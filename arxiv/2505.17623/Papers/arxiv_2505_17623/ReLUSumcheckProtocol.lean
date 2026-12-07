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

public import Papers.arxiv_2505_17623.ReLUAndNeuralNet
public import Papers.arxiv_2505_17623.TranscriptTreeBridges
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Interactive ReLU Sum-Check Protocol (Algorithm 7)

Formalizes **Algorithm 7** (`main.tex:748-791`):
* `reluDualSumcheckReduction`: interactive degree-3 sum-check augmented with two
  `polyCommitOpenReduction` (Algorithm 2) calls on `P_A` and `P_Y` checking
  `c_v.value = Ĩ(s, r) · (ã(r)^2 - ỹ(r)^2)` (repairing the missing squares at `main.tex:786`);
* zero-error completeness (`reluDualSumcheck_complete` and witness-preserving variant
  `reluDualSumcheck_complete_fixed`);
* interactive soundness (`reluDualSumcheck_sound`) with error `3 v / |F|` modulo
  polynomial-commitment cheating (`ReLUSumcheckCheats`);
* computable `Type`-level special-soundness transcript-tree extractor (`reluDualSumcheckExtract`,
  `reluDualSumcheck_tree_extract`) and explicit computable bridges from `ReLUSumcheckCheats`
  trees to `ReLUSumcheckDLogRelTuple` (`reluSumcheckCheatsPairExtract`,
  `reluSumcheckCheats_pair_implies_dlogRel`, `reluSumcheckCheatsTreeExtract`,
  `reluSumcheckCheats_tree_implies_dlogRel`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Algorithm 7: Sum-Check Protocol for Equality Check with Dual PolyCommits -/

/-- Generators for Algorithm 7 (`main.tex:748-791`). -/
structure ReLUSumcheckParams (v : ℕ) (G : Type) where
  /-- Left generators for `ã` (`g`). -/
  gA : Fin (2 ^ v) → G
  /-- Right generators for `ã` (`h`). -/
  hA : Fin (2 ^ v) → G
  /-- Left generators for `ỹ` (`g`). -/
  gY : Fin (2 ^ v) → G
  /-- Right generators for `ỹ` (`h`). -/
  hY : Fin (2 ^ v) → G
  /-- Base generator `u`. -/
  u : G

/-- Statement for Algorithm 7: commitments `P_A, P_Y` and evaluation challenge `s ∈ F^v`. -/
structure ReLUSumcheckStmt (v : ℕ) (F G : Type) where
  /-- Commitment to `ã`. -/
  pA : G
  /-- Commitment to `ỹ`. -/
  pY : G
  /-- Challenge vector `s ∈ F^v`. -/
  s : Fin v → F

/-- Witness for Algorithm 7: Boolean-hypercube tables `(a, y)`. -/
structure ReLUSumcheckWit (v : ℕ) (F : Type) where
  /-- Left hypercube function `a : (Fin v → Bool) → F`. -/
  a : (Fin v → Bool) → F
  /-- Right hypercube function `y : (Fin v → Bool) → F`. -/
  y : (Fin v → Bool) → F

/-- Protocol specification for Algorithm 7's two polynomial-commitment openings and final check. -/
@[reducible, expose] def reluSumcheckOpenSpec (v : ℕ) (F G : Type) [Monoid F] : Spec :=
  ([] ++ polyCommitSpec F G v) ++ (([] ++ polyCommitSpec F G v) ++ [])

/-- Full protocol specification of Algorithm 7 (`main.tex:748-791`). -/
@[reducible, expose] def reluSumcheckSpec (v : ℕ) (F G : Type) [Semiring F] : Spec :=
  ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) v) ++
    reluSumcheckOpenSpec v F G

/-- Initial claim phase of Algorithm 7 verifying the claimed equality sum `w = 0`. -/
@[expose] noncomputable def reluSumcheckClaimPhase {v : ℕ} {F G : Type} [Field F] [DecidableEq F] :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover F (OracleInterface.full F)]
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G × Sumcheck.Claim F 0) (ReLUSumcheckWit v F) where
  prover st wit :=
    let w : F := MvPolynomial.eval st.s (reluEqPoly wit.a wit.y)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (w, (st, ⟨Fin.elim0, w⟩), wit))
  verifier :=
    { samplers := ()
      decide := fun st _ => do
        let w : F ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover F (OracleInterface.full F)])
          (.inr (.inl ()))
        return if w = 0 then some (st, ⟨Fin.elim0, w⟩) else none }

/-- Degree-3 sum-check rounds phase of Algorithm 7 over `reluSumcheckPoly`. -/
@[expose] noncomputable def reluSumcheckRoundsPhase {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) v)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (ReLUSumcheckWit v F) :=
  reluSumcheckClaimPhase.append
    (framedSumcheckRoundsReduction 3 v
      (fun (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) =>
        reluSumcheckPoly wit.a wit.y st.s))

/-- Dual-`PolyCommit` opening and final squared check phase of Algorithm 7 (`main.tex:780-786`). -/
@[expose] noncomputable def reluSumcheckOpenPhase {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (reluSumcheckOpenSpec v F G)
      (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F) :=
  let stepA :=
    (pureCheckReduction
      (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) =>
        (x, (⟨x.1.pA, x.2.challenges⟩ : PolyCommitStmt v F G)))
      (fun (wit : ReLUSumcheckWit v F) => (wit, wit.a)) (fun _ => true)).append
      (Reduction.frame
        (Ctx := ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (WCtx := ReLUSumcheckWit v F)
        (polyCommitOpenReduction e prm.gA prm.hA prm.u))
  let stepY :=
    ((pureCheckReduction
      (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × (PolyCommitOut v F G × Unit)) =>
        ((x.1, x.2.1.val), (⟨x.1.1.pY, x.1.2.challenges⟩ : PolyCommitStmt v F G)))
      (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => (w.1, w.1.y))
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) (WCtx := ReLUSumcheckWit v F)
        (polyCommitOpenReduction e prm.gY prm.hY prm.u))).append
      (pureCheckReduction
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) => x.1.1.1)
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => w.1)
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) =>
          let idVal := ∏ i : Fin v,
            (x.1.1.1.s i * x.1.1.2.challenges i +
              (1 - x.1.1.1.s i) * (1 - x.1.1.2.challenges i))
          decide (x.1.1.2.value = idVal * (x.1.2 ^ 2 - x.2.1.val ^ 2))))
  stepA.append stepY

/-- **Algorithm 7 (`main.tex:748-791`)**: degree-3 sum-check augmented
with two interactive `polyCommitOpenReduction` (Algorithm 2) calls on `P_A` and `P_Y`,
checking `f(r) = Ĩ(s, r) · (ã(r)^2 - ỹ(r)^2)` (repaired from missing squares at `main.tex:786`).
-/
@[expose] noncomputable def reluDualSumcheckReduction {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (reluSumcheckSpec v F G)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F) :=
  reluSumcheckRoundsPhase.append (reluSumcheckOpenPhase e prm)

/-- Input/output relation for Algorithm 7: `P_A, P_Y` commit to `a, y` and `a b ^ 2 = y b ^ 2`
for every `b ∈ {0, 1}^v`. -/
@[expose] def reluSumcheckRel {v : ℕ} {F G : Type} [CommRing F] [AddCommMonoid G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) : Prop :=
  st.pA = vectorCommit prm.gA (wit.a ∘ e.symm) ∧ st.pY = vectorCommit prm.gY (wit.y ∘ e.symm) ∧
    ∀ b : Fin v → Bool, wit.a b ^ 2 = wit.y b ^ 2

/-- Definitional unfolding of `reluSumcheckRoundsPhase`. -/
theorem reluSumcheckRoundsPhase_def {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] :
    (reluSumcheckRoundsPhase (v := v) (F := F) (G := G)) =
      reluSumcheckClaimPhase.append
        (framedSumcheckRoundsReduction 3 v
          (fun (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) =>
            reluSumcheckPoly wit.a wit.y st.s)) := rfl

/-- Definitional unfolding of `reluSumcheckOpenPhase`. -/
theorem reluSumcheckOpenPhase_def {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G) :
    (reluSumcheckOpenPhase (F := F) e prm) =
      ((pureCheckReduction
          (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) =>
            (x, (⟨x.1.pA, x.2.challenges⟩ : PolyCommitStmt v F G)))
          (fun (wit : ReLUSumcheckWit v F) => (wit, wit.a)) (fun _ => true)).append
        (Reduction.frame
          (Ctx := ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (WCtx := ReLUSumcheckWit v F)
          (polyCommitOpenReduction e prm.gA prm.hA prm.u))).append
      (((pureCheckReduction
          (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × (PolyCommitOut v F G × Unit)) =>
            ((x.1, x.2.1.val), (⟨x.1.1.pY, x.1.2.challenges⟩ : PolyCommitStmt v F G)))
          (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => (w.1, w.1.y))
          (fun _ => true)).append
          (Reduction.frame
            (Ctx := (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) (WCtx := ReLUSumcheckWit v F)
            (polyCommitOpenReduction e prm.gY prm.hY prm.u))).append
        (pureCheckReduction
          (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
              (PolyCommitOut v F G × Unit)) => x.1.1.1)
          (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => w.1)
          (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
              (PolyCommitOut v F G × Unit)) =>
            let idVal := ∏ i : Fin v,
              (x.1.1.1.s i * x.1.1.2.challenges i +
                (1 - x.1.1.1.s i) * (1 - x.1.1.2.challenges i))
            decide (x.1.1.2.value = idVal * (x.1.2 ^ 2 - x.2.1.val ^ 2))))) := rfl

/-- Definitional unfolding of `reluDualSumcheckReduction`. -/
theorem reluDualSumcheckReduction_def {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G) :
    (reluDualSumcheckReduction (F := F) e prm) =
      reluSumcheckRoundsPhase.append (reluSumcheckOpenPhase e prm) := rfl

/-- Generic completeness of `reluSumcheckClaimPhase` for any invariant ensuring `a^2 = y^2`. -/
theorem reluSumcheckClaimPhase_complete_of {v : ℕ} {F G : Type}
    [Field F] [DecidableEq F]
    (inv : ReLUSumcheckStmt v F G → ReLUSumcheckWit v F → Prop)
    (hsq : ∀ st wit, inv st wit → ∀ b : Fin v → Bool, wit.a b ^ 2 = wit.y b ^ 2) :
    reluSumcheckClaimPhase.Complete World.plain inv
      (fun (out, c₀) (wit : ReLUSumcheckWit v F) => inv out wit ∧
        Sumcheck.partialSum (reluSumcheckPoly wit.a wit.y out.s) c₀.challenges = c₀.value) 0 := by
  intro st wit hrel
  have hpoly0 : reluEqPoly wit.a wit.y = 0 :=
    (relu_sq_eq_iff_poly_zero wit.a wit.y).mp (hsq st wit hrel)
  have hw0 : MvPolynomial.eval st.s (reluEqPoly wit.a wit.y) = 0 := by rw [hpoly0, map_zero]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [reluSumcheckClaimPhase, runStrategy, plainLaw_bind, plainLaw_pure,
    _root_.PMF.pure_bind, Verifier.outputOn, Spec.Transcript.challenges]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  refine ⟨?_, hrel, ?_⟩
  · simp only [hw0]
    change (if (0 : F) = 0 then some (st, (⟨Fin.elim0, 0⟩ : Sumcheck.Claim F 0)) else none) =
      some (st, ⟨Fin.elim0, 0⟩)
    simp only [ite_true]
  · rw [Subsingleton.elim (⟨Fin.elim0, _⟩ : Sumcheck.Claim F 0).challenges Fin.elim0,
      partialSum_reluSumcheckPoly_eq]

/-- Witness-preserving completeness of Algorithm 7 (`reluDualSumcheckReduction`). -/
theorem reluDualSumcheck_complete_fixed {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (wit₀ : ReLUSumcheckWit v F) :
    (reluDualSumcheckReduction (F := F) (G := G) e prm).Complete World.plain
      (fun st w => reluSumcheckRel e prm st w ∧ w = wit₀)
      (fun out w => reluSumcheckRel e prm out w ∧ w = wit₀) 0 := by
  have h1 := reluSumcheckClaimPhase_complete_of (v := v) (F := F) (G := G)
    (fun st w => reluSumcheckRel e prm st w ∧ w = wit₀) (fun _ _ h => h.1.2.2)
  have h2 := framedSumcheckRoundsReduction_complete (F := F) 3 v
    (fun (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) =>
      reluSumcheckPoly wit.a wit.y st.s)
    (fun st wit => reluSumcheckRel e prm st wit ∧ wit = wit₀)
    (fun st wit _ j => degreeOf_reluSumcheckPoly_le wit.a wit.y st.s j)
  have h12 := h1.append h2
  have hchkA :
      (pureCheckReduction
        (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) =>
          (x, (⟨x.1.pA, x.2.challenges⟩ : PolyCommitStmt v F G)))
        (fun (wit : ReLUSumcheckWit v F) => (wit, wit.a)) (fun _ => true)).Complete World.plain
        (fun (st, c_v) wit => (reluSumcheckRel e prm st wit ∧ wit = wit₀) ∧
          MvPolynomial.eval c_v.challenges (reluSumcheckPoly wit.a wit.y st.s) = c_v.value)
        (fun (x, stA) (wit, fA) =>
          ((reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
            MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value) ∧
          (fA = wit₀.a ∧ (x, stA).2.z = x.2.challenges ∧ polyCommitInRel e prm.gA stA fA)) 0 := by
    refine pureCheckReduction_complete fun ⟨st, c_v⟩ wit ⟨⟨hst, hwit⟩, hev⟩ => ?_
    subst hwit; exact ⟨rfl, ⟨⟨hst, rfl⟩, hev⟩, rfl, rfl, hst.1⟩
  have hstepA := hchkA.append (polyCommitOpenReduction_frame_complete e prm.gA prm.hA prm.u
    (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (wit : ReLUSumcheckWit v F) =>
      (reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
        MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value)
    (fun _ => wit₀.a) (fun x => x.2.challenges))
  have hchkY :
      (pureCheckReduction
        (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) ×
            (PolyCommitOut v F G × Unit)) =>
          ((x.1, x.2.1.val), (⟨x.1.1.pY, x.1.2.challenges⟩ : PolyCommitStmt v F G)))
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => (w.1, w.1.y))
        (fun _ => true)).Complete World.plain
        (fun (x, outA) (wit, fA) =>
          ((reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
            MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value) ∧
          (fA.1 = wit₀.a ∧ outA.1.z = x.2.challenges ∧ polyCommitOutRel e prm.gA outA.1 fA.1))
        (fun ((x, va), stY) (wit, fY) =>
          ((reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
            x.2.value = MvPolynomial.eval (Sum.elim x.1.s x.2.challenges) (idMatrixMLE v) *
              (va ^ 2 - MvPolynomial.eval x.2.challenges (mle wit.y) ^ 2)) ∧
          (fY = wit₀.y ∧ ((x, va), stY).2.z = x.2.challenges ∧
            polyCommitInRel e prm.gY stY fY)) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨st, c_v⟩, ⟨outA, _⟩⟩ ⟨wit, ⟨fA, _⟩⟩
        ⟨⟨⟨hst, hwit⟩, hev⟩, ⟨hfA, hzA, _, hvalA⟩⟩ => ?_
    subst hwit
    dsimp only at hfA hzA hvalA
    rw [hfA, hzA] at hvalA
    rw [eval_reluSumcheckPoly] at hev
    refine ⟨rfl, ⟨⟨hst, rfl⟩, ?_⟩, rfl, rfl, hst.2.1⟩
    rw [← hev, hvalA]
  have hstepY := hchkY.append (polyCommitOpenReduction_frame_complete e prm.gY prm.hY prm.u
    (fun ((x, va) : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F)
         (wit : ReLUSumcheckWit v F) =>
      (reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
        x.2.value = MvPolynomial.eval (Sum.elim x.1.s x.2.challenges) (idMatrixMLE v) *
          (va ^ 2 - MvPolynomial.eval x.2.challenges (mle wit.y) ^ 2))
    (fun _ => wit₀.y) (fun (x, _) => x.2.challenges))
  have hchkFinal :
      (pureCheckReduction
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) => x.1.1.1)
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => w.1)
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) =>
          let idVal := ∏ i : Fin v,
            (x.1.1.1.s i * x.1.1.2.challenges i +
              (1 - x.1.1.1.s i) * (1 - x.1.1.2.challenges i))
          decide (x.1.1.2.value = idVal * (x.1.2 ^ 2 - x.2.1.val ^ 2)))).Complete World.plain
        (fun ((x, va), outY) (wit, fY) =>
          ((reluSumcheckRel e prm x.1 wit ∧ wit = wit₀) ∧
            x.2.value = MvPolynomial.eval (Sum.elim x.1.s x.2.challenges) (idMatrixMLE v) *
              (va ^ 2 - MvPolynomial.eval x.2.challenges (mle wit.y) ^ 2)) ∧
          (fY.1 = wit₀.y ∧ outY.1.z = x.2.challenges ∧ polyCommitOutRel e prm.gY outY.1 fY.1))
        (fun out w => reluSumcheckRel e prm out w ∧ w = wit₀) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨⟨st, c_v⟩, va⟩, ⟨outY, _⟩⟩ ⟨wit, ⟨fY, _⟩⟩
        ⟨⟨⟨hst, hwit⟩, hval⟩, ⟨hfY, hzY, _, hvalY⟩⟩ => ?_
    subst hwit
    dsimp only at hfY hzY hvalY
    rw [hfY, hzY] at hvalY
    have hdecide : c_v.value =
        (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
          (va ^ 2 - outY.val ^ 2) := by
      rw [hval, hvalY, eval_idMatrixMLE]
    exact ⟨by simp [hdecide], hst, rfl⟩
  have hopen := hstepA.append (hstepY.append hchkFinal)
  have hall := h12.append hopen
  dsimp only [reluDualSumcheckReduction, reluSumcheckRoundsPhase, reluSumcheckOpenPhase]
  simpa only [zero_add] using hall

/-- **Completeness of Algorithm 7 (`main.tex:748-791`)**: honest execution succeeds with `0` error
and establishes `reluSumcheckRel`. -/
theorem reluDualSumcheck_complete {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G) :
    (reluDualSumcheckReduction (F := F) (G := G) e prm).Complete World.plain
      (reluSumcheckRel e prm) (reluSumcheckRel e prm) 0 := by
  intro st wit hrel
  have hfix := reluDualSumcheck_complete_fixed e prm wit st wit ⟨hrel, rfl⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hfix ⊢
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hfix
  intro ⟨hout, hrel_out⟩
  exact hr ⟨hout, hrel_out.1⟩

/-- Embedded polynomial-commitment cheating event for Algorithm 7 relative to committed tables
`(a₀, y₀)`. -/
@[expose] def ReLUSumcheckCheats {v : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (τ : Spec.Transcript (reluSumcheckSpec v F G)) : Prop :=
  let sp := Spec.Transcript.split
    ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) v)
    (reluSumcheckOpenSpec v F G) τ
  let sp1 := Spec.Transcript.split
    [.prover F (OracleInterface.full F)] (iterSpec (fun _ => Sumcheck.roundSpec F) v) sp.1
  let w : F := sp1.1.1
  let τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v) := sp1.2
  let spOpen := Spec.Transcript.split ([] ++ polyCommitSpec F G v)
    (([] ++ polyCommitSpec F G v) ++ []) sp.2
  let τ_pcA : Spec.Transcript (polyCommitSpec F G v) :=
    (Spec.Transcript.split [] (polyCommitSpec F G v) spOpen.1).2
  let spOpen2 := Spec.Transcript.split ([] ++ polyCommitSpec F G v) [] spOpen.2
  let τ_pcY : Spec.Transcript (polyCommitSpec F G v) :=
    (Spec.Transcript.split [] (polyCommitSpec F G v) spOpen2.1).2
  ∃ c_v, (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_v ∧
    (PolyCommitCheats e prm.gA prm.hA prm.u st.pA a₀ c_v.challenges τ_pcA ∨
     PolyCommitCheats e prm.gY prm.hY prm.u st.pY y₀ c_v.challenges τ_pcY)

private theorem reluSumcheckOpenPhase_outputOn {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (c_v : Sumcheck.Claim F v)
    (τ_open : Spec.Transcript (reluSumcheckOpenSpec v F G))
    (out : ReLUSumcheckStmt v F G)
    (hvo : (reluSumcheckOpenPhase (F := F) (G := G) e prm).verifier.outputOn
      (st, c_v) τ_open = some out) :
    out = st ∧
    ∃ outA outY,
      let spOpen := Spec.Transcript.split ([] ++ polyCommitSpec F G v)
        (([] ++ polyCommitSpec F G v) ++ []) τ_open
      let τ_pcA := (Spec.Transcript.split [] (polyCommitSpec F G v) spOpen.1).2
      let spOpen2 := Spec.Transcript.split ([] ++ polyCommitSpec F G v) [] spOpen.2
      let τ_pcY := (Spec.Transcript.split [] (polyCommitSpec F G v) spOpen2.1).2
      (polyCommitOpenReduction e prm.gA prm.hA prm.u).verifier.outputOn
        ⟨st.pA, c_v.challenges⟩ τ_pcA = some (outA, ()) ∧
      (polyCommitOpenReduction e prm.gY prm.hY prm.u).verifier.outputOn
        ⟨st.pY, c_v.challenges⟩ τ_pcY = some (outY, ()) ∧
      c_v.value =
        (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
          (outA.val ^ 2 - outY.val ^ 2) := by
  dsimp only [reluSumcheckOpenPhase, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨midA, hmidA, hstepY⟩ := hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidA
  obtain ⟨stA, hstA, hframeA⟩ := hmidA
  rw [Verifier.outputOn_pureCheckReduction] at hstA
  simp only [ite_true, Option.some.injEq] at hstA; subst hstA
  rw [Verifier.outputOn_frame] at hframeA
  obtain ⟨⟨outA, uA⟩, hipaA, hmidA_eq⟩ := Option.map_eq_some_iff.mp hframeA
  cases uA; subst hmidA_eq
  rw [outputOn_append, Option.bind_eq_some_iff] at hstepY
  obtain ⟨midY, hmidY, hfinal⟩ := hstepY
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidY
  obtain ⟨stY, hstY, hframeY⟩ := hmidY
  rw [Verifier.outputOn_pureCheckReduction] at hstY
  simp only [ite_true, Option.some.injEq] at hstY; subst hstY
  rw [Verifier.outputOn_frame] at hframeY
  obtain ⟨⟨outY, uY⟩, hipaY, hmidY_eq⟩ := Option.map_eq_some_iff.mp hframeY
  cases uY; subst hmidY_eq
  rw [Verifier.outputOn_pureCheckReduction] at hfinal
  split_ifs at hfinal with hdec
  rw [Option.some.injEq] at hfinal; subst hfinal
  rw [decide_eq_true_eq] at hdec
  exact ⟨rfl, outA, outY, hipaA, hipaY, hdec⟩

/-- Every accepting transcript of `reluDualSumcheckReduction` preserves `st`. -/
theorem reluDualSumcheck_output_preserves {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G)
    (τ : Spec.Transcript (reluSumcheckSpec v F G))
    (out : ReLUSumcheckStmt v F G)
    (hout : (reluDualSumcheckReduction (F := F) (G := G) e prm).verifier.outputOn st τ =
      some out) :
    out = st := by
  dsimp only [reluDualSumcheckReduction, reluSumcheckRoundsPhase, Reduction.append] at hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hout
  obtain ⟨midR, hmidR, hopen⟩ := hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidR
  obtain ⟨midC, hmidC, hsc⟩ := hmidR
  let spC := (Spec.Transcript.split [.prover F (OracleInterface.full F)]
    (iterSpec (fun _ => Sumcheck.roundSpec F) v)
    (Spec.Transcript.split _ (reluSumcheckOpenSpec v F G) τ).1).1
  have hspC : spC = (spC.1, ()) := by cases spC; rfl
  let w₀ := spC.1
  have hqC : (reluSumcheckClaimPhase (v := v) (F := F) (G := G)).verifier.outputOn st spC =
      if w₀ = 0 then some (st, ⟨Fin.elim0, w₀⟩) else none := by
    rw [hspC]
    simp only [reluSumcheckClaimPhase, Verifier.outputOn, w₀]
    rfl
  rw [hqC] at hmidC
  split_ifs at hmidC with hw0
  rw [Option.some.injEq] at hmidC
  subst hmidC
  rw [Verifier.outputOn_framedSumcheck] at hsc
  obtain ⟨c_v, _, hc_eq⟩ := Option.map_eq_some_iff.mp hsc
  subst hc_eq
  exact (reluSumcheckOpenPhase_outputOn e prm st c_v _ out hopen).1

/-- **Interactive Soundness of Algorithm 7 (`main.tex:748-791`)**: for commitments `P_A, P_Y` to
`a₀, y₀` and any fixed challenge `st.s` where `eval st.s (reluEqPoly a₀ y₀) ≠ 0`, the verifier
accepts without triggering `ReLUSumcheckCheats` with probability at most `3 v / |F|`. -/
theorem reluDualSumcheck_sound {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (_hPA : st.pA = vectorCommit prm.gA (a₀ ∘ e.symm))
    (_hPY : st.pY = vectorCommit prm.gY (y₀ ∘ e.symm))
    (hne : MvPolynomial.eval st.s (reluEqPoly a₀ y₀) ≠ 0)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (reluSumcheckSpec v F G) α)) :
    (World.plain.eval ((reluDualSumcheckReduction (F := F) (G := G) e prm).verifier.execute
        st P_strat)).toOuterMeasure
        {r | r.output.isSome ∧ ¬ ReLUSumcheckCheats e prm st a₀ y₀ r.transcript} ≤
      v * ((3 : ℝ≥0∞) / Fintype.card F) := by
  let V_c := (reluSumcheckClaimPhase (v := v) (F := F) (G := G)).verifier
  let V_sc := (framedSumcheckRoundsReduction 3 v
    (fun (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) =>
      reluSumcheckPoly wit.a wit.y st.s)).verifier
  let V_open := (reluSumcheckOpenPhase (F := F) (G := G) e prm).verifier
  have hout_open : ∀ (w : F)
      (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v))
      (τ_open : Spec.Transcript (reluSumcheckOpenSpec v F G))
      (c_v : Sumcheck.Claim F v) (out : ReLUSumcheckStmt v F G),
      V_open.outputOn (st, c_v) τ_open = some out →
      (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_v →
      MvPolynomial.eval c_v.challenges (reluSumcheckPoly a₀ y₀ st.s) = c_v.value ∨
        ReLUSumcheckCheats e prm st a₀ y₀
          (Spec.Transcript.append
            ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) v)
            (reluSumcheckOpenSpec v F G)
            (Spec.Transcript.append [.prover F (OracleInterface.full F)]
              (iterSpec (fun _ => Sumcheck.roundSpec F) v) (w, ()) τ_sc)
            τ_open) := by
    intro w τ_sc τ_open c_v out hvo hsc
    obtain ⟨hout_eq, outA, outY, hipaA, hipaY, hdec⟩ :=
      reluSumcheckOpenPhase_outputOn e prm st c_v _ out hvo
    subst out
    have hpcA := polyCommitOpen_output_sound e prm.gA prm.hA prm.u
      ⟨st.pA, c_v.challenges⟩ a₀ _ outA hipaA
    have hpcY := polyCommitOpen_output_sound e prm.gY prm.hY prm.u
      ⟨st.pY, c_v.challenges⟩ y₀ _ outY hipaY
    rcases hpcA.2.2 with hvalA | hcheatA
    · rcases hpcY.2.2 with hvalY | hcheatY
      · refine Or.inl ?_
        rw [eval_reluSumcheckPoly, eval_idMatrixMLE, hdec, hvalA, hvalY]
      · refine Or.inr ⟨c_v, ?_, Or.inr ?_⟩
        · simpa [Spec.Transcript.split_append] using hsc
        · simpa [Spec.Transcript.split_append] using hcheatY
    · refine Or.inr ⟨c_v, ?_, Or.inl ?_⟩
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
          (iterSpec (fun _ => Sumcheck.roundSpec F) v) ·) <$>
        ((ProverStrategy.split _ (reluSumcheckOpenSpec v F G) ·) <$> P_strat) >>=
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
  by_cases hw : w = 0
  · subst hw
    have hsum_ne : Sumcheck.partialSum (reluSumcheckPoly a₀ y₀ st.s) Fin.elim0 ≠ 0 := by
      rw [partialSum_reluSumcheckPoly_eq]; exact hne
    have hsc_bound := sumcheckRoundsVerifier_sound_eval 3 v (reluSumcheckPoly a₀ y₀ st.s)
      (degreeOf_reluSumcheckPoly_le a₀ y₀ st.s) ⟨Fin.elim0, 0⟩ hsum_ne (pure kw)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsc_bound
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
        {r | ∃ c_n, (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, 0⟩ r.1 = some c_n ∧
          MvPolynomial.eval c_n.challenges (reluSumcheckPoly a₀ y₀ st.s) = c_n.value}ᶜ _ 0
        fun (τ_sc, stOpen) _ hr => ?_) ?_
    · dsimp only [Function.comp_apply]
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun rO hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      obtain ⟨hsome, hnocheat⟩ := hev
      rcases Option.isSome_iff_exists.mp hsome with ⟨out, hout⟩
      change ((V_c.append V_sc).append V_open).outputOn st _ = some out at hout
      rw [outputOn_append, Spec.Transcript.split_append, outputOn_append,
        Spec.Transcript.split_append] at hout
      obtain ⟨mid1, hmid1, hopen⟩ := Option.bind_eq_some_iff.mp hout
      obtain ⟨mid0, hmid0, hsc_raw⟩ := Option.bind_eq_some_iff.mp hmid1
      have hq : V_c.outputOn st (0, ()) = some (st, ⟨Fin.elim0, 0⟩) := by
        simp only [V_c, reluSumcheckClaimPhase, Verifier.outputOn]
        change (if (0 : F) = 0 then some (st, (⟨Fin.elim0, 0⟩ : Sumcheck.Claim F 0))
            else none) =
          some (st, ⟨Fin.elim0, 0⟩)
        simp only [ite_true]
      rw [hq, Option.some.injEq] at hmid0
      subst hmid0
      rw [Verifier.outputOn_framedSumcheck] at hsc_raw
      obtain ⟨c_v, hsc, hc_eq⟩ := Option.map_eq_some_iff.mp hsc_raw
      subst hc_eq
      rcases hout_open 0 τ_sc rO.1 c_v out hopen hsc with hev | hcheat
      · exact hr ⟨c_v, hsc, hev⟩
      · exact hnocheat hcheat
    · rw [compl_compl, add_zero]
      have hsmp : V_sc.samplers = (sumcheckRoundsVerifier F 3 v).samplers :=
        framedSumcheckRoundsReduction_samplers 3 v _
      rw [hsmp]
      refine le_trans ?_ (by simpa only [Nat.cast_ofNat] using hsc_bound)
      exact MeasureTheory.measure_mono fun r hr => by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq] using hr
  · refine le_trans
      (Cslib.Probability.PMF.toOuterMeasure_bind_le (error := 0) _ _ _ fun (τ_sc, stOpen) => ?_)
      zero_le
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun rO hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨hsome, _⟩ := hev
    rcases Option.isSome_iff_exists.mp hsome with ⟨out, hout⟩
    change ((V_c.append V_sc).append V_open).outputOn st _ = some out at hout
    rw [outputOn_append, Spec.Transcript.split_append, outputOn_append,
      Spec.Transcript.split_append] at hout
    obtain ⟨mid1, hmid1, _⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨mid0, hmid0, _⟩ := Option.bind_eq_some_iff.mp hmid1
    have hq : V_c.outputOn st (w, ()) = none := by
      simp only [V_c, reluSumcheckClaimPhase, Verifier.outputOn]
      change (if w = 0 then some (st, (⟨Fin.elim0, w⟩ : Sumcheck.Claim F 0)) else none) = none
      simp [hw]
    rw [hq] at hmid0
    cases hmid0

/-! ### Special-Soundness Transcript-Tree Extraction & DLog Bridge (Algorithm 7) -/

/-- Explicit discrete-logarithm relation tuple among either `(gA, hA, u)` or `(gY, hY, u)` of
Algorithm 7 (`ReLUSumcheckParams`). -/
inductive ReLUSumcheckDLogRelTuple (v : ℕ) (F : Type) : Type where
  /-- Relation in the `A`-matrix generators `(gA, hA, u)`. -/
  | aRel : DLogRelTuple (Fin (2 ^ v)) F → ReLUSumcheckDLogRelTuple v F
  /-- Relation in the `Y`-matrix generators `(gY, hY, u)`. -/
  | yRel : DLogRelTuple (Fin (2 ^ v)) F → ReLUSumcheckDLogRelTuple v F

/-- Validity of a `ReLUSumcheckDLogRelTuple` with respect to `prm`. -/
@[expose] def ReLUSumcheckDLogRelTuple.Valid {v : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (prm : ReLUSumcheckParams v G) : ReLUSumcheckDLogRelTuple v F → Prop
  | .aRel rel => rel.Valid prm.gA prm.hA prm.u
  | .yRel rel => rel.Valid prm.gY prm.hY prm.u

/-- Validity characterization for `ReLUSumcheckDLogRelTuple.aRel`. -/
theorem ReLUSumcheckDLogRelTuple.valid_aRel_iff {v : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (prm : ReLUSumcheckParams v G) (rel : DLogRelTuple (Fin (2 ^ v)) F) :
    (ReLUSumcheckDLogRelTuple.aRel rel).Valid prm ↔ rel.Valid prm.gA prm.hA prm.u := by rfl

/-- Validity characterization for `ReLUSumcheckDLogRelTuple.yRel`. -/
theorem ReLUSumcheckDLogRelTuple.valid_yRel_iff {v : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (prm : ReLUSumcheckParams v G) (rel : DLogRelTuple (Fin (2 ^ v)) F) :
    (ReLUSumcheckDLogRelTuple.yRel rel).Valid prm ↔ rel.Valid prm.gY prm.hY prm.u := by rfl

/-- Construct a full `reluSumcheckSpec` transcript from `w`, `τ_sc`, `τ_pcA`, and `τ_pcY`. -/
@[expose] def mkReLUSumcheckTranscript {v : ℕ} {F G : Type} [Semiring F]
    (w : F) (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v))
    (τ_pcA : Spec.Transcript (polyCommitSpec F G v))
    (τ_pcY : Spec.Transcript (polyCommitSpec F G v)) :
    Spec.Transcript (reluSumcheckSpec v F G) :=
  Spec.Transcript.append
    ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) v)
    (reluSumcheckOpenSpec v F G)
    (Spec.Transcript.append [.prover F (OracleInterface.full F)]
      (iterSpec (fun _ => Sumcheck.roundSpec F) v) (w, ()) τ_sc)
    (Spec.Transcript.append ([] ++ polyCommitSpec F G v) (([] ++ polyCommitSpec F G v) ++ [])
      τ_pcA (Spec.Transcript.append ([] ++ polyCommitSpec F G v) [] τ_pcY ()))

/-- Accepting output characterization for `reluDualSumcheckReduction` on
`mkReLUSumcheckTranscript`. -/
theorem reluDualSumcheck_outputOn_split {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (w : F)
    (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v))
    (τ_pcA : Spec.Transcript (polyCommitSpec F G v))
    (τ_pcY : Spec.Transcript (polyCommitSpec F G v))
    (out : ReLUSumcheckStmt v F G)
    (hout : (reluDualSumcheckReduction (F := F) (G := G) e prm).verifier.outputOn st
      (mkReLUSumcheckTranscript w τ_sc τ_pcA τ_pcY) = some out) :
    out = st ∧ w = 0 ∧
    ∃ c_v outA outY,
      (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_v ∧
      (polyCommitOpenReduction e prm.gA prm.hA prm.u).verifier.outputOn
        ⟨st.pA, c_v.challenges⟩ τ_pcA = some (outA, ()) ∧
      (polyCommitOpenReduction e prm.gY prm.hY prm.u).verifier.outputOn
        ⟨st.pY, c_v.challenges⟩ τ_pcY = some (outY, ()) ∧
      c_v.value =
        (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
          (outA.val ^ 2 - outY.val ^ 2) := by
  dsimp only [reluDualSumcheckReduction, reluSumcheckRoundsPhase,
    reluSumcheckOpenPhase, mkReLUSumcheckTranscript, Reduction.append] at hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
  obtain ⟨midR, hmidR, hopen⟩ := hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmidR
  obtain ⟨midC, hmidC, hsc⟩ := hmidR
  have hqC : (reluSumcheckClaimPhase (v := v) (F := F) (G := G)).verifier.outputOn st (w, ()) =
      if w = 0 then some (st, ⟨Fin.elim0, w⟩) else none := rfl
  rw [hqC] at hmidC
  split_ifs at hmidC with hw0
  rw [Option.some.injEq] at hmidC
  subst hmidC
  rw [Verifier.outputOn_framedSumcheck] at hsc
  obtain ⟨c_v, hc_sc, hc_eq⟩ := Option.map_eq_some_iff.mp hsc
  subst hc_eq
  obtain ⟨hout_eq, outA, outY, houtA, houtY, hdec⟩ :=
    reluSumcheckOpenPhase_outputOn e prm st c_v _ out hopen
  subst out
  simp only [Spec.Transcript.split_append] at houtA houtY
  exact ⟨rfl, hw0, c_v, outA, outY, hc_sc, houtA, houtY, hdec⟩

/-- Transcript tree for Algorithm 7 (`reluDualSumcheckReduction`), combining a `4^v`-branching
sum-check tree with two `2 × 4^v` polynomial-commitment opening trees at every sum-check leaf. -/
structure ReLUSumcheckTranscriptTree (v : ℕ) (F G : Type) [Semiring F] where
  /-- Prover's initial claimed sum `w` (checked `w = 0` by the verifier). -/
  w : F
  /-- `4^v`-branching degree-3 sum-check transcript tree. -/
  sc : SumcheckTranscriptTree F 3 v
  /-- Opening tree for `P_A` at each sum-check challenge leaf `q`. -/
  pcA : (Fin v → Fin 4) → PolyCommitTranscriptTree v F G
  /-- Opening tree for `P_Y` at each sum-check challenge leaf `q`. -/
  pcY : (Fin v → Fin 4) → PolyCommitTranscriptTree v F G

/-- Valid challenge distinctness predicate for `ReLUSumcheckTranscriptTree`. -/
@[expose] def ReLUSumcheckTranscriptTree.ValidChallenges {v : ℕ} {F G : Type} [Semiring F]
    (tr : ReLUSumcheckTranscriptTree v F G) : Prop :=
  tr.sc.DistinctChallenges ∧ ∀ q, (tr.pcA q).ipa.ValidChallenges ∧ (tr.pcY q).ipa.ValidChallenges

/-- Concrete `Spec.Transcript (reluSumcheckSpec v F G)` at leaf `(q, sA, pA, sY, pY)`. -/
@[expose] def ReLUSumcheckTranscriptTree.transcriptAt {v : ℕ} {F G : Type} [Semiring F]
    (tr : ReLUSumcheckTranscriptTree v F G) (q : Fin v → Fin 4)
    (sA : Bool) (pA : Fin v → Fin 4) (sY : Bool) (pY : Fin v → Fin 4) :
    Spec.Transcript (reluSumcheckSpec v F G) :=
  mkReLUSumcheckTranscript tr.w (tr.sc.transcriptAt q)
    ((tr.pcA q).transcriptAt sA pA) ((tr.pcY q).transcriptAt sY pY)

/-- Characterization of `ReLUSumcheckCheats` on `ReLUSumcheckTranscriptTree.transcriptAt`. -/
theorem reluSumcheckCheats_transcriptAt_iff {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (tr : ReLUSumcheckTranscriptTree v F G) (q : Fin v → Fin 4)
    (sA : Bool) (pA : Fin v → Fin 4) (sY : Bool) (pY : Fin v → Fin 4) :
    ReLUSumcheckCheats e prm st a₀ y₀ (tr.transcriptAt q sA pA sY pY) ↔
      ∃ c_v, (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, tr.w⟩
          (tr.sc.transcriptAt q) = some c_v ∧
        (PolyCommitCheats e prm.gA prm.hA prm.u st.pA a₀ c_v.challenges
            ((tr.pcA q).transcriptAt sA pA) ∨
         PolyCommitCheats e prm.gY prm.hY prm.u st.pY y₀ c_v.challenges
            ((tr.pcY q).transcriptAt sY pY)) := by
  simp only [ReLUSumcheckCheats, ReLUSumcheckTranscriptTree.transcriptAt,
    mkReLUSumcheckTranscript, Spec.Transcript.split_append, List.nil_append]
  rfl

/-- Computable `Type`-level extractor for Algorithm 7 (`reluDualSumcheckReduction`):
operates purely on transcript field scalars over `[Field F] [DecidableEq F]` and returns either
`none` (certifying `eval st.s (reluEqPoly a₀ y₀) = 0`) or `some rel` with an explicit
`ReLUSumcheckDLogRelTuple`. -/
@[expose] def reluDualSumcheckExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ y₀ : (Fin v → Bool) → F)
    (tr : ReLUSumcheckTranscriptTree v F G) : Option (ReLUSumcheckDLogRelTuple v F) :=
  findSomeFinFun 4 fun q : Fin v → Fin 4 =>
    let chal := tr.sc.challengesAt q
    match polyCommitOpenTreeExtract e a₀ chal (tr.pcA q) with
    | some relA => some (.aRel relA)
    | none =>
      match polyCommitOpenTreeExtract e y₀ chal (tr.pcY q) with
      | some relY => some (.yRel relY)
      | none => none

/-- **Computable special soundness of Algorithm 7 (`reluDualSumcheckReduction`)**:
over arbitrary `[AddCommGroup G] [Module F G]` (with zero commitment-injectivity or span
hypotheses), `reluDualSumcheckExtract` either certifies `eval st.s (reluEqPoly a₀ y₀) = 0`
(`none`) or returns a concrete valid `ReLUSumcheckDLogRelTuple` (`some rel`). -/
theorem reluDualSumcheck_tree_extract {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (hPA : st.pA = vectorCommit prm.gA (a₀ ∘ e.symm))
    (hPY : st.pY = vectorCommit prm.gY (y₀ ∘ e.symm))
    (tr : ReLUSumcheckTranscriptTree v F G) (hval : tr.ValidChallenges)
    (hacc : ∀ q sA pA sY pY, ∃ out,
      (reluDualSumcheckReduction (F := F) (G := G) e prm).verifier.outputOn st
        (tr.transcriptAt q sA pA sY pY) = some out) :
    match reluDualSumcheckExtract e a₀ y₀ tr with
    | none => MvPolynomial.eval st.s (reluEqPoly a₀ y₀) = 0
    | some rel => rel.Valid prm := by
  let q₀ : Fin v → Fin 4 := fun _ => 0
  obtain ⟨out₀, hout₀⟩ := hacc q₀ false (fun _ => 0) false (fun _ => 0)
  have hw0 : tr.w = 0 :=
    (reluDualSumcheck_outputOn_split e prm st tr.w (tr.sc.transcriptAt q₀)
      ((tr.pcA q₀).transcriptAt false (fun _ => 0))
      ((tr.pcY q₀).transcriptAt false (fun _ => 0)) out₀ hout₀).2.1
  have hleaf : ∀ q : Fin v → Fin 4, ∃ c_v : Sumcheck.Claim F v,
      (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
        some c_v ∧
      c_v.challenges = tr.sc.challengesAt q ∧
      (polyCommitOpenTreeExtract e a₀ (tr.sc.challengesAt q) (tr.pcA q) = none →
        (tr.pcA q).val = MvPolynomial.eval (tr.sc.challengesAt q) (mle a₀)) ∧
      (∀ rel, polyCommitOpenTreeExtract e a₀ (tr.sc.challengesAt q) (tr.pcA q) = some rel →
        rel.Valid prm.gA prm.hA prm.u) ∧
      (polyCommitOpenTreeExtract e y₀ (tr.sc.challengesAt q) (tr.pcY q) = none →
        (tr.pcY q).val = MvPolynomial.eval (tr.sc.challengesAt q) (mle y₀)) ∧
      (∀ rel, polyCommitOpenTreeExtract e y₀ (tr.sc.challengesAt q) (tr.pcY q) = some rel →
        rel.Valid prm.gY prm.hY prm.u) ∧
      c_v.value =
        (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
          ((tr.pcA q).val ^ 2 - (tr.pcY q).val ^ 2) := by
    intro q
    have hsplit_q : ∀ sA pA sY pY, ∃ c_v outA outY,
        (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
          some c_v ∧
        (polyCommitOpenReduction e prm.gA prm.hA prm.u).verifier.outputOn
          ⟨st.pA, c_v.challenges⟩ ((tr.pcA q).transcriptAt sA pA) = some (outA, ()) ∧
        (polyCommitOpenReduction e prm.gY prm.hY prm.u).verifier.outputOn
          ⟨st.pY, c_v.challenges⟩ ((tr.pcY q).transcriptAt sY pY) = some (outY, ()) ∧
        c_v.value =
          (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
            (outA.val ^ 2 - outY.val ^ 2) := by
      intro sA pA sY pY
      obtain ⟨out, hout⟩ := hacc q sA pA sY pY
      exact (reluDualSumcheck_outputOn_split e prm st tr.w (tr.sc.transcriptAt q)
        ((tr.pcA q).transcriptAt sA pA) ((tr.pcY q).transcriptAt sY pY) out hout).2.2
    obtain ⟨c_v, outA0, outY0, hsc_q, houtA0, houtY0, hchk0⟩ :=
      hsplit_q false (fun _ => 0) false (fun _ => 0)
    have hchal : c_v.challenges = tr.sc.challengesAt q :=
      sumcheckRoundsVerifier_outputOn_challenges 3 ⟨Fin.elim0, tr.w⟩ tr.sc q c_v hsc_q
    have haccA : ∀ sA pA, ∃ outA,
        (polyCommitOpenReduction e prm.gA prm.hA prm.u).verifier.outputOn
          ⟨st.pA, tr.sc.challengesAt q⟩ ((tr.pcA q).transcriptAt sA pA) = some (outA, ()) := by
      intro sA pA
      obtain ⟨c', outA, _, hsc', houtA, _, _⟩ := hsplit_q sA pA false (fun _ => 0)
      rw [hsc_q, Option.some.injEq] at hsc'
      subst hsc'
      rw [← hchal]
      exact ⟨outA, houtA⟩
    have haccY : ∀ sY pY, ∃ outY,
        (polyCommitOpenReduction e prm.gY prm.hY prm.u).verifier.outputOn
          ⟨st.pY, tr.sc.challengesAt q⟩ ((tr.pcY q).transcriptAt sY pY) = some (outY, ()) := by
      intro sY pY
      obtain ⟨c', _, outY, hsc', _, houtY, _⟩ := hsplit_q false (fun _ => 0) sY pY
      rw [hsc_q, Option.some.injEq] at hsc'
      subst hsc'
      rw [← hchal]
      exact ⟨outY, houtY⟩
    have hvA := polyCommitOpen_transcriptTree_extract e prm.gA prm.hA prm.u
      st.pA a₀ hPA (tr.sc.challengesAt q) (tr.pcA q) (hval.2 q).1 haccA
    have hvY := polyCommitOpen_transcriptTree_extract e prm.gY prm.hY prm.u
      st.pY y₀ hPY (tr.sc.challengesAt q) (tr.pcY q) (hval.2 q).2 haccY
    have hA0_eq : outA0.val = (tr.pcA q).val :=
      congrArg PolyCommitOut.val
        ((polyCommitOpen_outputOn_iff e prm.gA prm.hA prm.u ⟨st.pA, c_v.challenges⟩
          (tr.pcA q).val ((tr.pcA q).ipa.transcriptAt false (fun _ => 0)) outA0).mp houtA0).1
    have hY0_eq : outY0.val = (tr.pcY q).val :=
      congrArg PolyCommitOut.val
        ((polyCommitOpen_outputOn_iff e prm.gY prm.hY prm.u ⟨st.pY, c_v.challenges⟩
          (tr.pcY q).val ((tr.pcY q).ipa.transcriptAt false (fun _ => 0)) outY0).mp houtY0).1
    refine ⟨c_v, hsc_q, hchal,
      fun h => by rw [h] at hvA; exact hvA,
      fun rel h => by rw [h] at hvA; exact hvA,
      fun h => by rw [h] at hvY; exact hvY,
      fun rel h => by rw [h] at hvY; exact hvY, ?_⟩
    rw [hchk0, hA0_eq, hY0_eq]
  cases hfind : reluDualSumcheckExtract e a₀ y₀ tr with
  | some rel =>
    dsimp only [reluDualSumcheckExtract] at hfind
    obtain ⟨q, hq⟩ := findSomeFinFun_eq_some _ rel hfind
    obtain ⟨_, _, _, _, hvA_some, _, hvY_some, _⟩ := hleaf q
    cases hA : polyCommitOpenTreeExtract e a₀ (tr.sc.challengesAt q) (tr.pcA q) with
    | some relA => rw [hA] at hq; cases hq; exact hvA_some relA hA
    | none =>
      rw [hA] at hq
      cases hY : polyCommitOpenTreeExtract e y₀ (tr.sc.challengesAt q) (tr.pcY q) with
      | some relY => rw [hY] at hq; cases hq; exact hvY_some relY hY
      | none => rw [hY] at hq; cases hq
  | none =>
    dsimp only [reluDualSumcheckExtract] at hfind
    rw [findSomeFinFun_eq_none] at hfind
    have hsc_leaves : ∀ q : Fin v → Fin 4, ∃ c_v : Sumcheck.Claim F v,
        (sumcheckRoundsVerifier F 3 v).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
          some c_v ∧
        MvPolynomial.eval c_v.challenges (reluSumcheckPoly a₀ y₀ st.s) = c_v.value := by
      intro q
      obtain ⟨c_v, hsc_q, hchal, hvA_none, _, hvY_none, _, hchk⟩ := hleaf q
      have hq := hfind q
      cases hA : polyCommitOpenTreeExtract e a₀ (tr.sc.challengesAt q) (tr.pcA q) with
      | some relA => rw [hA] at hq; cases hq
      | none =>
        cases hY : polyCommitOpenTreeExtract e y₀ (tr.sc.challengesAt q) (tr.pcY q) with
        | some relY => rw [hA, hY] at hq; cases hq
        | none =>
          refine ⟨c_v, hsc_q, ?_⟩
          rw [eval_reluSumcheckPoly, eval_idMatrixMLE, hchk, hvA_none hA, hvY_none hY, hchal]
    have hsum := sumcheckRoundsVerifier_tree_extract 3 v (reluSumcheckPoly a₀ y₀ st.s)
      (degreeOf_reluSumcheckPoly_le a₀ y₀ st.s) ⟨Fin.elim0, tr.w⟩ tr.sc hval.1 hsc_leaves
    rw [partialSum_reluSumcheckPoly_eq, hw0] at hsum
    exact hsum

/-- Computable candidate pair extractor for `ReLUSumcheckCheats` at a fixed sum-check prefix
`τ_sc` and two opening trees `(trA, trY)`, computed strictly from transcript field scalars. -/
@[expose] def reluSumcheckCheatsPairExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ y₀ : (Fin v → Bool) → F)
    (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v))
    (trA : PolyCommitTranscriptTree v F G) (trY : PolyCommitTranscriptTree v F G) :
    ReLUSumcheckDLogRelTuple v F × ReLUSumcheckDLogRelTuple v F :=
  let chal := sumcheckTranscriptChallenges τ_sc
  ( .aRel (polyCommitCheatsExtract e a₀ chal trA),
    .yRel (polyCommitCheatsExtract e y₀ chal trY) )

/-- **Pairwise bridge from `ReLUSumcheckCheats` to `ReLUSumcheckDLogRelTuple`**: at any fixed
sum-check prefix `(w, τ_sc)` with independent `2 × 4^v` opening trees `(trA, trY)` whose joint
leaves all trigger `ReLUSumcheckCheats`, at least one of the two explicitly constructed tuples
in `reluSumcheckCheatsPairExtract` is valid. -/
theorem reluSumcheckCheats_pair_implies_dlogRel {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (hPA : st.pA = vectorCommit prm.gA (a₀ ∘ e.symm))
    (hPY : st.pY = vectorCommit prm.gY (y₀ ∘ e.symm))
    (w : F) (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) v))
    (trA : PolyCommitTranscriptTree v F G) (trY : PolyCommitTranscriptTree v F G)
    (hvalA : trA.ipa.ValidChallenges) (hvalY : trY.ipa.ValidChallenges)
    (hcheat : ∀ sA pA sY pY,
      ReLUSumcheckCheats e prm st a₀ y₀
        (mkReLUSumcheckTranscript w τ_sc (trA.transcriptAt sA pA) (trY.transcriptAt sY pY))) :
    let res := reluSumcheckCheatsPairExtract e a₀ y₀ τ_sc trA trY
    res.1.Valid prm ∨ res.2.Valid prm := by
  have h0 := hcheat false (fun _ => 0) false (fun _ => 0)
  simp only [ReLUSumcheckCheats, mkReLUSumcheckTranscript, Spec.Transcript.split_append,
    List.nil_append] at h0
  obtain ⟨c_v, hsc, _⟩ := h0
  have hchal : c_v.challenges = sumcheckTranscriptChallenges τ_sc :=
    sumcheckRoundsVerifier_outputOn_transcriptChallenges 3 ⟨Fin.elim0, w⟩ τ_sc c_v hsc
  have hdisj : ∀ sA pA sY pY,
      PolyCommitCheats e prm.gA prm.hA prm.u st.pA a₀ c_v.challenges (trA.transcriptAt sA pA) ∨
      PolyCommitCheats e prm.gY prm.hY prm.u st.pY y₀ c_v.challenges (trY.transcriptAt sY pY) := by
    intro sA pA sY pY
    have hs := hcheat sA pA sY pY
    simp only [ReLUSumcheckCheats, mkReLUSumcheckTranscript, Spec.Transcript.split_append,
      List.nil_append] at hs
    obtain ⟨c', hsc', hc'⟩ := hs
    rw [hsc, Option.some.injEq] at hsc'
    subst hsc'
    exact hc'
  dsimp only [reluSumcheckCheatsPairExtract]
  by_cases hAllA : ∀ sA pA,
      PolyCommitCheats e prm.gA prm.hA prm.u st.pA a₀ c_v.challenges (trA.transcriptAt sA pA)
  · refine Or.inl ?_
    rw [← hchal]
    exact polyCommitCheats_tree_implies_dlogRel e prm.gA prm.hA prm.u st.pA a₀ hPA
      c_v.challenges trA hvalA hAllA
  · refine Or.inr ?_
    push Not at hAllA
    obtain ⟨sA₀, pA₀, hnA⟩ := hAllA
    have hAllY : ∀ sY pY,
        PolyCommitCheats e prm.gY prm.hY prm.u st.pY y₀ c_v.challenges (trY.transcriptAt sY pY) :=
      fun sY pY => (hdisj sA₀ pA₀ sY pY).resolve_left hnA
    rw [← hchal]
    exact polyCommitCheats_tree_implies_dlogRel e prm.gY prm.hY prm.u st.pY y₀ hPY
      c_v.challenges trY hvalY hAllY

/-- Computable candidate pair extractor for `ReLUSumcheckCheats` over a full
`ReLUSumcheckTranscriptTree`. -/
@[expose] def reluSumcheckCheatsTreeExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ y₀ : (Fin v → Bool) → F)
    (tr : ReLUSumcheckTranscriptTree v F G) :
    ReLUSumcheckDLogRelTuple v F × ReLUSumcheckDLogRelTuple v F :=
  let q₀ : Fin v → Fin 4 := fun _ => 0
  reluSumcheckCheatsPairExtract e a₀ y₀ (tr.sc.transcriptAt q₀) (tr.pcA q₀) (tr.pcY q₀)

/-- **Full-tree bridge from `ReLUSumcheckCheats` to `ReLUSumcheckDLogRelTuple`**: any
`ReLUSumcheckTranscriptTree` whose leaves all trigger `ReLUSumcheckCheats` yields at least one
valid tuple in `reluSumcheckCheatsTreeExtract`. -/
theorem reluSumcheckCheats_tree_implies_dlogRel {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (st : ReLUSumcheckStmt v F G) (a₀ y₀ : (Fin v → Bool) → F)
    (hPA : st.pA = vectorCommit prm.gA (a₀ ∘ e.symm))
    (hPY : st.pY = vectorCommit prm.gY (y₀ ∘ e.symm))
    (tr : ReLUSumcheckTranscriptTree v F G) (hval : tr.ValidChallenges)
    (hcheat : ∀ q sA pA sY pY,
      ReLUSumcheckCheats e prm st a₀ y₀ (tr.transcriptAt q sA pA sY pY)) :
    let res := reluSumcheckCheatsTreeExtract e a₀ y₀ tr
    res.1.Valid prm ∨ res.2.Valid prm :=
  let q₀ : Fin v → Fin 4 := fun _ => 0
  reluSumcheckCheats_pair_implies_dlogRel e prm st a₀ y₀ hPA hPY tr.w
    (tr.sc.transcriptAt q₀) (tr.pcA q₀) (tr.pcY q₀) (hval.2 q₀).1 (hval.2 q₀).2
    (hcheat q₀)

end Papers.arxiv_2505_17623
