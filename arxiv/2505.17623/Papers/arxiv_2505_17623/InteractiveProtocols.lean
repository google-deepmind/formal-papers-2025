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

public import CslibFrontier.Computability.Interactive.Sumcheck
public import Papers.arxiv_2505_17623.BulletproofExtraction
public import Papers.arxiv_2505_17623.VectorCommitAndBulletproofs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive Protocol Reductions for IPA, PolyCommit, and Range Proofs

Formalizes Algorithms 2, 3, and 6 of `arXiv:2505.17623` as `Cslib.Interactive.Reduction`
protocols in the plain public-coin model, together with:
* sequential union-bound composition (`Verifier.execute_append_union_le`) and context-framing
  combinators (`Reduction.frame`, `pureCheckReduction`);
* power-of-two padding (`padPow2`) and `Nat.clog 2` bounds (`pow_clog_two_le`);
* Algorithm 3 (`ipaReduction`): completeness (`ipaReduction_complete`), transcript equivalence with
  `ipaVerify` (`ipaReduction_outputOn_iff`), and complexity counts (`ipaCommElems`,
  `ipaProverOps`, `ipaVerifierOps`);
* Algorithm 2 (`polyCommitOpenReduction`): completeness (`polyCommitOpenReduction_complete`),
  cheating-event decomposition (`PolyCommitCheats`, `polyCommitOpen_output_sound`), and
  complexity counts (`polyCommitCommElems`, `polyCommitProverOps`, `polyCommitVerifierOps`);
* Algorithm 6 (`rangeProofReduction`): completeness (`rangeProofReduction_complete`),
  Schwartz–Zippel over `Fˣ × F` + embedded-IPA union-bound soundness
  (`rangeProofReduction_sound`), and complexity counts (`rangeProofCommElems`,
  `rangeProofProverOps`, `rangeProofVerifierOps`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### General Sequential Union Bound, Framing Combinators, and Padding -/

/-- General sequential union-bound composition for two plain-model verifiers: if `V₁` satisfies an
acceptance predicate `good₁` except with probability at most `ε₁`, `event` never holds when `V₁`
rejects, and whenever `V₁` accepts with `good₁` the continuation `V₂` satisfies `event` with
probability at most `ε₂`, then `V₁.append V₂` satisfies `event` with probability at most
`ε₁ + ε₂`. -/
theorem Verifier.execute_append_union_le {s₁ s₂ : Spec} {S₁ S₂ S₃ : Type}
    (V₁ : Verifier Cslib.OracleSpec.empty s₁ S₁ S₂)
    (V₂ : Verifier Cslib.OracleSpec.empty s₂ S₂ S₃)
    (x : S₁) {α : Type}
    (P : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) (s₁ ++ s₂) α))
    (good₁ : Spec.Transcript s₁ → S₂ → Prop)
    (event : Execution (s₁ ++ s₂) S₃ α → Prop)
    (hnone : ∀ τ₁ (r₂ : Execution s₂ S₃ α), V₁.outputOn x τ₁ = none →
      ¬ event ⟨Spec.Transcript.append s₁ s₂ τ₁ r₂.transcript, none, r₂.result⟩)
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : (World.plain.eval (V₁.execute x ((ProverStrategy.split s₁ s₂ ·) <$> P))).toOuterMeasure
      {r₁ | ∃ y, r₁.output = some y ∧ ¬ good₁ r₁.transcript y} ≤ ε₁)
    (h₂ : ∀ τ₁ y, V₁.outputOn x τ₁ = some y → good₁ τ₁ y →
      ∀ (Q : ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) s₂ α),
        (World.plain.eval (V₂.execute y (pure Q))).toOuterMeasure
          {r₂ | event ⟨Spec.Transcript.append s₁ s₂ τ₁ r₂.transcript, r₂.output, r₂.result⟩} ≤
          ε₂) :
    (World.plain.eval ((V₁.append V₂).execute x P)).toOuterMeasure {r | event r} ≤ ε₁ + ε₂ := by
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at h₁ ⊢
  rw [Verifier.plainLaw_run_append]
  refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun r₁ _ hr₁ => ?_)
    (add_le_add h₁ le_rfl)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_and] at hr₁
  rw [PMF.toOuterMeasure_map_apply]
  cases hout : V₁.outputOn x r₁.1 with
  | none =>
    refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, outputOn_append,
      Spec.Transcript.split_append, hout, Option.bind_none] at hr₂
    exact hnone r₁.1 ⟨r₂.1, none, r₂.2⟩ hout hr₂
  | some y =>
    have hgood : good₁ r₁.1 y := not_not.mp (hr₁ y hout)
    have hl₂ := h₂ r₁.1 y hout hgood r₁.2
    simp only [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
      plainLaw_pure, _root_.PMF.pure_bind] at hl₂
    refine (MeasureTheory.measure_mono fun r₂ hr₂ => ?_).trans hl₂
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, outputOn_append,
      Spec.Transcript.split_append, hout, Option.bind_some] at hr₂ ⊢
    exact hr₂

/-- Maps a post-processing function over the terminal output of a `ProverStrategy`. -/
@[expose] def proverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP} {α β : Type} (f : α → β) :
    ∀ (s : Spec), ProverStrategy (Cslib.ProbOracleComp oP) s α →
      ProverStrategy (Cslib.ProbOracleComp oP) s β
  | [], a => f a
  | .prover _ _ :: s, st =>
    Bind.bind (m := Cslib.ProbOracleComp oP) st fun p => pure (p.1, proverStrategyMap f s p.2)
  | .verifier _ :: s, st =>
    fun c => Bind.bind (m := Cslib.ProbOracleComp oP) (st c) fun st' =>
      pure (proverStrategyMap f s st')

private theorem runStrategy_proverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP}
    {s : Spec} {α β : Type}
    (smp : Spec.PerChallenge Cslib.ProbComp s)
    (st : ProverStrategy (Cslib.ProbOracleComp oP) s α) (f : α → β) :
    runStrategy s smp (proverStrategyMap f s st) =
      (fun r => (r.1, f r.2)) <$> runStrategy s smp st := by
  induction s generalizing α β with
  | nil => simp [proverStrategyMap, runStrategy]
  | cons r s ih =>
    cases r with
    | prover M I =>
      simp only [proverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext p
      rw [ih]; simp [map_eq_bind_pure_comp]
    | verifier C =>
      simp only [proverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext c
      congr 1; funext st'
      rw [ih]; simp [map_eq_bind_pure_comp]

/-- Frame a plain-model reduction with a read-only context statement `Ctx` and witness `WCtx`. -/
@[expose] noncomputable def Reduction.frame {s : Spec} {S₁ W₁ S₂ W₂ Ctx WCtx : Type}
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s
      (Ctx × S₁) (WCtx × W₁) (Ctx × S₂) (WCtx × W₂) where
  prover st w :=
    (proverStrategyMap (fun (y, w') => ((st.1, y), (w.1, w'))) s) <$> R.prover st.2 w.2
  verifier :=
    { samplers := R.verifier.samplers
      decide := fun st ch => Option.map (st.1, ·) <$> R.verifier.decide st.2 ch }

/-- `Verifier.outputOn` of a framed reduction propagates the context statement. -/
theorem Verifier.outputOn_frame {s : Spec} {S₁ W₁ S₂ W₂ Ctx WCtx : Type}
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂)
    (ctx : Ctx) (x : S₁) (τ : Spec.Transcript s) :
    (Reduction.frame (WCtx := WCtx) R).verifier.outputOn (ctx, x) τ =
      (R.verifier.outputOn x τ).map (ctx, ·) := by
  simp only [Reduction.frame, Verifier.outputOn, Cslib.OracleComp.interpret_map]
  rfl

/-- Verifier samplers of a framed reduction coincide with the underlying verifier's samplers. -/
theorem Reduction.frame_samplers {s : Spec} {S₁ W₁ S₂ W₂ Ctx WCtx : Type}
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂) :
    (Reduction.frame (Ctx := Ctx) (WCtx := WCtx) R).verifier.samplers = R.verifier.samplers := by
  rfl

/-- Completeness of a framed reduction lifts from the underlying reduction for any relation on the
carried context and witness. -/
theorem Reduction.Complete.frame {s : Spec} {S₁ W₁ S₂ W₂ Ctx WCtx : Type}
    {R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop} (relCtx : Ctx → WCtx → Prop) {ε : ℝ≥0∞}
    (h : R.Complete World.plain rel₁ rel₂ ε) :
    (Reduction.frame R).Complete World.plain
      (fun (c, x) (wc, w) => relCtx c wc ∧ rel₁ x w)
      (fun (c, y) (wc, w') => relCtx c wc ∧ rel₂ y w') ε := by
  rintro ⟨c, x⟩ ⟨wc, w⟩ ⟨hc, hx⟩
  have hrun := h x w hx
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hrun ⊢
  have hlaw :
      plainLaw ((Reduction.frame (Ctx := Ctx) (WCtx := WCtx) R).prover (c, x) (wc, w) >>=
          runStrategy s (Reduction.frame (Ctx := Ctx) (WCtx := WCtx) R).verifier.samplers) =
      (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).map
        fun r => (r.1, ((c, r.2.1), (wc, r.2.2))) := by
    simp only [Reduction.frame, plainLaw_bind, plainLaw_map, _root_.PMF.bind_map,
      _root_.PMF.map_bind]
    congr 1; funext st
    simp only [Function.comp_def, runStrategy_proverStrategyMap, plainLaw_map]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hrun
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Verifier.outputOn_frame] at hr ⊢
  dsimp only [Execution.output, Execution.result] at hr ⊢
  intro ⟨hout, hrel⟩
  apply hr
  refine ⟨?_, hc, hrel⟩
  rw [hout]
  rfl

/-- A zero-round reduction applying a deterministic output map and Boolean check. -/
@[expose] noncomputable def pureCheckReduction {S₁ W₁ S₂ W₂ : Type}
    (outStmt : S₁ → S₂) (outWit : W₁ → W₂) (check : S₁ → Bool) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [] S₁ W₁ S₂ W₂ where
  prover st w := pure (outStmt st, outWit w)
  verifier :=
    { samplers := ()
      decide := fun st _ => pure (if check st then some (outStmt st) else none) }

/-- `Verifier.outputOn` of `pureCheckReduction` evaluates the deterministic check. -/
theorem Verifier.outputOn_pureCheckReduction {S₁ W₁ S₂ W₂ : Type}
    (outStmt : S₁ → S₂) (outWit : W₁ → W₂) (check : S₁ → Bool)
    (st : S₁) (τ : Spec.Transcript []) :
    (pureCheckReduction outStmt outWit check :
      Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [] S₁ W₁ S₂ W₂).verifier.outputOn
      st τ = if check st then some (outStmt st) else none := by
  simp [pureCheckReduction, Verifier.outputOn]; rfl

/-- Completeness of `pureCheckReduction` when `check st = true` on valid inputs. -/
theorem pureCheckReduction_complete {S₁ W₁ S₂ W₂ : Type}
    {outStmt : S₁ → S₂} {outWit : W₁ → W₂} {check : S₁ → Bool}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    (hchk : ∀ st w, rel₁ st w → check st = true ∧ rel₂ (outStmt st) (outWit w)) :
    (pureCheckReduction outStmt outWit check).Complete World.plain rel₁ rel₂ 0 := by
  intro st w hrel
  obtain ⟨hc, hr⟩ := hchk st w hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [pureCheckReduction, runStrategy, Verifier.outputOn, hc, ite_true]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨rfl, hr⟩))

/-- Upper bound `2 ^ Nat.clog 2 N ≤ 2 * N` for any `N ≥ 1`. -/
theorem pow_clog_two_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hgt
  · decide
  · have hc : Nat.clog 2 N ≠ 0 := by
      intro h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) N
      rw [h0, pow_zero] at hle
      omega
    have hpos : 0 < Nat.clog 2 N := Nat.pos_of_ne_zero hc
    have hprev : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hle
      push Not at hle
      have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    calc
      2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.le_of_lt hprev)

/-- Pad a length-`M` vector to length `2 ^ Nat.clog 2 M`. -/
@[expose] def padPow2 {M : ℕ} {α : Type*} (zero : α) (v : Fin M → α) :
    Fin (2 ^ Nat.clog 2 M) → α :=
  fun i => if h : i.val < M then v ⟨i.val, h⟩ else zero

/-- Canonical embedding of `Fin M` into `Fin (2 ^ Nat.clog 2 M)`. -/
@[expose] def finToClog {M : ℕ} (i : Fin M) : Fin (2 ^ Nat.clog 2 M) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide : 1 < 2) M)⟩

/-- Value projection for `finToClog`. -/
theorem finToClog_val {M : ℕ} (i : Fin M) : (finToClog i).val = i.val := rfl

/-- `padPow2` agrees with `v` on embedded indices `finToClog i`. -/
@[simp]
theorem padPow2_finToClog {M : ℕ} {α : Type*} (zero : α) (v : Fin M → α) (i : Fin M) :
    padPow2 zero v (finToClog i) = v i := by
  unfold padPow2 finToClog
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- `padPow2` vanishes outside `M`. -/
theorem padPow2_of_ge {M : ℕ} {α : Type*} (zero : α) (v : Fin M → α)
    {i : Fin (2 ^ Nat.clog 2 M)} (hi : M ≤ i.val) : padPow2 zero v i = zero := by
  unfold padPow2
  split_ifs with h
  · omega
  · rfl

/-- `padPow2` agrees with `v` at any in-bounds index `i.val < M`. -/
theorem padPow2_of_lt {M : ℕ} {α : Type*} (zero : α) (v : Fin M → α)
    {i : Fin (2 ^ Nat.clog 2 M)} (hi : i.val < M) :
    padPow2 zero v i = v ⟨i.val, hi⟩ := by
  unfold padPow2; simp [hi]

private theorem vecInner_comm {ι F : Type*} [Fintype ι] [CommRing F] (a b : ι → F) :
    vecInner a b = vecInner b a := by
  simp only [vecInner_def]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Zero-padding preserves vector inner products. -/
theorem vecInner_padPow2 {M : ℕ} {F : Type*} [CommRing F] (a b : Fin M → F) :
    vecInner (padPow2 0 a) (padPow2 0 b) = vecInner a b := by
  classical
  simp only [vecInner_def]
  have hpart :
      ∑ i : Fin (2 ^ Nat.clog 2 M), padPow2 0 a i * padPow2 0 b i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => i.val < M),
          padPow2 0 a i * padPow2 0 b i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => ¬ i.val < M),
          padPow2 0 a i * padPow2 0 b i) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => ¬ i.val < M),
        padPow2 0 a i * padPow2 0 b i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [padPow2_of_ge 0 a hi, zero_mul]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun i _ => finToClog i) ?_ ?_ ?_ ?_).symm
  · intro i _; simp [finToClog, i.isLt]
  · intro i₁ _ i₂ _ h; ext; simpa [finToClog] using congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp only [padPow2_finToClog]

/-- Zero-padding preserves vector commitments on the prefix generators `g ∘ finToClog`. -/
theorem vectorCommit_padPow2 {M : ℕ} {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G]
    (g : Fin (2 ^ Nat.clog 2 M) → G) (a : Fin M → F) :
    vectorCommit g (padPow2 0 a) = vectorCommit (g ∘ finToClog) a := by
  classical
  simp only [vectorCommit_def]
  have hpart :
      ∑ i : Fin (2 ^ Nat.clog 2 M), padPow2 0 a i • g i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => i.val < M),
          padPow2 0 a i • g i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => ¬ i.val < M),
          padPow2 0 a i • g i) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => ¬ i.val < M),
        padPow2 0 a i • g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [padPow2_of_ge 0 a hi, zero_smul]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun i _ => finToClog i) ?_ ?_ ?_ ?_).symm
  · intro i _; simp [finToClog, i.isLt]
  · intro i₁ _ i₂ _ h; ext; simpa [finToClog] using congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp only [padPow2_finToClog, Function.comp_apply]

/-- Zero-padding preserves dual Pedersen commitments on prefix generators. -/
theorem pedersenVecCommit_padPow2 {M : ℕ} {F G : Type*} [Semiring F] [AddCommMonoid G]
    [Module F G] (g h : Fin (2 ^ Nat.clog 2 M) → G) (a b : Fin M → F) :
    pedersenVecCommit g h (padPow2 0 a) (padPow2 0 b) =
      pedersenVecCommit (g ∘ finToClog) (h ∘ finToClog) a b := by
  simp only [pedersenVecCommit_def, vectorCommit_padPow2]

/-! ### Section 2.2 & Algorithm 3: Interactive Reduction for IPA -/

/-- Statement for the recursive `k`-round inner-product body (Algorithm 3 lines 592–608):
generators `(g, h, u)` and target commitment `P`. -/
structure IpaStmt (F G : Type) (k : ℕ) where
  /-- Left generators. -/
  g : Fin (2 ^ k) → G
  /-- Right generators. -/
  h : Fin (2 ^ k) → G
  /-- Inner-product base generator. -/
  u : G
  /-- Target commitment. -/
  P : G

/-- Witness `(a, b)` for `IpaStmt`. -/
structure IpaWit (F : Type) (k : ℕ) where
  /-- Left witness vector. -/
  a : Fin (2 ^ k) → F
  /-- Right witness vector. -/
  b : Fin (2 ^ k) → F

/-- Combined Pedersen–inner-product relation `P = g^a h^b u^{⟨a, b⟩}`. -/
@[expose] def ipaBodyRel {F G : Type} [Semiring F] [AddCommMonoid G] [Module F G] (k : ℕ) :
    IpaStmt F G k → IpaWit F k → Prop :=
  fun st w => st.P = pedersenVecCommit st.g st.h w.a w.b + vecInner w.a w.b • st.u

/-- Outer statement for Algorithm 3: generators `(g, h, u)`, Pedersen commitment `P`, and claimed
inner product `c`. -/
structure IpaClaim (F G : Type) (k : ℕ) where
  /-- Left generators. -/
  g : Fin (2 ^ k) → G
  /-- Right generators. -/
  h : Fin (2 ^ k) → G
  /-- Base generator. -/
  u : G
  /-- Commitment `P = g^a h^b`. -/
  P : G
  /-- Claimed inner product `c = ⟨a, b⟩`. -/
  c : F

/-- Outer relation of Algorithm 3 (`main.tex:576-588`): `P = g^a h^b ∧ c = ⟨a, b⟩`. -/
@[expose] def ipaRel {F G : Type} [Semiring F] [AddCommMonoid G] [Module F G] (k : ℕ) :
    IpaClaim F G k → IpaWit F k → Prop :=
  fun st w => st.P = pedersenVecCommit st.g st.h w.a w.b ∧ st.c = vecInner w.a w.b

/-- One recursive round of Algorithm 3: prover sends `(L, R) ∈ G × G`, verifier sends nonzero
challenge `x ∈ Fˣ`. -/
abbrev ipaRoundSpec (F G : Type) [Monoid F] : Spec :=
  [.prover (G × G) (OracleInterface.full (G × G)), .verifier Fˣ]

/-- Protocol specification of the `k`-round recursive IPA body (`k` folding rounds followed by
final scalars `(a₀, b₀) ∈ F × F`). -/
@[reducible, expose] def ipaBodySpec (F G : Type) [Monoid F] : ℕ → Spec
  | 0 => [.prover (F × F) (OracleInterface.full (F × F))]
  | k + 1 => ipaRoundSpec F G ++ ipaBodySpec F G k

/-- Protocol specification of Algorithm 3 (`main.tex:576-612`): outer challenge `x₀ ∈ Fˣ`
followed by the `k`-round recursive IPA body. -/
@[reducible, expose] def ipaSpec (F G : Type) [Monoid F] (k : ℕ) : Spec :=
  .verifier Fˣ :: ipaBodySpec F G k

/-- One folding round of Algorithm 3 (`main.tex:597-606`), as an interactive reduction from
`ipaBodyRel (k + 1)` to `ipaBodyRel k`. -/
@[expose] noncomputable def ipaRoundReduction {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (ipaRoundSpec F G)
      (IpaStmt F G (k + 1)) (IpaWit F (k + 1)) (IpaStmt F G k) (IpaWit F k) where
  prover st w :=
    let L := ipaCommitL st.g st.h st.u w.a w.b
    let R := ipaCommitR st.g st.h st.u w.a w.b
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty
        ((G × G) × (Fˣ → Cslib.ProbOracleComp Cslib.OracleSpec.empty _)) from
      pure ((L, R), fun x =>
        pure (⟨ipaFoldG st.g (x : F), ipaFoldH st.h (x : F), st.u, ipaFoldP st.P L R (x : F)⟩,
          ⟨ipaFoldA w.a (x : F), ipaFoldB w.b (x : F)⟩)))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform Fˣ, ())
      decide := fun st c => do
        let LR ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec (ipaRoundSpec F G)) (.inr (.inl ()))
        return some ⟨ipaFoldG st.g c.1.val, ipaFoldH st.h c.1.val, st.u,
          ipaFoldP st.P LR.1 LR.2 c.1.val⟩ }

/-- A single folding round of IPA is perfectly complete. -/
theorem ipaRoundReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    (ipaRoundReduction (F := F) (G := G) k).Complete World.plain (ipaBodyRel (k + 1))
      (ipaBodyRel k) 0 := by
  intro st w hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [ipaRoundReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun x => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨rfl, ipa_fold_invariant st.g st.h st.u st.P w.a w.b x.ne_zero hrel⟩

/-- The `k`-round recursive IPA body (`main.tex:592-608`) as an interactive reduction to `Accept`.
-/
@[expose] noncomputable def ipaBodyReduction {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ k : ℕ, Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (ipaBodySpec F G k)
      (IpaStmt F G k) (IpaWit F k) Unit Unit
  | 0 =>
    { prover := fun _ w =>
        pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty ((F × F) × (Unit × Unit)) from
          pure ((w.a ⟨0, by decide⟩, w.b ⟨0, by decide⟩), ((), ())))
      verifier :=
        { samplers := ()
          decide := fun st _ => by
            classical
            exact do
              let ab ← Cslib.OracleComp.query
                (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec (ipaBodySpec F G 0))
                (.inr (.inl ()))
              return if st.P = ab.1 • st.g ⟨0, by decide⟩ + ab.2 • st.h ⟨0, by decide⟩ +
                  (ab.1 * ab.2) • st.u
                then some () else none } }
  | k + 1 => (ipaRoundReduction k).append (ipaBodyReduction k)

/-- Perfect completeness of `ipaBodyReduction`. -/
theorem ipaBodyReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ k : ℕ, (ipaBodyReduction (F := F) (G := G) k).Complete World.plain (ipaBodyRel k) Accept 0
  | 0 => by
    intro st w hrel
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [ipaBodyReduction, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind]
    have hsum0 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (2 ^ 0) → M),
        ∑ i : Fin (2 ^ 0), f i = f ⟨0, by decide⟩ := fun f =>
      Finset.sum_eq_single ⟨0, by decide⟩
        (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
        (fun h => absurd (Finset.mem_univ _) h)
    have hchk : st.P = w.a ⟨0, by decide⟩ • st.g ⟨0, by decide⟩ +
        w.b ⟨0, by decide⟩ • st.h ⟨0, by decide⟩ +
        (w.a ⟨0, by decide⟩ * w.b ⟨0, by decide⟩) • st.u := by
      rw [hrel, pedersenVecCommit_def, vectorCommit_def, vectorCommit_def, vecInner_def,
        hsum0, hsum0, hsum0]
    classical
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
      (ite_eq_right fun h => h ⟨?_, trivial⟩))
    change (if st.P = w.a ⟨0, by decide⟩ • st.g ⟨0, by decide⟩ +
        w.b ⟨0, by decide⟩ • st.h ⟨0, by decide⟩ +
        (w.a ⟨0, by decide⟩ * w.b ⟨0, by decide⟩) • st.u then some () else none) = some ()
    simp [hchk]
  | k + 1 => by
    have h : (ipaBodyReduction (F := F) (G := G) (k + 1)).Complete World.plain
        (ipaBodyRel (k + 1)) Accept (0 + 0) :=
      (ipaRoundReduction_complete (F := F) (G := G) k).append (ipaBodyReduction_complete k)
    simpa only [zero_add] using h

/-- Outer challenge stage `[.verifier Fˣ]` of Algorithm 3 (`main.tex:590`): samples `x₀ ∈ Fˣ`
and shifts `(g, h, u, P, c) ↦ (g, h, x₀ • u, P + c • (x₀ • u))`. -/
@[expose] noncomputable def ipaOuterReduction {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.verifier Fˣ]
      (IpaClaim F G k) (IpaWit F k) (IpaStmt F G k) (IpaWit F k) where
  prover st w :=
    pure (show Fˣ → Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from fun x₀ =>
      pure (⟨st.g, st.h, (x₀ : F) • st.u, st.P + st.c • ((x₀ : F) • st.u)⟩, w))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform Fˣ, ())
      decide := fun st c =>
        pure (some ⟨st.g, st.h, c.1.val • st.u, st.P + st.c • (c.1.val • st.u)⟩) }

/-- Completeness of `ipaOuterReduction`. -/
theorem ipaOuterReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    (ipaOuterReduction (F := F) (G := G) k).Complete World.plain (ipaRel k) (ipaBodyRel k) 0 := by
  intro st w ⟨hP, hc⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [ipaOuterReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    _root_.PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun x₀ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨rfl, by simp [ipaBodyRel, hP, hc]⟩

/-- **Algorithm 3 (`main.tex:576-612`)** as a composed
`Cslib.Interactive.Reduction` in the plain model. -/
@[expose] noncomputable def ipaReduction {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (ipaSpec F G k)
      (IpaClaim F G k) (IpaWit F k) Unit Unit :=
  (ipaOuterReduction k).append (ipaBodyReduction k)

/-- **Completeness of `ipaReduction` (`Algorithm 3`)**: honest runs accept with error `0`. -/
theorem ipaReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    (ipaReduction (F := F) (G := G) k).Complete World.plain (ipaRel k) Accept 0 := by
  have h : (ipaReduction (F := F) (G := G) k).Complete World.plain (ipaRel k) Accept (0 + 0) :=
    (ipaOuterReduction_complete (F := F) (G := G) k).append (ipaBodyReduction_complete k)
  simpa only [zero_add] using h

/-- Convert a transcript of `ipaBodySpec` into an `IpaTranscript` and vector of nonzero challenges.
-/
@[expose] def ipaBodyToTranscript {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, Spec.Transcript (ipaBodySpec F G k) → IpaTranscript G F k × (Fin k → F)
  | 0, ((a, b), ()) => (.base a b, Fin.elim0)
  | _ + 1, (LR, x, rest) =>
    let (tr, xs) := ipaBodyToTranscript rest
    (.step LR.1 LR.2 tr, Fin.cons (x : F) xs)

/-- An accepting transcript of `ipaBodyReduction` satisfies `ipaVerify` on the converted
`IpaTranscript`. -/
theorem ipaBodyReduction_outputOn_iff {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (st : IpaStmt F G k) (τ : Spec.Transcript (ipaBodySpec F G k)),
      (ipaBodyReduction (F := F) (G := G) k).verifier.outputOn st τ = some () ↔
        ipaVerify st.g st.h st.u st.P (ipaBodyToTranscript τ).2 (ipaBodyToTranscript τ).1
  | 0, st, ((a, b), ()) => by
    classical
    simp only [ipaBodyReduction, Verifier.outputOn, Spec.Transcript.challenges]
    change (if st.P = a • st.g ⟨0, by decide⟩ + b • st.h ⟨0, by decide⟩ + (a * b) • st.u
        then some () else none) = some () ↔ _
    simp [ipaVerify_base, ipaBodyToTranscript]
  | k + 1, st, (LR, x, rest) => by
    have ih := ipaBodyReduction_outputOn_iff (F := F) (G := G)
      ⟨ipaFoldG st.g (x : F), ipaFoldH st.h (x : F), st.u, ipaFoldP st.P LR.1 LR.2 (x : F)⟩
      rest
    let V₁ := (ipaRoundReduction (F := F) (G := G) k).verifier
    let V₂ := (ipaBodyReduction (F := F) (G := G) k).verifier
    let τ_full : Spec.Transcript (ipaRoundSpec F G ++ ipaBodySpec F G k) := (LR, x, rest)
    have hsplit : (ipaBodyReduction (F := F) (G := G) (k + 1)).verifier.outputOn st (LR, x, rest) =
        V₂.outputOn ⟨ipaFoldG st.g (x : F), ipaFoldH st.h (x : F), st.u,
          ipaFoldP st.P LR.1 LR.2 (x : F)⟩ rest := by
      change (V₁.append V₂).outputOn st τ_full = _
      rw [outputOn_append V₁ V₂ st τ_full]
      have hV₁ : V₁.outputOn st (Spec.Transcript.split (ipaRoundSpec F G) (ipaBodySpec F G k)
          τ_full).1 = some ⟨ipaFoldG st.g (x : F), ipaFoldH st.h (x : F), st.u,
            ipaFoldP st.P LR.1 LR.2 (x : F)⟩ := by
        simp only [V₁, ipaRoundReduction, Verifier.outputOn, Spec.Transcript.split,
          Spec.Transcript.challenges]
        rfl
      rw [hV₁, Option.bind_some]
      rfl
    rw [hsplit]
    simpa [ipaBodyToTranscript, ipaVerify_step] using ih

/-- An accepting transcript of `ipaReduction` reduces directly to `ipaVerify` with nonzero outer
challenge `τ.1 : Fˣ`. -/
theorem ipaReduction_outputOn_iff {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (st : IpaClaim F G k)
    (τ : Spec.Transcript (ipaSpec F G k)) :
    (ipaReduction (F := F) (G := G) k).verifier.outputOn st τ = some () ↔
      ipaVerify st.g st.h ((τ.1 : F) • st.u) (st.P + st.c • ((τ.1 : F) • st.u))
        (ipaBodyToTranscript τ.2).2 (ipaBodyToTranscript τ.2).1 := by
  have h := ipaBodyReduction_outputOn_iff
    ⟨st.g, st.h, (τ.1 : F) • st.u, st.P + st.c • ((τ.1 : F) • st.u)⟩ τ.2
  let V₁ := (ipaOuterReduction (F := F) (G := G) k).verifier
  let V₂ := (ipaBodyReduction (F := F) (G := G) k).verifier
  let τ_full : Spec.Transcript ([.verifier Fˣ] ++ ipaBodySpec F G k) := τ
  have hsplit : (ipaReduction (F := F) (G := G) k).verifier.outputOn st τ =
      V₂.outputOn ⟨st.g, st.h, (τ.1 : F) • st.u, st.P + st.c • ((τ.1 : F) • st.u)⟩ τ.2 := by
    change (V₁.append V₂).outputOn st τ_full = _
    rw [outputOn_append V₁ V₂ st τ_full]
    have hV₁ : V₁.outputOn st (Spec.Transcript.split [.verifier Fˣ] (ipaBodySpec F G k)
        τ_full).1 = some ⟨st.g, st.h, (τ.1 : F) • st.u,
          st.P + st.c • ((τ.1 : F) • st.u)⟩ := by
      simp only [V₁, ipaOuterReduction, Verifier.outputOn, Spec.Transcript.split,
        Spec.Transcript.challenges, Cslib.OracleComp.interpret_pure]
      rfl
    rw [hV₁, Option.bind_some]
    rfl
  rw [hsplit]
  exact h

/-- Group-element and field-element communication of Algorithm 3 (`main.tex:265`):
`2 * k` group elements (`(L, R)` per round) plus `2` final field elements (`a, b`). -/
@[expose] def ipaCommElems (k : ℕ) : ℕ := 2 * k + 2

/-- Definitional unfolding lemma for `ipaCommElems`. -/
theorem ipaCommElems_def (k : ℕ) : ipaCommElems k = 2 * k + 2 := rfl

/-- Every converted `ipaBodyToTranscript` sends exactly `2 * k` group elements (`main.tex:265`). -/
theorem ipaBody_groupElems_eq {F G : Type} [Monoid F] {k : ℕ}
    (τ : Spec.Transcript (ipaBodySpec F G k)) :
    ipaTranscriptGroupElems (ipaBodyToTranscript τ).1 = 2 * k :=
  ipaTranscriptGroupElems_eq _

/-- Prover group/field operation count for Algorithm 3 over length `2^k`:
each round `i` computes `L, R` and folds `g, h, a, b` in work `6 * 2 ^ (k - i)`. -/
@[expose] def ipaProverOps (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 6 * 2 ^ (k - i)

/-- Verifier group/field operation count for Algorithm 3 over length `2^k`:
each round `i` folds `g, h` in work `4 * 2 ^ (k - i)` plus `3` final scalar ops. -/
@[expose] def ipaVerifierOps (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 4 * 2 ^ (k - i) + 3

private theorem sum_pow_two_sub_le (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ (k - i) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ x ∈ Finset.range k, 2 ^ (k + 1 - (x + 1)) = 2 ^ (k - x) := fun x _ => by
      rw [Nat.succ_sub_succ_eq_sub]
    have h0 : 2 ^ (k + 1 - 0) = 2 * 2 ^ k := by rw [Nat.sub_zero, pow_succ']
    calc
      (∑ x ∈ Finset.range k, 2 ^ (k + 1 - (x + 1))) + 2 ^ (k + 1 - 0)
          = (∑ x ∈ Finset.range k, 2 ^ (k - x)) + 2 * 2 ^ k := by
            rw [Finset.sum_congr rfl hshift, h0]
      _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := Nat.add_le_add_right ih _
      _ = 2 * 2 ^ (k + 1) := by rw [pow_succ']; ring

/-- `ipaProverOps k` is `O(2^k)` (`≤ 12 * 2^k`). -/
theorem ipaProverOps_le (k : ℕ) : ipaProverOps k ≤ 12 * 2 ^ k := by
  unfold ipaProverOps
  rw [← Finset.mul_sum]
  exact le_trans (Nat.mul_le_mul_left 6 (sum_pow_two_sub_le k)) (by ring_nf; exact le_rfl)

/-- `ipaVerifierOps k` is `O(2^k)` (`≤ 8 * 2^k + 3`). -/
theorem ipaVerifierOps_le (k : ℕ) : ipaVerifierOps k ≤ 8 * 2 ^ k + 3 := by
  unfold ipaVerifierOps
  rw [← Finset.mul_sum]
  exact Nat.add_le_add_right
    (le_trans (Nat.mul_le_mul_left 4 (sum_pow_two_sub_le k)) (by ring_nf; exact le_rfl)) 3

/-! ### Section 2.3 & Algorithm 2: Interactive Polynomial Commitment Scheme -/

/-- Statement for opening a committed multilinear polynomial at `z : Fin v → F`. -/
structure PolyCommitStmt (v : ℕ) (F G : Type) where
  /-- Commitment `P₁ = g^a`. -/
  P₁ : G
  /-- Evaluation point `z ∈ F^v`. -/
  z : Fin v → F

/-- Output statement of Algorithm 2: original `(P₁, z)` together with the claimed value `val`. -/
structure PolyCommitOut (v : ℕ) (F G : Type) where
  /-- Commitment `P₁`. -/
  P₁ : G
  /-- Evaluation point `z`. -/
  z : Fin v → F
  /-- Claimed value `val = ã(z)`. -/
  val : F

/-- Input relation for `polyCommitOpenReduction`: `P₁` commits to witness evaluation table `a`. -/
@[expose] def polyCommitInRel {v : ℕ} {F G : Type} [Semiring F] [AddCommMonoid G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g : Fin (2 ^ v) → G) :
    PolyCommitStmt v F G → ((Fin v → Bool) → F) → Prop :=
  fun st a => st.P₁ = vectorCommit g (a ∘ e.symm)

/-- Characterization of `polyCommitInRel`. -/
theorem polyCommitInRel_iff {v : ℕ} {F G : Type} [Semiring F] [AddCommMonoid G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g : Fin (2 ^ v) → G)
    (st : PolyCommitStmt v F G) (a : (Fin v → Bool) → F) :
    polyCommitInRel e g st a ↔ st.P₁ = vectorCommit g (a ∘ e.symm) := Iff.rfl

/-- Output relation for `polyCommitOpenReduction`: `P₁` commits to `a` and
`val = eval z (mle a)`. -/
@[expose] def polyCommitOutRel {v : ℕ} {F G : Type} [CommRing F] [AddCommMonoid G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g : Fin (2 ^ v) → G) :
    PolyCommitOut v F G → ((Fin v → Bool) → F) → Prop :=
  fun out a => out.P₁ = vectorCommit g (a ∘ e.symm) ∧ out.val = MvPolynomial.eval out.z (mle a)

/-- First move of Algorithm 2 (`main.tex:625-626`): prover sends `val = ã(z)`, forming the
IPA claim `(g, h, u, P₁ + h^b, val)` while retaining `PolyCommitOut` in context. -/
@[expose] noncomputable def polyCommitClaimReduction {v : ℕ} {F G : Type} [CommRing F]
    [AddCommGroup G] [Module F G] (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G)
    (u : G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover F (OracleInterface.full F)]
      (PolyCommitStmt v F G) ((Fin v → Bool) → F)
      (PolyCommitOut v F G × IpaClaim F G v) (((Fin v → Bool) → F) × IpaWit F v) where
  prover st a :=
    let val := MvPolynomial.eval st.z (mle a)
    let b := mleBasisVec st.z ∘ e.symm
    let P := polyCommitOpenP st.P₁ h b
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (F × ((PolyCommitOut v F G × IpaClaim F G v) × (((Fin v → Bool) → F) × IpaWit F v))) from
      pure (val, ((⟨st.P₁, st.z, val⟩, ⟨g, h, u, P, val⟩), (a, ⟨a ∘ e.symm, b⟩))))
  verifier :=
    { samplers := ()
      decide := fun st _ => do
        let val ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover F (OracleInterface.full F)])
          (.inr (.inl ()))
        let P := polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm)
        return some (⟨st.P₁, st.z, val⟩, ⟨g, h, u, P, val⟩) }

private theorem polyCommitClaimReduction_complete {v : ℕ} {F G : Type} [CommRing F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G) :
    (polyCommitClaimReduction (F := F) (G := G) e g h u).Complete World.plain
      (polyCommitInRel e g)
      (fun (out, claim) (a, wit) => polyCommitOutRel e g out a ∧ ipaRel v claim wit) 0 := by
  intro st a hP₁
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [polyCommitClaimReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    _root_.PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  refine ⟨?_, ⟨hP₁, rfl⟩, ?_, ?_⟩
  · rfl
  · rw [polyCommitOpenP_def, pedersenVecCommit_def, hP₁]
  · rw [polyCommit_eval_eq_inner, vecInner_equiv]

/-- Protocol specification of Algorithm 2 (`main.tex:615-629`): prover sends `val : F`, followed by
`ipaSpec F G v`. -/
@[reducible, expose] def polyCommitSpec (F G : Type) [Monoid F] (v : ℕ) : Spec :=
  [.prover F (OracleInterface.full F)] ++ ipaSpec F G v

/-- **Algorithm 2 (`main.tex:615-629`)** as a `Cslib.Interactive.Reduction`,
composed directly from `polyCommitClaimReduction` and `Reduction.frame (ipaReduction v)`. -/
@[expose] noncomputable def polyCommitOpenReduction {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (polyCommitSpec F G v)
      (PolyCommitStmt v F G) ((Fin v → Bool) → F)
      (PolyCommitOut v F G × Unit) (((Fin v → Bool) → F) × Unit) :=
  (polyCommitClaimReduction e g h u).append
    (Reduction.frame (WCtx := ((Fin v → Bool) → F)) (Ctx := PolyCommitOut v F G) (ipaReduction v))

private theorem polyCommitOpenReduction_complete_of {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (R_in : PolyCommitStmt v F G → ((Fin v → Bool) → F) → Prop)
    (R_out : PolyCommitOut v F G → ((Fin v → Bool) → F) → Prop)
    (h1 : (polyCommitClaimReduction (F := F) (G := G) e g h u).Complete World.plain
      R_in (fun (out, claim) (a, wit) => R_out out a ∧ ipaRel v claim wit) 0) :
    (polyCommitOpenReduction (F := F) (G := G) e g h u).Complete World.plain
      R_in (fun out w => R_out out.1 w.1) 0 := by
  have h2 := Reduction.Complete.frame R_out (ipaReduction_complete (F := F) (G := G) v)
  have happ := h1.append h2
  rw [zero_add] at happ
  intro st a ha
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) (happ st a ha)
  intro ⟨hout, hrel⟩
  exact hr ⟨hout, hrel.1⟩

/-- **Completeness of `polyCommitOpenReduction` (`Algorithm 2`, `main.tex:615-629`)**:
an honest commitment opening succeeds with error `0`. -/
theorem polyCommitOpenReduction_complete {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G) :
    (polyCommitOpenReduction (F := F) (G := G) e g h u).Complete World.plain
      (polyCommitInRel e g) (fun out w => polyCommitOutRel e g out.1 w.1) 0 :=
  polyCommitOpenReduction_complete_of e g h u _ _
    (polyCommitClaimReduction_complete (F := F) e g h u)

/-- Transcript false-opening event for Algorithm 2 relative to a committed polynomial `a₀`:
the verifier outputs `some (out, ())` with `out.val ≠ MvPolynomial.eval z (mle a₀)`.
By `polyCommit_false_opening_implies_dlogRel`, any `2 × 4^v` tree of transcripts triggering
this event yields an explicit non-trivial discrete-logarithm relation among `(g, h, u)`. -/
@[expose] def PolyCommitCheats {v : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (P₁ : G) (a₀ : (Fin v → Bool) → F) (z : Fin v → F)
    (τ : Spec.Transcript (polyCommitSpec F G v)) : Prop :=
  ∃ out, (polyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩ τ = some (out, ()) ∧
    out.val ≠ MvPolynomial.eval z (mle a₀)

/-- Every accepting transcript of `polyCommitOpenReduction` either outputs the true multilinear
evaluation `MvPolynomial.eval st.z (mle a₀)` or triggers `PolyCommitCheats`. -/
theorem polyCommitOpen_output_sound {v : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (st : PolyCommitStmt v F G) (a₀ : (Fin v → Bool) → F)
    (τ : Spec.Transcript (polyCommitSpec F G v))
    (out : PolyCommitOut v F G)
    (hout : (polyCommitOpenReduction e g h u).verifier.outputOn st τ = some (out, ())) :
    out.P₁ = st.P₁ ∧ out.z = st.z ∧
      (out.val = MvPolynomial.eval st.z (mle a₀) ∨
        PolyCommitCheats e g h u st.P₁ a₀ st.z τ) := by
  have hst : out.P₁ = st.P₁ ∧ out.z = st.z := by
    have hτ : ∃ (val : F) (τ' : Spec.Transcript (ipaSpec F G v)), τ = (val, τ') :=
      ⟨τ.1, τ.2, rfl⟩
    rcases hτ with ⟨val, τ', rfl⟩
    simp only [polyCommitOpenReduction, Reduction.append] at hout
    rw [outputOn_append] at hout
    have hq :
        (polyCommitClaimReduction (F := F) (G := G) e g h u).verifier.outputOn st
            (Spec.Transcript.split [.prover F (OracleInterface.full F)] (ipaSpec F G v)
              (val, τ')).1 =
          some (⟨st.P₁, st.z, val⟩,
            ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩) := by
      simp only [polyCommitClaimReduction, Verifier.outputOn, Spec.Transcript.split,
        Spec.Transcript.challenges]
      rfl
    rw [hq, Option.bind_some] at hout
    cases hsub : (Reduction.frame (WCtx := (Fin v → Bool) → F) (Ctx := PolyCommitOut v F G)
        (ipaReduction (F := F) (G := G) v)).verifier.outputOn
        (⟨st.P₁, st.z, val⟩, ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩)
        (Spec.Transcript.split [.prover F (OracleInterface.full F)] (ipaSpec F G v)
          (val, τ')).2 with
    | none => simp [hsub] at hout
    | some p =>
      simp only [hsub, Option.some.injEq] at hout
      rw [Verifier.outputOn_frame] at hsub
      cases hsub2 : (ipaReduction (F := F) (G := G) v).verifier.outputOn
          ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩
          (Spec.Transcript.split [.prover F (OracleInterface.full F)] (ipaSpec F G v)
            (val, τ')).2 with
      | none => simp [hsub2] at hsub
      | some u0 =>
        simp only [hsub2, Option.map_some, Option.some.injEq] at hsub
        have hp := congrArg Prod.fst (hsub.trans hout)
        exact ⟨(congrArg PolyCommitOut.P₁ hp).symm, (congrArg PolyCommitOut.z hp).symm⟩
  refine ⟨hst.1, hst.2, ?_⟩
  by_cases heq : out.val = MvPolynomial.eval st.z (mle a₀)
  · exact Or.inl heq
  · exact Or.inr ⟨out, hout, heq⟩

/-- Characterization of `polyCommitOpenReduction.verifier.outputOn` on a split transcript. -/
theorem polyCommitOpen_outputOn_iff {v : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (st : PolyCommitStmt v F G) (val : F) (τ : Spec.Transcript (ipaSpec F G v))
    (out : PolyCommitOut v F G) :
    (polyCommitOpenReduction e g h u).verifier.outputOn st
        (Spec.Transcript.append [.prover F (OracleInterface.full F)] (ipaSpec F G v)
          (val, ()) τ) = some (out, ()) ↔
      out = ⟨st.P₁, st.z, val⟩ ∧
      (ipaReduction (F := F) (G := G) v).verifier.outputOn
        ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩ τ = some () := by
  constructor
  · intro hout
    dsimp only [polyCommitOpenReduction, Reduction.append] at hout
    rw [outputOn_append, Spec.Transcript.split_append] at hout
    have h1 :
        (polyCommitClaimReduction (F := F) (G := G) e g h u).verifier.outputOn st (val, ()) =
          some (⟨st.P₁, st.z, val⟩,
            ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩) := by
      simp only [polyCommitClaimReduction, Verifier.outputOn, Spec.Transcript.challenges]
      rfl
    rw [h1, Option.bind_some, Verifier.outputOn_frame] at hout
    obtain ⟨u0, hu0, heq⟩ := Option.map_eq_some_iff.mp hout
    cases u0
    exact ⟨(congrArg Prod.fst heq).symm, hu0⟩
  · rintro ⟨rfl, hipa⟩
    dsimp only [polyCommitOpenReduction, Reduction.append]
    rw [outputOn_append, Spec.Transcript.split_append]
    have h1 :
        (polyCommitClaimReduction (F := F) (G := G) e g h u).verifier.outputOn st (val, ()) =
          some (⟨st.P₁, st.z, val⟩,
            ⟨g, h, u, polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm), val⟩) := by
      simp only [polyCommitClaimReduction, Verifier.outputOn, Spec.Transcript.challenges]
      rfl
    rw [h1, Option.bind_some, Verifier.outputOn_frame, hipa]
    rfl

/-- Communication count (elements in `G` and `F`) of Algorithm 2 (`main.tex:615-629`). -/
@[expose] def polyCommitCommElems (v : ℕ) : ℕ := 1 + ipaCommElems v

/-- Prover operations of Algorithm 2 (`O(2^v)`). -/
@[expose] def polyCommitProverOps (v : ℕ) : ℕ := 2 ^ v + ipaProverOps v

/-- Verifier operations of Algorithm 2 (`O(2^v)`). -/
@[expose] def polyCommitVerifierOps (v : ℕ) : ℕ := 2 ^ v + ipaVerifierOps v

/-- `polyCommitCommElems v` is `O(v)` (`2 * v + 3`). -/
theorem polyCommitCommElems_eq (v : ℕ) : polyCommitCommElems v = 2 * v + 3 := by
  simp [polyCommitCommElems, ipaCommElems]; omega

/-- `polyCommitProverOps v` is `O(2^v)` (`≤ 13 * 2^v`). -/
theorem polyCommitProverOps_le (v : ℕ) : polyCommitProverOps v ≤ 13 * 2 ^ v := by
  unfold polyCommitProverOps
  have h := ipaProverOps_le v
  omega

/-- `polyCommitVerifierOps v` is `O(2^v)` (`≤ 9 * 2^v + 3`). -/
theorem polyCommitVerifierOps_le (v : ℕ) : polyCommitVerifierOps v ≤ 9 * 2 ^ v + 3 := by
  unfold polyCommitVerifierOps
  have h := ipaVerifierOps_le v
  omega

/-! ### Reusable Commitment-Agnostic Sum-Check & Fixed-Witness PolyCommit Helpers -/

/-- Maps a post-processing function over the output of a commitment-agnostic `ProverStrategy`. -/
@[expose] def mmProverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP} {α β : Type}
    (f : α → β) :
    ∀ (s : Spec), ProverStrategy (Cslib.ProbOracleComp oP) s α →
      ProverStrategy (Cslib.ProbOracleComp oP) s β
  | [], a => f a
  | .prover _ _ :: s, st =>
    Bind.bind (m := Cslib.ProbOracleComp oP) st fun p => pure (p.1, mmProverStrategyMap f s p.2)
  | .verifier _ :: s, st =>
    fun c => Bind.bind (m := Cslib.ProbOracleComp oP) (st c) fun st' =>
      pure (mmProverStrategyMap f s st')

private theorem mmRunStrategy_proverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP}
    {s : Spec} {α β : Type}
    (smp : Spec.PerChallenge Cslib.ProbComp s)
    (st : ProverStrategy (Cslib.ProbOracleComp oP) s α) (f : α → β) :
    runStrategy s smp (mmProverStrategyMap f s st) =
      (fun r => (r.1, f r.2)) <$> runStrategy s smp st := by
  induction s generalizing α β with
  | nil => simp [mmProverStrategyMap, runStrategy]
  | cons r s ih =>
    cases r with
    | prover M I =>
      simp only [mmProverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext p
      rw [ih]; simp [map_eq_bind_pure_comp]
    | verifier C =>
      simp only [mmProverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext c
      congr 1; funext st'
      rw [ih]; simp [map_eq_bind_pure_comp]

/-- Verifier for `n` rounds of sum-check of degree bound `d`, independent of any polynomial `P`. -/
@[expose] noncomputable def sumcheckRoundsVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) :
    Verifier Cslib.OracleSpec.empty (iterSpec (fun _ => Sumcheck.roundSpec F) n)
      (Sumcheck.Claim F 0) (Sumcheck.Claim F n) :=
  (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
    (W := fun _ => Unit) (Sumcheck.round d (0 : MvPolynomial (Fin n) F)) n).verifier

private theorem sumcheck_iterate_verifier_eq_aux {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) (P : MvPolynomial (Fin n) F) :
    ∀ k : ℕ,
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d P) k).verifier =
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d (0 : MvPolynomial (Fin n) F)) k).verifier
  | 0 => rfl
  | k + 1 => by
    change (Reduction.iterate (Sumcheck.round d P) k).verifier.append
        (Sumcheck.round d P k).verifier =
      (Reduction.iterate (Sumcheck.round d (0 : MvPolynomial (Fin n) F)) k).verifier.append
        (Sumcheck.round d (0 : MvPolynomial (Fin n) F) k).verifier
    rw [sumcheck_iterate_verifier_eq_aux d n P k]
    rfl

private theorem sumcheck_iterate_verifier_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) (P : MvPolynomial (Fin n) F) :
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round d P) n).verifier =
    sumcheckRoundsVerifier F d n :=
  sumcheck_iterate_verifier_eq_aux d n P n

private theorem sumcheck_iter_verifier_indep_local {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n₁ n₂ : ℕ) (P₁ : MvPolynomial (Fin n₁) F) (P₂ : MvPolynomial (Fin n₂) F) :
    ∀ k : ℕ,
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d P₁) k).verifier =
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d P₂) k).verifier
  | 0 => rfl
  | k + 1 => by
    change (Reduction.iterate (Sumcheck.round d P₁) k).verifier.append
        (Sumcheck.round d P₁ k).verifier =
      (Reduction.iterate (Sumcheck.round d P₂) k).verifier.append
        (Sumcheck.round d P₂ k).verifier
    rw [sumcheck_iter_verifier_indep_local d n₁ n₂ P₁ P₂ k]
    rfl

/-- Base round (`n = 0`) output characterization for `sumcheckRoundsVerifier`. -/
theorem sumcheckRoundsVerifier_zero_outputOn {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c₀ : Sumcheck.Claim F 0) :
    (sumcheckRoundsVerifier F d 0).outputOn c₀ () = some c₀ := by
  dsimp only [sumcheckRoundsVerifier, Reduction.iterate, Reduction.id, Verifier.outputOn]
  exact Cslib.OracleComp.interpret_pure _ (some c₀)

/-- Inductive step (`n = k + 1`) output characterization for `sumcheckRoundsVerifier`. -/
theorem sumcheckRoundsVerifier_succ_outputOn {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d k : ℕ) (c₀ : Sumcheck.Claim F 0)
    (τ_prev : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k))
    (g : Polynomial F) (r : F) :
    (sumcheckRoundsVerifier F d (k + 1)).outputOn c₀
        (Spec.Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k)
          (Sumcheck.roundSpec F) τ_prev (g, r, ())) =
      ((sumcheckRoundsVerifier F d k).outputOn c₀ τ_prev).bind fun c_k =>
        if Sumcheck.accepts d c_k.value g then
          some ⟨Fin.snoc c_k.challenges r, g.eval r⟩
        else none := by
  change ((Reduction.iterate (Sumcheck.round d (0 : MvPolynomial (Fin (k + 1)) F))
      k).verifier.append (Sumcheck.round d (0 : MvPolynomial (Fin (k + 1)) F) k).verifier).outputOn
      c₀ (Spec.Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k)
        (Sumcheck.roundSpec F) τ_prev (g, r, ())) = _
  rw [outputOn_append, Spec.Transcript.split_append,
    sumcheck_iter_verifier_indep_local d (k + 1) k 0 0 k]
  change ((sumcheckRoundsVerifier F d k).outputOn c₀ τ_prev).bind _ = _
  cases (sumcheckRoundsVerifier F d k).outputOn c₀ τ_prev with
  | none => rfl
  | some c_k => rfl

/-- Commitment-agnostic `n`-round sum-check reduction carrying read-only context `Ctx` and
witness `W` whose target polynomial `polyOf ctx w` is supplied dynamically on the prover side. -/
@[expose] noncomputable def framedSumcheckRoundsReduction {F Ctx W : Type} [Field F] [Fintype F]
    [DecidableEq F] (d n : ℕ) (polyOf : Ctx → W → MvPolynomial (Fin n) F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (iterSpec (fun _ => Sumcheck.roundSpec F) n)
      (Ctx × Sumcheck.Claim F 0) W (Ctx × Sumcheck.Claim F n) W where
  prover x w :=
    (mmProverStrategyMap (fun (c_n, _) => ((x.1, c_n), w)) _) <$>
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d (polyOf x.1 w)) n).prover x.2 ()
  verifier :=
    { samplers := (sumcheckRoundsVerifier F d n).samplers
      decide := fun x c =>
        Option.map (x.1, ·) <$> (sumcheckRoundsVerifier F d n).decide x.2 c }

/-- `framedSumcheckRoundsReduction` reuses the exact verifier samplers of
`sumcheckRoundsVerifier`. -/
theorem framedSumcheckRoundsReduction_samplers {F Ctx W : Type} [Field F] [Fintype F]
    [DecidableEq F] (d n : ℕ) (polyOf : Ctx → W → MvPolynomial (Fin n) F) :
    (framedSumcheckRoundsReduction d n polyOf).verifier.samplers =
      (sumcheckRoundsVerifier F d n).samplers := by
  simp only [framedSumcheckRoundsReduction]

/-- `Verifier.outputOn` of `framedSumcheckRoundsReduction` propagates `ctx`. -/
theorem Verifier.outputOn_framedSumcheck {F Ctx W : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) (polyOf : Ctx → W → MvPolynomial (Fin n) F)
    (ctx : Ctx) (c₀ : Sumcheck.Claim F 0)
    (τ : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) n)) :
    (framedSumcheckRoundsReduction d n polyOf).verifier.outputOn (ctx, c₀) τ =
      ((sumcheckRoundsVerifier F d n).outputOn c₀ τ).map (ctx, ·) := by
  simp only [framedSumcheckRoundsReduction, Verifier.outputOn, Cslib.OracleComp.interpret_map]
  rfl

/-- Zero-error completeness of `framedSumcheckRoundsReduction` whenever `polyOf ctx w` has
individual degree at most `d` and round-0 partial sum equal to `c₀.value`. -/
theorem framedSumcheckRoundsReduction_complete {F Ctx W : Type} [Field F] [Fintype F]
    [DecidableEq F] (d n : ℕ) (polyOf : Ctx → W → MvPolynomial (Fin n) F)
    (relCtx : Ctx → W → Prop)
    (hdeg : ∀ ctx w, relCtx ctx w → ∀ j, (polyOf ctx w).degreeOf j ≤ d) :
    (framedSumcheckRoundsReduction d n polyOf).Complete World.plain
      (fun (ctx, c₀) w => relCtx ctx w ∧
        Sumcheck.partialSum (polyOf ctx w) c₀.challenges = c₀.value)
      (fun (ctx, c_n) w => relCtx ctx w ∧
        MvPolynomial.eval c_n.challenges (polyOf ctx w) = c_n.value) 0 := by
  rintro ⟨ctx, c₀⟩ w ⟨hctx, hsum⟩
  have hiter := Reduction.Complete.iterate n
    (R := Sumcheck.round d (polyOf ctx w)) (rel := Sumcheck.rel (polyOf ctx w)) (ε := fun _ => 0)
    fun i hi => Sumcheck.round_complete d (polyOf ctx w) (hdeg ctx w hctx) hi
  simp only [Finset.sum_const_zero] at hiter
  have hrun := hiter c₀ () hsum
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hrun ⊢
  have hlaw :
      plainLaw ((framedSumcheckRoundsReduction d n polyOf).prover (ctx, c₀) w >>=
          runStrategy _ (framedSumcheckRoundsReduction d n polyOf).verifier.samplers) =
        (plainLaw ((Reduction.iterate (Sumcheck.round d (polyOf ctx w)) n).prover c₀ () >>=
          runStrategy _ (Reduction.iterate
            (Sumcheck.round d (polyOf ctx w)) n).verifier.samplers)).map
            fun r => (r.1, ((ctx, r.2.1), w)) := by
    simp only [framedSumcheckRoundsReduction, plainLaw_bind, plainLaw_map, _root_.PMF.bind_map,
      _root_.PMF.map_bind, sumcheck_iterate_verifier_eq]
    congr 1; funext st
    simp only [Function.comp_def, mmRunStrategy_proverStrategyMap, plainLaw_map]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hrun
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Verifier.outputOn_framedSumcheck,
    sumcheck_iterate_verifier_eq] at hr ⊢
  dsimp only [Execution.output, Execution.result] at hr ⊢
  intro ⟨hout, hrel_n⟩
  apply hr
  refine ⟨?_, hctx, ?_⟩
  · rw [hout]; rfl
  · rw [Sumcheck.rel, Sumcheck.partialSum_self] at hrel_n
    exact hrel_n

/-- Generic evaluation-soundness wrapper for `sumcheckRoundsVerifier`: for any polynomial `P` of
individual degree at most `d` with `partialSum P c₀.challenges ≠ c₀.value` and any prover strategy,
reaching an accepting claim `c_n` where `eval c_n.challenges P = c_n.value` has probability at most
`n * (d / |F|)`. -/
theorem sumcheckRoundsVerifier_sound_eval {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) (P : MvPolynomial (Fin n) F) (hdeg : ∀ j, P.degreeOf j ≤ d)
    (c₀ : Sumcheck.Claim F 0) (hne : Sumcheck.partialSum P c₀.challenges ≠ c₀.value)
    {α : Type} (Q : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (iterSpec (fun _ => Sumcheck.roundSpec F) n) α)) :
    (World.plain.eval ((sumcheckRoundsVerifier F d n).execute c₀ Q)).toOuterMeasure
        {r | ∃ c_n, r.output = some c_n ∧ MvPolynomial.eval c_n.challenges P = c_n.value} ≤
      n * ((d : ℝ≥0∞) / Fintype.card F) := by
  let s := iterSpec (fun _ => Sumcheck.roundSpec F) n
  let V_r := (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
    (W := fun _ => Unit) (Sumcheck.round d P) n).verifier
  let V_f := (Sumcheck.finalCheck P).verifier
  let Q' : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) (s ++ []) α) :=
    Q >>= fun st => ProverStrategy.append s [] st (fun a => pure a)
  have hsound := Sumcheck.proof_sound d P hdeg c₀ (fun ⟨_, h⟩ => hne h) α Q'
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hsound ⊢
  change (plainLaw (Q' >>= runStrategy (s ++ []) (V_r.append V_f).samplers)).toOuterMeasure _ ≤
      _ at hsound
  have hlaw :
      plainLaw (Q' >>= runStrategy (s ++ []) (V_r.append V_f).samplers) =
        (plainLaw (Q >>= runStrategy s V_r.samplers)).map
          fun r => (Spec.Transcript.append s [] r.1 (), r.2) := by
    simp only [Q', bind_assoc]
    rw [plainLaw_bind]
    have hl : ∀ st : ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) s α,
        plainLaw (ProverStrategy.append s [] st (fun a => pure a) >>=
            runStrategy (s ++ []) (V_r.append V_f).samplers) =
          (plainLaw (runStrategy s V_r.samplers st)).map
            fun r => (Spec.Transcript.append s [] r.1 (), r.2) := by
      intro st
      have hpa := plainLaw_run_append s [] V_r.samplers V_f.samplers st (fun a => pure a)
      simp only [runStrategy, pure_bind, plainLaw_pure] at hpa
      erw [hpa]
      unfold PMF.map
      congr 1; funext r₁
      erw [_root_.PMF.pure_bind]
      rfl
    have hbind :
        (plainLaw Q).bind (fun st =>
            plainLaw (ProverStrategy.append s [] st (fun a => pure a) >>=
              runStrategy (s ++ []) (V_r.append V_f).samplers)) =
          (plainLaw Q).bind fun st =>
            (plainLaw (runStrategy s V_r.samplers st)).map
              fun r => (Spec.Transcript.append s [] r.1 (), r.2) := by
      congr 1; funext st; exact hl st
    rw [hbind]
    unfold PMF.map
    rw [plainLaw_bind, _root_.PMF.bind_bind]
  rw [hlaw, PMF.toOuterMeasure_map_apply] at hsound
  rw [← sumcheck_iterate_verifier_eq d n P]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hsound
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
  obtain ⟨c_n, hc_n, hev⟩ := hr
  refine ⟨(), Set.mem_univ _, ?_⟩
  change (V_r.append V_f).outputOn c₀ (Spec.Transcript.append s [] r.1 ()) = some ()
  rw [outputOn_append, Spec.Transcript.split_append]
  have hvr : V_r.outputOn c₀ r.1 = some c_n := hc_n
  dsimp only
  rw [hvr, Option.bind_some]
  simp only [V_f, Sumcheck.finalCheck, Verifier.outputOn, Spec.Transcript.challenges,
    Cslib.OracleComp.interpret_pure]
  exact ite_eq_left hev

/-- Completeness of `polyCommitOpenReduction` preserving the exact committed function `a₀`. -/
theorem polyCommitOpenReduction_complete_fixed {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (a₀ : (Fin v → Bool) → F) :
    (polyCommitOpenReduction (F := F) (G := G) e g h u).Complete World.plain
      (fun st a => a = a₀ ∧ polyCommitInRel e g st a)
      (fun out w => w.1 = a₀ ∧ polyCommitOutRel e g out.1 w.1) 0 := by
  refine polyCommitOpenReduction_complete_of (F := F) (G := G) e g h u
    (fun st a => a = a₀ ∧ polyCommitInRel e g st a)
    (fun out a => a = a₀ ∧ polyCommitOutRel e g out a) ?_
  intro st a ⟨ha, hP₁⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [polyCommitClaimReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    _root_.PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  refine ⟨rfl, ⟨ha, hP₁, rfl⟩, ?_, ?_⟩
  · rw [polyCommitOpenP_def, pedersenVecCommit_def, hP₁]
  · rw [polyCommit_eval_eq_inner, vecInner_equiv]

/-- Completeness of `polyCommitOpenReduction` preserving the exact committed function `a₀` and
evaluation point `z₀`. -/
theorem polyCommitOpenReduction_complete_at {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (a₀ : (Fin v → Bool) → F) (z₀ : Fin v → F) :
    (polyCommitOpenReduction (F := F) (G := G) e g h u).Complete World.plain
      (fun st a => a = a₀ ∧ st.z = z₀ ∧ polyCommitInRel e g st a)
      (fun out w => w.1 = a₀ ∧ out.1.z = z₀ ∧ polyCommitOutRel e g out.1 w.1) 0 := by
  refine polyCommitOpenReduction_complete_of (F := F) (G := G) e g h u
    (fun st a => a = a₀ ∧ st.z = z₀ ∧ polyCommitInRel e g st a)
    (fun out a => a = a₀ ∧ out.z = z₀ ∧ polyCommitOutRel e g out a) ?_
  intro st a ⟨ha, hz, hP₁⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [polyCommitClaimReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    _root_.PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  refine ⟨rfl, ⟨ha, hz, hP₁, rfl⟩, ?_, ?_⟩
  · rw [polyCommitOpenP_def, pedersenVecCommit_def, hP₁]
  · rw [polyCommit_eval_eq_inner, vecInner_equiv]

/-- Completeness of a framed `polyCommitOpenReduction` preserving arbitrary context relation
`relCtx`, function map `aOf`, and evaluation point map `zOf`. -/
theorem polyCommitOpenReduction_frame_complete {v : ℕ} {F G Ctx WCtx : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (relCtx : Ctx → WCtx → Prop) (aOf : WCtx → (Fin v → Bool) → F)
    (zOf : Ctx → Fin v → F) :
    (Reduction.frame (Ctx := Ctx) (WCtx := WCtx)
        (polyCommitOpenReduction (F := F) (G := G) e g h u)).Complete World.plain
      (fun (c, st) (wc, a) =>
        relCtx c wc ∧ a = aOf wc ∧ st.z = zOf c ∧ polyCommitInRel e g st a)
      (fun (c, out) (wc, w) =>
        relCtx c wc ∧ w.1 = aOf wc ∧ out.1.z = zOf c ∧ polyCommitOutRel e g out.1 w.1) 0 := by
  rintro ⟨c, st⟩ ⟨wc, a⟩ ⟨hc, ha, hz, hP₁⟩
  have hfr := Reduction.Complete.frame (Ctx := Ctx) (WCtx := WCtx)
    (fun c' wc' => c' = c ∧ wc' = wc ∧ relCtx c wc)
    (polyCommitOpenReduction_complete_at e g h u (aOf wc) (zOf c))
    (c, st) (wc, a) ⟨⟨rfl, rfl, hc⟩, ha, hz, hP₁⟩
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hfr
  intro ⟨hout, ⟨rfl, rfl, hctx⟩, hw, hzout, hrel⟩
  exact hr ⟨hout, hctx, hw, hzout, hrel⟩

end Papers.arxiv_2505_17623
