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

public import Papers.arxiv_2505_17623.NonCompressingIdealization
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`g` Span-Proof Primitive & Repaired Algorithms 2 and 6

Provides repairs for the shared-generator commitment-span vulnerability of `arXiv:2505.17623`
(see `ProtocolRefutations.lean` for probability-1 zero-DLog forgeries against the verbatim
protocols):

* **Pure-`g` folding proof of generator-span (`pureSpanReduction`)**:
  a `k`-round interactive protocol checking `P = vectorCommit g a` with **no** `h` or `u`
  generators (`pureSpanCommElems k = 2 * k + 1`, `specProverRounds = k + 1`), zero-error
  completeness (`pureSpanReduction_complete`), zero-DLog `3^k`-ary tree extraction
  (`pureSpanExtract`, `pureSpan_tree_extract`), and unconditional non-membership rejection
  (`pureSpanReduction_sound_of_not_in_span`: acceptance probability `≤ 4 k / (|F| - 1)` whenever
  `¬ ∃ a, P = vectorCommit g a`).
* **`prefixGen`**: zero-pads a length-`M` generator slice to `2 ^ Nat.clog 2 M` so
  `pureSpanReduction` certifies `P = vectorCommit g v` for arbitrary non-power-of-two `M`.
* **Repaired Algorithm 2 (`repairedPolyCommitOpenReduction`)**: prepends `pureSpanReduction` on
  `P₁`, restoring unconditional computable special-soundness extraction
  (`repairedPolyCommit_tree_extract`) without external span hypotheses.
* **Repaired Algorithm 6 (`repairedRangeProofReduction`)**: prepends `pureSpanReduction` on `P`,
  making the `\Ensure` postcondition (`P = g_M^v ∧ ∀ j, v j < 2^n`, `main.tex:729`) hold
  unconditionally (`repairedRangeProofReduction_sound` and
  `repairedRangeProofReduction_sound_noncompressing_idealization`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Prefix Generator Extension -/

/-- Zero-pad a length-`M` generator family `g : Fin M → G` to length `2 ^ Nat.clog 2 M`. -/
@[expose] def prefixGen {M : ℕ} {G : Type*} [AddCommMonoid G] (g : Fin M → G) :
    Fin (2 ^ Nat.clog 2 M) → G :=
  fun i => if h : i.val < M then g ⟨i.val, h⟩ else 0

theorem vectorCommit_prefixGen {M : ℕ} {F G : Type*} [CommRing F] [AddCommMonoid G] [Module F G]
    (g : Fin M → G) (a : Fin (2 ^ Nat.clog 2 M) → F) :
    vectorCommit (prefixGen g) a = vectorCommit g (fun j : Fin M => a (finToClog j)) := by
  rw [vectorCommit_def, vectorCommit_def]
  have hfilt :
      ∑ i : Fin (2 ^ Nat.clog 2 M), a i • prefixGen g i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 M) => i.val < M),
          a i • prefixGen g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < M
    · simp [hi]
    · simp [prefixGen, hi]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ => finToClog j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa [finToClog_val] using congrArg Fin.val h)
  · intro i hi
    have him : i.val < M := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, him⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp only [prefixGen, finToClog_val, j.isLt, ↓reduceDIte]

theorem vectorCommit_prefixGen_padPow2 {M : ℕ} {F G : Type*} [CommRing F] [AddCommMonoid G]
    [Module F G] (g : Fin M → G) (v : Fin M → F) :
    vectorCommit (prefixGen g) (padPow2 0 v) = vectorCommit g v := by
  rw [vectorCommit_prefixGen]
  congr 1; funext j; exact padPow2_finToClog 0 v j

theorem exists_vectorCommit_prefixGen_iff {M : ℕ} {F G : Type*} [CommRing F] [AddCommMonoid G]
    [Module F G] (g : Fin M → G) (P : G) :
    (∃ a : Fin (2 ^ Nat.clog 2 M) → F, P = vectorCommit (prefixGen g) a) ↔
      (∃ v : Fin M → F, P = vectorCommit g v) := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨fun j => a (finToClog j), vectorCommit_prefixGen g a⟩
  · rintro ⟨v, rfl⟩; exact ⟨padPow2 0 v, (vectorCommit_prefixGen_padPow2 g v).symm⟩

/-! ### Pure-`g` Folding Proof of Generator-Span -/

/-- Statement for the `k`-round pure-`g` generator-span proof: generators `g` and target `P`. -/
structure PureSpanStmt (F G : Type) (k : ℕ) where
  /-- Generator vector `g : Fin (2 ^ k) → G`. -/
  g : Fin (2 ^ k) → G
  /-- Claimed element `P ∈ G`. -/
  P : G

/-- Witness for `PureSpanStmt`: coefficient vector `a : Fin (2 ^ k) → F`. -/
structure PureSpanWit (F : Type) (k : ℕ) where
  /-- Coefficient vector `a` satisfying `P = vectorCommit g a`. -/
  a : Fin (2 ^ k) → F

/-- Generator-span relation `P = vectorCommit g a`. -/
@[expose] def pureSpanRel {F G : Type} [Semiring F] [AddCommMonoid G] [Module F G] (k : ℕ) :
    PureSpanStmt F G k → PureSpanWit F k → Prop :=
  fun st wit => st.P = vectorCommit st.g wit.a

/-- One folding round of `pureSpanReduction`: prover sends `(L, R) ∈ G × G`, verifier sends
`x ∈ Fˣ`. -/
abbrev pureSpanRoundSpec (F G : Type) [Monoid F] : Spec :=
  [.prover (G × G) (OracleInterface.full (G × G)), .verifier Fˣ]

/-- Protocol specification of `pureSpanReduction` (`k` folding rounds plus final scalar `a₀ : F`).
-/
@[reducible, expose] def pureSpanSpec (F G : Type) [Monoid F] : ℕ → Spec
  | 0 => [.prover F (OracleInterface.full F)]
  | k + 1 => pureSpanRoundSpec F G ++ pureSpanSpec F G k

/-- Communication elements of `pureSpanSpec`: `2 * k` group elements plus `1` field element. -/
@[expose] def pureSpanCommElems (k : ℕ) : ℕ := 2 * k + 1

/-- Prover operations of `pureSpanReduction`. -/
@[expose] def pureSpanProverOps (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 3 * 2 ^ (k - i)

/-- Verifier operations of `pureSpanReduction`. -/
@[expose] def pureSpanVerifierOps (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 2 * 2 ^ (k - i) + 2

theorem specProverRounds_pureSpanSpec (F G : Type) [Monoid F] : ∀ k : ℕ,
    specProverRounds (pureSpanSpec F G k) = k + 1
  | 0 => rfl
  | k + 1 => by
      change specProverRounds (pureSpanRoundSpec F G ++ pureSpanSpec F G k) = k + 2
      rw [specProverRounds_append, specProverRounds_pureSpanSpec F G k]
      change 1 + (k + 1) = k + 2
      omega

/-- Pure-`g` folding invariant: for `x ≠ 0` and `P = g^a`, folding preserves `P' = (g')^{a'}`
with `L = g_{R}^{a_L}` and `R = g_{L}^{a_R}`. -/
theorem pureSpan_fold_invariant {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g : Fin (2 ^ (k + 1)) → G) (P : G) (a : Fin (2 ^ (k + 1)) → F)
    {x : F} (hx : x ≠ 0) (hP : P = vectorCommit g a) :
    ipaFoldP P (vectorCommit (ipaRight g) (ipaLeft a))
        (vectorCommit (ipaLeft g) (ipaRight a)) x =
      vectorCommit (ipaFoldG g x) (ipaFoldA a x) := by
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hx'x : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  have hsplit : vectorCommit g a =
      vectorCommit (ipaLeft g) (ipaLeft a) + vectorCommit (ipaRight g) (ipaRight a) :=
    sum_pow_two_succ (f := fun i => a i • g i)
  rw [ipaFoldP_def, hP, hsplit, vectorCommit_def, vectorCommit_def, vectorCommit_def,
    vectorCommit_def]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ipaFoldG_apply]
  rw [show ipaFoldA a x i = x * ipaLeft a i + x⁻¹ * ipaRight a i from rfl]
  simp only [smul_add, ← mul_smul, add_mul, add_smul]
  have c1 : (x * ipaLeft a i) * x⁻¹ = ipaLeft a i := by rw [mul_right_comm, hxx, one_mul]
  have c2 : (x * ipaLeft a i) * x = x ^ 2 * ipaLeft a i := by ring
  have c3 : (x⁻¹ * ipaRight a i) * x⁻¹ = x⁻¹ ^ 2 * ipaRight a i := by ring
  have c4 : (x⁻¹ * ipaRight a i) * x = ipaRight a i := by rw [mul_right_comm, hx'x, one_mul]
  rw [c1, c2, c3, c4]
  abel

/-- One folding round of `pureSpanReduction`. -/
@[expose] noncomputable def pureSpanRoundReduction {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (k : ℕ) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (pureSpanRoundSpec F G)
      (PureSpanStmt F G (k + 1)) (PureSpanWit F (k + 1))
      (PureSpanStmt F G k) (PureSpanWit F k) where
  prover st w :=
    let L := vectorCommit (ipaRight st.g) (ipaLeft w.a)
    let R := vectorCommit (ipaLeft st.g) (ipaRight w.a)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty
        ((G × G) × (Fˣ → Cslib.ProbOracleComp Cslib.OracleSpec.empty _)) from
      pure ((L, R), fun x =>
        pure (⟨ipaFoldG st.g (x : F), ipaFoldP st.P L R (x : F)⟩, ⟨ipaFoldA w.a (x : F)⟩)))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform Fˣ, ())
      decide := fun st c => do
        let LR ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec (pureSpanRoundSpec F G)) (.inr (.inl ()))
        return some ⟨ipaFoldG st.g c.1.val, ipaFoldP st.P LR.1 LR.2 c.1.val⟩ }

private theorem pureSpanRoundReduction_outputOn_aux {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] {k : ℕ} (st : PureSpanStmt F G (k + 1))
    (L R : G) (x : Fˣ) :
    (pureSpanRoundReduction (F := F) (G := G) k).verifier.outputOn st ((L, R), x, ()) =
      some ⟨ipaFoldG st.g (x : F), ipaFoldP st.P L R (x : F)⟩ := by
  simp only [pureSpanRoundReduction, Verifier.outputOn, Spec.Transcript.challenges]
  rfl

theorem pureSpanRoundReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    (pureSpanRoundReduction (F := F) (G := G) k).Complete World.plain
      (pureSpanRel (k + 1)) (pureSpanRel k) 0 := by
  intro st w hP
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [pureSpanRoundReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun x => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ?_
  dsimp only [Execution.output, Execution.result]
  exact ⟨pureSpanRoundReduction_outputOn_aux st _ _ x,
    pureSpan_fold_invariant st.g st.P w.a x.ne_zero hP⟩

/-- `k`-round pure-`g` interactive reduction certifying `P = vectorCommit g a`. -/
@[expose] noncomputable def pureSpanReduction {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ k : ℕ, Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (pureSpanSpec F G k)
      (PureSpanStmt F G k) (PureSpanWit F k) Unit Unit
  | 0 =>
    { prover := fun _ w =>
        pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty (F × (Unit × Unit)) from
          pure (w.a ⟨0, by decide⟩, ((), ())))
      verifier :=
        { samplers := ()
          decide := fun st _ => by
            classical
            exact do
              let a₀ : F ← Cslib.OracleComp.query
                (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec (pureSpanSpec F G 0))
                (.inr (.inl ()))
              return if st.P = a₀ • st.g ⟨0, by decide⟩ then some () else none } }
  | k + 1 => (pureSpanRoundReduction k).append (pureSpanReduction k)

private theorem pureSpanReduction_zero_outputOn {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (st : PureSpanStmt F G 0)
    (τ : Spec.Transcript (pureSpanSpec F G 0)) :
    (pureSpanReduction (F := F) (G := G) 0).verifier.outputOn st τ =
      by classical exact if st.P = τ.1 • st.g ⟨0, by decide⟩ then some () else none := by
  classical
  simp only [pureSpanReduction, Verifier.outputOn, Spec.Transcript.challenges]
  rfl

private theorem pureSpanRoundReduction_outputOn {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (st : PureSpanStmt F G (k + 1)) (L R : G) (x : Fˣ) :
    (pureSpanRoundReduction (F := F) (G := G) k).verifier.outputOn st ((L, R), x, ()) =
      some ⟨ipaFoldG st.g (x : F), ipaFoldP st.P L R (x : F)⟩ := by
  simp only [pureSpanRoundReduction, Verifier.outputOn, Spec.Transcript.challenges]
  rfl

/-- Zero-error completeness of `pureSpanReduction`. -/
theorem pureSpanReduction_complete {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ k : ℕ, (pureSpanReduction (F := F) (G := G) k).Complete World.plain
      (pureSpanRel k) Accept 0
  | 0 => by
    intro st w hP
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [pureSpanReduction, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind]
    have hsum0 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (2 ^ 0) → M),
        ∑ i : Fin (2 ^ 0), f i = f ⟨0, by decide⟩ := fun f =>
      Finset.sum_eq_single ⟨0, by decide⟩
        (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
        (fun h => absurd (Finset.mem_univ _) h)
    have hEq : st.P = w.a ⟨0, by decide⟩ • st.g ⟨0, by decide⟩ := by
      rw [hP, vectorCommit_def, hsum0]
    classical
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
      (ite_eq_right fun h => h ⟨?_, trivial⟩))
    change (if st.P = w.a ⟨0, by decide⟩ • st.g ⟨0, by decide⟩ then some () else none) = some ()
    simp [hEq]
  | k + 1 => by
    have h : ((pureSpanRoundReduction (F := F) (G := G) k).append
        (pureSpanReduction (F := F) (G := G) k)).Complete World.plain
        (pureSpanRel (k + 1)) Accept (0 + 0) :=
      (pureSpanRoundReduction_complete (F := F) (G := G) k).append
        (pureSpanReduction_complete (F := F) (G := G) k)
    simpa only [pureSpanReduction, zero_add] using h

/-! ### Computable `3^k`-ary Zero-DLog Tree Extraction for `pureSpanReduction` -/

/-- A `3^k`-ary transcript tree for `pureSpanReduction`. -/
inductive PureSpanTranscriptTree (F G : Type) [Monoid F] : ℕ → Type where
  /-- Base (`k = 0`): scalar `a₀ : F`. -/
  | base (a : F) : PureSpanTranscriptTree F G 0
  /-- Step (`k + 1`): `(L, R)`, `3` nonzero challenges `x`, and `3` child subtrees. -/
  | step {k : ℕ} (L R : G) (x : Fin 3 → Fˣ) (sub : Fin 3 → PureSpanTranscriptTree F G k) :
      PureSpanTranscriptTree F G (k + 1)

/-- Concrete `Spec.Transcript (pureSpanSpec F G k)` at leaf `p : Fin k → Fin 3`. -/
@[expose] def PureSpanTranscriptTree.transcriptAt {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, PureSpanTranscriptTree F G k → (Fin k → Fin 3) → Spec.Transcript (pureSpanSpec F G k)
  | 0, .base a, _ => (a, ())
  | _ + 1, .step L R x sub, p =>
      Spec.Transcript.append (pureSpanRoundSpec F G) (pureSpanSpec F G _)
        ((L, R), x (p 0), ()) ((sub (p 0)).transcriptAt (Fin.tail p))

/-- Pairwise distinct challenge squares at every node of `PureSpanTranscriptTree`. -/
@[expose] def PureSpanTranscriptTree.DistinctSquares {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, PureSpanTranscriptTree F G k → Prop
  | 0, .base _ => True
  | _ + 1, .step _ _ x sub =>
      (∀ i j : Fin 3, i ≠ j → (x i : F) ^ 2 ≠ (x j : F) ^ 2) ∧ ∀ i, (sub i).DistinctSquares

/-- Vandermonde linear combination coefficients for `3` challenge squares. -/
@[expose] def pureSpanVandermondeCoeffs {F : Type*} [Field F] (x : Fin 3 → Fˣ) : Fin 3 → F :=
  let u₀ := (x 0 : F) ^ 2
  let u₁ := (x 1 : F) ^ 2
  let u₂ := (x 2 : F) ^ 2
  fun j => match j with
    | 0 => u₀ * (-(u₁ + u₂)) / ((u₀ - u₁) * (u₀ - u₂))
    | 1 => u₁ * (-(u₀ + u₂)) / ((u₁ - u₀) * (u₁ - u₂))
    | 2 => u₂ * (-(u₀ + u₁)) / ((u₂ - u₀) * (u₂ - u₁))

private theorem pureSpanVandermonde_specs {F : Type*} [Field F] (x : Fin 3 → Fˣ)
    (hdist : ∀ i j : Fin 3, i ≠ j → (x i : F) ^ 2 ≠ (x j : F) ^ 2) :
    let c := pureSpanVandermondeCoeffs x
    (∑ j : Fin 3, c j * (x j : F) ^ 2 = 0) ∧
    (∑ j : Fin 3, c j = 1) ∧
    (∑ j : Fin 3, c j * ((x j : F)⁻¹) ^ 2 = 0) := by
  have h01 : (x 0 : F) ^ 2 - (x 1 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 0 1 (by decide))
  have h02 : (x 0 : F) ^ 2 - (x 2 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 0 2 (by decide))
  have h10 : (x 1 : F) ^ 2 - (x 0 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 1 0 (by decide))
  have h12 : (x 1 : F) ^ 2 - (x 2 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 1 2 (by decide))
  have h20 : (x 2 : F) ^ 2 - (x 0 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 2 0 (by decide))
  have h21 : (x 2 : F) ^ 2 - (x 1 : F) ^ 2 ≠ 0 := sub_ne_zero.mpr (hdist 2 1 (by decide))
  have hx0 : (x 0 : F) ≠ 0 := (x 0).ne_zero
  have hx1 : (x 1 : F) ≠ 0 := (x 1).ne_zero
  have hx2 : (x 2 : F) ≠ 0 := (x 2).ne_zero
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, pureSpanVandermondeCoeffs]
    field_simp
    ring
  · simp only [Fin.sum_univ_three, pureSpanVandermondeCoeffs]
    field_simp
    ring
  · simp only [Fin.sum_univ_three, pureSpanVandermondeCoeffs]
    field_simp
    ring

/-- Combine `3` folded child witness vectors into a length-`2^(k+1)` vector. -/
@[expose] def pureSpanCombineVec {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (a : Fin 3 → Fin (2 ^ k) → F) : Fin (2 ^ (k + 1)) → F :=
  let c := pureSpanVandermondeCoeffs x
  fun i =>
    if h : i.val < 2 ^ k then
      ∑ j : Fin 3, c j * (x j : F)⁻¹ * a j ⟨i.val, h⟩
    else
      ∑ j : Fin 3, c j * (x j : F) *
        a j ⟨i.val - 2 ^ k, by have hlt : i.val < 2 ^ k * 2 := Nat.pow_succ 2 k ▸ i.isLt; omega⟩

private theorem pureSpanCombineVec_left {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (a : Fin 3 → Fin (2 ^ k) → F) (i : Fin (2 ^ k)) :
    ipaLeft (pureSpanCombineVec x a) i =
      ∑ j : Fin 3, pureSpanVandermondeCoeffs x j * (x j : F)⁻¹ * a j i := by
  rw [ipaLeft_apply, pureSpanCombineVec]
  have hi : (leftHalf i).val < 2 ^ k := i.isLt
  simp only [hi, ↓reduceDIte]
  rfl

private theorem pureSpanCombineVec_right {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (a : Fin 3 → Fin (2 ^ k) → F) (i : Fin (2 ^ k)) :
    ipaRight (pureSpanCombineVec x a) i =
      ∑ j : Fin 3, pureSpanVandermondeCoeffs x j * (x j : F) * a j i := by
  rw [ipaRight_apply, pureSpanCombineVec]
  have hge : ¬ (rightHalf i).val < 2 ^ k := by rw [rightHalf_val]; omega
  simp only [hge, ↓reduceDIte]
  congr 1; funext j; congr 1
  refine congrArg (a j) (Fin.ext ?_)
  dsimp only; rw [rightHalf_val]; omega

private theorem pureSpan_combine_of_three {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (g : Fin (2 ^ (k + 1)) → G) (P L R : G) (x : Fin 3 → Fˣ)
    (hdist : ∀ i j : Fin 3, i ≠ j → (x i : F) ^ 2 ≠ (x j : F) ^ 2)
    (a : Fin 3 → Fin (2 ^ k) → F)
    (hchild : ∀ j : Fin 3, ipaFoldP P L R (x j : F) = vectorCommit (ipaFoldG g (x j : F)) (a j)) :
    P = vectorCommit g (pureSpanCombineVec x a) := by
  have hspec := pureSpanVandermonde_specs x hdist
  set c := pureSpanVandermondeCoeffs x
  have hL :
      ∑ j : Fin 3, c j • ipaFoldP P L R (x j : F) = P := by
    calc
      ∑ j : Fin 3, c j • ipaFoldP P L R (x j : F)
        = ∑ j : Fin 3, ((c j * (x j : F) ^ 2) • L + c j • P + (c j * ((x j : F)⁻¹) ^ 2) • R) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ipaFoldP_def, smul_add, smul_add, smul_smul, smul_smul]
      _ = (∑ j : Fin 3, c j * (x j : F) ^ 2) • L + (∑ j : Fin 3, c j) • P +
            (∑ j : Fin 3, c j * ((x j : F)⁻¹) ^ 2) • R := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = (0 : F) • L + (1 : F) • P + (0 : F) • R := by rw [hspec.1, hspec.2.1, hspec.2.2]
      _ = P := by rw [zero_smul, one_smul, zero_smul, zero_add, add_zero]
  have hR :
      ∑ j : Fin 3, c j • vectorCommit (ipaFoldG g (x j : F)) (a j) =
        vectorCommit g (pureSpanCombineVec x a) := by
    have hsplit : vectorCommit g (pureSpanCombineVec x a) =
        vectorCommit (ipaLeft g) (ipaLeft (pureSpanCombineVec x a)) +
        vectorCommit (ipaRight g) (ipaRight (pureSpanCombineVec x a)) :=
      sum_pow_two_succ (f := fun i => pureSpanCombineVec x a i • g i)
    rw [hsplit]
    have hLsum :
        vectorCommit (ipaLeft g) (ipaLeft (pureSpanCombineVec x a)) =
          ∑ j : Fin 3, c j • ∑ i : Fin (2 ^ k), (a j i * (x j : F)⁻¹) • ipaLeft g i := by
      rw [vectorCommit_def]
      calc
        ∑ i : Fin (2 ^ k), ipaLeft (pureSpanCombineVec x a) i • ipaLeft g i
          = ∑ i : Fin (2 ^ k), ∑ j : Fin 3, (c j * (x j : F)⁻¹ * a j i) • ipaLeft g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pureSpanCombineVec_left, Finset.sum_smul]
        _ = ∑ j : Fin 3, ∑ i : Fin (2 ^ k), (c j * (x j : F)⁻¹ * a j i) • ipaLeft g i :=
            Finset.sum_comm
        _ = ∑ j : Fin 3, c j • ∑ i : Fin (2 ^ k), (a j i * (x j : F)⁻¹) • ipaLeft g i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]; congr 1; ring
    have hRsum :
        vectorCommit (ipaRight g) (ipaRight (pureSpanCombineVec x a)) =
          ∑ j : Fin 3, c j • ∑ i : Fin (2 ^ k), (a j i * (x j : F)) • ipaRight g i := by
      rw [vectorCommit_def]
      calc
        ∑ i : Fin (2 ^ k), ipaRight (pureSpanCombineVec x a) i • ipaRight g i
          = ∑ i : Fin (2 ^ k), ∑ j : Fin 3, (c j * (x j : F) * a j i) • ipaRight g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pureSpanCombineVec_right, Finset.sum_smul]
        _ = ∑ j : Fin 3, ∑ i : Fin (2 ^ k), (c j * (x j : F) * a j i) • ipaRight g i :=
            Finset.sum_comm
        _ = ∑ j : Fin 3, c j • ∑ i : Fin (2 ^ k), (a j i * (x j : F)) • ipaRight g i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]; congr 1; ring
    rw [hLsum, hRsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add]
    congr 1
    rw [vectorCommit_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ipaFoldG_apply, smul_add, smul_smul, smul_smul]
  rw [← hL, ← hR]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (hchild j)

/-- Computable `Type`-level extractor from a `3^k`-ary `PureSpanTranscriptTree` returning `a` with
`P = vectorCommit g a` without any discrete-log assumption or `Classical.choice`. -/
@[expose] def pureSpanExtract {F G : Type} [Field F] :
    ∀ {k : ℕ}, PureSpanTranscriptTree F G k → Fin (2 ^ k) → F
  | 0, .base a => fun _ => a
  | _ + 1, .step _ _ x sub => pureSpanCombineVec x fun j => pureSpanExtract (sub j)

private theorem pureSpanRound_outputOn_step {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (st : PureSpanStmt F G (k + 1)) (L R : G) (x : Fˣ)
    (τ : Spec.Transcript (pureSpanSpec F G k)) :
    (pureSpanReduction (F := F) (G := G) (k + 1)).verifier.outputOn st
        (Spec.Transcript.append (pureSpanRoundSpec F G) (pureSpanSpec F G k) ((L, R), x, ()) τ) =
      (pureSpanReduction (F := F) (G := G) k).verifier.outputOn
        ⟨ipaFoldG st.g (x : F), ipaFoldP st.P L R (x : F)⟩ τ := by
  change ((pureSpanRoundReduction (F := F) (G := G) k).verifier.append
    (pureSpanReduction (F := F) (G := G) k).verifier).outputOn st
      (Spec.Transcript.append (pureSpanRoundSpec F G) (pureSpanSpec F G k) ((L, R), x, ()) τ) = _
  rw [outputOn_append, Spec.Transcript.split_append, pureSpanRoundReduction_outputOn]
  rfl

/-- **Zero-DLog computable special soundness of `pureSpanReduction`**: any `3^k`-ary
`PureSpanTranscriptTree` with pairwise distinct challenge squares whose leaves all accept yields
`st.P = vectorCommit st.g (pureSpanExtract tr)`. -/
theorem pureSpan_tree_extract {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (st : PureSpanStmt F G k) (tr : PureSpanTranscriptTree F G k),
      tr.DistinctSquares →
      (∀ p : Fin k → Fin 3,
        (pureSpanReduction (F := F) (G := G) k).verifier.outputOn st (tr.transcriptAt p) =
          some ()) →
      st.P = vectorCommit st.g (pureSpanExtract tr)
  | 0, st, .base a, _, hacc => by
    have h0 := hacc Fin.elim0
    change (pureSpanReduction (F := F) (G := G) 0).verifier.outputOn st (a, ()) = some () at h0
    rw [pureSpanReduction_zero_outputOn] at h0
    classical
    split_ifs at h0 with heq
    rw [heq, vectorCommit_def]
    symm
    exact Finset.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0))
      (fun i _ hi => absurd (Fin.ext (by have := i.isLt; simp at this; omega)) hi)
      (fun hm => absurd (Finset.mem_univ _) hm)
  | k + 1, st, .step L R x sub, ⟨hdist, hsub⟩, hacc => by
    refine pureSpan_combine_of_three st.g st.P L R x hdist (fun j => pureSpanExtract (sub j)) ?_
    intro j
    refine pureSpan_tree_extract ⟨ipaFoldG st.g (x j : F), ipaFoldP st.P L R (x j : F)⟩ (sub j)
      (hsub j) fun p => ?_
    have hp := hacc (Fin.cons j p)
    change (pureSpanReduction (F := F) (G := G) (k + 1)).verifier.outputOn st
      (Spec.Transcript.append (pureSpanRoundSpec F G) (pureSpanSpec F G k)
        ((L, R), x j, ()) ((sub j).transcriptAt p)) = some () at hp
    rwa [pureSpanRound_outputOn_step] at hp

/-- **Unconditional non-membership soundness of `pureSpanReduction`**: if
`¬ ∃ a, st.P = vectorCommit st.g a`, any prover strategy convinces the verifier with probability at
most `4 * k / (|F| - 1)`. -/
theorem pureSpanReduction_sound_of_not_in_span {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (st : PureSpanStmt F G k)
      (_hnospan : ∀ a : Fin (2 ^ k) → F, st.P ≠ vectorCommit st.g a)
      {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) (pureSpanSpec F G k) α)),
      (World.plain.eval ((pureSpanReduction (F := F) (G := G) k).verifier.execute
        st P_strat)).toOuterMeasure {r | r.output = some ()} ≤
        ((4 * k : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ)
  | 0, st, hnospan, α, P_strat => by
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun r hr => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr
    rcases r with ⟨⟨a₀, _⟩, _res⟩
    have h0 : (pureSpanReduction (F := F) (G := G) 0).verifier.outputOn st (a₀, ()) = some () :=
      hr
    rw [pureSpanReduction_zero_outputOn] at h0
    classical
    split_ifs at h0 with heq
    apply hnospan (fun _ => a₀)
    rw [heq, vectorCommit_def]
    symm
    exact Finset.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0))
      (fun i _ hi => absurd (Fin.ext (by have := i.isLt; simp at this; omega)) hi)
      (fun hm => absurd (Finset.mem_univ _) hm)
  | k + 1, st, hnospan, α, P_strat => by
    let V₁ := (pureSpanRoundReduction (F := F) (G := G) k).verifier
    let V₂ := (pureSpanReduction (F := F) (G := G) k).verifier
    let good₁ : Spec.Transcript (pureSpanRoundSpec F G) → PureSpanStmt F G k → Prop :=
      fun _ st' => ∀ a' : Fin (2 ^ k) → F, st'.P ≠ vectorCommit st'.g a'
    have hmain := Verifier.execute_append_union_le V₁ V₂ st P_strat good₁
      (fun r => r.output = some ())
      (fun τ₁ r₂ _ hev => by
        simp only [Execution.output] at hev
        cases hev)
      (ε₁ := ((4 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ))
      (ε₂ := ((4 * k : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ))
      (by
        rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
        have hV1_law :
            plainLaw ((ProverStrategy.split (pureSpanRoundSpec F G) (pureSpanSpec F G k) ·) <$>
                P_strat >>= runStrategy _ V₁.samplers) =
              (plainLaw P_strat).bind fun st0 =>
                (plainLaw (ProverStrategy.split _ _ st0)).bind fun (LR, k1) =>
                  (Cslib.Probability.PMF.uniformOfFintype Fˣ).bind fun x =>
                    (plainLaw (k1 x)).bind fun k_rest => PMF.pure ((LR, x, ()), k_rest) := by
          simp only [V₁, pureSpanRoundReduction, runStrategy, plainLaw_bind, plainLaw_pure,
            plainLaw_map, plainLaw_sample, Cslib.ProbComp.eval_uniform,
            _root_.PMF.pure_bind, _root_.PMF.bind_bind, _root_.PMF.bind_map]
          rfl
        rw [hV1_law]
        simp only
        refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
        refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (LR, k1) => ?_
        classical
        let badSet : Finset Fˣ := Finset.univ.filter fun x : Fˣ =>
          ∃ a' : Fin (2 ^ k) → F,
            ipaFoldP st.P LR.1 LR.2 (x : F) = vectorCommit (ipaFoldG st.g (x : F)) a'
        have hcard : badSet.card ≤ 4 := by
          have hno3 : ∀ x₀ x₁ x₂ : Fˣ, x₀ ∈ badSet → x₁ ∈ badSet → x₂ ∈ badSet →
              (x₀ : F) ^ 2 = (x₁ : F) ^ 2 ∨ (x₀ : F) ^ 2 = (x₂ : F) ^ 2 ∨
                (x₁ : F) ^ 2 = (x₂ : F) ^ 2 := by
            intro x₀ x₁ x₂ hx0 hx1 hx2
            by_contra hne
            push Not at hne
            have h0 := (Finset.mem_filter.mp hx0).2
            have h1 := (Finset.mem_filter.mp hx1).2
            have h2 := (Finset.mem_filter.mp hx2).2
            obtain ⟨a₀, ha₀⟩ := h0
            obtain ⟨a₁, ha₁⟩ := h1
            obtain ⟨a₂, ha₂⟩ := h2
            let xs : Fin 3 → Fˣ := ![x₀, x₁, x₂]
            let as : Fin 3 → Fin (2 ^ k) → F := ![a₀, a₁, a₂]
            have hdist : ∀ i j : Fin 3, i ≠ j → (xs i : F) ^ 2 ≠ (xs j : F) ^ 2 := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> dsimp [xs] at hij ⊢ <;>
                first
                | exact absurd rfl hij
                | exact hne.1
                | exact hne.2.1
                | exact hne.2.2
                | exact Ne.symm hne.1
                | exact Ne.symm hne.2.1
                | exact Ne.symm hne.2.2
            have hch : ∀ j : Fin 3,
                ipaFoldP st.P LR.1 LR.2 (xs j : F) =
                  vectorCommit (ipaFoldG st.g (xs j : F)) (as j) := by
              intro j; fin_cases j <;> simp [xs, as, ha₀, ha₁, ha₂]
            exact hnospan (pureSpanCombineVec xs as)
              (pureSpan_combine_of_three st.g st.P LR.1 LR.2 xs hdist as hch)
          by_cases he : badSet = ∅
          · simp [he]
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
            by_cases hall0 : ∀ x ∈ badSet, (x : F) ^ 2 = (x₀ : F) ^ 2
            · have hsub : badSet ⊆ ({x₀, -x₀} : Finset Fˣ) := by
                intro x hx
                have hsq := hall0 x hx
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
                · rw [Units.ext h]; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Units.ext h))
              exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by decide))
            · push Not at hall0
              obtain ⟨x₁, hx₁, hne1⟩ := hall0
              have hsub : badSet ⊆ ({x₀, -x₀, x₁, -x₁} : Finset Fˣ) := by
                intro x hx
                have h3 := hno3 x₀ x₁ x hx₀ hx₁ hx
                rcases h3 with h01 | h0x | h1x
                · exact absurd h01.symm hne1
                · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0x.symm with h | h
                  · exact Finset.mem_insert.mpr (Or.inl (Units.ext h))
                  · exact Finset.mem_insert.mpr
                      (Or.inr (Finset.mem_insert.mpr (Or.inl (Units.ext h))))
                · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1x.symm with h | h
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                      (Or.inr (Finset.mem_insert.mpr (Or.inl (Units.ext h))))))
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                      (Or.inr (Finset.mem_insert.mpr
                        (Or.inr (Finset.mem_singleton.mpr (Units.ext h)))))))
              refine (Finset.card_le_card hsub).trans ?_
              have hle : ({x₀, -x₀, x₁, -x₁} : Finset Fˣ).card ≤ 4 := by
                refine (Finset.card_insert_le _ _).trans ?_
                have h2 := Finset.card_insert_le (-x₀) ({x₁, -x₁} : Finset Fˣ)
                have h3 := Finset.card_insert_le x₁ ({-x₁} : Finset Fˣ)
                simp at h3; omega
              exact hle
        have huni := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype (badSet : Set Fˣ)
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
          (Cslib.Probability.PMF.uniformOfFintype Fˣ) _ (badSet : Set Fˣ) _ 0 ?_) ?_
        · intro x _ hx
          refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k_rest => ?_)
            le_rfl
          rw [PMF.toOuterMeasure_pure_apply]
          split_ifs with hev
          · exfalso
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
            obtain ⟨y, hy, hnot⟩ := hev
            have hy_eq : y = ⟨ipaFoldG st.g (x : F), ipaFoldP st.P LR.1 LR.2 (x : F)⟩ := by
              dsimp only [V₁] at hy
              rw [pureSpanRoundReduction_outputOn] at hy
              exact Option.some.inj hy.symm
            subst hy_eq
            apply hnot
            intro a' ha'
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a', ha'⟩)
          · exact le_rfl
        · rw [add_zero, huni, Fintype.card_units, ← div_eq_mul_inv]
          have hcard_eq :
              (Finset.univ.filter fun x : Fˣ => x ∈ (badSet : Set Fˣ)).card = badSet.card := by
            simp
          rw [hcard_eq]
          exact ENNReal.div_le_div_right (Nat.cast_le (α := ℝ≥0∞).mpr hcard) _)
      (fun τ₁ y _ hgood₁ Q =>
        pureSpanReduction_sound_of_not_in_span y hgood₁ (pure Q))
    refine le_trans hmain ?_
    have hadd : ((4 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
        ((4 * k : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) =
        ((4 * (k + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) := by
      rw [← ENNReal.add_div, ← Nat.cast_add]; congr 2; ring
    exact le_of_eq hadd

/-! ### Reusable Pre-Execution `pureSpan` Framing Combinator -/

/-- Prepend `pureSpanReduction v` on `(getG st, getP st)` before a protocol on `(S, W)`. -/
@[expose] noncomputable def pureSpanCheckReduction {F G S W : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (v : ℕ) (getG : S → Fin (2 ^ v) → G) (getP : S → G) (getA : W → Fin (2 ^ v) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (pureSpanSpec F G v) S W S W where
  prover st w :=
    (mmProverStrategyMap (fun _ => (st, w)) (pureSpanSpec F G v)) <$>
      (pureSpanReduction (F := F) (G := G) v).prover ⟨getG st, getP st⟩ ⟨getA w⟩
  verifier :=
    { samplers := (pureSpanReduction (F := F) (G := G) v).verifier.samplers
      decide := fun st ch =>
        Option.map (fun _ => st) <$>
          (pureSpanReduction (F := F) (G := G) v).verifier.decide ⟨getG st, getP st⟩ ch }

private theorem pureSpan_mmRunStrategy_proverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP}
    {s : Spec} {α β : Type}
    (smp : Spec.PerChallenge Cslib.ProbComp s)
    (st : ProverStrategy (Cslib.ProbOracleComp oP) s α) (f : α → β) :
    runStrategy s smp (mmProverStrategyMap f s st) =
      (fun r => (r.1, f r.2)) <$> runStrategy s smp st := by
  induction s generalizing α β with
  | nil => rfl
  | cons r s ih =>
    cases r with
    | prover M I =>
      have hmap : mmProverStrategyMap f (.prover M I :: s) st =
          Bind.bind (m := Cslib.ProbOracleComp oP) st
            (fun p => pure (p.1, mmProverStrategyMap f s p.2)) := rfl
      rw [hmap]
      simp only [runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext p
      rw [ih]; simp [map_eq_bind_pure_comp]
    | verifier C =>
      have hmap : mmProverStrategyMap f (.verifier C :: s) st =
          (fun c => Bind.bind (m := Cslib.ProbOracleComp oP) (st c)
            fun st' => pure (mmProverStrategyMap f s st')) := rfl
      rw [hmap]
      simp only [runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext c
      congr 1; funext st'
      rw [ih]; simp [map_eq_bind_pure_comp]

theorem pureSpanCheckReduction_outputOn_iff {F G S W : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (v : ℕ) (getG : S → Fin (2 ^ v) → G) (getP : S → G) (getA : W → Fin (2 ^ v) → F)
    (st st' : S) (τ : Spec.Transcript (pureSpanSpec F G v)) :
    (pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.outputOn st τ =
        some st' ↔
      st' = st ∧
        (pureSpanReduction (F := F) (G := G) v).verifier.outputOn ⟨getG st, getP st⟩ τ =
          some () := by
  have hmap : (pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.outputOn st τ =
      ((pureSpanReduction (F := F) (G := G) v).verifier.outputOn ⟨getG st, getP st⟩ τ).map
        (fun _ => st) := by
    simp only [pureSpanCheckReduction, Verifier.outputOn, Cslib.OracleComp.interpret_map]
    rfl
  rw [hmap]
  cases (pureSpanReduction (F := F) (G := G) v).verifier.outputOn ⟨getG st, getP st⟩ τ with
  | none => simp
  | some u => cases u; simp [eq_comm]

theorem pureSpanCheckReduction_complete {F G S W : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (v : ℕ) (getG : S → Fin (2 ^ v) → G) (getP : S → G) (getA : W → Fin (2 ^ v) → F)
    (rel : S → W → Prop) (hrel : ∀ st w, rel st w → getP st = vectorCommit (getG st) (getA w)) :
    (pureSpanCheckReduction (F := F) (G := G) v getG getP getA).Complete World.plain rel rel 0 := by
  intro st w hw
  have hcomp := pureSpanReduction_complete (F := F) (G := G) v ⟨getG st, getP st⟩ ⟨getA w⟩
    (hrel st w hw)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hcomp ⊢
  have hlaw :
      plainLaw ((pureSpanCheckReduction (F := F) (G := G) v getG getP getA).prover st w >>=
          runStrategy _
            (pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.samplers) =
        (plainLaw ((pureSpanReduction (F := F) (G := G) v).prover ⟨getG st, getP st⟩ ⟨getA w⟩ >>=
          runStrategy _ (pureSpanReduction (F := F) (G := G) v).verifier.samplers)).map
            fun r => (r.1, (st, w)) := by
    simp only [pureSpanCheckReduction, plainLaw_bind, plainLaw_map, _root_.PMF.bind_map,
      _root_.PMF.map_bind]
    congr 1; funext st0
    simp only [Function.comp_def, pureSpan_mmRunStrategy_proverStrategyMap, plainLaw_map]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hcomp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
  intro ⟨hout, hacc⟩
  apply hr
  have hmap : (pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.outputOn st r.1 =
      ((pureSpanReduction (F := F) (G := G) v).verifier.outputOn ⟨getG st, getP st⟩ r.1).map
        (fun _ => st) := by
    simp only [pureSpanCheckReduction, Verifier.outputOn, Cslib.OracleComp.interpret_map]
    rfl
  dsimp only [Execution.output, Execution.result] at hout ⊢
  rw [hmap, hout]
  exact ⟨rfl, hw⟩

theorem pureSpanCheckReduction_sound_of_not_in_span {F G S W : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (v : ℕ) (getG : S → Fin (2 ^ v) → G) (getP : S → G) (getA : W → Fin (2 ^ v) → F)
    (st : S) (hnospan : ∀ a : Fin (2 ^ v) → F, getP st ≠ vectorCommit (getG st) a)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) (pureSpanSpec F G v) α)) :
    (World.plain.eval ((pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.execute
      st P_strat)).toOuterMeasure {r | r.output.isSome} ≤
      ((4 * v : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) := by
  have hsnd := pureSpanReduction_sound_of_not_in_span (F := F) (G := G)
    ⟨getG st, getP st⟩ hnospan P_strat
  refine le_trans ?_ hsnd
  rw [World.plain_eval_execute, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.measure_mono fun r hr => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr ⊢
  cases h : ((pureSpanCheckReduction (F := F) (G := G) v getG getP getA).verifier.outputOn st r.1)
  with
  | none => simp [h] at hr
  | some st' =>
      rw [pureSpanCheckReduction_outputOn_iff] at h
      exact h.2

/-! ### Repaired Algorithm 2 (Polynomial Commitment with Unconditional Span Proof) -/

/-- Repaired Algorithm 2 protocol specification: `pureSpanSpec` on `P₁` followed by
`polyCommitSpec`. -/
@[reducible, expose] def repairedPolyCommitSpec (F G : Type) [Monoid F] (v : ℕ) : Spec :=
  pureSpanSpec F G v ++ polyCommitSpec F G v

/-- **Repaired Algorithm 2**: prepends `pureSpanReduction` on `P₁` before `polyCommitOpenReduction`,
enforcing `P₁ ∈ span(g)` unconditionally. -/
@[expose] noncomputable def repairedPolyCommitOpenReduction {v : ℕ} {F G : Type} [Field F]
    [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (repairedPolyCommitSpec F G v)
      (PolyCommitStmt v F G) ((Fin v → Bool) → F)
      (PolyCommitOut v F G × Unit) (((Fin v → Bool) → F) × Unit) :=
  (pureSpanCheckReduction v (fun _ => g) (fun st => st.P₁) (fun a => a ∘ e.symm)).append
    (polyCommitOpenReduction e g h u)

/-- Zero-error completeness of `repairedPolyCommitOpenReduction`. -/
theorem repairedPolyCommitOpenReduction_complete {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G) :
    (repairedPolyCommitOpenReduction (F := F) (G := G) e g h u).Complete World.plain
      (polyCommitInRel e g) (fun out w => polyCommitOutRel e g out.1 w.1) 0 := by
  have h1 := pureSpanCheckReduction_complete (F := F) (G := G) v
    (fun _ => g) (fun st : PolyCommitStmt v F G => st.P₁) (fun a => a ∘ e.symm)
    (polyCommitInRel e g) fun st a ha => by rwa [polyCommitInRel_iff] at ha
  have h2 := polyCommitOpenReduction_complete (F := F) (G := G) e g h u
  have h12 := h1.append h2
  rw [zero_add] at h12
  exact h12

/-- Transcript tree for `repairedPolyCommitOpenReduction`. -/
structure RepairedPolyCommitTranscriptTree (v : ℕ) (F G : Type) [Monoid F] where
  /-- `3^v`-ary pure-`g` span-proof tree for `P₁`. -/
  span : PureSpanTranscriptTree F G v
  /-- `2 × 4^v` PolyCommit transcript tree. -/
  pc : PolyCommitTranscriptTree v F G

/-- Valid challenges predicate for `RepairedPolyCommitTranscriptTree`. -/
@[expose] def RepairedPolyCommitTranscriptTree.ValidChallenges {v : ℕ} {F G : Type} [Monoid F]
    (tr : RepairedPolyCommitTranscriptTree v F G) : Prop :=
  tr.span.DistinctSquares ∧ tr.pc.ipa.ValidChallenges

/-- Concrete `Spec.Transcript (repairedPolyCommitSpec F G v)` at `(p₁, s, p₂)`. -/
@[expose] def RepairedPolyCommitTranscriptTree.transcriptAt {v : ℕ} {F G : Type} [Monoid F]
    (tr : RepairedPolyCommitTranscriptTree v F G)
    (p₁ : Fin v → Fin 3) (s : Bool) (p₂ : Fin v → Fin 4) :
    Spec.Transcript (repairedPolyCommitSpec F G v) :=
  Spec.Transcript.append (pureSpanSpec F G v) (polyCommitSpec F G v)
    (tr.span.transcriptAt p₁) (tr.pc.transcriptAt s p₂)

/-- Computable extracted evaluation table `a₀ : (Fin v → Bool) → F` from `tr.span`. -/
@[expose] def repairedPolyCommitTreeWitness {v : ℕ} {F G : Type} [Field F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (tr : RepairedPolyCommitTranscriptTree v F G) :
    (Fin v → Bool) → F :=
  (pureSpanExtract tr.span) ∘ e

/-- Computable `Type`-level DLog relation extractor for `repairedPolyCommitOpenReduction`. -/
@[expose] def repairedPolyCommitOpenTreeExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (z : Fin v → F)
    (tr : RepairedPolyCommitTranscriptTree v F G) : Option (DLogRelTuple (Fin (2 ^ v)) F) :=
  polyCommitOpenTreeExtract e (repairedPolyCommitTreeWitness e tr) z tr.pc

/-- **Unconditional special soundness of `repairedPolyCommitOpenReduction`**: with **zero**
external span hypothesis on `P₁`, any accepting `RepairedPolyCommitTranscriptTree` either certifies
`P₁ = vectorCommit g (a₀ ∘ e.symm)` and `tr.pc.val = eval z (mle a₀)` for the extracted table
`a₀ := repairedPolyCommitTreeWitness e tr`, or returns an explicit valid `DLogRelTuple`. -/
theorem repairedPolyCommit_tree_extract {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u P₁ : G) (z : Fin v → F)
    (tr : RepairedPolyCommitTranscriptTree v F G) (hval : tr.ValidChallenges)
    (hacc : ∀ p₁ s p₂,
      ∃ out, (repairedPolyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩
        (tr.transcriptAt p₁ s p₂) = some (out, ())) :
    match repairedPolyCommitOpenTreeExtract e z tr with
    | none =>
        let a₀ := repairedPolyCommitTreeWitness e tr
        P₁ = vectorCommit g (a₀ ∘ e.symm) ∧ tr.pc.val = MvPolynomial.eval z (mle a₀)
    | some rel => rel.Valid g h u := by
  have hp_acc : ∀ p₁ : Fin v → Fin 3,
      (pureSpanReduction (F := F) (G := G) v).verifier.outputOn ⟨g, P₁⟩
        (tr.span.transcriptAt p₁) = some () := by
    intro p₁
    obtain ⟨out, hout⟩ := hacc p₁ false (fun _ => 0)
    change (((pureSpanCheckReduction v (fun _ => g) (fun st : PolyCommitStmt v F G => st.P₁)
      (fun a => a ∘ e.symm)).verifier.append
      (polyCommitOpenReduction e g h u).verifier).outputOn ⟨P₁, z⟩
        (Spec.Transcript.append (pureSpanSpec F G v) (polyCommitSpec F G v)
          (tr.span.transcriptAt p₁) (tr.pc.transcriptAt false (fun _ => 0))) = some (out, ()))
      at hout
    rw [outputOn_append, Spec.Transcript.split_append] at hout
    cases h1 : (pureSpanCheckReduction v (fun _ => g) (fun st : PolyCommitStmt v F G => st.P₁)
        (fun a => a ∘ e.symm)).verifier.outputOn ⟨P₁, z⟩ (tr.span.transcriptAt p₁) with
    | none => rw [h1] at hout; cases hout
    | some st' =>
        rw [pureSpanCheckReduction_outputOn_iff] at h1
        exact h1.2
  have hP₁ : P₁ = vectorCommit g (repairedPolyCommitTreeWitness e tr ∘ e.symm) := by
    have hsp := pureSpan_tree_extract ⟨g, P₁⟩ tr.span hval.1 hp_acc
    have hcomp : repairedPolyCommitTreeWitness e tr ∘ e.symm = pureSpanExtract tr.span := by
      funext i; simp [repairedPolyCommitTreeWitness]
    rwa [hcomp]
  have hpc_acc : ∀ s p₂,
      ∃ out, (polyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩
        (tr.pc.transcriptAt s p₂) = some (out, ()) := by
    intro s p₂
    obtain ⟨out, hout⟩ := hacc (fun _ => 0) s p₂
    change (((pureSpanCheckReduction v (fun _ => g) (fun st : PolyCommitStmt v F G => st.P₁)
      (fun a => a ∘ e.symm)).verifier.append
      (polyCommitOpenReduction e g h u).verifier).outputOn ⟨P₁, z⟩
        (Spec.Transcript.append (pureSpanSpec F G v) (polyCommitSpec F G v)
          (tr.span.transcriptAt (fun _ => 0)) (tr.pc.transcriptAt s p₂)) = some (out, ()))
      at hout
    rw [outputOn_append, Spec.Transcript.split_append] at hout
    cases h1 : (pureSpanCheckReduction v (fun _ => g) (fun st : PolyCommitStmt v F G => st.P₁)
        (fun a => a ∘ e.symm)).verifier.outputOn ⟨P₁, z⟩ (tr.span.transcriptAt (fun _ => 0)) with
    | none => rw [h1] at hout; cases hout
    | some st' =>
        rw [h1] at hout
        rw [pureSpanCheckReduction_outputOn_iff] at h1
        rw [h1.1] at hout
        exact ⟨out, hout⟩
  have hpc := polyCommitOpen_transcriptTree_extract e g h u P₁
    (repairedPolyCommitTreeWitness e tr) hP₁ z tr.pc hval.2 hpc_acc
  dsimp only [repairedPolyCommitOpenTreeExtract]
  cases hres : polyCommitOpenTreeExtract e (repairedPolyCommitTreeWitness e tr) z tr.pc with
  | none =>
      rw [hres] at hpc
      exact ⟨hP₁, hpc⟩
  | some rel =>
      rw [hres] at hpc
      exact hpc

/-! ### Repaired Algorithm 6 (Aggregated Range Proof with Unconditional Span Proof) -/

/-- Repaired Algorithm 6 protocol specification: `pureSpanSpec` on `P` followed by
`rangeProofSpec`. -/
@[reducible, expose] def repairedRangeProofSpec (F G : Type) [Monoid F] (m n : ℕ) : Spec :=
  pureSpanSpec F G (Nat.clog 2 m) ++ rangeProofSpec F G m n

/-- **Repaired Algorithm 6**: prepends `pureSpanReduction` on `P` (using `prefixGen`) before
`rangeProofReduction`, enforcing `P ∈ span(g_M)` unconditionally. -/
@[expose] noncomputable def repairedRangeProofReduction {m n : ℕ} {F G : Type} [Field F]
    [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (repairedRangeProofSpec F G m n)
      G (Fin m → ℕ) Unit Unit :=
  (pureSpanCheckReduction (Nat.clog 2 m) (fun _ => prefixGen (prm.gM ∘ finToClog)) id
    (fun vals => padPow2 0 (fun j => (vals j : F)))).append (rangeProofReduction prm)

/-- Zero-error completeness of `repairedRangeProofReduction`. -/
theorem repairedRangeProofReduction_complete {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    (repairedRangeProofReduction (F := F) prm).Complete World.plain
      (rangeProofInRel (n := n) (F := F) prm.gM) Accept 0 := by
  have h1 := pureSpanCheckReduction_complete (F := F) (G := G) (Nat.clog 2 m)
    (fun _ => prefixGen (prm.gM ∘ finToClog)) id
    (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))
    (rangeProofInRel (n := n) (F := F) prm.gM)
    fun P vals hrel => by
      dsimp only [id_eq]
      rw [vectorCommit_prefixGen_padPow2]
      exact hrel.1
  have h2 := rangeProofReduction_complete (F := F) prm
  have h12 := h1.append h2
  rw [zero_add] at h12
  exact h12

/-- Transcript tree for `repairedRangeProofReduction`. -/
structure RepairedRangeProofTranscriptTree (m n : ℕ) (F G : Type) [Monoid F] where
  /-- `3^(clog 2 m)`-ary pure-`g` span-proof tree for `P`. -/
  span : PureSpanTranscriptTree F G (Nat.clog 2 m)
  /-- Algorithm 6 range-proof transcript tree. -/
  rp : RangeProofTranscriptTree m n F G

/-- Valid challenges predicate for `RepairedRangeProofTranscriptTree`. -/
@[expose] def RepairedRangeProofTranscriptTree.ValidChallenges {m n : ℕ} {F G : Type} [Monoid F]
    (tr : RepairedRangeProofTranscriptTree m n F G) : Prop :=
  tr.span.DistinctSquares ∧ tr.rp.ValidChallenges

/-- Concrete `Spec.Transcript (repairedRangeProofSpec F G m n)`. -/
@[expose] def RepairedRangeProofTranscriptTree.transcriptAt {m n : ℕ} {F G : Type} [Monoid F]
    (tr : RepairedRangeProofTranscriptTree m n F G)
    (p₀ : Fin (Nat.clog 2 m) → Fin 3)
    (iy : Fin (2 ^ Nat.clog 2 (m * n))) (iz : Fin (m + 2))
    (s₁ : Bool) (p₁ : Fin (Nat.clog 2 m) → Fin 4)
    (s₂ : Bool) (p₂ : Fin (Nat.clog 2 (m * n)) → Fin 4) :
    Spec.Transcript (repairedRangeProofSpec F G m n) :=
  Spec.Transcript.append (pureSpanSpec F G (Nat.clog 2 m)) (rangeProofSpec F G m n)
    (tr.span.transcriptAt p₀) (tr.rp.transcriptAt iy iz s₁ p₁ s₂ p₂)

/-- Computable extracted vector `v : Fin m → F` from `tr.span`. -/
@[expose] def repairedRangeProofWitness {m n : ℕ} {F G : Type} [Field F]
    (tr : RepairedRangeProofTranscriptTree m n F G) : Fin m → F :=
  fun j => pureSpanExtract tr.span (finToClog j)

/-- Computable `Type`-level DLog relation extractor for `repairedRangeProofReduction`. -/
@[expose] def repairedRangeProofExtract {m n : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (tr : RepairedRangeProofTranscriptTree m n F G) : Option (RangeProofDLogRelTuple m n F) :=
  rangeProofExtract (repairedRangeProofWitness tr) tr.rp

/-- **Unconditional special soundness of `repairedRangeProofReduction`**: with **zero**
external span hypothesis on `P`, any accepting `RepairedRangeProofTranscriptTree` certifies either
`P = vectorCommit (prm.gM ∘ finToClog) v ∧ ∀ j, ∃ x < 2^n, v j = (x : F)` for
`v := repairedRangeProofWitness tr`, or returns an explicit valid `RangeProofDLogRelTuple`. -/
theorem repairedRangeProofReduction_sound {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) (P : G)
    (tr : RepairedRangeProofTranscriptTree m n F G) (hval : tr.ValidChallenges)
    (hacc : ∀ p₀ iy iz s₁ p₁ s₂ p₂,
      (repairedRangeProofReduction (F := F) prm).verifier.outputOn P
        (tr.transcriptAt p₀ iy iz s₁ p₁ s₂ p₂) = some ()) :
    match repairedRangeProofExtract tr with
    | none =>
        let v := repairedRangeProofWitness tr
        P = vectorCommit (prm.gM ∘ finToClog) v ∧
          ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F)
    | some rel => rel.Valid prm := by
  have hp_acc : ∀ p₀ : Fin (Nat.clog 2 m) → Fin 3,
      (pureSpanReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn
        ⟨prefixGen (prm.gM ∘ finToClog), P⟩ (tr.span.transcriptAt p₀) = some () := by
    intro p₀
    let iy₀ : Fin (2 ^ Nat.clog 2 (m * n)) := ⟨0, Nat.pow_pos (by decide)⟩
    let iz₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
    have h0 := hacc p₀ iy₀ iz₀ false (fun _ => 0) false (fun _ => 0)
    change (((pureSpanCheckReduction (Nat.clog 2 m) (fun _ => prefixGen (prm.gM ∘ finToClog))
      id (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier.append
        (rangeProofReduction prm).verifier).outputOn P
          (Spec.Transcript.append (pureSpanSpec F G (Nat.clog 2 m)) (rangeProofSpec F G m n)
            (tr.span.transcriptAt p₀)
            (tr.rp.transcriptAt iy₀ iz₀ false (fun _ => 0) false (fun _ => 0))) = some ()) at h0
    rw [outputOn_append, Spec.Transcript.split_append] at h0
    cases h1 : (pureSpanCheckReduction (Nat.clog 2 m) (fun _ => prefixGen (prm.gM ∘ finToClog))
        id (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier.outputOn P
        (tr.span.transcriptAt p₀) with
    | none => rw [h1] at h0; cases h0
    | some st' =>
        rw [pureSpanCheckReduction_outputOn_iff] at h1
        exact h1.2
  have hP : P = vectorCommit (prm.gM ∘ finToClog) (repairedRangeProofWitness tr) := by
    have hsp := pureSpan_tree_extract ⟨prefixGen (prm.gM ∘ finToClog), P⟩ tr.span hval.1 hp_acc
    rw [vectorCommit_prefixGen] at hsp
    exact hsp
  have hrp_acc : ∀ iy iz s₁ p₁ s₂ p₂,
      (rangeProofReduction (F := F) prm).verifier.outputOn P
        (tr.rp.transcriptAt iy iz s₁ p₁ s₂ p₂) = some () := by
    intro iy iz s₁ p₁ s₂ p₂
    have h0 := hacc (fun _ => 0) iy iz s₁ p₁ s₂ p₂
    change (((pureSpanCheckReduction (Nat.clog 2 m) (fun _ => prefixGen (prm.gM ∘ finToClog))
      id (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier.append
        (rangeProofReduction prm).verifier).outputOn P
          (Spec.Transcript.append (pureSpanSpec F G (Nat.clog 2 m)) (rangeProofSpec F G m n)
            (tr.span.transcriptAt (fun _ => 0)) (tr.rp.transcriptAt iy iz s₁ p₁ s₂ p₂)) =
        some ()) at h0
    rw [outputOn_append, Spec.Transcript.split_append] at h0
    cases h1 : (pureSpanCheckReduction (Nat.clog 2 m) (fun _ => prefixGen (prm.gM ∘ finToClog))
        id (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier.outputOn P
        (tr.span.transcriptAt (fun _ => 0)) with
    | none => rw [h1] at h0; cases h0
    | some st' =>
        rw [h1] at h0
        rw [pureSpanCheckReduction_outputOn_iff] at h1
        rw [h1.1] at h0
        exact h0
  have hrp := rangeProofReduction_sound_of_span prm P (repairedRangeProofWitness tr) hP
    tr.rp hval.2 hrp_acc
  dsimp only [repairedRangeProofExtract]
  cases hres : rangeProofExtract (repairedRangeProofWitness tr) tr.rp with
  | none =>
      rw [hres] at hrp
      exact ⟨hP, hrp⟩
  | some rel =>
      rw [hres] at hrp
      exact hrp

/-- **Unconditional non-compressing idealization of `repairedRangeProofReduction`**: under
`prm.NonCompressingInjective F`, for **any** `P : G` (with **no** external span hypothesis!) not
committed to any in-range vector `vals : Fin m → ℕ` (`∀ j, vals j < 2^n`), any prover strategy
convinces the verifier without triggering `RangeProofIpaCheats` with probability at most
`(4 * Nat.clog 2 m + max (2 ^ Nat.clog 2 (m * n)) (m + 1)) / (|F| - 1)`. -/
theorem repairedRangeProofReduction_sound_noncompressing_idealization {m n : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : RangeProofParams m n G) (hbind : prm.NonCompressingInjective F) (P : G)
    (hbad : ¬ ∃ vals : Fin m → ℕ,
      (∀ j : Fin m, vals j < 2 ^ n) ∧
      P = vectorCommit (prm.gM ∘ finToClog) (fun j => (vals j : F)))
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedRangeProofSpec F G m n) α)) :
    (World.plain.eval ((repairedRangeProofReduction (F := F) prm).verifier.execute
      P P_strat)).toOuterMeasure
        {r | r.output = some () ∧
          ∀ v : Fin m → F, P = vectorCommit (prm.gM ∘ finToClog) v →
            ¬ RangeProofIpaCheats prm P v
              (Spec.Transcript.split (pureSpanSpec F G (Nat.clog 2 m))
                (rangeProofSpec F G m n) r.transcript).2} ≤
      ((4 * Nat.clog 2 m + max (2 ^ Nat.clog 2 (m * n)) (m + 1) : ℕ) : ℝ≥0∞) /
        (Fintype.card F - 1 : ℕ) := by
  by_cases hspan : ∃ v : Fin m → F, P = vectorCommit (prm.gM ∘ finToClog) v
  · obtain ⟨v, hv⟩ := hspan
    have hv_bad : ¬ ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F) := by
      intro hok
      choose vals hvals using hok
      apply hbad
      refine ⟨vals, fun j => (hvals j).1, ?_⟩
      rw [hv]
      congr 1; funext j; exact (hvals j).2
    let V₁ := (pureSpanCheckReduction (F := F) (G := G) (Nat.clog 2 m)
      (fun _ => prefixGen (prm.gM ∘ finToClog)) id
      (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier
    let V₂ := (rangeProofReduction (F := F) prm).verifier
    have hV : (repairedRangeProofReduction (F := F) prm).verifier = V₁.append V₂ := rfl
    rw [hV, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    change (plainLaw (P_strat >>= runStrategy _ (V₁.append V₂).samplers)).toOuterMeasure _ ≤ _
    rw [Verifier.plainLaw_run_append V₁ V₂]
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (τ₁, k2) => ?_) le_rfl
    have hrp := rangeProofReduction_sound_noncompressing_idealization prm hbind P v hv hv_bad
      (pure k2)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hrp
    refine le_trans ?_ (le_trans hrp ?_)
    · rw [PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun r₂ hr => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
        at hr ⊢
      obtain ⟨hout, hnocheat⟩ := hr
      rw [outputOn_append, Spec.Transcript.split_append] at hout
      cases h1 : V₁.outputOn P τ₁ with
      | none => rw [h1] at hout; cases hout
      | some P' =>
          rw [h1] at hout
          rw [pureSpanCheckReduction_outputOn_iff] at h1
          rw [h1.1] at hout
          refine ⟨hout, ?_⟩
          have hch := hnocheat v hv
          rwa [Spec.Transcript.split_append] at hch
    · exact ENNReal.div_le_div_right
        (Nat.cast_le (α := ℝ≥0∞).mpr (Nat.le_add_left _ _)) _
  · have hnospan_pref : ∀ a : Fin (2 ^ Nat.clog 2 m) → F,
        P ≠ vectorCommit (prefixGen (prm.gM ∘ finToClog)) a := by
      intro a ha
      exact hspan ((exists_vectorCommit_prefixGen_iff (prm.gM ∘ finToClog) P).mp ⟨a, ha⟩)
    have hpre := pureSpanCheckReduction_sound_of_not_in_span (F := F) (G := G) (Nat.clog 2 m)
      (fun _ => prefixGen (prm.gM ∘ finToClog)) id
      (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F))) P hnospan_pref
      ((ProverStrategy.split (pureSpanSpec F G (Nat.clog 2 m))
        (rangeProofSpec F G m n) ·) <$> P_strat)
    let V₁ := (pureSpanCheckReduction (F := F) (G := G) (Nat.clog 2 m)
      (fun _ => prefixGen (prm.gM ∘ finToClog)) id
      (fun vals : Fin m → ℕ => padPow2 0 (fun j => (vals j : F)))).verifier
    let V₂ := (rangeProofReduction (F := F) prm).verifier
    have hV : (repairedRangeProofReduction (F := F) prm).verifier = V₁.append V₂ := rfl
    refine le_trans ?_ (le_trans hpre ?_)
    · rw [hV, World.plain_eval_execute, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_map_apply, Verifier.plainLaw_run_append V₁ V₂]
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
        {r₁ | (V₁.outputOn P r₁.1).isSome}ᶜ _ 0
        (fun (τ₁, k2) _ hnone => by
          rw [PMF.toOuterMeasure_map_apply]
          refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂
          have h1 := hr₂.1
          rw [outputOn_append, Spec.Transcript.split_append] at h1
          have hnot : V₁.outputOn P τ₁ = none := by
            cases hv1 : V₁.outputOn P τ₁ with
            | none => rfl
            | some _ => exfalso; apply hnone; simp [hv1]
          rw [hnot] at h1; cases h1)) ?_
      rw [compl_compl, add_zero]
      exact le_rfl
    · exact ENNReal.div_le_div_right
        (Nat.cast_le (α := ℝ≥0∞).mpr (Nat.le_add_right _ _)) _

end Papers.arxiv_2505_17623
