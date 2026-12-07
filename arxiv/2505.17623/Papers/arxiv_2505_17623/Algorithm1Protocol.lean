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

public import Papers.arxiv_2505_17623.Algorithm1Base
public import Papers.arxiv_2505_17623.ProtocolComplexity

/-!
# Interactive MatMul + Fixed-Point Rounding (Algorithm 1): Span-Conditional Extraction

Formalizes computable `Type`-level special-soundness transcript-tree extraction for verbatim
Algorithm 1 (`main.tex:406-461`) under explicit `span(prm.gC)` witnesses (`Alg1SpanWitness`),
together with `Spec`-linked prover round counts:
* `Alg1SpanWitness`, `Alg1ExtractResult`, `alg1LayerExtractOfSpan`,
  `alg1LayerReduction_sound_of_inGSpan`;
* `Alg1TranscriptTree`, `alg1ExtractOfSpan`, `algorithm1Reduction_sound_of_inGSpan`;
* `alg1LayerCryptoCheatsExtract`, `alg1LayerCryptoCheats_tree_implies_dlogRel` (returning pure
  `Alg1DLogRelTuple`s under `Alg1SpanWitness.Valid`);
* `specProverRounds_alg1LayerSpec`, `specProverRounds_algorithm1Spec`.

As shown in `ProtocolRefutations.lean` (`alg1_zero_dlog_forgery_prob1`), the generator-span
condition is essential for verbatim Algorithm 1 because prover commitments outside `span(prm.gC)`
admit a probability-1 zero-DLog forgery; see `RepairedLayerProtocols.lean` and
`RepairedNetworkProtocol.lean` for the repaired Algorithm 1 with unconditional soundness.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.OracleSpec
open scoped Cslib

/-- Computable search over `Alg1MatMulLeafIdx` returning the first `some` value. -/
@[expose] def findSomeAlg1MatMul {α : Type*} {ℓn ℓm ℓk : ℕ}
    (f : Alg1MatMulLeafIdx ℓn ℓm ℓk → Option α) : Option α :=
  findSomeFinFunSum 2 fun σ =>
    findSomeFinFun 3 fun q =>
      findSomeBool fun sA =>
        findSomeFinFun 4 fun pA =>
          findSomeBool fun sB =>
            findSomeFinFun 4 fun pB =>
              findSomeBool fun sC =>
                findSomeFinFun 4 fun pC =>
                  f (σ, q, sA, pA, sB, pB, sC, pC)

theorem findSomeAlg1MatMul_eq_none {α : Type*} {ℓn ℓm ℓk : ℕ}
    (f : Alg1MatMulLeafIdx ℓn ℓm ℓk → Option α) :
    findSomeAlg1MatMul f = none ↔ ∀ idx₁, f idx₁ = none := by
  simp only [findSomeAlg1MatMul, findSomeFinFunSum_eq_none, findSomeFinFun_eq_none,
    findSomeBool_eq_none, Prod.forall]

theorem findSomeAlg1MatMul_eq_some {α : Type*} {ℓn ℓm ℓk : ℕ}
    (f : Alg1MatMulLeafIdx ℓn ℓm ℓk → Option α) (a : α) :
    findSomeAlg1MatMul f = some a → ∃ idx₁, f idx₁ = some a := by
  intro h
  obtain ⟨σ, h⟩ := findSomeFinFunSum_eq_some _ a h
  obtain ⟨q, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨sA, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨pA, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨sB, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨pB, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨sC, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨pC, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨(σ, q, sA, pA, sB, pB, sC, pC), h⟩

/-- Computable list of all `Alg1MatMulLeafIdx` coordinates. -/
@[expose] def listAlg1MatMul (ℓn ℓm ℓk : ℕ) : List (Alg1MatMulLeafIdx ℓn ℓm ℓk) :=
  (listFinFunSum 2 ℓn ℓk).flatMap fun σ =>
    (listFinFun 3 ℓm).flatMap fun q =>
      [false, true].flatMap fun sA =>
        (listFinFun 4 (ℓn + ℓm)).flatMap fun pA =>
          [false, true].flatMap fun sB =>
            (listFinFun 4 (ℓm + ℓk)).flatMap fun pB =>
              [false, true].flatMap fun sC =>
                (listFinFun 4 (ℓn + ℓk)).map fun pC =>
                  (σ, q, sA, pA, sB, pB, sC, pC)

theorem mem_listAlg1MatMul {ℓn ℓm ℓk : ℕ} (idx₁ : Alg1MatMulLeafIdx ℓn ℓm ℓk) :
    idx₁ ∈ listAlg1MatMul ℓn ℓm ℓk := by
  rcases idx₁ with ⟨σ, q, sA, pA, sB, pB, sC, pC⟩
  simp only [listAlg1MatMul, List.mem_flatMap, List.mem_map]
  exact ⟨σ, mem_listFinFunSum σ, q, mem_listFinFun _ _, sA, by cases sA <;> simp,
    pA, mem_listFinFun _ _, sB, by cases sB <;> simp, pB, mem_listFinFun _ _,
    sC, by cases sC <;> simp, pC, mem_listFinFun _ _, rfl⟩

/-- Computable search over `Alg1RoundLeafIdx` returning the first `some` value. -/
@[expose] def findSomeAlg1Round {α : Type*} {ℓn ℓk s t : ℕ}
    (f : Alg1RoundLeafIdx ℓn ℓk s t → Option α) : Option α :=
  findSomeFin fun iyE => findSomeFin fun izE => findSomeBool fun s₁E =>
    findSomeFinFun 4 fun p₁E => findSomeBool fun s₂E => findSomeFinFun 4 fun p₂E =>
      findSomeFin fun iyC => findSomeFin fun izC => findSomeBool fun s₁C =>
        findSomeFinFun 4 fun p₁C => findSomeBool fun s₂C => findSomeFinFun 4 fun p₂C =>
          f ((iyE, izE, s₁E, p₁E, s₂E, p₂E), (iyC, izC, s₁C, p₁C, s₂C, p₂C))

theorem findSomeAlg1Round_eq_none {α : Type*} {ℓn ℓk s t : ℕ}
    (f : Alg1RoundLeafIdx ℓn ℓk s t → Option α) :
    findSomeAlg1Round f = none ↔ ∀ idx₂, f idx₂ = none := by
  simp only [findSomeAlg1Round, findSomeFin_eq_none, findSomeBool_eq_none, findSomeFinFun_eq_none,
    Prod.forall]

theorem findSomeAlg1Round_eq_some {α : Type*} {ℓn ℓk s t : ℕ}
    (f : Alg1RoundLeafIdx ℓn ℓk s t → Option α) (a : α) :
    findSomeAlg1Round f = some a → ∃ idx₂, f idx₂ = some a := by
  intro h
  obtain ⟨iyE, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨izE, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨s₁E, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₁E, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨s₂E, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₂E, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨iyC, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨izC, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨s₁C, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₁C, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨s₂C, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₂C, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨((iyE, izE, s₁E, p₁E, s₂E, p₂E), (iyC, izC, s₁C, p₁C, s₂C, p₂C)), h⟩

/-- Computable search over `Alg1LayerLeafIdx` returning the first `some` value. -/
@[expose] def findSomeAlg1LayerLeaf {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : Alg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) : Option α :=
  findSomeAlg1MatMul fun idx₁ => findSomeAlg1Round fun idx₂ => f (idx₁, idx₂)

theorem findSomeAlg1LayerLeaf_eq_none {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : Alg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) :
    findSomeAlg1LayerLeaf f = none ↔ ∀ leaf, f leaf = none := by
  simp only [findSomeAlg1LayerLeaf, findSomeAlg1MatMul_eq_none, findSomeAlg1Round_eq_none,
    Prod.forall]

theorem findSomeAlg1LayerLeaf_eq_some {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : Alg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) (a : α) :
    findSomeAlg1LayerLeaf f = some a → ∃ leaf, f leaf = some a := by
  intro h
  obtain ⟨idx₁, h⟩ := findSomeAlg1MatMul_eq_some _ a h
  obtain ⟨idx₂, h⟩ := findSomeAlg1Round_eq_some _ a h
  exact ⟨(idx₁, idx₂), h⟩

/-- Computable list of all `Alg1RoundLeafIdx` coordinates. -/
@[expose] def listAlg1Round (ℓn ℓk s t : ℕ) : List (Alg1RoundLeafIdx ℓn ℓk s t) :=
  let half (b : ℕ) :=
    (listFin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * b))).flatMap fun iy =>
      (listFin (2 ^ (ℓn + ℓk) + 2)).flatMap fun iz =>
        [false, true].flatMap fun s₁ =>
          (listFinFun 4 (Nat.clog 2 (2 ^ (ℓn + ℓk)))).flatMap fun p₁ =>
            [false, true].flatMap fun s₂ =>
              (listFinFun 4 (Nat.clog 2 (2 ^ (ℓn + ℓk) * b))).map fun p₂ =>
                (iy, iz, s₁, p₁, s₂, p₂)
  (half s).flatMap fun hE => (half (t + 2)).map fun hC => (hE, hC)

theorem mem_listAlg1Round {ℓn ℓk s t : ℕ} (idx₂ : Alg1RoundLeafIdx ℓn ℓk s t) :
    idx₂ ∈ listAlg1Round ℓn ℓk s t := by
  rcases idx₂ with ⟨⟨iyE, izE, s₁E, p₁E, s₂E, p₂E⟩, ⟨iyC, izC, s₁C, p₁C, s₂C, p₂C⟩⟩
  simp only [listAlg1Round, List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨iyE, mem_listFin _, izE, mem_listFin _, s₁E, by cases s₁E <;> simp, p₁E,
    mem_listFinFun _ _, s₂E, by cases s₂E <;> simp, p₂E, mem_listFinFun _ _, rfl⟩,
    _, ⟨iyC, mem_listFin _, izC, mem_listFin _, s₁C, by cases s₁C <;> simp, p₁C,
    mem_listFinFun _ _, s₂C, by cases s₂C <;> simp, p₂C, mem_listFinFun _ _, rfl⟩, rfl⟩

/-- Computable list of all `Alg1LayerLeafIdx` coordinates. -/
@[expose] def listAlg1LayerLeaf (ℓn ℓm ℓk s t : ℕ) : List (Alg1LayerLeafIdx ℓn ℓm ℓk s t) :=
  (listAlg1MatMul ℓn ℓm ℓk).flatMap fun idx₁ =>
    (listAlg1Round ℓn ℓk s t).map fun idx₂ => (idx₁, idx₂)

theorem mem_listAlg1LayerLeaf {ℓn ℓm ℓk s t : ℕ} (leaf : Alg1LayerLeafIdx ℓn ℓm ℓk s t) :
    leaf ∈ listAlg1LayerLeaf ℓn ℓm ℓk s t := by
  rcases leaf with ⟨idx₁, idx₂⟩
  simp only [listAlg1LayerLeaf, List.mem_flatMap, List.mem_map]
  exact ⟨idx₁, mem_listAlg1MatMul idx₁, idx₂, mem_listAlg1Round idx₂, rfl⟩

/-- Explicit `span(prm.gC)` witness coordinates `(c0, cPrime)` for the Stage-1 product commitment
`tr.stage1.pC` and every Stage-2 rounded commitment `(tr.stage2 idx₁).pC'` in an
`Alg1LayerTranscriptTree`. -/
structure Alg1SpanWitness (ℓn ℓm ℓk : ℕ) (F : Type) : Type where
  /-- Matrix coordinates committing to `tr.stage1.pC` under `prm.gC`. -/
  c0 : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F
  /-- Vector coordinates committing to `(tr.stage2 idx₁).pC'` under `prm.gC`. -/
  cPrime : Alg1MatMulLeafIdx ℓn ℓm ℓk → Fin (2 ^ (ℓn + ℓk)) → F

/-- Validity of an `Alg1SpanWitness`: `tr.stage1.pC` and every `(tr.stage2 idx₁).pC'` equal
the corresponding `prm.gC`-commitments. -/
@[expose] def Alg1SpanWitness.Valid {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p)) : Prop :=
  tr.stage1.pC = matrixCommit prm.gC sw.c0 ∧
  ∀ idx₁, (tr.stage2 idx₁).pC' = vectorCommit prm.gC (sw.cPrime idx₁)

/-- Computable extraction outcome for `alg1LayerReduction` and `algorithm1Reduction`: either every
leaf outputs the honest `(out.pC, out.pC')` commitments or an explicit non-trivial
`Alg1DLogRelTuple` is returned. -/
inductive Alg1ExtractResult (ℓn ℓm ℓk s t : ℕ) (F : Type) : Type where
  /-- Transcript tree certifies every leaf's output commitments `(out.pC, out.pC')`. -/
  | honest : Alg1ExtractResult ℓn ℓm ℓk s t F
  /-- Transcript tree yields an explicit non-trivial `Alg1DLogRelTuple`. -/
  | dlogRel : Alg1DLogRelTuple ℓn ℓm ℓk s t F → Alg1ExtractResult ℓn ℓm ℓk s t F

/-- Computable `Type`-level span-conditional soundness extractor for `alg1LayerReduction`,
operating strictly on transcript field scalars over `ZMod p` together with an `Alg1SpanWitness`. -/
@[expose] def alg1LayerExtractOfSpan {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (wit : Alg1Wit ℓn ℓm ℓk) (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G) :
    Alg1ExtractResult ℓn ℓm ℓk s t (ZMod p) :=
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let e := matrixBoolEquiv ℓn ℓk
  match findSomeFinFunSum 2 fun σ =>
      (matMulDualSumcheckExtract (tr.stage1.r1 σ) (tr.stage1.r2 σ)
        A_p B_p (tr.stage1.alg5 σ)).map Alg1DLogRelTuple.alg5 with
  | some rel => .dlogRel rel
  | none =>
    match findSomeFinFunSum 2 fun σ =>
        (polyCommitOpenTreeExtract e (matrixVecFunc sw.c0)
          (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ)).map
          Alg1DLogRelTuple.pcC with
    | some rel => .dlogRel rel
    | none =>
      let stage2Res : Option (Alg1DLogRelTuple ℓn ℓm ℓk s t (ZMod p)) :=
        findSomeAlg1MatMul fun idx₁ =>
          let node2 := tr.stage2 idx₁
          let c' := sw.cPrime idx₁
          let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
            fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
          let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
          match rangeProofExtract targetE node2.rpE with
          | some rel => some (.rpE rel)
          | none => (rangeProofExtract targetC' node2.rpC').map Alg1DLogRelTuple.rpC'
      match stage2Res with
      | some rel => .dlogRel rel
      | none => .honest

/-- **Span-conditional computable special soundness of `alg1LayerReduction` (`main.tex:422-457`)**:
assuming an `Alg1SpanWitness` `sw` certifying `tr.stage1.pC ∈ span(prm.gC)` and
`(tr.stage2 idx₁).pC' ∈ span(prm.gC)`, for any accepting `Alg1LayerTranscriptTree` on committed
fixed-point valid `(A_int, B_int)`, `alg1LayerExtractOfSpan p wit sw tr` returns either:
* `.honest`: every leaf outputs both
  `out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt))` and
  `out.pC' = matrixCommit prm.gC (matrixIntCast p (R(wit.aInt * wit.bInt)))`; or
* `.dlogRel rel`: an explicit valid `Alg1DLogRelTuple` among `prm`.

Without the generator-span assumption `hsw`, verbatim Algorithm 1 admits a probability-1 zero-DLog
forgery (`alg1_zero_dlog_forgery_prob1` in `ProtocolRefutations.lean`). -/
theorem alg1LayerReduction_sound_of_inGSpan {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (_hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hrel : alg1LayerInRel p prm (P_A, P_B) wit)
    (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (hsw : sw.Valid p prm tr) (hval : tr.ValidChallenges)
    (hacc : ∀ leaf, ∃ out,
      (alg1LayerReduction p prm).verifier.outputOn (P_A, P_B) (tr.transcriptAt leaf) = some out) :
    match alg1LayerExtractOfSpan p wit sw tr with
    | .honest => ∀ leaf out,
      (alg1LayerReduction p prm).verifier.outputOn (P_A, P_B) (tr.transcriptAt leaf) = some out →
        out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)) ∧
        out.pC' = matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt)))
    | .dlogRel rel => rel.Valid prm := by
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let e := matrixBoolEquiv ℓn ℓk
  let idx₂₀ := Alg1RoundLeafIdx.default ℓn ℓk s t
  have hsplit1 : ∀ σ q sA pA sB pB sC pC,
      ∃ (mmOut : MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G)
        (outC : PolyCommitOut (ℓn + ℓk) (ZMod p) G),
        (matMulDualSumcheckReduction (F := ZMod p) (G := G) prm.toMatMul).verifier.outputOn
          ⟨P_A, P_B, tr.stage1.r1 σ, tr.stage1.r2 σ⟩
          ((tr.stage1.alg5 σ).transcriptAt q sA pA sB pB) = some mmOut ∧
        (polyCommitOpenReduction e prm.gC prm.hC prm.u).verifier.outputOn
          ⟨tr.stage1.pC, matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)⟩
          ((tr.stage1.pcC σ).transcriptAt sC pC) = some (outC, ()) ∧
        mmOut.w = outC.val := fun σ q sA pA sB pB sC pC =>
    let ⟨out, hout⟩ := hacc ((σ, q, sA, pA, sB, pB, sC, pC), idx₂₀)
    (alg1Layer_outputOn_split p prm P_A P_B tr.stage1.pC (tr.stage1.r1 σ)
      (tr.stage1.r2 σ) _ _ _ _ _ out hout).2.1
  have hmm_acc : ∀ σ q sA pA sB pB, ∃ mmOut,
      (matMulDualSumcheckReduction (F := ZMod p) (G := G) prm.toMatMul).verifier.outputOn
        ⟨P_A, P_B, tr.stage1.r1 σ, tr.stage1.r2 σ⟩
        ((tr.stage1.alg5 σ).transcriptAt q sA pA sB pB) = some mmOut := fun σ q sA pA sB pB =>
    let ⟨mmOut, _, hmm, _⟩ := hsplit1 σ q sA pA sB pB false (fun _ => 0); ⟨mmOut, hmm⟩
  have hpc_acc : ∀ σ sC pC, ∃ outC,
      (polyCommitOpenReduction e prm.gC prm.hC prm.u).verifier.outputOn
        ⟨tr.stage1.pC, matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)⟩
        ((tr.stage1.pcC σ).transcriptAt sC pC) = some (outC, ()) := fun σ sC pC =>
    let ⟨_, outC, _, houtC, _⟩ :=
      hsplit1 σ (fun _ => 0) false (fun _ => 0) false (fun _ => 0) sC pC
    ⟨outC, houtC⟩
  have hPC₀_vec : tr.stage1.pC = vectorCommit prm.gC (matrixVecFunc sw.c0 ∘ e.symm) := by
    rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hsw.1
  dsimp only [alg1LayerExtractOfSpan]
  cases hfindMM : findSomeFinFunSum 2 fun σ =>
      (matMulDualSumcheckExtract (tr.stage1.r1 σ) (tr.stage1.r2 σ)
        A_p B_p (tr.stage1.alg5 σ)).map Alg1DLogRelTuple.alg5 with
  | some rel =>
    obtain ⟨σ, hσ⟩ := findSomeFinFunSum_eq_some _ rel hfindMM
    have hmm := matMulDualSumcheck_tree_extract prm.toMatMul
      ⟨P_A, P_B, tr.stage1.r1 σ, tr.stage1.r2 σ⟩ A_p B_p hrel.1 hrel.2.1
      (tr.stage1.alg5 σ) (hval.1.2 σ).1 (hmm_acc σ)
    cases h5 : matMulDualSumcheckExtract (tr.stage1.r1 σ) (tr.stage1.r2 σ)
        A_p B_p (tr.stage1.alg5 σ) with
    | none => rw [h5] at hσ; simp at hσ
    | some rel5 =>
      rw [h5] at hσ hmm; simp only [Option.map_some, Option.some.injEq] at hσ
      subst hσ; exact hmm
  | none =>
    rw [findSomeFinFunSum_eq_none] at hfindMM
    cases hfindPC : findSomeFinFunSum 2 fun σ =>
        (polyCommitOpenTreeExtract e (matrixVecFunc sw.c0)
          (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ)).map
          Alg1DLogRelTuple.pcC with
    | some rel =>
      obtain ⟨σ, hσ⟩ := findSomeFinFunSum_eq_some _ rel hfindPC
      have hpc := polyCommitOpen_transcriptTree_extract e prm.gC prm.hC prm.u
        tr.stage1.pC (matrixVecFunc sw.c0) hPC₀_vec
        (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ)
        (hval.1.2 σ).2 (hpc_acc σ)
      cases hpc_ext : polyCommitOpenTreeExtract e (matrixVecFunc sw.c0)
          (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ) with
      | none => rw [hpc_ext] at hσ; simp at hσ
      | some relC =>
        rw [hpc_ext] at hσ hpc; simp only [Option.map_some, Option.some.injEq] at hσ
        subst hσ; exact hpc
    | none =>
      rw [findSomeFinFunSum_eq_none] at hfindPC
      have hgrid : ∀ σ : Fin ℓn ⊕ Fin ℓk → Fin 2,
          MvPolynomial.eval (fun i => tr.stage1.pts i (σ i)) (matrixMLE sw.c0) =
          MvPolynomial.eval (fun i => tr.stage1.pts i (σ i)) (matMulSumPoly A_p B_p) := by
        intro σ
        have hσ_none := hfindMM σ
        have h5_none : matMulDualSumcheckExtract (tr.stage1.r1 σ) (tr.stage1.r2 σ)
            A_p B_p (tr.stage1.alg5 σ) = none := by
          cases h5 : matMulDualSumcheckExtract (tr.stage1.r1 σ) (tr.stage1.r2 σ)
              A_p B_p (tr.stage1.alg5 σ) with
          | none => rfl
          | some _ => rw [h5] at hσ_none; simp at hσ_none
        have hw_mm := matMulDualSumcheck_tree_extract prm.toMatMul
          ⟨P_A, P_B, tr.stage1.r1 σ, tr.stage1.r2 σ⟩ A_p B_p hrel.1 hrel.2.1
          (tr.stage1.alg5 σ) (hval.1.2 σ).1 (hmm_acc σ)
        rw [h5_none] at hw_mm
        have hpcσ_none := hfindPC σ
        have hpc_none : polyCommitOpenTreeExtract e (matrixVecFunc sw.c0)
            (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ) = none := by
          cases hpc_e : polyCommitOpenTreeExtract e (matrixVecFunc sw.c0)
              (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ) with
          | none => rfl
          | some _ => rw [hpc_e] at hpcσ_none; simp at hpcσ_none
        have hv_pc := polyCommitOpen_transcriptTree_extract e prm.gC prm.hC prm.u
          tr.stage1.pC (matrixVecFunc sw.c0) hPC₀_vec
          (matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)) (tr.stage1.pcC σ)
          (hval.1.2 σ).2 (hpc_acc σ)
        rw [hpc_none] at hv_pc
        obtain ⟨mmOut0, outC0, hmm0, houtC0, hweq0⟩ :=
          hsplit1 σ (fun _ => 0) false (fun _ => 0) false (fun _ => 0) false (fun _ => 0)
        have hmm0_eq : mmOut0.w = (tr.stage1.alg5 σ).w :=
          congrArg MatMulSumcheckOut.w
            ((matMulDualSumcheck_outputOn_split prm.toMatMul
              ⟨P_A, P_B, tr.stage1.r1 σ, tr.stage1.r2 σ⟩ (tr.stage1.alg5 σ).w
              _ _ _ mmOut0 hmm0).1)
        have houtC0_eq : outC0.val = (tr.stage1.pcC σ).val :=
          congrArg PolyCommitOut.val
            ((polyCommitOpen_outputOn_iff e prm.gC prm.hC prm.u
              ⟨tr.stage1.pC, matrixPoint (tr.stage1.r1 σ) (tr.stage1.r2 σ)⟩
              (tr.stage1.pcC σ).val ((tr.stage1.pcC σ).ipa.transcriptAt false (fun _ => 0))
              outC0).mp houtC0).1
        have hpt : (fun i => tr.stage1.pts i (σ i)) =
            Sum.elim (tr.stage1.r1 σ) (tr.stage1.r2 σ) := by
          ext x; cases x <;> rfl
        rw [hpt, ← eval_mle_matrixVecFunc sw.c0 (tr.stage1.r1 σ) (tr.stage1.r2 σ),
          eval_matMulSumPoly A_p B_p, ← hv_pc, ← hw_mm, ← hmm0_eq, ← houtC0_eq, hweq0]
      have hC₀_eq : sw.c0 = C_p := (matrixMul_iff_mle_eq A_p B_p sw.c0).mpr
        (eq_of_isMultilinear_of_eval_grid_eq (mle_isMultilinearExtension _).2
          (matMulSumPoly_isMultilinear A_p B_p) tr.stage1.pts hval.1.1 hgrid)
      have hPC_eq : tr.stage1.pC = matrixCommit prm.gC C_p := hsw.1.trans (by rw [hC₀_eq])
      have hrpE_acc : ∀ idx₁ iy iz s₁ p₁ s₂ p₂,
          (rangeProofReduction (F := ZMod p) (G := G) prm.rpE).verifier.outputOn
            (tr.stage1.pC - ((2 : ZMod p) ^ s) • (tr.stage2 idx₁).pC' +
              vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1)))
            ((tr.stage2 idx₁).rpE.transcriptAt iy iz s₁ p₁ s₂ p₂) = some () :=
        fun idx₁ iy iz s₁ p₁ s₂ p₂ =>
          let ⟨outE, houtE⟩ := hacc (idx₁, (iy, iz, s₁, p₁, s₂, p₂), idx₂₀.2)
          (alg1Layer_outputOn_split p prm P_A P_B tr.stage1.pC (tr.stage1.r1 idx₁.1)
            (tr.stage1.r2 idx₁.1) _ _ (tr.stage2 idx₁).pC' _ _ outE houtE).2.2.1
      have hrpC'_acc : ∀ idx₁ iy iz s₁ p₁ s₂ p₂,
          (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.outputOn
            ((tr.stage2 idx₁).pC' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1)))
            ((tr.stage2 idx₁).rpC'.transcriptAt iy iz s₁ p₁ s₂ p₂) = some () :=
        fun idx₁ iy iz s₁ p₁ s₂ p₂ =>
          let ⟨outC, houtC⟩ := hacc (idx₁, idx₂₀.1, (iy, iz, s₁, p₁, s₂, p₂))
          (alg1Layer_outputOn_split p prm P_A P_B tr.stage1.pC (tr.stage1.r1 idx₁.1)
            (tr.stage1.r2 idx₁.1) _ _ (tr.stage2 idx₁).pC' _ _ outC houtC).2.2.2
      have hNode2 : ∀ (idx₁ : Alg1MatMulLeafIdx ℓn ℓm ℓk),
          let node2 := tr.stage2 idx₁
          let c' := sw.cPrime idx₁
          let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
            fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
          let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
          match (match rangeProofExtract targetE node2.rpE with
                 | some rel => some (Alg1DLogRelTuple.rpE rel)
                 | none => (rangeProofExtract targetC' node2.rpC').map Alg1DLogRelTuple.rpC') with
          | some rel => rel.Valid prm
          | none => node2.pC' =
              matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))) := by
        intro idx₁
        let node2 := tr.stage2 idx₁
        let c' := sw.cPrime idx₁
        have hc' : node2.pC' = vectorCommit prm.gC c' := hsw.2 idx₁
        let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
          fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
        let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
        have hPE_commit : tr.stage1.pC - ((2 : ZMod p) ^ s) • node2.pC' +
              vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1)) =
            vectorCommit (prm.rpE.gM ∘ finToClog) targetE := by
          have h1 : vectorCommit prm.gC targetE =
              vectorCommit prm.gC (matrixFlatFun C_p) -
                ((2 : ZMod p) ^ s) • vectorCommit prm.gC c' +
                vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1)) := by
            dsimp only [targetE]
            rw [vectorCommit_add, vectorCommit_sub, vectorCommit_smul]
          rw [hPC_eq, hc', matrixCommit_def]
          exact h1.symm
        have hPC'_commit : node2.pC' +
              vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1)) =
            vectorCommit (prm.rpC'.gM ∘ finToClog) targetC' := by
          have h1 : vectorCommit (prm.rpC'.gM ∘ finToClog) targetC' =
              vectorCommit prm.gC c' +
                vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1)) := by
            dsimp only [targetC']
            rw [Alg1Params.gC_def, prm.h_g_eq, vectorCommit_add]
          rw [hc']; exact h1.symm
        have hE_snd := rangeProofReduction_sound_of_span prm.rpE _ targetE hPE_commit node2.rpE
          (hval.2 idx₁).1 (hrpE_acc idx₁)
        have hC'_snd := rangeProofReduction_sound_of_span prm.rpC' _ targetC' hPC'_commit
          node2.rpC' (hval.2 idx₁).2 (hrpC'_acc idx₁)
        cases hrpE_res : rangeProofExtract targetE node2.rpE with
        | some rel =>
          rw [hrpE_res] at hE_snd
          dsimp only; rw [hrpE_res]; exact hE_snd
        | none =>
          rw [hrpE_res] at hE_snd
          dsimp only; rw [hrpE_res]; dsimp only
          cases hrpC'_res : rangeProofExtract targetC' node2.rpC' with
          | some rel =>
            rw [hrpC'_res] at hC'_snd; exact hC'_snd
          | none =>
            rw [hrpC'_res] at hC'_snd
            have hE_range : ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ s ∧
                matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)) j -
                  (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1) = (x : ZMod p) := by
              intro j
              simpa only [targetE, C_p, A_p, B_p, matrixIntCast_mul] using hE_snd j
            exact hc'.trans (alg1_round_arithmetic_eq p hs hbits prm.gC wit hrel.2.2 c'
              hE_range hC'_snd)
      dsimp only
      cases hStage2 : findSomeAlg1MatMul (fun idx₁ =>
          let node2 := tr.stage2 idx₁
          let c' := sw.cPrime idx₁
          let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
            fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
          let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
          match rangeProofExtract targetE node2.rpE with
          | some rel => some (Alg1DLogRelTuple.rpE rel)
          | none => (rangeProofExtract targetC' node2.rpC').map Alg1DLogRelTuple.rpC') with
      | some rel =>
        obtain ⟨idx₁, hidx₁⟩ := findSomeAlg1MatMul_eq_some _ rel hStage2
        have hn := hNode2 idx₁
        dsimp only at hn
        rw [hidx₁] at hn
        exact hn
      | none =>
        rw [findSomeAlg1MatMul_eq_none] at hStage2
        dsimp only
        intro leaf out hout
        obtain ⟨rfl, _, _, _⟩ := alg1Layer_outputOn_split p prm P_A P_B tr.stage1.pC
          (tr.stage1.r1 leaf.1.1) (tr.stage1.r2 leaf.1.1) _ _ (tr.stage2 leaf.1).pC' _ _
          out hout
        have hn := hNode2 leaf.1
        dsimp only at hn
        rw [hStage2 leaf.1] at hn
        refine ⟨?_, hn⟩
        simpa only [C_p, A_p, B_p, matrixIntCast_mul] using hPC_eq

/-- Full transcript tree for `algorithm1Reduction`, adding the prover's initial input
commitments `(P_A, P_B)` to an `Alg1LayerTranscriptTree`. -/
structure Alg1TranscriptTree (ℓn ℓm ℓk s t p : ℕ) (G : Type) where
  /-- Prover's initial commitment `P_A`. -/
  pA : G
  /-- Prover's initial commitment `P_B`. -/
  pB : G
  /-- Layer transcript tree for `alg1LayerReduction`. -/
  layer : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G

/-- Concrete `Spec.Transcript (algorithm1Spec ℓn ℓm ℓk s t p G)` at `leaf`. -/
@[expose] def Alg1TranscriptTree.transcriptAt {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : Alg1TranscriptTree ℓn ℓm ℓk s t p G) (leaf : Alg1LayerLeafIdx ℓn ℓm ℓk s t) :
    Spec.Transcript (algorithm1Spec ℓn ℓm ℓk s t p G) :=
  Spec.Transcript.append [.prover (G × G) (OracleInterface.full (G × G))]
    (alg1LayerSpec ℓn ℓm ℓk s t p G) ((tr.pA, tr.pB), ()) (tr.layer.transcriptAt leaf)

/-- Computable `Type`-level span-conditional extractor for full `algorithm1Reduction`. -/
@[expose] def alg1ExtractOfSpan {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (wit : Alg1Wit ℓn ℓm ℓk) (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1TranscriptTree ℓn ℓm ℓk s t p G) :
    Alg1ExtractResult ℓn ℓm ℓk s t (ZMod p) :=
  alg1LayerExtractOfSpan p wit sw tr.layer

/-- **Span-conditional computable special soundness of full `algorithm1Reduction`
(`main.tex:412-459`)**: under `sw.Valid p prm tr.layer`, for any fixed-point valid `(A_int, B_int)`
and any accepting `Alg1TranscriptTree` with committed `(P_A, P_B)`, `alg1ExtractOfSpan p wit sw tr`
returns either `.honest` (every leaf outputs honest `(out.pC, out.pC')`) or `.dlogRel rel`. -/
theorem algorithm1Reduction_sound_of_inGSpan {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G)
    (wit : Alg1Wit ℓn ℓm ℓk)
    (hfp : ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
    (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1TranscriptTree ℓn ℓm ℓk s t p G)
    (hsw : sw.Valid p prm tr.layer) (hval : tr.layer.ValidChallenges)
    (hPA : tr.pA = matrixCommit prm.gA (matrixIntCast p wit.aInt))
    (hPB : tr.pB = matrixCommit prm.gB (matrixIntCast p wit.bInt))
    (hacc : ∀ leaf, ∃ out,
      (algorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out) :
    match alg1ExtractOfSpan p wit sw tr with
    | .honest => ∀ leaf out,
      (algorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
        out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)) ∧
        out.pC' = matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt)))
    | .dlogRel rel => rel.Valid prm := by
  have hunpack : ∀ leaf out,
      (algorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
      (alg1LayerReduction p prm).verifier.outputOn (tr.pA, tr.pB) (tr.layer.transcriptAt leaf) =
        some out := fun leaf out hout => by
    rwa [← algorithm1Reduction_outputOn_cons p prm (tr.pA, tr.pB)]
  have hsound := alg1LayerReduction_sound_of_inGSpan p hp2 hs hbits prm tr.pA tr.pB wit
    ⟨hPA, hPB, hfp⟩ sw tr.layer hsw hval
    (fun leaf => let ⟨out, hout⟩ := hacc leaf; ⟨out, hunpack leaf out hout⟩)
  dsimp only [alg1ExtractOfSpan]
  cases hres : alg1LayerExtractOfSpan p wit sw tr.layer with
  | honest =>
    rw [hres] at hsound
    exact fun leaf out hout => hsound leaf out (hunpack leaf out hout)
  | dlogRel rel => rw [hres] at hsound; exact hsound

/-- Computable `Type`-level candidate extractor for `Alg1LayerCryptoCheats` over a full
`Alg1LayerTranscriptTree` equipped with an `Alg1SpanWitness`, returning a finite list of
pure `Alg1DLogRelTuple` candidates computed strictly from transcript field scalars. -/
@[expose] def alg1LayerCryptoCheatsExtract {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} (wit : Alg1Wit ℓn ℓm ℓk) (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G) :
    List (Alg1DLogRelTuple ℓn ℓm ℓk s t (ZMod p)) :=
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let e := matrixBoolEquiv ℓn ℓk
  let σ₀ : Fin ℓn ⊕ Fin ℓk → Fin 2 := fun _ => 0
  let r₁₀ := tr.stage1.r1 σ₀
  let r₂₀ := tr.stage1.r2 σ₀
  let pt₀ := matrixPoint r₁₀ r₂₀
  let pc₀ := tr.stage1.pcC σ₀
  let mm₀ := matMulSumcheckCheatsTreeExtract r₁₀ r₂₀ A_p B_p (tr.stage1.alg5 σ₀)
  let stage1List : List (Alg1DLogRelTuple ℓn ℓm ℓk s t (ZMod p)) :=
    [.alg5 mm₀.1, .alg5 mm₀.2,
     .pcC (polyCommitCheatsExtract e (matrixVecFunc sw.c0) pt₀ pc₀)]
  let stage2List : List (Alg1DLogRelTuple ℓn ℓm ℓk s t (ZMod p)) :=
    (listAlg1MatMul ℓn ℓm ℓk).flatMap fun idx₁ =>
      let node2 := tr.stage2 idx₁
      let c' := sw.cPrime idx₁
      let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
        fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
      let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
      let resE := rangeProofIpaCheatsTreeExtract targetE node2.rpE
      let resC' := rangeProofIpaCheatsTreeExtract targetC' node2.rpC'
      [.rpE resE.1, .rpE resE.2, .rpC' resC'.1, .rpC' resC'.2]
  stage1List ++ stage2List

/-- **Full-tree bridge from `Alg1LayerCryptoCheats` to discrete-log relation extraction**: for any
`Alg1LayerTranscriptTree` with valid `span(prm.gC)` witness `sw` whose leaves all trigger
`Alg1LayerCryptoCheats`, `alg1LayerCryptoCheatsExtract p wit sw tr` contains a valid non-trivial
discrete-log relation `rel` (`rel.Valid prm`). -/
theorem alg1LayerCryptoCheats_tree_implies_dlogRel {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hPA : P_A = matrixCommit prm.gA (matrixIntCast p wit.aInt))
    (hPB : P_B = matrixCommit prm.gB (matrixIntCast p wit.bInt))
    (sw : Alg1SpanWitness ℓn ℓm ℓk (ZMod p))
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (hsw : sw.Valid p prm tr) (hval : tr.ValidChallenges)
    (hcheat : ∀ leaf, Alg1LayerCryptoCheats p prm P_A P_B wit (tr.transcriptAt leaf)) :
    ∃ rel ∈ alg1LayerCryptoCheatsExtract p wit sw tr, rel.Valid prm := by
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let e := matrixBoolEquiv ℓn ℓk
  by_cases hAllMM : ∀ (idx₁ : Alg1MatMulLeafIdx ℓn ℓm ℓk),
      let (σ, q, sA, pA, sB, pB, sC, pC) := idx₁
      let r₁ := tr.stage1.r1 σ; let r₂ := tr.stage1.r2 σ
      MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁, r₂⟩ A_p B_p
        ((tr.stage1.alg5 σ).transcriptAt q sA pA sB pB) ∨
      ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
          tr.stage1.pC = matrixCommit prm.gC C₀) ∧
        ∃ outC, (polyCommitOpenReduction e prm.gC prm.hC prm.u).verifier.outputOn
          ⟨tr.stage1.pC, matrixPoint r₁ r₂⟩ ((tr.stage1.pcC σ).transcriptAt sC pC) =
            some (outC, ()) ∧
        ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
          tr.stage1.pC = matrixCommit prm.gC C₀ →
          outC.val ≠ MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc C₀)))
  · let σ₀ : Fin ℓn ⊕ Fin ℓk → Fin 2 := fun _ => 0
    let r₁ := tr.stage1.r1 σ₀; let r₂ := tr.stage1.r2 σ₀
    let pt₀ := matrixPoint r₁ r₂
    let pc₀ := tr.stage1.pcC σ₀
    by_cases hAllPC : ∀ sC pC,
        ∃ outC, (polyCommitOpenReduction e prm.gC prm.hC prm.u).verifier.outputOn
          ⟨tr.stage1.pC, pt₀⟩ (pc₀.transcriptAt sC pC) = some (outC, ()) ∧
        ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
          tr.stage1.pC = matrixCommit prm.gC C₀ →
          outC.val ≠ MvPolynomial.eval pt₀ (mle (matrixVecFunc C₀))
    · have hPC₀_vec : tr.stage1.pC = vectorCommit prm.gC (matrixVecFunc sw.c0 ∘ e.symm) := by
        rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hsw.1
      have hPC_cheats : ∀ sC pC,
          PolyCommitCheats e prm.gC prm.hC prm.u tr.stage1.pC (matrixVecFunc sw.c0) pt₀
            (pc₀.transcriptAt sC pC) := fun sC pC =>
        let ⟨outC, houtC, hne⟩ := hAllPC sC pC; ⟨outC, houtC, hne sw.c0 hsw.1⟩
      refine ⟨.pcC (polyCommitCheatsExtract e (matrixVecFunc sw.c0) pt₀ pc₀), ?_, ?_⟩
      · simp [alg1LayerCryptoCheatsExtract, pc₀, pt₀, r₁, r₂, σ₀, e]
      · exact polyCommitCheats_tree_implies_dlogRel e prm.gC prm.hC prm.u
          tr.stage1.pC (matrixVecFunc sw.c0) hPC₀_vec pt₀ pc₀ (hval.1.2 σ₀).2 hPC_cheats
    · push Not at hAllPC; obtain ⟨sC₀, pC₀, hnPC⟩ := hAllPC
      have hmm := matMulSumcheckCheats_tree_implies_dlogRel prm.toMatMul
        ⟨P_A, P_B, r₁, r₂⟩ A_p B_p hPA hPB (tr.stage1.alg5 σ₀) (hval.1.2 σ₀).1
        (fun q sA pA sB pB =>
          (hAllMM (σ₀, q, sA, pA, sB, pB, sC₀, pC₀)).resolve_right
            fun ⟨_, outC, houtC, hne⟩ =>
              let ⟨C₁, hPC₁, heq₁⟩ := hnPC outC houtC
              hne C₁ hPC₁ heq₁)
      rcases hmm with h1 | h2
      · refine ⟨.alg5 (matMulSumcheckCheatsTreeExtract r₁ r₂ A_p B_p
            (tr.stage1.alg5 σ₀)).1, ?_, h1⟩
        simp only [alg1LayerCryptoCheatsExtract, List.mem_append, List.mem_cons]
        left; left; rfl
      · refine ⟨.alg5 (matMulSumcheckCheatsTreeExtract r₁ r₂ A_p B_p
            (tr.stage1.alg5 σ₀)).2, ?_, h2⟩
        simp only [alg1LayerCryptoCheatsExtract, List.mem_append, List.mem_cons]
        left; right; left; rfl
  · push Not at hAllMM; obtain ⟨idx₁, hnMM⟩ := hAllMM
    let node2 := tr.stage2 idx₁
    let c' := sw.cPrime idx₁
    have hc' : node2.pC' = vectorCommit prm.gC c' := hsw.2 idx₁
    let P_E_sh := tr.stage1.pC - ((2 : ZMod p) ^ s) • node2.pC' +
      vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
    let P_C'_sh := node2.pC' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
    let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
      fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
    let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p := fun j => c' j + (2 : ZMod p) ^ (t + 1)
    have hround_all : ∀ idx₂ : Alg1RoundLeafIdx ℓn ℓk s t,
        tr.stage1.pC = matrixCommit prm.gC C_p ∧
        (RangeProofIpaCheats prm.rpE P_E_sh targetE
            (node2.rpE.transcriptAt idx₂.1.1 idx₂.1.2.1 idx₂.1.2.2.1
              idx₂.1.2.2.2.1 idx₂.1.2.2.2.2.1 idx₂.1.2.2.2.2.2) ∨
          RangeProofIpaCheats prm.rpC' P_C'_sh targetC'
            (node2.rpC'.transcriptAt idx₂.2.1 idx₂.2.2.1 idx₂.2.2.2.1
              idx₂.2.2.2.2.1 idx₂.2.2.2.2.2.1 idx₂.2.2.2.2.2.2)) := fun idx₂ => by
      have hleaf := hcheat (idx₁, idx₂)
      have hnMM' := hnMM
      rcases idx₁ with ⟨σ, q, sA, pA, sB, pB, sC, pC⟩
      dsimp only at hnMM'
      push Not at hnMM'
      rw [Alg1LayerTranscriptTree.transcriptAt_def] at hleaf; dsimp only at hleaf
      rw [alg1LayerCryptoCheats_mk_iff] at hleaf
      have h3 := (hleaf.resolve_left hnMM'.1).resolve_left ?_
      · exact ⟨h3.1, h3.2.2 c' hc'⟩
      · rintro ⟨hC₀_ex, outC, houtC, hne⟩
        obtain ⟨C₀, hPC₀, heq⟩ := hnMM'.2 hC₀_ex outC houtC
        exact hne C₀ hPC₀ heq
    have hPC_eq : tr.stage1.pC = matrixCommit prm.gC C_p :=
      (hround_all (Alg1RoundLeafIdx.default ℓn ℓk s t)).1
    have hPE_commit : P_E_sh = vectorCommit (prm.rpE.gM ∘ finToClog) targetE := by
      dsimp only [P_E_sh, targetE]; rw [hPC_eq, hc']
      change matrixCommit prm.gC C_p - ((2 : ZMod p) ^ s) • vectorCommit prm.gC c' +
        vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1)) = vectorCommit prm.gC _
      rw [matrixCommit_def, vectorCommit_add, vectorCommit_sub, vectorCommit_smul]
    have hPC'_commit : P_C'_sh = vectorCommit (prm.rpC'.gM ∘ finToClog) targetC' := by
      dsimp only [P_C'_sh, targetC']; rw [hc', ← prm.h_g_eq]
      change vectorCommit prm.gC c' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1)) =
        vectorCommit prm.gC _; rw [vectorCommit_add]
    have hmem2 : ∀ rel ∈
        [(Alg1DLogRelTuple.rpE (rangeProofIpaCheatsTreeExtract targetE node2.rpE).1),
         .rpE (rangeProofIpaCheatsTreeExtract targetE node2.rpE).2,
         .rpC' (rangeProofIpaCheatsTreeExtract targetC' node2.rpC').1,
         .rpC' (rangeProofIpaCheatsTreeExtract targetC' node2.rpC').2],
        rel ∈ alg1LayerCryptoCheatsExtract p wit sw tr := by
      intro rel hrel
      dsimp only [alg1LayerCryptoCheatsExtract]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx₁, mem_listAlg1MatMul idx₁, hrel⟩)
    by_cases hAllE : ∀ iy iz s₁ p₁ s₂ p₂,
        RangeProofIpaCheats prm.rpE P_E_sh targetE (node2.rpE.transcriptAt iy iz s₁ p₁ s₂ p₂)
    · have hrp := rangeProofIpaCheats_tree_implies_dlogRel prm.rpE P_E_sh targetE
        hPE_commit node2.rpE (hval.2 idx₁).1 hAllE
      rcases hrp with h1 | h2
      · exact ⟨.rpE _, hmem2 _ (by simp), h1⟩
      · exact ⟨.rpE _, hmem2 _ (by simp), h2⟩
    · push Not at hAllE; obtain ⟨iyE, izE, s₁E, p₁E, s₂E, p₂E, hnE⟩ := hAllE
      have hAllC' : ∀ iy iz s₁ p₁ s₂ p₂,
          RangeProofIpaCheats prm.rpC' P_C'_sh targetC'
            (node2.rpC'.transcriptAt iy iz s₁ p₁ s₂ p₂) := fun iy iz s₁ p₁ s₂ p₂ =>
        (hround_all ((iyE, izE, s₁E, p₁E, s₂E, p₂E), (iy, iz, s₁, p₁, s₂, p₂))).2.resolve_left hnE
      have hrp := rangeProofIpaCheats_tree_implies_dlogRel prm.rpC' P_C'_sh targetC'
        hPC'_commit node2.rpC' (hval.2 idx₁).2 hAllC'
      rcases hrp with h1 | h2
      · exact ⟨.rpC' _, hmem2 _ (by simp), h1⟩
      · exact ⟨.rpC' _, hmem2 _ (by simp), h2⟩

/-! ### Exact `Spec`-Linked Prover Round Counts for Algorithm 1 -/

/-- Exact number of prover message rounds in `alg1LayerSpec`. -/
theorem specProverRounds_alg1LayerSpec (ℓn ℓm ℓk s t p : ℕ) (G : Type) :
    specProverRounds (alg1LayerSpec ℓn ℓm ℓk s t p G) =
      (2 * ℓn + 3 * ℓm + 2 * ℓk + 8) +
        (1 + (ℓn + ℓk + Nat.clog 2 (2 ^ (ℓn + ℓk) * s) + 4) +
          (ℓn + ℓk + Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2)) + 4)) := by
  have hdef : alg1LayerSpec ℓn ℓm ℓk s t p G =
      (((([.prover G (OracleInterface.full G),
            .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))] ++
          matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G) ++
          ([] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk))) ++ []) ++
        ((([.prover G (OracleInterface.full G)] ++
          rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s) ++
          ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) ++ [])) := rfl
  rw [hdef, specProverRounds_append,
    specProverRounds_append, specProverRounds_append, specProverRounds_append,
    specProverRounds_cons_prover, specProverRounds_cons_verifier, specProverRounds_nil,
    specProverRounds_matMulSumcheckSpec, specProverRounds_append, specProverRounds_polyCommitSpec,
    specProverRounds_append, specProverRounds_append, specProverRounds_append,
    specProverRounds_cons_prover, specProverRounds_rangeProofSpec, specProverRounds_append,
    specProverRounds_rangeProofSpec, Nat.clog_pow _ _ (by decide : 1 < 2)]
  simp only [specProverRounds_nil]
  omega

/-- Exact number of prover message rounds in `algorithm1Spec`. -/
theorem specProverRounds_algorithm1Spec (ℓn ℓm ℓk s t p : ℕ) (G : Type) :
    specProverRounds (algorithm1Spec ℓn ℓm ℓk s t p G) =
      1 + specProverRounds (alg1LayerSpec ℓn ℓm ℓk s t p G) := rfl

end Papers.arxiv_2505_17623
