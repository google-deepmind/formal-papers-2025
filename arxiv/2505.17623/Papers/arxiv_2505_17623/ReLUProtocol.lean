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

public import Papers.arxiv_2505_17623.ProtocolComplexity
public import Papers.arxiv_2505_17623.ReLUBase

/-!
# Interactive ReLU Layer Protocol (Algorithm 8): Span-Conditional Soundness Extraction

Formalizes computable `Type`-level special-soundness transcript-tree extraction for verbatim
Algorithm 8 (`main.tex:793-827`) under explicit `span(prm.g)` witnesses (`Alg8SpanWitness`),
together with `Spec`-linked prover round counts:
* `Alg8SpanWitness`, `Alg8ExtractResult`, `alg8LayerExtractOfSpan`,
  `alg8LayerReduction_sound_of_inGSpan`;
* `Alg8TranscriptTree`, `alg8ExtractOfSpan`, `algorithm8Reduction_sound_of_inGSpan`;
* `alg8LayerCryptoCheatsExtract`, `alg8LayerCryptoCheats_tree_implies_dlogRel` (returning pure
  `Alg8DLogRelTuple`s under `Alg8SpanWitness.Valid`);
* `specProverRounds_alg8LayerSpec`, `specProverRounds_algorithm8Spec`.

As shown in `ProtocolRefutations.lean` (`alg8_zero_dlog_forgery_prob1`), the generator-span
condition is essential for verbatim Algorithm 8 because prover commitments `P_Y ∉ span(prm.g)`
admit a probability-1 zero-DLog forgery; see `RepairedLayerProtocols.lean` and
`RepairedNetworkProtocol.lean` for the repaired Algorithm 8 with unconditional soundness.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.OracleSpec
open scoped Cslib

/-- Computable search over `Alg8Stage1LeafIdx` returning the first `some` value. -/
@[expose] def findSomeAlg8Stage1 {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8Stage1LeafIdx ℓn ℓk r → Option α) : Option α :=
  findSomeFin fun iy =>
    findSomeFin fun iz =>
      findSomeBool fun s₁ =>
        findSomeFinFun 4 fun p₁ =>
          findSomeBool fun s₂ =>
            findSomeFinFun 4 fun p₂ =>
              f (iy, iz, s₁, p₁, s₂, p₂)

theorem findSomeAlg8Stage1_eq_none {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8Stage1LeafIdx ℓn ℓk r → Option α) :
    findSomeAlg8Stage1 f = none ↔ ∀ idx₁, f idx₁ = none := by
  simp only [findSomeAlg8Stage1, findSomeFin_eq_none, findSomeBool_eq_none,
    findSomeFinFun_eq_none, Prod.forall]

theorem findSomeAlg8Stage1_eq_some {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8Stage1LeafIdx ℓn ℓk r → Option α) (a : α) :
    findSomeAlg8Stage1 f = some a → ∃ idx₁, f idx₁ = some a := by
  intro h
  obtain ⟨iy, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨iz, h⟩ := findSomeFin_eq_some _ a h
  obtain ⟨s₁, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₁, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨s₂, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨p₂, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨(iy, iz, s₁, p₁, s₂, p₂), h⟩

/-- Computable search over `Alg8LayerLeafIdx` returning the first `some` value. -/
@[expose] def findSomeAlg8LayerLeaf {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8LayerLeafIdx ℓn ℓk r → Option α) : Option α :=
  findSomeAlg8Stage1 fun idx₁ =>
    findSomeFinFun 2 fun σ =>
      findSomeFinFun 4 fun q =>
        findSomeBool fun sA =>
          findSomeFinFun 4 fun pA =>
            findSomeBool fun sY =>
              findSomeFinFun 4 fun pY =>
                f (idx₁, σ, q, sA, pA, sY, pY)

theorem findSomeAlg8LayerLeaf_eq_none {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8LayerLeafIdx ℓn ℓk r → Option α) :
    findSomeAlg8LayerLeaf f = none ↔ ∀ leaf, f leaf = none := by
  simp only [findSomeAlg8LayerLeaf, findSomeAlg8Stage1_eq_none, findSomeFinFun_eq_none,
    findSomeBool_eq_none, Prod.forall]

theorem findSomeAlg8LayerLeaf_eq_some {α : Type*} {ℓn ℓk r : ℕ}
    (f : Alg8LayerLeafIdx ℓn ℓk r → Option α) (a : α) :
    findSomeAlg8LayerLeaf f = some a → ∃ leaf, f leaf = some a := by
  intro h
  obtain ⟨idx₁, h⟩ := findSomeAlg8Stage1_eq_some _ a h
  obtain ⟨σ, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨q, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨sA, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨pA, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨sY, h⟩ := findSomeBool_eq_some _ a h
  obtain ⟨pY, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨(idx₁, σ, q, sA, pA, sY, pY), h⟩

/-- Computable list of all `Alg8Stage1LeafIdx` coordinates. -/
@[expose] def listAlg8Stage1 (ℓn ℓk r : ℕ) : List (Alg8Stage1LeafIdx ℓn ℓk r) :=
  (listFin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r))).flatMap fun iy =>
    (listFin (2 ^ (ℓn + ℓk) + 2)).flatMap fun iz =>
      [false, true].flatMap fun s₁ =>
        (listFinFun 4 (Nat.clog 2 (2 ^ (ℓn + ℓk)))).flatMap fun p₁ =>
          [false, true].flatMap fun s₂ =>
            (listFinFun 4 (Nat.clog 2 (2 ^ (ℓn + ℓk) * r))).map fun p₂ =>
              (iy, iz, s₁, p₁, s₂, p₂)

theorem mem_listAlg8Stage1 {ℓn ℓk r : ℕ} (idx₁ : Alg8Stage1LeafIdx ℓn ℓk r) :
    idx₁ ∈ listAlg8Stage1 ℓn ℓk r := by
  rcases idx₁ with ⟨iy, iz, s₁, p₁, s₂, p₂⟩
  simp only [listAlg8Stage1, List.mem_flatMap, List.mem_map]
  exact ⟨iy, mem_listFin _, iz, mem_listFin _, s₁, by cases s₁ <;> simp, p₁,
    mem_listFinFun _ _, s₂, by cases s₂ <;> simp, p₂, mem_listFinFun _ _, rfl⟩

/-- Explicit `span(prm.g)` witness `y` for the prover-sent commitment `tr.pY` in an
`Alg8LayerTranscriptTree`. -/
structure Alg8SpanWitness (ℓn ℓk : ℕ) (F : Type) : Type where
  /-- Vector coordinates committing to `tr.pY` under `prm.g`. -/
  y : Fin (2 ^ (ℓn + ℓk)) → F

/-- Validity of an `Alg8SpanWitness`: `tr.pY = vectorCommit prm.g sw.y`. -/
@[expose] def Alg8SpanWitness.Valid {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G)
    (sw : Alg8SpanWitness ℓn ℓk (ZMod p)) : Prop :=
  tr.pY = vectorCommit prm.g sw.y

/-- Outcome of computable `Type`-level extraction from an `Alg8LayerTranscriptTree`: either
all leaves produce the honest `ReLU(A)` commitment or an explicit `Alg8DLogRelTuple` is
returned (`dlogRel`). -/
inductive Alg8ExtractResult (ℓn ℓk r : ℕ) (F : Type) : Type where
  /-- Every leaf produces `out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))`. -/
  | honest : Alg8ExtractResult ℓn ℓk r F
  /-- Explicit discrete-log relation tuple among `Alg8Params`. -/
  | dlogRel : Alg8DLogRelTuple ℓn ℓk r F → Alg8ExtractResult ℓn ℓk r F

/-- Computable `Type`-level span-conditional extractor for `alg8LayerReduction`
(`main.tex:806-823`), operating strictly on transcript field scalars over `ZMod p` together
with an `Alg8SpanWitness`. -/
@[expose] def alg8LayerExtractOfSpan {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G) : Alg8ExtractResult ℓn ℓk r (ZMod p) :=
  match rangeProofExtract sw.y tr.rpY with
  | some rel => .dlogRel (.rpY rel)
  | none =>
    let a₀ := matrixVecFunc (matrixIntCast p A_int)
    let y₀ := matrixVecFunc (matrixOfFlat sw.y)
    match findSomeAlg8Stage1 fun idx₁ =>
        findSomeFinFun 2 fun σ =>
          (reluDualSumcheckExtract (matrixBoolEquiv ℓn ℓk) a₀ y₀
            ((tr.stage2 idx₁).alg7 σ)).map .reluSC with
    | some rel => .dlogRel rel
    | none => .honest

/-- **Span-conditional computable special soundness of `alg8LayerReduction` (`main.tex:806-823`)**:
assuming `sw.Valid p prm tr` (`tr.pY ∈ span(prm.g)`), from any accepting
`Alg8LayerTranscriptTree` on committed symmetric-field `A_int`,
`alg8LayerExtractOfSpan p A_int sw tr` either certifies
`out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))` at every leaf, or returns an
explicit valid `Alg8DLogRelTuple`.

Without the generator-span assumption `hsw`, verbatim Algorithm 8 admits a probability-1 zero-DLog
forgery (`alg8_zero_dlog_forgery_prob1` in `ProtocolRefutations.lean`). -/
theorem alg8LayerReduction_sound_of_inGSpan {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G)
    (hsw : sw.Valid p prm tr) (hval : tr.ValidChallenges)
    (hacc : ∀ leaf, ∃ out,
      (alg8LayerReduction p prm).verifier.outputOn P_A (tr.transcriptAt leaf) = some out) :
    match alg8LayerExtractOfSpan p A_int sw tr with
    | .honest =>
      ∀ leaf out,
        (alg8LayerReduction p prm).verifier.outputOn P_A (tr.transcriptAt leaf) = some out →
          out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))
    | .dlogRel rel => rel.Valid prm := by
  have hrp_acc : ∀ iy iz s₁ p₁ s₂ p₂,
      (rangeProofReduction (F := ZMod p) prm.rpY).verifier.outputOn tr.pY
        (tr.rpY.transcriptAt iy iz s₁ p₁ s₂ p₂) = some () := by
    intro iy iz s₁ p₁ s₂ p₂
    let idx₁ : Alg8Stage1LeafIdx ℓn ℓk r := (iy, iz, s₁, p₁, s₂, p₂)
    let σ₀ : Fin (ℓn + ℓk) → Fin 2 := fun _ => 0
    let q₀ : Fin (ℓn + ℓk) → Fin 4 := fun _ => 0
    obtain ⟨out, hout⟩ := hacc (idx₁, σ₀, q₀, false, q₀, false, q₀)
    exact (alg8Layer_outputOn_split p prm P_A tr.pY _ _ _ _ out hout).2.1
  have hPY_rp : tr.pY = vectorCommit (prm.rpY.gM ∘ finToClog) sw.y := hsw
  have hrp_snd := rangeProofReduction_sound_of_span prm.rpY tr.pY sw.y hPY_rp tr.rpY hval.1 hrp_acc
  dsimp only [alg8LayerExtractOfSpan]
  cases hrp : rangeProofExtract sw.y tr.rpY with
  | some rel =>
    dsimp only at hrp_snd ⊢; rw [hrp] at hrp_snd; exact hrp_snd
  | none =>
    dsimp only at hrp_snd ⊢; rw [hrp] at hrp_snd
    let a₀ : (Fin (ℓn + ℓk) → Bool) → ZMod p := matrixVecFunc (matrixIntCast p A_int)
    let y₀ : (Fin (ℓn + ℓk) → Bool) → ZMod p := matrixVecFunc (matrixOfFlat sw.y)
    have hPA_vec : P_A =
        vectorCommit prm.toReLU.gA (a₀ ∘ (matrixBoolEquiv ℓn ℓk).symm) := by
      rw [matrixVecFunc_comp_symm]; exact hPA
    have hPY_vec : tr.pY =
        vectorCommit prm.toReLU.gY (y₀ ∘ (matrixBoolEquiv ℓn ℓk).symm) := by
      rw [matrixVecFunc_comp_symm, matrixFlatFun_ofFlat]; exact hsw
    have halg7_acc : ∀ idx₁ σ q sA pA sY pY, ∃ rsOut,
        (reluDualSumcheckReduction (F := ZMod p) (G := G)
          (matrixBoolEquiv ℓn ℓk) prm.toReLU).verifier.outputOn
          ⟨P_A, tr.pY, fun i => (tr.stage2 idx₁).pts i (σ i)⟩
          (((tr.stage2 idx₁).alg7 σ).transcriptAt q sA pA sY pY) = some rsOut := by
      intro idx₁ σ q sA pA sY pY
      obtain ⟨out', hout'⟩ := hacc (idx₁, σ, q, sA, pA, sY, pY)
      exact ⟨_, (alg8Layer_outputOn_split p prm P_A tr.pY _ _ _ _ out' hout').2.2.1⟩
    cases hfind : findSomeAlg8Stage1 (fun idx₁ =>
        findSomeFinFun 2 fun σ =>
          (reluDualSumcheckExtract (matrixBoolEquiv ℓn ℓk) a₀ y₀
            ((tr.stage2 idx₁).alg7 σ)).map Alg8DLogRelTuple.reluSC) with
    | some rel =>
      obtain ⟨idx₁, hidx₁⟩ := findSomeAlg8Stage1_eq_some _ rel hfind
      obtain ⟨σ, hσ⟩ := findSomeFinFun_eq_some _ rel hidx₁
      have hsc_snd := reluDualSumcheck_tree_extract (matrixBoolEquiv ℓn ℓk) prm.toReLU
        ⟨P_A, tr.pY, fun i => (tr.stage2 idx₁).pts i (σ i)⟩ a₀ y₀ hPA_vec hPY_vec
        ((tr.stage2 idx₁).alg7 σ) ((hval.2 idx₁).2 σ) (halg7_acc idx₁ σ)
      cases hsc : reluDualSumcheckExtract (matrixBoolEquiv ℓn ℓk) a₀ y₀
          ((tr.stage2 idx₁).alg7 σ) with
      | none => rw [hsc] at hσ; simp at hσ
      | some rel7 =>
        rw [hsc] at hσ hsc_snd; simp only [Option.map_some, Option.some.injEq] at hσ
        subst hσ; exact hsc_snd
    | none =>
      rw [findSomeAlg8Stage1_eq_none] at hfind
      intro leaf out hout
      rcases alg8Layer_outputOn_split p prm P_A tr.pY _ _ _ _ out hout with
        ⟨rfl, _, _, h2P⟩
      have hsq : ∀ b : Fin (ℓn + ℓk) → Bool, a₀ b ^ 2 = y₀ b ^ 2 := by
        have hgrid : ∀ σ : Fin (ℓn + ℓk) → Fin 2,
            MvPolynomial.eval (fun i => (tr.stage2 leaf.1).pts i (σ i))
              (reluEqPoly a₀ y₀) = 0 := by
          intro σ
          have hσ_none := (findSomeFinFun_eq_none _).mp (hfind leaf.1) σ
          have hsc_none : reluDualSumcheckExtract (matrixBoolEquiv ℓn ℓk) a₀ y₀
              ((tr.stage2 leaf.1).alg7 σ) = none := by
            cases hsc : reluDualSumcheckExtract (matrixBoolEquiv ℓn ℓk) a₀ y₀
                ((tr.stage2 leaf.1).alg7 σ) with
            | none => rfl
            | some _ => rw [hsc] at hσ_none; simp at hσ_none
          have hsc_snd := reluDualSumcheck_tree_extract (matrixBoolEquiv ℓn ℓk) prm.toReLU
            ⟨P_A, tr.pY, fun i => (tr.stage2 leaf.1).pts i (σ i)⟩ a₀ y₀ hPA_vec hPY_vec
            ((tr.stage2 leaf.1).alg7 σ) ((hval.2 leaf.1).2 σ) (halg7_acc leaf.1 σ)
          rw [hsc_none] at hsc_snd
          exact hsc_snd
        exact (relu_sq_eq_iff_poly_zero a₀ y₀).mpr
          (eq_zero_of_isMultilinear_of_eval_grid_eq_zero
            (multilinearExtension_mem_restrictDegree _)
            (tr.stage2 leaf.1).pts (hval.2 leaf.1).1 hgrid)
      exact alg8_relu_commit_of_range p hp2 hr prm P_A tr.pY (tr.stage2 leaf.1).pB A_int hPA
        hA_sym sw.y hsw hrp_snd hsq h2P

/-- Full transcript tree for `algorithm8Reduction`, adding the prover's initial input commitment
`P_A` to an `Alg8LayerTranscriptTree`. -/
structure Alg8TranscriptTree (ℓn ℓk r p : ℕ) (G : Type) where
  /-- Prover's initial input commitment `P_A`. -/
  pA : G
  /-- Layer transcript tree for `alg8LayerReduction`. -/
  layer : Alg8LayerTranscriptTree ℓn ℓk r p G

/-- Concrete `Spec.Transcript (algorithm8Spec ℓn ℓk r p G)` at `leaf`. -/
@[expose] def Alg8TranscriptTree.transcriptAt {ℓn ℓk r p : ℕ} {G : Type}
    (tr : Alg8TranscriptTree ℓn ℓk r p G) (leaf : Alg8LayerLeafIdx ℓn ℓk r) :
    Spec.Transcript (algorithm8Spec ℓn ℓk r p G) :=
  Spec.Transcript.append [.prover G (OracleInterface.full G)] (alg8LayerSpec ℓn ℓk r p G)
    (tr.pA, ()) (tr.layer.transcriptAt leaf)

/-- Computable `Type`-level span-conditional extractor for full `algorithm8Reduction`. -/
@[expose] def alg8ExtractOfSpan {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8TranscriptTree ℓn ℓk r p G) : Alg8ExtractResult ℓn ℓk r (ZMod p) :=
  alg8LayerExtractOfSpan p A_int sw tr.layer

/-- **Span-conditional computable special soundness of full `algorithm8Reduction`
(`main.tex:799-824`)**: under `sw.Valid p prm tr.layer`, for any symmetric-field `A_int`,
`alg8ExtractOfSpan p A_int sw tr` on an accepting `Alg8TranscriptTree` with
`tr.pA = matrixCommit prm.g (matrixIntCast p A_int)` either certifies
`out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))` at every leaf, or returns an
explicit valid `Alg8DLogRelTuple`. -/
theorem algorithm8Reduction_sound_of_inGSpan {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G)
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8TranscriptTree ℓn ℓk r p G)
    (hsw : sw.Valid p prm tr.layer) (hval : tr.layer.ValidChallenges)
    (hPA : tr.pA = matrixCommit prm.g (matrixIntCast p A_int))
    (hacc : ∀ leaf, ∃ out,
      (algorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out) :
    match alg8ExtractOfSpan p A_int sw tr with
    | .honest =>
      ∀ leaf out,
        (algorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
          out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))
    | .dlogRel rel => rel.Valid prm := by
  have hunpack : ∀ leaf out,
      (algorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
      (alg8LayerReduction p prm).verifier.outputOn tr.pA (tr.layer.transcriptAt leaf) =
        some out := fun leaf out hout => by
    rwa [← algorithm8Reduction_outputOn_cons p prm tr.pA]
  have hsound := alg8LayerReduction_sound_of_inGSpan p hp2 hr prm tr.pA A_int hPA hA_sym
    sw tr.layer hsw hval (fun leaf => let ⟨out, hout⟩ := hacc leaf; ⟨out, hunpack leaf out hout⟩)
  dsimp only [alg8ExtractOfSpan]
  cases hres : alg8LayerExtractOfSpan p A_int sw tr.layer with
  | honest =>
    rw [hres] at hsound
    exact fun leaf out hout => hsound leaf out (hunpack leaf out hout)
  | dlogRel rel => rw [hres] at hsound; exact hsound

/-- Computable `Type`-level witness list extractor for `Alg8LayerCryptoCheats` equipped with an
`Alg8SpanWitness`: returns a finite list of pure `Alg8DLogRelTuple` candidates computed strictly
from transcript field scalars over `ZMod p`. -/
@[expose] def alg8LayerCryptoCheatsExtract {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G) :
    List (Alg8DLogRelTuple ℓn ℓk r (ZMod p)) :=
  let allIdx1 := listAlg8Stage1 ℓn ℓk r
  let σ₀ : Fin (ℓn + ℓk) → Fin 2 := fun _ => 0
  let e := matrixBoolEquiv ℓn ℓk
  let a₀ := matrixVecFunc (matrixIntCast p A_int)
  let y₀ := matrixVecFunc (matrixOfFlat sw.y)
  let rpRes := rangeProofIpaCheatsTreeExtract sw.y tr.rpY
  let stage2List : List (Alg8DLogRelTuple ℓn ℓk r (ZMod p)) :=
    allIdx1.flatMap fun idx₁ =>
      let res := reluSumcheckCheatsTreeExtract e a₀ y₀ ((tr.stage2 idx₁).alg7 σ₀)
      [.reluSC res.1, .reluSC res.2]
  [.rpY rpRes.1, .rpY rpRes.2] ++ stage2List

/-- **Full-tree bridge from `Alg8LayerCryptoCheats` to discrete-log relation extraction**: any
`Alg8LayerTranscriptTree` with valid `span(prm.g)` witness `sw` whose leaves all trigger
`Alg8LayerCryptoCheats` contains a valid non-trivial discrete-log relation `rel`
(`rel.Valid prm`) in `alg8LayerCryptoCheatsExtract p A_int sw tr`. -/
theorem alg8LayerCryptoCheats_tree_implies_dlogRel {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (sw : Alg8SpanWitness ℓn ℓk (ZMod p))
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G)
    (hsw : sw.Valid p prm tr) (hval : tr.ValidChallenges)
    (hcheat : ∀ leaf, Alg8LayerCryptoCheats p prm P_A A_int (tr.transcriptAt leaf)) :
    ∃ rel ∈ alg8LayerCryptoCheatsExtract p A_int sw tr, rel.Valid prm := by
  let σ₀ : Fin (ℓn + ℓk) → Fin 2 := fun _ => 0
  let e := matrixBoolEquiv ℓn ℓk
  let a₀ := matrixVecFunc (matrixIntCast p A_int)
  let y₀ := matrixVecFunc (matrixOfFlat sw.y)
  by_cases hAllRp : ∀ iy iz s₁ p₁ s₂ p₂,
      RangeProofIpaCheats prm.rpY tr.pY sw.y (tr.rpY.transcriptAt iy iz s₁ p₁ s₂ p₂)
  · have hrp := rangeProofIpaCheats_tree_implies_dlogRel prm.rpY tr.pY sw.y hsw tr.rpY hval.1 hAllRp
    rcases hrp with h1 | h2
    · exact ⟨.rpY _, by simp [alg8LayerCryptoCheatsExtract], h1⟩
    · exact ⟨.rpY _, by simp [alg8LayerCryptoCheatsExtract], h2⟩
  · push Not at hAllRp
    obtain ⟨iy₁, iz₁, s₁₁, p₁₁, s₂₁, p₂₁, hnRp⟩ := hAllRp
    let idx₁ : Alg8Stage1LeafIdx ℓn ℓk r := (iy₁, iz₁, s₁₁, p₁₁, s₂₁, p₂₁)
    have hPA_vec : P_A = vectorCommit prm.toReLU.gA (a₀ ∘ e.symm) := by
      rw [matrixVecFunc_comp_symm]; exact hPA
    have hPY_vec : tr.pY = vectorCommit prm.toReLU.gY (y₀ ∘ e.symm) := by
      rw [matrixVecFunc_comp_symm, matrixFlatFun_ofFlat]; exact hsw
    have hsc_cheat : ∀ q sA pA sY pY, ReLUSumcheckCheats e prm.toReLU
        ⟨P_A, tr.pY, fun i => (tr.stage2 idx₁).pts i (σ₀ i)⟩ a₀ y₀
        (((tr.stage2 idx₁).alg7 σ₀).transcriptAt q sA pA sY pY) := by
      intro q sA pA sY pY
      have hleaf := hcheat (idx₁, σ₀, q, sA, pA, sY, pY)
      rw [alg8LayerCryptoCheats_transcriptAt_iff] at hleaf; dsimp only at hleaf
      exact (hleaf.2 sw.y hsw).resolve_left hnRp
    have hsc := reluSumcheckCheats_tree_implies_dlogRel e prm.toReLU
      ⟨P_A, tr.pY, fun i => (tr.stage2 idx₁).pts i (σ₀ i)⟩ a₀ y₀ hPA_vec hPY_vec
      ((tr.stage2 idx₁).alg7 σ₀) ((hval.2 idx₁).2 σ₀) hsc_cheat
    rcases hsc with h1 | h2
    · refine ⟨.reluSC (reluSumcheckCheatsTreeExtract e a₀ y₀ ((tr.stage2 idx₁).alg7 σ₀)).1,
        ?_, h1⟩
      simp only [alg8LayerCryptoCheatsExtract, List.mem_append, List.mem_flatMap, List.mem_cons]
      right; exact ⟨idx₁, mem_listAlg8Stage1 idx₁, Or.inl rfl⟩
    · refine ⟨.reluSC (reluSumcheckCheatsTreeExtract e a₀ y₀ ((tr.stage2 idx₁).alg7 σ₀)).2,
        ?_, h2⟩
      simp only [alg8LayerCryptoCheatsExtract, List.mem_append, List.mem_flatMap, List.mem_cons]
      right; exact ⟨idx₁, mem_listAlg8Stage1 idx₁, Or.inr (Or.inl rfl)⟩

/-! ### Exact `Spec`-Linked Prover Round Counts for Algorithm 8 -/

/-- Exact number of prover message rounds in `reluSumcheckSpec`. -/
theorem specProverRounds_reluSumcheckSpec (v : ℕ) (F G : Type) [Semiring F] :
    specProverRounds (reluSumcheckSpec v F G) = 3 * v + 5 := by
  have hdef : reluSumcheckSpec v F G =
      ([.prover F (OracleInterface.full F)] ++
        iterSpec (fun _ => Sumcheck.roundSpec F) v) ++
        (([] ++ polyCommitSpec F G v) ++ (([] ++ polyCommitSpec F G v) ++ [])) := rfl
  rw [hdef, specProverRounds_append, specProverRounds_append, specProverRounds_cons_prover,
    specProverRounds_nil, specProverRounds_iterSpec, specProverRounds_append,
    specProverRounds_append, specProverRounds_polyCommitSpec,
    specProverRounds_append, specProverRounds_append, specProverRounds_polyCommitSpec,
    Finset.sum_const, Finset.card_range, smul_eq_mul,
    show specProverRounds (Sumcheck.roundSpec F) = 1 from rfl, mul_one]
  simp only [specProverRounds_nil]
  omega

/-- Exact number of prover message rounds in `alg8LayerSpec`. -/
theorem specProverRounds_alg8LayerSpec (ℓn ℓk r p : ℕ) (G : Type) :
    specProverRounds (alg8LayerSpec ℓn ℓk r p G) =
      (1 + (ℓn + ℓk + Nat.clog 2 (2 ^ (ℓn + ℓk) * r) + 4)) +
        (1 + (3 * (ℓn + ℓk) + 5)) := by
  have hdef : alg8LayerSpec ℓn ℓk r p G =
      (([.prover G (OracleInterface.full G)] ++
          rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) ++
        ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
          reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) ++ [] := rfl
  rw [hdef, specProverRounds_append, specProverRounds_nil, Nat.add_zero,
    specProverRounds_append, specProverRounds_append, specProverRounds_cons_prover,
    specProverRounds_nil, specProverRounds_rangeProofSpec, specProverRounds_append,
    specProverRounds_cons_prover, specProverRounds_cons_verifier, specProverRounds_nil,
    specProverRounds_reluSumcheckSpec, Nat.clog_pow _ _ (by decide : 1 < 2)]

/-- Exact number of prover message rounds in `algorithm8Spec`. -/
theorem specProverRounds_algorithm8Spec (ℓn ℓk r p : ℕ) (G : Type) :
    specProverRounds (algorithm8Spec ℓn ℓk r p G) =
      1 + specProverRounds (alg8LayerSpec ℓn ℓk r p G) := rfl

end Papers.arxiv_2505_17623
