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

public import Papers.arxiv_2505_17623.InteractiveProtocols
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Multilinear Grid Vanishing & Transcript-Tree Bridges to `BulletproofExtraction`

Bridges actual `Spec.Transcript` trees of the interactive `Cslib.Interactive.Reduction` protocols
in `InteractiveProtocols.lean` to the computable special-soundness tree extractors in
`BulletproofExtraction.lean`, together with sum-check transcript-tree extraction:
* `eq_zero_of_isMultilinear_of_eval_grid_eq_zero`, `eq_of_isMultilinear_of_eval_grid_eq`:
  a multilinear polynomial over an integral domain vanishes identically if it vanishes on a
  `2`-point-per-coordinate product grid.
* `IpaBodyTranscriptTree`, `ipaBodyTranscriptTree_toValid`, `IpaTranscriptTree`,
  `ipaReductionExtract`, `ipaReduction_tree_extract`: explicit bridge from `2 × 4^k`
  `Spec.Transcript (ipaSpec F G k)` trees of `ipaReduction` (Algorithm 3) to `IpaExtractTree.Valid`
  and computable `DLogRelTuple` extraction.
* `PolyCommitTranscriptTree`, `polyCommitOpenTreeExtract`, `polyCommitOpen_transcriptTree_extract`,
  `polyCommitCheatsExtract`, `polyCommitCheats_tree_implies_dlogRel`: explicit bridge from
  `2 × 4^v` `Spec.Transcript` trees of `polyCommitOpenReduction` (Algorithm 2) to computable
  `DLogRelTuple` extraction.
* `SumcheckTranscriptTree`, `SumcheckTranscriptTree.challengesAt`,
  `sumcheckRoundsVerifier_tree_extract`: explicit `(d + 1)^n` transcript-tree soundness extraction
  for the degree-`d` `n`-round sum-check verifier.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.OracleSpec
open scoped Cslib

/-! ### Multilinear Grid Vanishing & Transcript-Tree Bridges to `BulletproofExtraction` -/

/-- A multilinear polynomial over an integral domain that vanishes on any `2`-point-per-coordinate
product grid `∏ i, {pts i 0, pts i 1}` (`pts i 0 ≠ pts i 1`) is identically zero. -/
theorem eq_zero_of_isMultilinear_of_eval_grid_eq_zero {ι R : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {f : MvPolynomial ι R} (hf : IsMultilinear f)
    (pts : ι → Fin 2 → R) (hpts : ∀ i, pts i 0 ≠ pts i 1)
    (heval : ∀ b : ι → Fin 2, MvPolynomial.eval (fun i => pts i (b i)) f = 0) :
    f = 0 := by
  classical
  let S : ι → Finset R := fun i => {pts i 0, pts i 1}
  have hcard : ∀ i : ι, (S i).card = 2 := fun i => Finset.card_pair (hpts i)
  have hdeg : ∀ i : ι, f.degreeOf i < (S i).card := fun i => by
    rw [hcard i]
    exact Nat.lt_succ_of_le (isMultilinear_iff_degreeOf.mp hf i)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f S hdeg fun x hx => ?_
  let b : ι → Fin 2 := fun i => if x i = pts i 0 then 0 else 1
  have hbx : (fun i => pts i (b i)) = x := by
    funext i
    have hi : x i = pts i 0 ∨ x i = pts i 1 := by simpa [S] using hx i
    rcases hi with h0 | h1
    · simp [b, h0]
    · simp [b, h1, (hpts i).symm]
  rw [← hbx]
  exact heval b

/-- Two multilinear polynomials over an integral domain that agree on any `2`-point-per-coordinate
product grid are equal as formal polynomials. -/
theorem eq_of_isMultilinear_of_eval_grid_eq {ι R : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {f g : MvPolynomial ι R} (hf : IsMultilinear f) (hg : IsMultilinear g)
    (pts : ι → Fin 2 → R) (hpts : ∀ i, pts i 0 ≠ pts i 1)
    (heval : ∀ b : ι → Fin 2,
      MvPolynomial.eval (fun i => pts i (b i)) f =
      MvPolynomial.eval (fun i => pts i (b i)) g) :
    f = g := by
  have hsub : IsMultilinear (f - g) := Submodule.sub_mem _ hf hg
  have hzero : f - g = 0 :=
    eq_zero_of_isMultilinear_of_eval_grid_eq_zero hsub pts hpts fun b => by
      simp [heval b]
  exact sub_eq_zero.mp hzero

/-- A `4`-ary tree of actual `Spec.Transcript (ipaBodySpec F G k)` transcripts for the `k`-round
recursive IPA body (`ipaBodyReduction`). -/
inductive IpaBodyTranscriptTree (F G : Type) [Monoid F] : ℕ → Type where
  /-- Base round (`k = 0`): final prover scalars `(a, b)`. -/
  | base (a b : F) : IpaBodyTranscriptTree F G 0
  /-- Recursive round (`k + 1`): prover `(L, R)`, `4` nonzero challenges, and `4` child subtrees. -/
  | step {k : ℕ} (L R : G) (x : Fin 4 → Fˣ) (sub : Fin 4 → IpaBodyTranscriptTree F G k) :
      IpaBodyTranscriptTree F G (k + 1)

/-- Extract the concrete `Spec.Transcript (ipaBodySpec F G k)` along branch `p : Fin k → Fin 4`. -/
@[expose] def IpaBodyTranscriptTree.transcriptAt {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, IpaBodyTranscriptTree F G k → (Fin k → Fin 4) → Spec.Transcript (ipaBodySpec F G k)
  | 0, .base a b, _ => ((a, b), ())
  | _ + 1, .step L R x sub, p =>
      Spec.Transcript.append (ipaRoundSpec F G) (ipaBodySpec F G _)
        ((L, R), x (p 0), ()) ((sub (p 0)).transcriptAt (Fin.tail p))

/-- Pairwise distinct challenge squares at every recursive node of `IpaBodyTranscriptTree`. -/
@[expose] def IpaBodyTranscriptTree.DistinctSquares {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, IpaBodyTranscriptTree F G k → Prop
  | 0, .base _ _ => True
  | _ + 1, .step _ _ x sub =>
      (∀ i j : Fin 4, i ≠ j → (x i : F) ^ 2 ≠ (x j : F) ^ 2) ∧
        ∀ i, (sub i).DistinctSquares

/-- Forget unit wrappers and convert an `IpaBodyTranscriptTree` to `IpaExtractTree`. -/
@[expose] def IpaBodyTranscriptTree.toIpaExtractTree {F G : Type} [Monoid F] :
    ∀ {k : ℕ}, IpaBodyTranscriptTree F G k → IpaExtractTree G F k
  | 0, .base a b => .base a b
  | _ + 1, .step L R x sub => .step L R (fun i => (x i : F)) fun i => (sub i).toIpaExtractTree

private theorem ipaBodyToTranscript_append_step {F G : Type} [Monoid F] {k : ℕ}
    (L R : G) (x : Fˣ) (τ : Spec.Transcript (ipaBodySpec F G k)) :
    ipaBodyToTranscript
        (Spec.Transcript.append (ipaRoundSpec F G) (ipaBodySpec F G k) ((L, R), x, ()) τ) =
      (.step L R (ipaBodyToTranscript τ).1, Fin.cons (x : F) (ipaBodyToTranscript τ).2) := by
  rfl

/-- Bridge lemma: if an `IpaBodyTranscriptTree` has pairwise distinct challenge squares and every
leaf transcript is accepted by `ipaBodyReduction`, then its `toIpaExtractTree` is `Valid`. -/
theorem ipaBodyTranscriptTree_toValid {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (st : IpaStmt F G k) (tr : IpaBodyTranscriptTree F G k),
      tr.DistinctSquares →
      (∀ p : Fin k → Fin 4,
        (ipaBodyReduction (F := F) (G := G) k).verifier.outputOn st (tr.transcriptAt p) = some ()) →
      tr.toIpaExtractTree.Valid st.g st.h st.u st.P
  | 0, st, .base a b, _, hacc => by
    have h0 := (ipaBodyReduction_outputOn_iff (F := F) (G := G) st
      ((IpaBodyTranscriptTree.base (F := F) (G := G) a b).transcriptAt Fin.elim0)).mp
      (hacc Fin.elim0)
    change ipaVerify st.g st.h st.u st.P Fin.elim0 (.base a b) at h0
    rw [ipaVerify_base] at h0
    exact h0
  | k + 1, st, .step L R x sub, hdist, hacc => by
    refine ⟨fun i => (x i).ne_zero, hdist.1, fun i => ?_⟩
    refine ipaBodyTranscriptTree_toValid
      ⟨ipaFoldG st.g (x i : F), ipaFoldH st.h (x i : F), st.u, ipaFoldP st.P L R (x i : F)⟩
      (sub i) (hdist.2 i) fun p => ?_
    have hleaf := (ipaBodyReduction_outputOn_iff (F := F) (G := G) st
      ((IpaBodyTranscriptTree.step L R x sub).transcriptAt (Fin.cons i p))).mp
      (hacc (Fin.cons i p))
    rw [IpaBodyTranscriptTree.transcriptAt, Fin.cons_zero, Fin.tail_cons,
      ipaBodyToTranscript_append_step] at hleaf
    simp only [ipaVerify_step, Fin.cons_zero, Fin.tail_cons] at hleaf
    exact (ipaBodyReduction_outputOn_iff (F := F) (G := G) _ _).mpr hleaf

/-- A `2 × 4^k` tree of accepting transcripts for `ipaReduction` (Algorithm 3). -/
structure IpaTranscriptTree (F G : Type) [Monoid F] (k : ℕ) where
  /-- First outer challenge `x₀ ∈ Fˣ`. -/
  x₀ : Fˣ
  /-- Second distinct outer challenge `x₀' ∈ Fˣ`. -/
  x₀' : Fˣ
  /-- First `4^k`-branching IPA body tree under `x₀`. -/
  tr₁ : IpaBodyTranscriptTree F G k
  /-- Second `4^k`-branching IPA body tree under `x₀'`. -/
  tr₂ : IpaBodyTranscriptTree F G k

/-- Challenge validity predicate for `IpaTranscriptTree`. -/
@[expose] def IpaTranscriptTree.ValidChallenges {F G : Type} [Monoid F] {k : ℕ}
    (tr : IpaTranscriptTree F G k) : Prop :=
  tr.x₀ ≠ tr.x₀' ∧ tr.tr₁.DistinctSquares ∧ tr.tr₂.DistinctSquares

/-- Extract the concrete `Spec.Transcript (ipaSpec F G k)` for side `s : Bool` and path `p`. -/
@[expose] def IpaTranscriptTree.transcriptAt {F G : Type} [Monoid F] {k : ℕ}
    (tr : IpaTranscriptTree F G k) (s : Bool) (p : Fin k → Fin 4) :
    Spec.Transcript (ipaSpec F G k) :=
  if s then (tr.x₀', tr.tr₂.transcriptAt p) else (tr.x₀, tr.tr₁.transcriptAt p)

/-- Computable `Type`-level extractor for Algorithm 3 (`ipaReduction`). -/
@[expose] def ipaReductionExtract {F G : Type} [Field F] [DecidableEq F] {k : ℕ}
    (c : F) (tr : IpaTranscriptTree F G k) :
    Sum ((Fin (2 ^ k) → F) × (Fin (2 ^ k) → F)) (DLogRelTuple (Fin (2 ^ k)) F) :=
  ipaProtocolExtract c (tr.x₀ : F) (tr.x₀' : F)
    tr.tr₁.toIpaExtractTree tr.tr₂.toIpaExtractTree

/-- Unfolding equation for `ipaReductionExtract`. -/
theorem ipaReductionExtract_eq {F G : Type} [Field F] [DecidableEq F] {k : ℕ}
    (c : F) (tr : IpaTranscriptTree F G k) :
    ipaReductionExtract c tr =
      ipaProtocolExtract c (tr.x₀ : F) (tr.x₀' : F)
        tr.tr₁.toIpaExtractTree tr.tr₂.toIpaExtractTree := rfl

/-- **Bridge theorem for Algorithm 3 (`ipaReduction`)**: from any `2 × 4^k` `IpaTranscriptTree`
with valid challenges all of whose leaves are accepted by `ipaReduction.verifier`,
`ipaReductionExtract claim.c tr` either extracts `(a, b)` with `P = g^a h^b` and `c = ⟨a, b⟩`, or
returns a valid `DLogRelTuple`. -/
theorem ipaReduction_tree_extract {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (claim : IpaClaim F G k)
    (tr : IpaTranscriptTree F G k) (hval : tr.ValidChallenges)
    (hacc : ∀ (s : Bool) (p : Fin k → Fin 4),
      (ipaReduction (F := F) (G := G) k).verifier.outputOn claim (tr.transcriptAt s p) = some ()) :
    match ipaReductionExtract claim.c tr with
    | Sum.inl (a, b) => claim.P = pedersenVecCommit claim.g claim.h a b ∧ claim.c = vecInner a b
    | Sum.inr rel => rel.Valid claim.g claim.h claim.u := by
  have hv₁ : tr.tr₁.toIpaExtractTree.Valid claim.g claim.h ((tr.x₀ : F) • claim.u)
      (claim.P + claim.c • ((tr.x₀ : F) • claim.u)) := by
    let st₁ : IpaStmt F G k :=
      ⟨claim.g, claim.h, (tr.x₀ : F) • claim.u, claim.P + claim.c • ((tr.x₀ : F) • claim.u)⟩
    refine ipaBodyTranscriptTree_toValid st₁ tr.tr₁ hval.2.1 fun p => ?_
    have h := (ipaReduction_outputOn_iff (F := F) (G := G) claim
      (tr.transcriptAt false p)).mp (hacc false p)
    simp only [IpaTranscriptTree.transcriptAt, Bool.false_eq_true, ↓reduceIte] at h
    exact (ipaBodyReduction_outputOn_iff (F := F) (G := G) st₁ _).mpr h
  have hv₂ : tr.tr₂.toIpaExtractTree.Valid claim.g claim.h ((tr.x₀' : F) • claim.u)
      (claim.P + claim.c • ((tr.x₀' : F) • claim.u)) := by
    let st₂ : IpaStmt F G k :=
      ⟨claim.g, claim.h, (tr.x₀' : F) • claim.u, claim.P + claim.c • ((tr.x₀' : F) • claim.u)⟩
    refine ipaBodyTranscriptTree_toValid st₂ tr.tr₂ hval.2.2 fun p => ?_
    have h := (ipaReduction_outputOn_iff (F := F) (G := G) claim
      (tr.transcriptAt true p)).mp (hacc true p)
    simp only [IpaTranscriptTree.transcriptAt, ↓reduceIte] at h
    exact (ipaBodyReduction_outputOn_iff (F := F) (G := G) st₂ _).mpr h
  have hne : (tr.x₀ : F) ≠ (tr.x₀' : F) := fun h => hval.1 (Units.ext h)
  exact ipa_protocol_tree_extract claim.g claim.h claim.u claim.P claim.c
    tr.x₀.ne_zero tr.x₀'.ne_zero hne tr.tr₁.toIpaExtractTree tr.tr₂.toIpaExtractTree hv₁ hv₂

/-- A `2 × 4^v` tree of `Spec.Transcript (polyCommitSpec F G v)` for Algorithm 2 sharing a
single claimed opening `val : F`. -/
structure PolyCommitTranscriptTree (v : ℕ) (F G : Type) [Monoid F] where
  /-- Claimed polynomial evaluation `val = ã(z)`. -/
  val : F
  /-- Embedded `2 × 4^v` IPA transcript tree. -/
  ipa : IpaTranscriptTree F G v

/-- Extract the concrete `Spec.Transcript (polyCommitSpec F G v)` for side `s` and path `p`. -/
@[expose] def PolyCommitTranscriptTree.transcriptAt {v : ℕ} {F G : Type} [Monoid F]
    (tr : PolyCommitTranscriptTree v F G) (s : Bool) (p : Fin v → Fin 4) :
    Spec.Transcript (polyCommitSpec F G v) :=
  Spec.Transcript.append [.prover F (OracleInterface.full F)] (ipaSpec F G v)
    (tr.val, ()) (tr.ipa.transcriptAt s p)

/-- Bridge from an accepting `PolyCommitTranscriptTree` to valid `IpaExtractTree`s. -/
theorem polyCommitOpen_transcriptTree_toValid {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u P₁ : G) (z : Fin v → F)
    (tr : PolyCommitTranscriptTree v F G) (hval : tr.ipa.ValidChallenges)
    (hacc : ∀ (s : Bool) (p : Fin v → Fin 4),
      ∃ out, (polyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩
        (tr.transcriptAt s p) = some (out, ())) :
    tr.ipa.tr₁.toIpaExtractTree.Valid g h ((tr.ipa.x₀ : F) • u)
        (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + tr.val • ((tr.ipa.x₀ : F) • u)) ∧
    tr.ipa.tr₂.toIpaExtractTree.Valid g h ((tr.ipa.x₀' : F) • u)
        (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + tr.val • ((tr.ipa.x₀' : F) • u)) := by
  have hipa : ∀ s p, (ipaReduction (F := F) (G := G) v).verifier.outputOn
      ⟨g, h, u, polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm), tr.val⟩
      (tr.ipa.transcriptAt s p) = some () := by
    intro s p
    obtain ⟨out, hout⟩ := hacc s p
    exact ((polyCommitOpen_outputOn_iff e g h u ⟨P₁, z⟩ tr.val (tr.ipa.transcriptAt s p)
      out).mp hout).2
  constructor
  · let st₁ : IpaStmt F G v :=
      ⟨g, h, (tr.ipa.x₀ : F) • u,
        polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + tr.val • ((tr.ipa.x₀ : F) • u)⟩
    refine ipaBodyTranscriptTree_toValid st₁ tr.ipa.tr₁ hval.2.1 fun p => ?_
    have h := (ipaReduction_outputOn_iff (F := F) (G := G)
      ⟨g, h, u, polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm), tr.val⟩
      (tr.ipa.transcriptAt false p)).mp (hipa false p)
    simp only [IpaTranscriptTree.transcriptAt, Bool.false_eq_true, ↓reduceIte] at h
    exact (ipaBodyReduction_outputOn_iff (F := F) (G := G) st₁ _).mpr h
  · let st₂ : IpaStmt F G v :=
      ⟨g, h, (tr.ipa.x₀' : F) • u,
        polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + tr.val • ((tr.ipa.x₀' : F) • u)⟩
    refine ipaBodyTranscriptTree_toValid st₂ tr.ipa.tr₂ hval.2.2 fun p => ?_
    have h := (ipaReduction_outputOn_iff (F := F) (G := G)
      ⟨g, h, u, polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm), tr.val⟩
      (tr.ipa.transcriptAt true p)).mp (hipa true p)
    simp only [IpaTranscriptTree.transcriptAt, ↓reduceIte] at h
    exact (ipaBodyReduction_outputOn_iff (F := F) (G := G) st₂ _).mpr h

/-- Computable `Type`-level extractor for `polyCommitOpenReduction` (Algorithm 2). -/
@[expose] def polyCommitOpenTreeExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ : (Fin v → Bool) → F) (z : Fin v → F)
    (tr : PolyCommitTranscriptTree v F G) : Option (DLogRelTuple (Fin (2 ^ v)) F) :=
  polyCommitExtract e a₀ z tr.val (tr.ipa.x₀ : F) (tr.ipa.x₀' : F)
    tr.ipa.tr₁.toIpaExtractTree tr.ipa.tr₂.toIpaExtractTree

/-- **Tree-extraction soundness of `polyCommitOpenReduction` (Algorithm 2)**: from any accepting
`2 × 4^v` `PolyCommitTranscriptTree` on commitment `P₁ = g^{a₀}`, `polyCommitOpenTreeExtract`
returns either `none` (forcing `tr.val = eval z (mle a₀)`) or `some rel` with `rel.Valid g h u`. -/
theorem polyCommitOpen_transcriptTree_extract {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u P₁ : G)
    (a₀ : (Fin v → Bool) → F) (hP₁ : P₁ = vectorCommit g (a₀ ∘ e.symm)) (z : Fin v → F)
    (tr : PolyCommitTranscriptTree v F G) (hval : tr.ipa.ValidChallenges)
    (hacc : ∀ (s : Bool) (p : Fin v → Fin 4),
      ∃ out, (polyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩
        (tr.transcriptAt s p) = some (out, ())) :
    match polyCommitOpenTreeExtract e a₀ z tr with
    | none => tr.val = MvPolynomial.eval z (mle a₀)
    | some rel => rel.Valid g h u := by
  have ⟨hv₁, hv₂⟩ := polyCommitOpen_transcriptTree_toValid e g h u P₁ z tr hval hacc
  have hne : (tr.ipa.x₀ : F) ≠ (tr.ipa.x₀' : F) := fun h0 => hval.1 (Units.ext h0)
  exact polyCommit_tree_extract e g h u P₁ a₀ hP₁ z tr.val tr.ipa.x₀.ne_zero tr.ipa.x₀'.ne_zero
    hne tr.ipa.tr₁.toIpaExtractTree tr.ipa.tr₂.toIpaExtractTree hv₁ hv₂

/-- Computable `DLogRelTuple` extractor for a `PolyCommitTranscriptTree` triggering
`PolyCommitCheats`. -/
@[expose] def polyCommitCheatsExtract {v : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ : (Fin v → Bool) → F) (z : Fin v → F)
    (tr : PolyCommitTranscriptTree v F G) : DLogRelTuple (Fin (2 ^ v)) F :=
  polyCommitFalseOpeningExtract e a₀ z tr.val (tr.ipa.x₀ : F) (tr.ipa.x₀' : F)
    tr.ipa.tr₁.toIpaExtractTree tr.ipa.tr₂.toIpaExtractTree

/-- **Explicit bridge from `PolyCommitCheats` to `DLogRelTuple.Valid`**: on any `2 × 4^v`
`PolyCommitTranscriptTree` whose leaves all trigger `PolyCommitCheats`, `polyCommitCheatsExtract`
returns a valid `DLogRelTuple` among `(g, h, u)`. -/
theorem polyCommitCheats_tree_implies_dlogRel {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u P₁ : G)
    (a₀ : (Fin v → Bool) → F) (hP₁ : P₁ = vectorCommit g (a₀ ∘ e.symm)) (z : Fin v → F)
    (tr : PolyCommitTranscriptTree v F G) (hval : tr.ipa.ValidChallenges)
    (hcheat : ∀ (s : Bool) (p : Fin v → Fin 4),
      PolyCommitCheats e g h u P₁ a₀ z (tr.transcriptAt s p)) :
    (polyCommitCheatsExtract e a₀ z tr).Valid g h u := by
  have ⟨hv₁, hv₂⟩ := polyCommitOpen_transcriptTree_toValid e g h u P₁ z tr hval fun s p =>
    let ⟨out, hout, _⟩ := hcheat s p; ⟨out, hout⟩
  have hne : (tr.ipa.x₀ : F) ≠ (tr.ipa.x₀' : F) := fun h0 => hval.1 (Units.ext h0)
  obtain ⟨out0, hout0, hne_val⟩ := hcheat false (fun _ => 0)
  have h0 := ((polyCommitOpen_outputOn_iff e g h u ⟨P₁, z⟩ tr.val
    (tr.ipa.transcriptAt false (fun _ => 0)) out0).mp hout0).1
  rw [h0] at hne_val
  exact polyCommit_false_opening_implies_dlogRel e g h u P₁ a₀ hP₁ z tr.val hne_val
    tr.ipa.x₀.ne_zero tr.ipa.x₀'.ne_zero hne tr.ipa.tr₁.toIpaExtractTree
    tr.ipa.tr₂.toIpaExtractTree hv₁ hv₂

/-- A `(d + 1)`-branching transcript tree for `k` rounds of degree-`d` sum-check
(`iterSpec (fun _ => Sumcheck.roundSpec F) k`). -/
inductive SumcheckTranscriptTree (F : Type) [Semiring F] (d : ℕ) : ℕ → Type where
  /-- Base (`k = 0`): empty transcript. -/
  | zero : SumcheckTranscriptTree F d 0
  /-- Step (`k + 1`): prefix tree for rounds `0..k-1`, plus `(g, r)` at each prefix leaf. -/
  | succ {k : ℕ} (prev : SumcheckTranscriptTree F d k)
      (node : (Fin k → Fin (d + 1)) → Polynomial F × (Fin (d + 1) → F)) :
      SumcheckTranscriptTree F d (k + 1)

/-- Extract the concrete `Spec.Transcript` for branch `q : Fin k → Fin (d + 1)`. -/
@[expose] def SumcheckTranscriptTree.transcriptAt {F : Type} [Semiring F] {d : ℕ} :
    ∀ {k : ℕ}, SumcheckTranscriptTree F d k → (Fin k → Fin (d + 1)) →
      Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k)
  | 0, .zero, _ => ()
  | _ + 1, .succ prev node, q =>
      Spec.Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) _) (Sumcheck.roundSpec F)
        (prev.transcriptAt (Fin.init q))
        ((node (Fin.init q)).1, (node (Fin.init q)).2 (q (Fin.last _)), ())

/-- Computably extract the challenge vector along branch `q : Fin k → Fin (d + 1)` from a
`SumcheckTranscriptTree`. -/
@[expose] def SumcheckTranscriptTree.challengesAt {F : Type} [Semiring F] {d : ℕ} :
    ∀ {k : ℕ}, SumcheckTranscriptTree F d k → (Fin k → Fin (d + 1)) → (Fin k → F)
  | 0, .zero, _ => Fin.elim0
  | _ + 1, .succ prev node, q =>
      Fin.snoc (prev.challengesAt (Fin.init q)) ((node (Fin.init q)).2 (q (Fin.last _)))

private theorem SumcheckTranscriptTree.transcriptAt_succ {F : Type} [Semiring F] {d k : ℕ}
    (prev : SumcheckTranscriptTree F d k)
    (node : (Fin k → Fin (d + 1)) → Polynomial F × (Fin (d + 1) → F))
    (q : Fin (k + 1) → Fin (d + 1)) :
    (SumcheckTranscriptTree.succ prev node).transcriptAt q =
      Spec.Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k)
        (Sumcheck.roundSpec F) (prev.transcriptAt (Fin.init q))
        ((node (Fin.init q)).1, (node (Fin.init q)).2 (q (Fin.last k)), ()) :=
  rfl

theorem sumcheckRoundsVerifier_outputOn_challenges {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) :
    ∀ {k : ℕ} (c₀ : Sumcheck.Claim F 0) (tr : SumcheckTranscriptTree F d k)
      (q : Fin k → Fin (d + 1)) (c_k : Sumcheck.Claim F k),
      (sumcheckRoundsVerifier F d k).outputOn c₀ (tr.transcriptAt q) = some c_k →
      c_k.challenges = tr.challengesAt q
  | 0, _, .zero, _, _, _ => Subsingleton.elim _ _
  | k + 1, c₀, .succ prev node, q, c_k1, hsome => by
    rw [SumcheckTranscriptTree.transcriptAt_succ, sumcheckRoundsVerifier_succ_outputOn,
      Option.bind_eq_some_iff] at hsome
    obtain ⟨c_k, hprev, hstep⟩ := hsome
    split_ifs at hstep
    cases hstep
    dsimp [SumcheckTranscriptTree.challengesAt]
    rw [sumcheckRoundsVerifier_outputOn_challenges d c₀ prev (Fin.init q) c_k hprev]
    rfl

/-- Computably extract the challenge vector from a raw `k`-round sum-check transcript. -/
@[expose] def sumcheckTranscriptChallenges {F : Type} [Semiring F] :
    ∀ {k : ℕ}, Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k) → (Fin k → F)
  | 0, _ => Fin.elim0
  | k + 1, τ =>
      let sp := Spec.Transcript.split (iterSpec (fun _ => Sumcheck.roundSpec F) k)
        (Sumcheck.roundSpec F) τ
      Fin.snoc (sumcheckTranscriptChallenges sp.1) sp.2.2.1

private theorem transcript_append_split_local (s₁ s₂ : Spec) (τ : Spec.Transcript (s₁ ++ s₂)) :
    Spec.Transcript.append s₁ s₂ (Spec.Transcript.split s₁ s₂ τ).1
      (Spec.Transcript.split s₁ s₂ τ).2 = τ := by
  induction s₁ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Spec.Transcript.append, Spec.Transcript.split]
    exact congrArg (τ.1, ·) (ih τ.2)

/-- Any accepting `sumcheckRoundsVerifier` claim on `τ` has challenges equal to
`sumcheckTranscriptChallenges τ`. -/
theorem sumcheckRoundsVerifier_outputOn_transcriptChallenges {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) :
    ∀ {k : ℕ} (c₀ : Sumcheck.Claim F 0)
      (τ : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k))
      (c_k : Sumcheck.Claim F k),
      (sumcheckRoundsVerifier F d k).outputOn c₀ τ = some c_k →
      c_k.challenges = sumcheckTranscriptChallenges τ
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | k + 1, c₀, τ, c_k1, hsome => by
    let sp := Spec.Transcript.split (iterSpec (fun _ => Sumcheck.roundSpec F) k)
      (Sumcheck.roundSpec F) τ
    have hτ : τ = Spec.Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k)
        (Sumcheck.roundSpec F) sp.1 (sp.2.1, sp.2.2.1, ()) :=
      (transcript_append_split_local (iterSpec (fun _ => Sumcheck.roundSpec F) k)
        (Sumcheck.roundSpec F) τ).symm
    rw [hτ, sumcheckRoundsVerifier_succ_outputOn, Option.bind_eq_some_iff] at hsome
    obtain ⟨c_k, hprev, hstep⟩ := hsome
    split_ifs at hstep
    cases hstep
    dsimp only [sumcheckTranscriptChallenges]
    rw [sumcheckRoundsVerifier_outputOn_transcriptChallenges d c₀ sp.1 c_k hprev]

/-- Challenge injectivity predicate (`d + 1` distinct challenges at every node). -/
@[expose] def SumcheckTranscriptTree.DistinctChallenges {F : Type} [Semiring F] {d : ℕ} :
    ∀ {k : ℕ}, SumcheckTranscriptTree F d k → Prop
  | 0, .zero => True
  | _ + 1, .succ prev node => prev.DistinctChallenges ∧ ∀ q, Function.Injective (node q).2

private theorem natDegree_roundPoly_le_local {F : Type} [Field F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n)
    (r : Fin i → F) : (Sumcheck.roundPoly P r).natDegree ≤ d := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun b _ => ?_)
  let φ : Fin n → Polynomial F := fun j =>
    if hlt : j.val < i then Polynomial.C (r ⟨j.val, hlt⟩)
    else if heq : j.val = i then Polynomial.X
    else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0)
  change (MvPolynomial.aeval φ P).natDegree ≤ d
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun m hm => ?_)
  dsimp only [Function.comp_apply]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hsingle : ∀ j : Fin n, (φ j ^ m j).natDegree ≤
      if j.val = i then m j else 0 := by
    intro j
    by_cases hlt : j.val < i
    · have h0 : (φ j).natDegree = 0 := by
        dsimp only [φ]
        rw [show (if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩) else _) =
            Polynomial.C (r ⟨j.val, hlt⟩) by simp [hlt]]
        exact Polynomial.natDegree_C _
      have hne : j.val ≠ i := by omega
      rw [show (if j.val = i then m j else 0) = 0 by simp [hne]]
      exact Polynomial.natDegree_pow_le.trans (by rw [h0, mul_zero])
    · by_cases heq : j.val = i
      · have h1 : (φ j).natDegree ≤ 1 := by
          dsimp only [φ]
          have hsub : (if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
              else if h' : j.val = i then Polynomial.X
              else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0)) =
              Polynomial.X := by simp [heq]
          rw [hsub]
          exact Polynomial.natDegree_X_le
        rw [show (if j.val = i then m j else 0) = m j by simp [heq]]
        exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m j) h1)
      · have h0 : (φ j).natDegree = 0 := by
          dsimp only [φ]
          have hsub : (if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
              else if h' : j.val = i then Polynomial.X
              else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0)) =
              Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0) := by
            simp [hlt, heq]
          rw [hsub]
          exact Polynomial.natDegree_C _
        rw [show (if j.val = i then m j else 0) = 0 by simp [heq]]
        exact Polynomial.natDegree_pow_le.trans (by rw [h0, mul_zero])
  refine le_trans (Finset.sum_le_sum fun j _ => hsingle j) ?_
  have hsum_le : ∑ j : Fin n, (if j.val = i then m j else 0) ≤ m ⟨i, hi⟩ := by
    have hsplit : ∑ j : Fin n, (if j.val = i then m j else 0) =
        ∑ j : Fin n, (if j = (⟨i, hi⟩ : Fin n) then m j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.ext_iff]
    rw [hsplit, Finset.sum_ite_eq']
    simp
  exact le_trans hsum_le (le_trans (MvPolynomial.monomial_le_degreeOf ⟨i, hi⟩ hm) (hP ⟨i, hi⟩))

private theorem eval_roundPoly_eq_local {F : Type} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) {i : ℕ} (r : Fin i → F) (z : F) :
    (Sumcheck.roundPoly P r).eval z = Sumcheck.partialSum P (Fin.snoc r z) := by
  simp only [Sumcheck.roundPoly, Sumcheck.partialSum]
  change Polynomial.evalRingHom z (∑ b, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let φ : Fin n → Polynomial F := fun j =>
    if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
    else if h' : j.val = i then Polynomial.X
    else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0)
  have hring :
      (Polynomial.evalRingHom z).comp (MvPolynomial.aeval φ).toRingHom =
        (MvPolynomial.eval (Sumcheck.point (Fin.snoc r z) b) : MvPolynomial (Fin n) F →+* F) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp
    · simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, MvPolynomial.eval_X]
      dsimp only [φ, Sumcheck.point, Fin.snoc]
      by_cases hlt : j.val < i
      · have hlt' : j.val < i + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : j.val = i
        · have hlt' : j.val < i + 1 := by omega
          simp [heq]
        · have hlt' : ¬ j.val < i + 1 := by omega
          cases hb : b ⟨j.val - (i + 1), by omega⟩ <;> simp [hlt, heq, hlt', hb]
  exact RingHom.congr_fun hring P

private theorem roundPoly_eval_zero_add_one_local {F : Type} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) {i : ℕ} (hi : i < n) (r : Fin i → F) :
    (Sumcheck.roundPoly P r).eval 0 + (Sumcheck.roundPoly P r).eval 1 =
      Sumcheck.partialSum P r := by
  rw [eval_roundPoly_eq_local, eval_roundPoly_eq_local]
  simp only [Sumcheck.partialSum]
  let e : (Fin (n - i) → Bool) ≃ Bool × (Fin (n - (i + 1)) → Bool) :=
    { toFun := fun b =>
        (b ⟨0, by omega⟩, fun j => b ⟨j.val + 1, by omega⟩)
      invFun := fun cb j =>
        if h0 : j.val = 0 then cb.1 else cb.2 ⟨j.val - 1, by omega⟩
      left_inv := fun b => by
        funext j
        dsimp only
        split_ifs with h0
        · exact congrArg b (Fin.ext (by simp [h0]))
        · exact congrArg b (Fin.ext (by simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]))
      right_inv := fun ⟨c, b⟩ => by
        ext
        · simp
        · simp }
  conv_rhs =>
    rw [Fintype.sum_equiv e
      (fun b => MvPolynomial.eval (Sumcheck.point r b) P)
      (fun cb => MvPolynomial.eval (Sumcheck.point r (e.symm cb)) P)
      (fun b => by rw [e.symm_apply_apply])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b _ =>
      congrArg (fun x => MvPolynomial.eval x P) (funext fun j => ?_)
    dsimp only [Sumcheck.point, e, Fin.snoc]
    by_cases hlt : j.val < i
    · have hlt' : j.val < i + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : j.val = i
      · simp [heq]
      · have hlt' : ¬ j.val < i + 1 := by omega
        have hj0 : j.val - i ≠ 0 := by omega
        suffices (if b ⟨j.val - (i + 1), by omega⟩ = true then (1 : F) else 0) =
            if b ⟨j.val - i - 1, by omega⟩ = true then 1 else 0 by
          simpa [hlt, hlt', hj0] using this
        exact if_congr (iff_of_eq (congrArg (· = true) (congrArg b (Fin.ext (by dsimp; omega)))))
          rfl rfl
  · refine Finset.sum_congr rfl fun b _ =>
      congrArg (fun x => MvPolynomial.eval x P) (funext fun j => ?_)
    dsimp only [Sumcheck.point, e, Fin.snoc]
    by_cases hlt : j.val < i
    · have hlt' : j.val < i + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : j.val = i
      · simp [heq]
      · have hlt' : ¬ j.val < i + 1 := by omega
        have hj0 : j.val - i ≠ 0 := by omega
        suffices (if b ⟨j.val - (i + 1), by omega⟩ = true then (1 : F) else 0) =
            if b ⟨j.val - i - 1, by omega⟩ = true then 1 else 0 by
          simpa [hlt, hlt', hj0] using this
        exact if_congr (iff_of_eq (congrArg (· = true) (congrArg b (Fin.ext (by dsimp; omega)))))
          rfl rfl

private theorem sumcheckRoundsVerifier_tree_extract_aux {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (d n : ℕ) (P : MvPolynomial (Fin n) F) (hdeg : ∀ j, P.degreeOf j ≤ d)
    (c₀ : Sumcheck.Claim F 0) (hne : Sumcheck.partialSum P c₀.challenges ≠ c₀.value) :
    ∀ {k : ℕ} (_hk : k ≤ n) (tr : SumcheckTranscriptTree F d k),
      tr.DistinctChallenges →
      (∃ q : Fin k → Fin (d + 1),
        (sumcheckRoundsVerifier F d k).outputOn c₀ (tr.transcriptAt q) = none) ∨
      (∃ q : Fin k → Fin (d + 1), ∃ c_k : Sumcheck.Claim F k,
        (sumcheckRoundsVerifier F d k).outputOn c₀ (tr.transcriptAt q) = some c_k ∧
        Sumcheck.partialSum P c_k.challenges ≠ c_k.value)
  | 0, _, .zero, _ => by
    refine Or.inr ⟨Fin.elim0, c₀, ?_, hne⟩
    rw [SumcheckTranscriptTree.transcriptAt, sumcheckRoundsVerifier_zero_outputOn]
  | k + 1, hk, .succ prev node, hdist => by
    have hk_lt : k < n := hk
    have ih := sumcheckRoundsVerifier_tree_extract_aux d n P hdeg c₀ hne
      (Nat.le_of_lt hk_lt) prev hdist.1
    have hinit : ∀ (q : Fin k → Fin (d + 1)) (i : Fin (d + 1)),
        Fin.init (Fin.snoc (α := fun _ => Fin (d + 1)) q i) = q := by
      intro q i
      funext j
      simp [Fin.init, Fin.snoc, j.isLt]
    have hlast : ∀ (q : Fin k → Fin (d + 1)) (i : Fin (d + 1)),
        (Fin.snoc (α := fun _ => Fin (d + 1)) q i) (Fin.last k) = i := by
      intro q i
      simp [Fin.snoc]
    rcases ih with ⟨q, hnone⟩ | ⟨q, c_k, hsome, hne_k⟩
    · refine Or.inl ⟨Fin.snoc q 0, ?_⟩
      rw [SumcheckTranscriptTree.transcriptAt_succ, hinit q 0, hlast q 0,
        sumcheckRoundsVerifier_succ_outputOn, hnone]
      rfl
    · let g := (node q).1
      let r := (node q).2
      by_cases hacc_g : Sumcheck.accepts d c_k.value g
      · obtain ⟨hdeg_g, hsum_g⟩ := hacc_g
        let hon := Sumcheck.roundPoly P c_k.challenges
        have hdeg_hon : hon.natDegree ≤ d := natDegree_roundPoly_le_local hdeg hk_lt c_k.challenges
        have hsum_hon : hon.eval 0 + hon.eval 1 = Sumcheck.partialSum P c_k.challenges :=
          roundPoly_eval_zero_add_one_local P hk_lt c_k.challenges
        have hg_ne : g ≠ hon := by
          intro heq
          apply hne_k
          rw [← hsum_hon, ← hsum_g, heq]
        have hsub_ne : g - hon ≠ 0 := sub_ne_zero.mpr hg_ne
        have hdeg_sub : (g - hon).natDegree ≤ d :=
          le_trans (Polynomial.natDegree_sub_le g hon) (max_le hdeg_g hdeg_hon)
        have hex : ∃ i : Fin (d + 1), g.eval (r i) ≠ hon.eval (r i) := by
          by_contra hall
          push Not at hall
          have hroots : ∀ i : Fin (d + 1), r i ∈ (g - hon).roots := by
            intro i
            rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, hall i,
              sub_self]
          have hsub_set : Finset.univ.image r ⊆ (g - hon).roots.toFinset := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨i, _, rfl⟩ := hx
            rw [Multiset.mem_toFinset]
            exact hroots i
          have hcard1 : (Finset.univ.image r).card = d + 1 := by
            rw [Finset.card_image_of_injective _ (hdist.2 q), Finset.card_fin]
          have hcard2 : (g - hon).roots.toFinset.card ≤ (g - hon).natDegree :=
            le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' (g - hon))
          have hlt := le_trans (Finset.card_le_card hsub_set) (le_trans hcard2 hdeg_sub)
          omega
        obtain ⟨i, hi⟩ := hex
        refine Or.inr ⟨Fin.snoc q i, ⟨Fin.snoc c_k.challenges (r i), g.eval (r i)⟩, ?_, ?_⟩
        · rw [SumcheckTranscriptTree.transcriptAt_succ, hinit q i, hlast q i,
            sumcheckRoundsVerifier_succ_outputOn, hsome]
          dsimp only [Option.bind_some, g, r]
          split_ifs with hacc2
          · rfl
          · exact absurd ⟨hdeg_g, hsum_g⟩ hacc2
        · rw [← eval_roundPoly_eq_local P c_k.challenges (r i)]
          exact hi.symm
      · refine Or.inl ⟨Fin.snoc q 0, ?_⟩
        rw [SumcheckTranscriptTree.transcriptAt_succ, hinit q 0, hlast q 0,
          sumcheckRoundsVerifier_succ_outputOn, hsome]
        dsimp only [Option.bind_some]
        split_ifs with hacc2
        · exact absurd hacc2 hacc_g
        · rfl

/-- **Sum-check transcript-tree extraction**: for any polynomial `P` of individual degree at most
`d` with `partialSum P c₀.challenges ≠ c₀.value`, on any `(d + 1)`-branching
`SumcheckTranscriptTree` with distinct challenges at every node, not all leaves can accept with
`eval c_n.challenges P = c_n.value`. -/
theorem sumcheckRoundsVerifier_tree_extract {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d n : ℕ) (P : MvPolynomial (Fin n) F) (hdeg : ∀ j, P.degreeOf j ≤ d)
    (c₀ : Sumcheck.Claim F 0) (tr : SumcheckTranscriptTree F d n)
    (hdist : tr.DistinctChallenges)
    (hacc : ∀ q : Fin n → Fin (d + 1), ∃ c_n : Sumcheck.Claim F n,
      (sumcheckRoundsVerifier F d n).outputOn c₀ (tr.transcriptAt q) = some c_n ∧
      MvPolynomial.eval c_n.challenges P = c_n.value) :
    Sumcheck.partialSum P c₀.challenges = c₀.value := by
  by_contra hne
  rcases sumcheckRoundsVerifier_tree_extract_aux d n P hdeg c₀ hne le_rfl tr hdist with
      ⟨q, hnone⟩ | ⟨q, c_n, hsome, hne_n⟩
  · obtain ⟨c_n, h1, _⟩ := hacc q
    rw [hnone] at h1; cases h1
  · obtain ⟨c_n', h1, hev⟩ := hacc q
    rw [hsome, Option.some.injEq] at h1
    subst h1
    rw [Sumcheck.partialSum_self] at hne_n
    exact hne_n hev

end Papers.arxiv_2505_17623
