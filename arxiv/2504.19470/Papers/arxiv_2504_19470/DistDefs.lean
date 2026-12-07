module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs

/-!
# Distributional Oracle Definitions (Section 5)

This module defines Section 5 distributional oracles and their associated bounded-error and
polynomial-space complexity classes (`QMA^D`, `PQP^D`, `polyQCPH^D`, and `PSPACE^D`).

## Main definitions

* `Papers.arxiv_2504_19470.DistributionalOracle`: family of polynomially indexed distributions
  over classical oracles with length locality.
* `Papers.arxiv_2504_19470.PromiseQMAWithDistOracle`, `QMAWithDistOracle`: `QMA^D`.
* `Papers.arxiv_2504_19470.PromisePolyQCSigmaWithDistOracle`,
  `PromisePolyQCPHWithDistOracle`, `PolyQCPHWithDistOracle`: `polyQCPH^D`.
* `Papers.arxiv_2504_19470.PromiseQMASharedWitnessPerDrawWithDistOracle`,
  `PromisePQPPerDrawWithDistOracle`, `PromisePSPACEPerDrawWithDistOracle`,
  `PromisePSPACESingleDrawAvgWithDistOracle`, `PromisePQPWithDistOracle`, `PQPWithDistOracle`,
  `PromisePSPACEWithDistOracle`: per-draw, single-draw bounded-error, and averaged `QMA^D` /
  `PQP^D` / `PSPACE^D`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Finset

/-- A Section 5 distributional oracle: at each level `n`, a uniformly random index string
`r_n ∈ {0,1}^{indexBits n}` (polynomially long so the verifier can read it) selects a classical
oracle realization, with queries of length `L` depending only on levels `m ≤ L`. -/
structure DistributionalOracle where
  /-- Number of random index bits at level `n`. -/
  indexBits : ℕ → ℕ
  /-- Polynomial bound on index length so verifiers can read the sampled index. -/
  polyIndexBits : ∃ p : Polynomial ℕ, ∀ n, indexBits n ≤ p.eval n
  /-- Classical oracle realized from the family of sampled indices `r`. -/
  oracle : (∀ n, Fin (indexBits n) → Bool) → ClassicalOracle
  /-- Locality: any query `q` depends only on sampled indices at levels `m ≤ q.length`. -/
  local_dep : ∀ (r₁ r₂ : ∀ n, Fin (indexBits n) → Bool) (q : List Bool),
    (∀ m ≤ q.length, r₁ m = r₂ m) → oracle r₁ q = oracle r₂ q

namespace DistributionalOracle

/-- Extend a finite prefix of sampled indices `r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool`
by zeros above `M`. -/
@[expose] def extendPrefix (D : DistributionalOracle) (M : ℕ)
    (r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) :
    ∀ n, Fin (D.indexBits n) → Bool :=
  fun n => if h : n ≤ M then r ⟨n, Nat.lt_succ_of_le h⟩ else fun _ => false

theorem extendPrefix_of_le (D : DistributionalOracle) (M : ℕ)
    (r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) {n : ℕ} (h : n ≤ M) :
    D.extendPrefix M r n = r ⟨n, Nat.lt_succ_of_le h⟩ := by
  unfold extendPrefix
  exact show (if h' : n ≤ M then r ⟨n, Nat.lt_succ_of_le h'⟩
      else fun _ : Fin (D.indexBits n) => false) = r ⟨n, Nat.lt_succ_of_le h⟩ from
    dite_eq_left h

theorem extendPrefix_of_gt (D : DistributionalOracle) (M : ℕ)
    (r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) {n : ℕ} (h : M < n) :
    D.extendPrefix M r n = fun _ => false := by
  unfold extendPrefix
  exact show (if h' : n ≤ M then r ⟨n, Nat.lt_succ_of_le h'⟩
      else fun _ : Fin (D.indexBits n) => false) = (fun _ : Fin (D.indexBits n) => false) from
    dite_eq_right (Nat.not_le_of_gt h)

/-- Finite average of a real-valued observable over uniform random indices up to level `M`. -/
@[expose] noncomputable def expectUpTo (D : DistributionalOracle) (M : ℕ)
    (f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ) : ℝ :=
  (∑ r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool, f (D.extendPrefix M r)) /
    (Fintype.card (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) : ℝ)

theorem expectUpTo_eq_div (D : DistributionalOracle) (M : ℕ)
    (f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ) :
    D.expectUpTo M f =
      (∑ r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool, f (D.extendPrefix M r)) /
        (Fintype.card (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) : ℝ) :=
  rfl

theorem expectUpTo_nonneg (D : DistributionalOracle) (M : ℕ)
    {f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ} (hf : ∀ r, 0 ≤ f r) :
    0 ≤ D.expectUpTo M f := by
  rw [D.expectUpTo_eq_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

theorem expectUpTo_le_one (D : DistributionalOracle) (M : ℕ)
    {f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ} (hf : ∀ r, f r ≤ 1) :
    D.expectUpTo M f ≤ 1 := by
  unfold expectUpTo
  have hpos : (0 : ℝ) < (Fintype.card (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  calc ∑ r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool, f (D.extendPrefix M r)
      ≤ ∑ _r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => hf _
    _ = _ := by simp

/-- Expected acceptance probability of circuit family `F` relative to distributional oracle `D`. -/
@[expose] noncomputable def circuitAcceptProb (D : DistributionalOracle)
    (F : UniformUnitaryOracleCircuitFamily) (x : List Bool) : ℝ :=
  D.expectUpTo (F.width x.length) fun r =>
    F.acceptProb (classicalPhaseOracle (D.oracle r)) x

theorem circuitAcceptProb_eq_expectUpTo (D : DistributionalOracle)
    (F : UniformUnitaryOracleCircuitFamily) (x : List Bool) :
    D.circuitAcceptProb F x =
      D.expectUpTo (F.width x.length) fun r =>
        F.acceptProb (classicalPhaseOracle (D.oracle r)) x :=
  rfl

/-- Expected acceptance probability of a quantum verifier `V` on `(x, ψ)` relative to `D`. -/
@[expose] noncomputable def verifierAcceptProb (D : DistributionalOracle)
    (V : UniformUnitaryOracleVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) : ℝ :=
  D.expectUpTo (V.width x.length) fun r =>
    V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ

theorem verifierAcceptProb_eq_expectUpTo (D : DistributionalOracle)
    (V : UniformUnitaryOracleVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    D.verifierAcceptProb V x ψ =
      D.expectUpTo (V.width x.length) fun r =>
        V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ :=
  rfl

/-- Expected acceptance probability of a quantum verifier `V` on classical proof `w` relative to
distributional oracle `D`. -/
@[expose] noncomputable def classicalVerifierAcceptProb (D : DistributionalOracle)
    (V : UniformUnitaryOracleVerifierFamily) (x w : List Bool) : ℝ :=
  D.expectUpTo (V.width x.length) fun r =>
    V.classicalAcceptProb (classicalPhaseOracle (D.oracle r)) x w

theorem classicalVerifierAcceptProb_eq_expectUpTo (D : DistributionalOracle)
    (V : UniformUnitaryOracleVerifierFamily) (x w : List Bool) :
    D.classicalVerifierAcceptProb V x w =
      D.expectUpTo (V.width x.length) fun r =>
        V.classicalAcceptProb (classicalPhaseOracle (D.oracle r)) x w :=
  rfl

end DistributionalOracle

/-- `QMA^D` relative to a distributional oracle `D`: the quantum witness depends on `D` (not on
the sampled index `r`), and expected acceptance probability over `r` is `≥ 2/3` vs `≤ 1/3`. -/
@[expose] def PromiseQMAWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    (∀ x ∈ L.yes, ∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧
      (2 : ℝ) / 3 ≤ D.verifierAcceptProb V x ψ) ∧
    (∀ x ∈ L.no, ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
      D.verifierAcceptProb V x ψ ≤ 1 / 3)}

/-- Decision-language `QMA^D`. -/
@[expose] def QMAWithDistOracle (D : DistributionalOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQMAWithDistOracle D}

/-- `polyQCΣ_i^D`: `n^i` alternating classical proofs (independent of sampled `r`). -/
@[expose] def PromisePolyQCSigmaWithDistOracle (D : DistributionalOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
    (∀ n, V.witnessLength n = n ^ i * p.eval n) ∧
    (∀ x ∈ L.yes, Alternation true (List.replicate (x.length ^ i) (p.eval x.length))
      (fun w => (2 : ℝ) / 3 ≤ D.classicalVerifierAcceptProb V x w)) ∧
    (∀ x ∈ L.no, Alternation false (List.replicate (x.length ^ i) (p.eval x.length))
      (fun w => D.classicalVerifierAcceptProb V x w ≤ 1 / 3))}

/-- `polyQCPH^D = ⋃_i polyQCΣ_i^D`. -/
@[expose] def PromisePolyQCPHWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  ⋃ i : ℕ, PromisePolyQCSigmaWithDistOracle D i

theorem mem_PromisePolyQCPHWithDistOracle_iff {D : DistributionalOracle}
    {L : PromiseProblem (List Bool)} :
    L ∈ PromisePolyQCPHWithDistOracle D ↔ ∃ i : ℕ, L ∈ PromisePolyQCSigmaWithDistOracle D i :=
  Set.mem_iUnion

/-- Decision-language `polyQCPH^D`. -/
@[expose] def PolyQCPHWithDistOracle (D : DistributionalOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePolyQCPHWithDistOracle D}

theorem mem_PolyQCPHWithDistOracle_iff {D : DistributionalOracle} {A : Set (List Bool)} :
    A ∈ PolyQCPHWithDistOracle D ↔ PromiseProblem.ofSet A ∈ PromisePolyQCPHWithDistOracle D :=
  Iff.rfl

/-- Per-draw `QMA^D` with a single `r`-independent quantum witness `ψ` (matching Section 5's
prover model where the witness cannot depend on the sampled index `r`). -/
@[expose] def PromiseQMASharedWitnessPerDrawWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    (∀ x ∈ L.yes, ∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧
      ∀ r, (2 : ℝ) / 3 ≤ V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ) ∧
    (∀ x ∈ L.no, ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
      ∀ r, V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ ≤ 1 / 3)}

/-- Per-draw `PQP^D`: a single uniform circuit decides `L` with `PQP` bounds for every realization
`D.oracle r` of the distributional oracle. -/
@[expose] def PromisePQPPerDrawWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily),
    ∀ r,
      (∀ x ∈ L.yes, (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ (q.eval x.length) ≤
        V.acceptProb (classicalPhaseOracle (D.oracle r)) x) ∧
      (∀ x ∈ L.no, V.acceptProb (classicalPhaseOracle (D.oracle r)) x ≤ 1 / 2)}

/-- Per-draw `PSPACE^D`: a single polynomial-space machine decides `L` for every realization
`D.oracle r`. -/
@[expose] def PromisePSPACEPerDrawWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ M : OracleSpaceMachine, ∀ r,
    (∀ x ∈ L.yes, M.run (D.oracle r) x = some true) ∧
    (∀ x ∈ L.no, M.run (D.oracle r) x = some false)}

/-- Single-draw bounded-error `PSPACE^D`: a single polynomial-space machine halting on every draw
`D.oracle r` whose `r`-averaged acceptance probability is `≥ 2/3` on YES and `≤ 1/3` on NO. -/
@[expose] def PromisePSPACESingleDrawAvgWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ M : OracleSpaceMachine,
    (∀ x ∈ L.yes ∪ L.no, ∀ r, (M.run (D.oracle r) x).isSome) ∧
    (∀ x ∈ L.yes, (2 : ℝ) / 3 ≤ D.expectUpTo (M.space x.length) fun r =>
      if M.run (D.oracle r) x = some true then 1 else 0) ∧
    (∀ x ∈ L.no, (D.expectUpTo (M.space x.length) fun r =>
      if M.run (D.oracle r) x = some true then (1 : ℝ) else 0) ≤ 1 / 3)}

/-- Decision-language single-draw bounded-error `PSPACE^D`. -/
@[expose] def PSPACESingleDrawAvgWithDistOracle (D : DistributionalOracle) :
    Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePSPACESingleDrawAvgWithDistOracle D}

/-- Averaged `PQP^D`: acceptance probability averaged over sampled indices `r` satisfies the `PQP`
bounds `≥ 1/2 + 2^{-q(n)}` vs `≤ 1/2`. -/
@[expose] def PromisePQPWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily),
    (∀ x ∈ L.yes, (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ (q.eval x.length) ≤ D.circuitAcceptProb V x) ∧
    (∀ x ∈ L.no, D.circuitAcceptProb V x ≤ 1 / 2)}

/-- Decision-language averaged `PQP^D`. -/
@[expose] def PQPWithDistOracle (D : DistributionalOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePQPWithDistOracle D}

/-- Parse a unary prefix `1^k 0 rest` returning `(k, rest)`. -/
private def parseUnaryPrefix : List Bool → ℕ × List Bool
  | true :: rest =>
    let p := parseUnaryPrefix rest
    (p.1 + 1, p.2)
  | false :: rest => (0, rest)
  | [] => (0, [])

/-- Parse `k` length-prefixed bit blocks from a bit list. -/
private def parseBitBlocks : ℕ → List Bool → List (List Bool) × List Bool
  | 0, rest => ([], rest)
  | k + 1, rest =>
    let p := parseUnaryPrefix rest
    let rest' := parseBitBlocks k (p.2.drop p.1)
    (p.2.take p.1 :: rest'.1, rest'.2)

/-- Encode an indexed query `(M, blocks, q)` in the format read by `indexedDistOracle`. -/
@[expose] def encIndexedDistQuery (M : ℕ) (blocks : List (List Bool)) (q : List Bool) : List Bool :=
  List.replicate M true ++ false ::
    (blocks.flatMap fun b => List.replicate b.length true ++ false :: b) ++ q

theorem encIndexedDistQuery_eq_append (M : ℕ) (blocks : List (List Bool)) (q : List Bool) :
    encIndexedDistQuery M blocks q =
      List.replicate M true ++ false ::
        (blocks.flatMap fun b => List.replicate b.length true ++ false :: b) ++ q :=
  rfl

/-- Classical oracle giving indexed access `(M, r_0, …, r_M, q) ↦ D.oracle r q`. -/
def indexedDistOracle (D : DistributionalOracle) : ClassicalOracle := fun s =>
  let p0 := parseUnaryPrefix s
  let p1 := parseBitBlocks (p0.1 + 1) p0.2
  D.oracle (fun n => fun i => (p1.1.getD n []).getD i.1 false) p1.2

private theorem parseUnaryPrefix_replicate (k : ℕ) (rest : List Bool) :
    parseUnaryPrefix (List.replicate k true ++ false :: rest) = (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, parseUnaryPrefix, ih]

private theorem parseBitBlocks_flatMap (blocks : List (List Bool)) (q : List Bool) :
    parseBitBlocks blocks.length
      ((blocks.flatMap fun b => List.replicate b.length true ++ false :: b) ++ q) =
      (blocks, q) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.cons_append,
      parseBitBlocks, parseUnaryPrefix_replicate, List.take_left, List.drop_left, ih]

theorem indexedDistOracle_enc (D : DistributionalOracle) (M : ℕ) (blocks : List (List Bool))
    (hbl : blocks.length = M + 1) (q : List Bool) :
    indexedDistOracle D (encIndexedDistQuery M blocks q) =
      D.oracle (fun n i => (blocks.getD n []).getD i.1 false) q := by
  unfold indexedDistOracle encIndexedDistQuery
  dsimp only
  have hpair :
      parseBitBlocks
          ((parseUnaryPrefix (List.replicate M true ++ false ::
            (blocks.flatMap fun b => List.replicate b.length true ++ false :: b) ++ q)).1 + 1)
          (parseUnaryPrefix (List.replicate M true ++ false ::
            (blocks.flatMap fun b => List.replicate b.length true ++ false :: b) ++ q)).2 =
        (blocks, q) := by
    rw [List.append_assoc, List.cons_append, parseUnaryPrefix_replicate, ← hbl,
      parseBitBlocks_flatMap]
  exact congrArg
    (fun p : List (List Bool) × List Bool =>
      D.oracle (fun n i => (p.1.getD n []).getD i.1 false) p.2)
    hpair

/-- `PSPACE^D` with indexed access to the distributional oracle (allowing summation over sampled
indices `r` in polynomial space). -/
@[expose] def PromisePSPACEWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  PromisePSPACEWithOracle (indexedDistOracle D)

end Papers.arxiv_2504_19470
