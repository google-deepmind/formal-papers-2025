module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.StabilizerCheck
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ParameterizedCircuit
public import PaperLib.LinearAlgebra.QuantumInformation.IsingQaoaExpectation
public import PaperLib.LinearAlgebra.QuantumInformation.SingleQubitStabilizer
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# MBQC Graph-Code Encoding, Algorithm 3, Logical Operators, and Appendix A

Formalization of Section 5 (`revised4_arxiv.tex:1254-1339`) and Appendix A
(`revised4_arxiv.tex:2089-2164`) of `arXiv:2501.12072v4` under standard Lean axioms:
1. Graph-message parity-check matrices `graphMessageHX` and `graphMessageHZ`, symplectic
   self-orthogonality, row linear independence, and single-message specializations.
2. Parity-check Gaussian elimination `eliminateLastColHX` / `eliminateLastColHZ`, pivot search
   `firstPivot?` (`firstPivot?_def`, `firstPivot?_eq_one`), the iterated `k`-message `algorithm1`
   formalizing Algorithm 3 (Appendix A.1, `revised4_arxiv.tex:2130-2162`) with invariants, and
   the single-message specialization `encodeSingleMessageHX` / `encodeSingleMessageHZ`.
3. Logical operators `mbqcLogicalZ` and `mbqcLogicalX`, stabilizer commutation, mutual
   anticommutation, non-membership in the stabilizer subgroup, and
   `stabilizerMinDist_le_msgDegree`.
4. Hilbert-space `graphState` built on the canonical `QuantumInformation.czOp`,
   `QuantumInformation.plusState`, `binaryProjectorOp`, and `SingleQubitStabilizer` carriers,
   the graph-state stabilizer eigenvalue equations, the controlled-Z decomposition
   (`appendixA_cz_equation`), state evolution (`appendixA_state_evolution`), refutation of the
   literal `/ 2` normalization formula (`revised4_arxiv.tex:2119`,
   `appendixA_literal_half_not_normalized`), and the repaired X-basis expansion
   (`appendixA_hadamard_x_expansion`).
-/

public section

namespace Papers.arxiv_2501_12072

open scoped Matrix InnerProductSpace
open QuantumCode QuantumInformation PaperLib.QuantumInformation

/-! ## Section 1: Graph-Message Parity-Check Matrices -/

/-- The X-block `[I_n : 0_{n × k}]` of the `(n + k)`-qubit graph-message parity-check matrix. -/
@[nolint defsWithUnderscore]
def graphMessageHX (n k : ℕ) : Matrix (Fin n) (Fin (n + k)) (ZMod 2) :=
  Matrix.of fun i j ↦
    Fin.addCases (fun j' : Fin n ↦ if i = j' then (1 : ZMod 2) else 0) (fun _ : Fin k ↦ 0) j

theorem graphMessageHX_def (n k : ℕ) :
    graphMessageHX n k = Matrix.of fun i j ↦
      Fin.addCases (fun j' : Fin n ↦ if i = j' then (1 : ZMod 2) else 0)
        (fun _ : Fin k ↦ 0) j := by
  rfl

@[simp]
theorem graphMessageHX_castAdd (n k : ℕ) (i j : Fin n) :
    graphMessageHX n k i (Fin.castAdd k j) = if i = j then 1 else 0 := by
  simp [graphMessageHX]

@[simp]
theorem graphMessageHX_natAdd (n k : ℕ) (i : Fin n) (j : Fin k) :
    graphMessageHX n k i (Fin.natAdd n j) = 0 := by
  simp [graphMessageHX]

/-- The Z-block `[A_cc : A_cm]` of the `(n + k)`-qubit graph-message parity-check matrix. -/
@[nolint defsWithUnderscore]
def graphMessageHZ {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) : Matrix (Fin n) (Fin (n + k)) (ZMod 2) :=
  Matrix.of fun i j ↦
    Fin.addCases (fun j' : Fin n ↦ G.adjMatrix (ZMod 2) i j') (fun j' : Fin k ↦ Acm i j') j

theorem graphMessageHZ_def {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) :
    graphMessageHZ G Acm = Matrix.of fun i j ↦
      Fin.addCases (fun j' : Fin n ↦ G.adjMatrix (ZMod 2) i j')
        (fun j' : Fin k ↦ Acm i j') j := by
  rfl

@[simp]
theorem graphMessageHZ_castAdd {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) (i j : Fin n) :
    graphMessageHZ G Acm i (Fin.castAdd k j) = G.adjMatrix (ZMod 2) i j := by
  simp [graphMessageHZ]

@[simp]
theorem graphMessageHZ_natAdd {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) (i : Fin n) (j : Fin k) :
    graphMessageHZ G Acm i (Fin.natAdd n j) = Acm i j := by
  simp [graphMessageHZ]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isSymplecticCheckPair_graphMessage {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) :
    IsSymplecticCheckPair (graphMessageHX n k) (graphMessageHZ G Acm) := by
  rw [isSymplecticCheckPair_iff_symplecticPairing]
  intro i j
  simp only [symplecticPairing_def, dotProduct, Matrix.row_apply, Fin.sum_univ_add,
    graphMessageHX_castAdd, graphMessageHX_natAdd, graphMessageHZ_castAdd,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ite_mul, one_mul, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsym : G.adjMatrix (ZMod 2) j i = G.adjMatrix (ZMod 2) i j := by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [hsym]
  exact zmod2_add_self _

theorem linearIndependent_graphMessage {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) :
    LinearIndependent (ZMod 2)
      (fun i : Fin n ↦ ((graphMessageHX n k).row i, (graphMessageHZ G Acm).row i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hfst := congrArg (fun p : (Fin (n + k) → ZMod 2) × (Fin (n + k) → ZMod 2) ↦
    p.1 (Fin.castAdd k j)) hg
  simpa [Prod.fst_sum, Finset.sum_apply, Matrix.row_apply, graphMessageHX_castAdd] using hfst

/-- Single-message specialization (`k = 1`) of `graphMessageHX`. -/
@[nolint defsWithUnderscore]
def singleMsgHX (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) (ZMod 2) := graphMessageHX n 1

theorem singleMsgHX_def (n : ℕ) : singleMsgHX n = graphMessageHX n 1 := by rfl

@[simp]
theorem singleMsgHX_castSucc (n : ℕ) (i j : Fin n) :
    singleMsgHX n i j.castSucc = if i = j then 1 else 0 := by
  simp [singleMsgHX, Fin.castSucc]

@[simp]
theorem singleMsgHX_last (n : ℕ) (i : Fin n) : singleMsgHX n i (Fin.last n) = 0 := by
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp]
  exact graphMessageHX_natAdd n 1 i 0

/-- Single-message specialization (`k = 1`) of `graphMessageHZ`. -/
@[nolint defsWithUnderscore]
def singleMsgHZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) : Matrix (Fin n) (Fin (n + 1)) (ZMod 2) :=
  graphMessageHZ G (Matrix.of fun i _ ↦ cm i)

theorem singleMsgHZ_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) :
    singleMsgHZ G cm = graphMessageHZ G (Matrix.of fun i _ ↦ cm i) := by rfl

@[simp]
theorem singleMsgHZ_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (i j : Fin n) :
    singleMsgHZ G cm i j.castSucc = G.adjMatrix (ZMod 2) i j := by
  simp [singleMsgHZ, Fin.castSucc]

@[simp]
theorem singleMsgHZ_last {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (i : Fin n) : singleMsgHZ G cm i (Fin.last n) = cm i := by
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp]
  simp [singleMsgHZ]

theorem isSymplecticCheckPair_singleMsg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) : IsSymplecticCheckPair (singleMsgHX n) (singleMsgHZ G cm) :=
  isSymplecticCheckPair_graphMessage G _

theorem linearIndependent_singleMsg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) :
    LinearIndependent (ZMod 2)
      (fun i : Fin n ↦ ((singleMsgHX n).row i, (singleMsgHZ G cm).row i)) :=
  linearIndependent_graphMessage G _

/-! ## Section 2: Algorithm 3 and Algebraic Invariants -/

/-- Returns the first row index `i` with `v i = 1`, matching the pivot search loop. -/
@[nolint defsWithUnderscore]
def firstPivot? {r : ℕ} (v : Fin r → ZMod 2) : Option (Fin r) :=
  (List.finRange r).find? fun i ↦ decide (v i = 1)

theorem firstPivot?_def {r : ℕ} (v : Fin r → ZMod 2) :
    firstPivot? v = (List.finRange r).find? fun i ↦ decide (v i = 1) := by rfl

theorem firstPivot?_eq_one {r : ℕ} {v : Fin r → ZMod 2} {p : Fin r}
    (hp : firstPivot? v = some p) : v p = 1 := by
  simpa using List.find?_some hp

theorem exists_firstPivot?_of_exists {r : ℕ} {v : Fin r → ZMod 2} (h : ∃ i : Fin r, v i = 1) :
    ∃ p : Fin r, firstPivot? v = some p ∧ v p = 1 := by
  cases hp : firstPivot? v with
  | some p => exact ⟨p, rfl, firstPivot?_eq_one hp⟩
  | none =>
    obtain ⟨i, hi⟩ := h
    rw [firstPivot?_def, List.find?_eq_none] at hp
    exact absurd hi (by simpa using hp i (List.mem_finRange i))

/-- Single elimination step on the X-block: add pivot row `p` modulo 2 to rows with `1` in the
last Z-column, then drop row `p` and the last column. -/
@[nolint defsWithUnderscore]
def eliminateLastColHX {r c : ℕ} (HX HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  Matrix.of fun i j ↦
    HX (p.succAbove i) j.castSucc + HZ (p.succAbove i) (Fin.last c) * HX p j.castSucc

@[simp]
theorem eliminateLastColHX_apply {r c : ℕ} (HX HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) (i : Fin r) (j : Fin c) :
    eliminateLastColHX HX HZ p i j =
      HX (p.succAbove i) j.castSucc + HZ (p.succAbove i) (Fin.last c) * HX p j.castSucc := by rfl

theorem eliminateLastColHX_apply_ite {r c : ℕ}
    (HX HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) (i : Fin r) (j : Fin c) :
    eliminateLastColHX HX HZ p i j =
      if HZ (p.succAbove i) (Fin.last c) = 1 then
        HX (p.succAbove i) j.castSucc + HX p j.castSucc
      else HX (p.succAbove i) j.castSucc := by
  rcases zmod2_eq_zero_or_one (HZ (p.succAbove i) (Fin.last c)) with h | h <;>
    simp [eliminateLastColHX_apply, h]

/-- Single elimination step on the Z-block: add pivot row `p` modulo 2 to rows with `1` in the
last Z-column, then drop row `p` and the last column. -/
@[nolint defsWithUnderscore]
def eliminateLastColHZ {r c : ℕ} (HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  Matrix.of fun i j ↦
    HZ (p.succAbove i) j.castSucc + HZ (p.succAbove i) (Fin.last c) * HZ p j.castSucc

@[simp]
theorem eliminateLastColHZ_apply {r c : ℕ} (HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) (i : Fin r) (j : Fin c) :
    eliminateLastColHZ HZ p i j =
      HZ (p.succAbove i) j.castSucc + HZ (p.succAbove i) (Fin.last c) * HZ p j.castSucc := by rfl

theorem eliminateLastColHZ_apply_ite {r c : ℕ}
    (HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2))
    (p : Fin (r + 1)) (i : Fin r) (j : Fin c) :
    eliminateLastColHZ HZ p i j =
      if HZ (p.succAbove i) (Fin.last c) = 1 then
        HZ (p.succAbove i) j.castSucc + HZ p j.castSucc
      else HZ (p.succAbove i) j.castSucc := by
  rcases zmod2_eq_zero_or_one (HZ (p.succAbove i) (Fin.last c)) with h | h <;>
    simp [eliminateLastColHZ_apply, h]

private theorem symplecticPairing_add_left {ι : Type*} [Fintype ι]
    (a₁ b₁ a₂ b₂ a' b' : ι → ZMod 2) :
    symplecticPairing (a₁ + a₂) (b₁ + b₂) a' b' =
      symplecticPairing a₁ b₁ a' b' + symplecticPairing a₂ b₂ a' b' := by
  simp only [symplecticPairing_def, add_dotProduct]; ring

private theorem symplecticPairing_smul_left {ι : Type*} [Fintype ι]
    (s : ZMod 2) (a b a' b' : ι → ZMod 2) :
    symplecticPairing (s • a) (s • b) a' b' = s * symplecticPairing a b a' b' := by
  simp only [symplecticPairing_def, smul_dotProduct, smul_eq_mul]; ring

private theorem symplecticPairing_add_right {ι : Type*} [Fintype ι]
    (a b a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    symplecticPairing a b (a₁ + a₂) (b₁ + b₂) =
      symplecticPairing a b a₁ b₁ + symplecticPairing a b a₂ b₂ := by
  simp only [symplecticPairing_def, dotProduct_add]; ring

private theorem symplecticPairing_smul_right {ι : Type*} [Fintype ι]
    (s : ZMod 2) (a b a' b' : ι → ZMod 2) :
    symplecticPairing a b (s • a') (s • b') = s * symplecticPairing a b a' b' := by
  simp only [symplecticPairing_def, dotProduct_smul, smul_eq_mul]; ring

theorem isSymplecticCheckPair_eliminateLastCol {r c : ℕ}
    {HX HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2)} {p : Fin (r + 1)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hXlast : ∀ i : Fin (r + 1), HX i (Fin.last c) = 0)
    (hp : HZ p (Fin.last c) = 1) :
    IsSymplecticCheckPair (eliminateLastColHX HX HZ p) (eliminateLastColHZ HZ p) := by
  rw [isSymplecticCheckPair_iff_symplecticPairing] at hsymp ⊢
  intro i j
  let rx : Fin r → Fin (c + 1) → ZMod 2 := fun u ↦
    HX.row (p.succAbove u) + HZ (p.succAbove u) (Fin.last c) • HX.row p
  let rz : Fin r → Fin (c + 1) → ZMod 2 := fun u ↦
    HZ.row (p.succAbove u) + HZ (p.succAbove u) (Fin.last c) • HZ.row p
  have hrx_last : ∀ u : Fin r, rx u (Fin.last c) = 0 := fun u ↦ by simp [rx, hXlast]
  have hrz_last : ∀ u : Fin r, rz u (Fin.last c) = 0 := fun u ↦ by
    simp [rz, hp, zmod2_add_self]
  have hfull : symplecticPairing (rx i) (rz i) (rx j) (rz j) = 0 := by
    simp only [rx, rz, symplecticPairing_add_left, symplecticPairing_smul_left,
      symplecticPairing_add_right, symplecticPairing_smul_right, hsymp, mul_zero, add_zero]
  have hsplit : symplecticPairing (rx i) (rz i) (rx j) (rz j) =
      symplecticPairing ((eliminateLastColHX HX HZ p).row i) ((eliminateLastColHZ HZ p).row i)
        ((eliminateLastColHX HX HZ p).row j) ((eliminateLastColHZ HZ p).row j) := by
    simp only [symplecticPairing_def, dotProduct, Fin.sum_univ_castSucc, hrx_last, hrz_last,
      mul_zero, add_zero]
    rfl
  rw [← hsplit]
  exact hfull

theorem linearIndependent_eliminateLastCol {r c : ℕ}
    {HX HZ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2)} {p : Fin (r + 1)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin (r + 1) ↦ (HX.row i, HZ.row i)))
    (hXlast : ∀ i : Fin (r + 1), HX i (Fin.last c) = 0)
    (hp : HZ p (Fin.last c) = 1) :
    LinearIndependent (ZMod 2) (fun i : Fin r ↦
      ((eliminateLastColHX HX HZ p).row i, (eliminateLastColHZ HZ p).row i)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  let f : Fin (r + 1) → ZMod 2 :=
    p.insertNth (∑ i : Fin r, g i * HZ (p.succAbove i) (Fin.last c)) g
  have hsum : ∑ k : Fin (r + 1), f k • (HX.row k, HZ.row k) = 0 := by
    rw [Fin.sum_univ_succAbove _ p]
    simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ext q
    · refine Fin.lastCases ?_ (fun j ↦ ?_) q
      · simp [Prod.fst_sum, hXlast]
      · have hgj := congrArg (fun v : (Fin c → ZMod 2) × (Fin c → ZMod 2) ↦ v.1 j) hg
        simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Matrix.row_apply, eliminateLastColHX_apply, Prod.fst_zero, Pi.zero_apply] at hgj
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Prod.fst_zero, Pi.zero_apply]
        rw [Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
        simpa [mul_add, mul_assoc] using hgj
    · refine Fin.lastCases ?_ (fun j ↦ ?_) q
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.row_apply, hp, mul_one, Prod.snd_zero, Pi.zero_apply]
        exact zmod2_add_self _
      · have hgj := congrArg (fun v : (Fin c → ZMod 2) × (Fin c → ZMod 2) ↦ v.2 j) hg
        simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Matrix.row_apply, eliminateLastColHZ_apply, Prod.snd_zero, Pi.zero_apply] at hgj
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Prod.snd_zero, Pi.zero_apply]
        rw [Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
        simpa [mul_add, mul_assoc] using hgj
  intro i
  simpa [f] using hli f hsum (p.succAbove i)

/-- Recursive elimination of `m` trailing message qubits from right to left. -/
@[nolint defsWithUnderscore]
def algorithm1Aux {n : ℕ} : ∀ (r m : ℕ),
    Matrix (Fin (r + m)) (Fin (n + m)) (ZMod 2) →
    Matrix (Fin (r + m)) (Fin (n + m)) (ZMod 2) →
    Option (Matrix (Fin r) (Fin n) (ZMod 2) × Matrix (Fin r) (Fin n) (ZMod 2))
  | _, 0, HX, HZ => some (HX, HZ)
  | r, m + 1, HX, HZ =>
    match firstPivot? (fun i ↦ HZ i (Fin.last (n + m))) with
    | none => none
    | some p => algorithm1Aux r m (eliminateLastColHX HX HZ p) (eliminateLastColHZ HZ p)

@[simp]
theorem algorithm1Aux_zero {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)) :
    algorithm1Aux r 0 HX HZ = some (HX, HZ) := by rfl

/-- Iterated parity-check elimination transforming an `n × 2(n + k)` graph-message check pair
into an `(n - k) × 2n` stabilizer parity-check pair. -/
@[nolint defsWithUnderscore]
def algorithm1 {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) :
    Option (Matrix (Fin (n - k)) (Fin n) (ZMod 2) × Matrix (Fin (n - k)) (Fin n) (ZMod 2)) :=
  let e : Fin (n - k + k) ≃ Fin n := finCongr (Nat.sub_add_cancel hk)
  algorithm1Aux (n - k) k ((graphMessageHX n k).submatrix e id)
    ((graphMessageHZ G Acm).submatrix e id)

theorem algorithm1_def {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2)) :
    algorithm1 hk G Acm =
      algorithm1Aux (n - k) k
        ((graphMessageHX n k).submatrix (finCongr (Nat.sub_add_cancel hk)) id)
        ((graphMessageHZ G Acm).submatrix (finCongr (Nat.sub_add_cancel hk)) id) := by rfl

theorem algorithm1Aux_invariants {n : ℕ} : ∀ (r m : ℕ)
    {HX HZ : Matrix (Fin (r + m)) (Fin (n + m)) (ZMod 2)}
    {HXout HZout : Matrix (Fin r) (Fin n) (ZMod 2)},
    IsSymplecticCheckPair HX HZ →
    LinearIndependent (ZMod 2) (fun i : Fin (r + m) ↦ (HX.row i, HZ.row i)) →
    (∀ (i : Fin (r + m)) (j : Fin m), HX i (Fin.natAdd n j) = 0) →
    algorithm1Aux r m HX HZ = some (HXout, HZout) →
    IsSymplecticCheckPair HXout HZout ∧
      LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HXout.row i, HZout.row i))
  | _, 0, _, _, _, _, hsymp, hli, _, hout => by
    simp only [algorithm1Aux_zero, Option.some.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨rfl, rfl⟩
    exact ⟨hsymp, hli⟩
  | r, m + 1, HX, HZ, _, _, hsymp, hli, hXmsg, hout => by
    simp only [algorithm1Aux] at hout
    cases hp : firstPivot? (fun i ↦ HZ i (Fin.last (n + m))) with
    | none => simp [hp] at hout
    | some p =>
      simp only [hp] at hout
      have hp1 : HZ p (Fin.last (n + m)) = 1 :=
        firstPivot?_eq_one (v := fun i ↦ HZ i (Fin.last (n + m))) hp
      have hXlast : ∀ i : Fin (r + (m + 1)), HX i (Fin.last (n + m)) = 0 := fun i ↦ by
        rw [show Fin.last (n + m) = Fin.natAdd n (Fin.last m) by ext; simp]
        exact hXmsg i (Fin.last m)
      have hXmsg' : ∀ (i : Fin (r + m)) (j : Fin m),
          eliminateLastColHX HX HZ p i (Fin.natAdd n j) = 0 := fun i j ↦ by
        rw [eliminateLastColHX_apply,
          show (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc by ext; simp]
        simp [hXmsg]
      exact algorithm1Aux_invariants r m
        (isSymplecticCheckPair_eliminateLastCol hsymp hXlast hp1)
        (linearIndependent_eliminateLastCol hli hXlast hp1)
        hXmsg' hout

theorem algorithm1_sound {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Acm : Matrix (Fin n) (Fin k) (ZMod 2))
    {HXout HZout : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    (hout : algorithm1 hk G Acm = some (HXout, HZout)) :
    IsSymplecticCheckPair HXout HZout ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n - k) ↦ (HXout.row i, HZout.row i)) ∧
      IsStabilizerSubgroup (checkStabilizerSubgroup HXout HZout) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HXout HZout)) = 2 ^ k := by
  let e : Fin (n - k + k) ≃ Fin n := finCongr (Nat.sub_add_cancel hk)
  have hsymp0 : IsSymplecticCheckPair ((graphMessageHX n k).submatrix e id)
      ((graphMessageHZ G Acm).submatrix e id) := by
    rw [isSymplecticCheckPair_iff_symplecticPairing]
    intro i j
    exact (isSymplecticCheckPair_iff_symplecticPairing _ _).mp
      (isSymplecticCheckPair_graphMessage G Acm) (e i) (e j)
  have hli0 : LinearIndependent (ZMod 2) (fun i : Fin (n - k + k) ↦
      (((graphMessageHX n k).submatrix e id).row i,
        ((graphMessageHZ G Acm).submatrix e id).row i)) :=
    (linearIndependent_graphMessage G Acm).comp e e.injective
  have ⟨hsymp, hli⟩ := algorithm1Aux_invariants (n - k) k hsymp0 hli0
    (fun i j ↦ graphMessageHX_natAdd n k (e i) j) hout
  refine ⟨hsymp, hli, isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli, ?_⟩
  have hfr := finrank_stabilizerCodespace_checkStabilizerSubgroup hsymp hli (by simp)
  simpa [Nat.sub_sub_self hk] using hfr

/-- Order-preserving bijection from `Fin (n - 1)` onto the indices of `Fin n` other than `piv`. -/
@[nolint defsWithUnderscore]
def skipPivot {n : ℕ} (piv : Fin n) (i : Fin (n - 1)) : Fin n :=
  ⟨if i.val < piv.val then i.val else i.val + 1, by
    split_ifs with h
    · exact lt_trans h piv.isLt
    · have := piv.isLt; omega⟩

theorem skipPivot_val {n : ℕ} (piv : Fin n) (i : Fin (n - 1)) :
    (skipPivot piv i).val = if i.val < piv.val then i.val else i.val + 1 := by rfl

theorem skipPivot_ne {n : ℕ} (piv : Fin n) (i : Fin (n - 1)) : skipPivot piv i ≠ piv := by
  intro h; have hv := congrArg Fin.val h; rw [skipPivot_val] at hv; split_ifs at hv <;> omega

theorem skipPivot_succ {n : ℕ} (piv : Fin (n + 1)) (i : Fin n) :
    skipPivot piv i = piv.succAbove i := by
  ext
  rw [skipPivot_val]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt piv i h]; rfl
  · rw [Fin.succAbove_of_le_castSucc piv i (Nat.le_of_not_lt h)]; rfl

/-- Single-message specialization of the X-block after eliminating message qubit with pivot `piv`.
-/
@[nolint defsWithUnderscore]
def encodeSingleMessageHX {n : ℕ} (cm : Fin n → ZMod 2) (piv : Fin n) :
    Matrix (Fin (n - 1)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    (if skipPivot piv i = j then (1 : ZMod 2) else 0) +
      cm (skipPivot piv i) * (if piv = j then (1 : ZMod 2) else 0)

@[simp]
theorem encodeSingleMessageHX_apply {n : ℕ} (cm : Fin n → ZMod 2) (piv : Fin n)
    (i : Fin (n - 1)) (j : Fin n) :
    encodeSingleMessageHX cm piv i j =
      (if skipPivot piv i = j then (1 : ZMod 2) else 0) +
        cm (skipPivot piv i) * (if piv = j then (1 : ZMod 2) else 0) := by rfl

/-- Single-message specialization of the Z-block after eliminating message qubit with pivot `piv`.
-/
@[nolint defsWithUnderscore]
def encodeSingleMessageHZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (piv : Fin n) : Matrix (Fin (n - 1)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    G.adjMatrix (ZMod 2) (skipPivot piv i) j +
      cm (skipPivot piv i) * G.adjMatrix (ZMod 2) piv j

@[simp]
theorem encodeSingleMessageHZ_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (piv : Fin n) (i : Fin (n - 1)) (j : Fin n) :
    encodeSingleMessageHZ G cm piv i j =
      G.adjMatrix (ZMod 2) (skipPivot piv i) j +
        cm (skipPivot piv i) * G.adjMatrix (ZMod 2) piv j := by rfl

theorem encodeSingleMessageHX_eq_eliminateLastCol {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (cm : Fin (m + 1) → ZMod 2) (piv : Fin (m + 1)) :
    encodeSingleMessageHX cm piv =
      eliminateLastColHX (singleMsgHX (m + 1)) (singleMsgHZ G cm) piv := by
  ext i j; simp [skipPivot_succ]

theorem encodeSingleMessageHZ_eq_eliminateLastCol {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (cm : Fin (m + 1) → ZMod 2) (piv : Fin (m + 1)) :
    encodeSingleMessageHZ G cm piv = eliminateLastColHZ (singleMsgHZ G cm) piv := by
  ext i j; simp [skipPivot_succ]

theorem algorithm1_single_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : firstPivot? cm = some piv) :
    algorithm1 (Nat.one_le_of_lt piv.isLt) G (Matrix.of fun i _ ↦ cm i) =
      some (encodeSingleMessageHX cm piv, encodeSingleMessageHZ G cm piv) := by
  cases n with
  | zero => exact Fin.elim0 piv
  | succ m =>
    have hsubX : (graphMessageHX (m + 1) 1).submatrix
        (finCongr (Nat.sub_add_cancel (Nat.one_le_of_lt piv.isLt))) id = singleMsgHX (m + 1) := by
      ext i j; rfl
    have hsubZ : (graphMessageHZ G (Matrix.of fun i _ ↦ cm i)).submatrix
        (finCongr (Nat.sub_add_cancel (Nat.one_le_of_lt piv.isLt))) id = singleMsgHZ G cm := by
      ext i j; rfl
    have hcm : (fun i : Fin (m + 1) ↦ singleMsgHZ G cm i (Fin.last (m + 1))) = cm := by
      ext i; exact singleMsgHZ_last G cm i
    rw [algorithm1_def, hsubX, hsubZ]
    change algorithm1Aux m 1 (singleMsgHX (m + 1)) (singleMsgHZ G cm) = _
    simp only [algorithm1Aux, Nat.add_zero, hcm, hpiv]
    rw [encodeSingleMessageHX_eq_eliminateLastCol G cm piv,
      encodeSingleMessageHZ_eq_eliminateLastCol G cm piv]

theorem isSymplecticCheckPair_encodeSingleMessage {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    IsSymplecticCheckPair (encodeSingleMessageHX cm piv) (encodeSingleMessageHZ G cm piv) := by
  cases n with
  | zero => exact Fin.elim0 piv
  | succ m =>
    rw [encodeSingleMessageHX_eq_eliminateLastCol G cm piv,
      encodeSingleMessageHZ_eq_eliminateLastCol G cm piv]
    exact isSymplecticCheckPair_eliminateLastCol (isSymplecticCheckPair_singleMsg G cm)
      (singleMsgHX_last (m + 1)) (by simpa using hpiv)

theorem linearIndependent_encodeSingleMessage {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    LinearIndependent (ZMod 2)
      (fun i : Fin (n - 1) ↦
        ((encodeSingleMessageHX cm piv).row i, (encodeSingleMessageHZ G cm piv).row i)) := by
  cases n with
  | zero => exact Fin.elim0 piv
  | succ m =>
    rw [encodeSingleMessageHX_eq_eliminateLastCol G cm piv,
      encodeSingleMessageHZ_eq_eliminateLastCol G cm piv]
    exact linearIndependent_eliminateLastCol (linearIndependent_singleMsg G cm)
      (singleMsgHX_last (m + 1)) (by simpa using hpiv)

/-! ## Section 3: Logical Operators and Distance-Degree Condition -/

/-- Logical `Z_l` operator `(0, cm)` acting as Pauli-`Z` on the message qubit's neighbors. -/
@[nolint defsWithUnderscore]
def mbqcLogicalZ {n : ℕ} (cm : Fin n → ZMod 2) : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (0, cm)

theorem mbqcLogicalZ_def {n : ℕ} (cm : Fin n → ZMod 2) : mbqcLogicalZ cm = (0, cm) := by rfl

@[simp]
theorem mbqcLogicalZ_fst {n : ℕ} (cm : Fin n → ZMod 2) : (mbqcLogicalZ cm).1 = 0 := by rfl

@[simp]
theorem mbqcLogicalZ_snd {n : ℕ} (cm : Fin n → ZMod 2) : (mbqcLogicalZ cm).2 = cm := by rfl

/-- Logical `X_l` operator obtained from the pivot row restricted to the `n` cluster qubits. -/
@[nolint defsWithUnderscore]
def mbqcLogicalX {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (piv : Fin n) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (Pi.single piv 1, (G.adjMatrix (ZMod 2)).row piv)

theorem mbqcLogicalX_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (piv : Fin n) :
    mbqcLogicalX G piv = (Pi.single piv 1, (G.adjMatrix (ZMod 2)).row piv) := by rfl

@[simp]
theorem mbqcLogicalX_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (piv : Fin n) :
    (mbqcLogicalX G piv).1 = Pi.single piv 1 := by rfl

@[simp]
theorem mbqcLogicalX_snd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (piv : Fin n) :
    (mbqcLogicalX G piv).2 = (G.adjMatrix (ZMod 2)).row piv := by rfl

/-- Number of cluster qubits adjacent to the message qubit. -/
@[nolint defsWithUnderscore]
def msgDegree {n : ℕ} (cm : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0).card

theorem msgDegree_def {n : ℕ} (cm : Fin n → ZMod 2) :
    msgDegree cm = (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0).card := by rfl

theorem checkPairSyndrome_mbqcLogicalZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    checkPairSyndrome (encodeSingleMessageHX cm piv) (encodeSingleMessageHZ G cm piv)
      (mbqcLogicalZ cm).1 (mbqcLogicalZ cm).2 = 0 := by
  ext i
  simp only [checkPairSyndrome_apply, Pi.zero_apply, mbqcLogicalZ_fst, mbqcLogicalZ_snd,
    Pi.add_apply, Matrix.mulVec_zero, zero_add, Matrix.mulVec, dotProduct,
    encodeSingleMessageHX_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hpiv, mul_one]
  exact zmod2_add_self _

theorem checkPairSyndrome_mbqcLogicalX {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (piv : Fin n) :
    checkPairSyndrome (encodeSingleMessageHX cm piv) (encodeSingleMessageHZ G cm piv)
      (mbqcLogicalX G piv).1 (mbqcLogicalX G piv).2 = 0 := by
  ext i
  simp only [checkPairSyndrome_apply, Pi.zero_apply, mbqcLogicalX_fst, mbqcLogicalX_snd,
    Pi.add_apply, Matrix.mulVec, dotProduct, encodeSingleMessageHZ_apply,
    encodeSingleMessageHX_apply, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq]
  have hsym : G.adjMatrix (ZMod 2) (skipPivot piv i) piv =
      G.adjMatrix (ZMod 2) piv (skipPivot piv i) := by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [hsym]
  exact zmod2_add_self _

theorem symplecticPairing_mbqcLogicalZ_mbqcLogicalX {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    symplecticPairing (mbqcLogicalZ cm).1 (mbqcLogicalZ cm).2
      (mbqcLogicalX G piv).1 (mbqcLogicalX G piv).2 = 1 := by
  simp [symplecticPairing_def, dotProduct, Pi.single_apply, hpiv]

theorem symplecticPairing_mbqcLogicalX_mbqcLogicalZ {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    symplecticPairing (mbqcLogicalX G piv).1 (mbqcLogicalX G piv).2
      (mbqcLogicalZ cm).1 (mbqcLogicalZ cm).2 = 1 := by
  rw [symplecticPairing_comm]
  exact symplecticPairing_mbqcLogicalZ_mbqcLogicalX G cm hpiv

private theorem symplecticPairing_eq_zero_of_mem_checkRowSpace {r ι : Type*}
    [Finite r] [Fintype ι] {HX HZ : Matrix r ι (ZMod 2)}
    {a b a' b' : ι → ZMod 2}
    (hmem : (a, b) ∈ checkRowSpace HX HZ)
    (hsyn : checkPairSyndrome HX HZ a' b' = 0) :
    symplecticPairing a b a' b' = 0 := by
  cases nonempty_fintype r
  obtain ⟨c, hc⟩ := mem_checkRowSpace_iff.mp hmem
  rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
  rw [symplecticPairing_def, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum,
    sum_dotProduct, sum_dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [smul_dotProduct, smul_eq_mul]
  change c i * (HX.row i ⬝ᵥ b') + c i * (HZ.row i ⬝ᵥ a') = 0
  rw [← mul_add, ← symplecticPairing_def, ← checkPairSyndrome_apply_eq_symplecticPairing,
    hsyn, Pi.zero_apply, mul_zero]

theorem mbqcLogicalZ_not_mem_checkRowSpace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    mbqcLogicalZ cm ∉
      checkRowSpace (encodeSingleMessageHX cm piv) (encodeSingleMessageHZ G cm piv) := by
  intro hmem
  rw [mbqcLogicalZ_def] at hmem
  have h0 := symplecticPairing_eq_zero_of_mem_checkRowSpace hmem
    (checkPairSyndrome_mbqcLogicalX G cm piv)
  have h1 := symplecticPairing_mbqcLogicalZ_mbqcLogicalX G cm hpiv
  simp only [mbqcLogicalZ_fst, mbqcLogicalZ_snd] at h1
  exact zero_ne_one (h0.symm.trans h1)

theorem mbqcLogicalX_not_mem_checkRowSpace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    mbqcLogicalX G piv ∉
      checkRowSpace (encodeSingleMessageHX cm piv) (encodeSingleMessageHZ G cm piv) := by
  intro hmem
  rw [mbqcLogicalX_def] at hmem
  have h0 := symplecticPairing_eq_zero_of_mem_checkRowSpace hmem
    (checkPairSyndrome_mbqcLogicalZ G cm hpiv)
  have h1 := symplecticPairing_mbqcLogicalX_mbqcLogicalZ G cm hpiv
  simp only [mbqcLogicalX_fst, mbqcLogicalX_snd] at h1
  exact zero_ne_one (h0.symm.trans h1)

/-- Pauli-group element representing the logical `Z_l` operator. -/
@[nolint defsWithUnderscore]
noncomputable def mbqcLogicalZPauli {n : ℕ} (cm : Fin n → ZMod 2) : Matrix.pauliGroup (Fin n) :=
  ⟨pauliHermUnitary (mbqcLogicalZ cm).1 (mbqcLogicalZ cm).2,
    pauliHermUnitary_mem_pauliGroup _ _⟩

/-- Pauli-group element representing the logical `X_l` operator. -/
@[nolint defsWithUnderscore]
noncomputable def mbqcLogicalXPauli {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (piv : Fin n) : Matrix.pauliGroup (Fin n) :=
  ⟨pauliHermUnitary (mbqcLogicalX G piv).1 (mbqcLogicalX G piv).2,
    pauliHermUnitary_mem_pauliGroup _ _⟩

theorem mbqcLogicalZPauli_mem_normalizer_diff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    let S := checkStabilizerSubgroup (encodeSingleMessageHX cm piv)
      (encodeSingleMessageHZ G cm piv)
    mbqcLogicalZPauli cm ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup (Fin n)) :
        Set (Matrix.pauliGroup (Fin n))) ∧
      mbqcLogicalZPauli cm ∉ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
        S.subgroupOf (Matrix.pauliGroup (Fin n)) := by
  intro S
  have hsymp := isSymplecticCheckPair_encodeSingleMessage G cm hpiv
  have hli := linearIndependent_encodeSingleMessage G cm hpiv
  constructor
  · rw [mem_normalizer_checkStabilizerSubgroup_iff hsymp hli]
    simpa [mbqcLogicalZPauli] using checkPairSyndrome_mbqcLogicalZ G cm hpiv
  · rw [mem_center_sup_checkStabilizerSubgroup_iff]
    simpa [mbqcLogicalZPauli, mbqcLogicalZ_def] using mbqcLogicalZ_not_mem_checkRowSpace G cm hpiv

theorem mbqcLogicalXPauli_mem_normalizer_diff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    let S := checkStabilizerSubgroup (encodeSingleMessageHX cm piv)
      (encodeSingleMessageHZ G cm piv)
    mbqcLogicalXPauli G piv ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup (Fin n)) :
        Set (Matrix.pauliGroup (Fin n))) ∧
      mbqcLogicalXPauli G piv ∉ Subgroup.center (Matrix.pauliGroup (Fin n)) ⊔
        S.subgroupOf (Matrix.pauliGroup (Fin n)) := by
  intro S
  have hsymp := isSymplecticCheckPair_encodeSingleMessage G cm hpiv
  have hli := linearIndependent_encodeSingleMessage G cm hpiv
  constructor
  · rw [mem_normalizer_checkStabilizerSubgroup_iff hsymp hli]
    simpa [mbqcLogicalXPauli] using checkPairSyndrome_mbqcLogicalX G cm piv
  · rw [mem_center_sup_checkStabilizerSubgroup_iff]
    simpa [mbqcLogicalXPauli, mbqcLogicalX_def] using mbqcLogicalX_not_mem_checkRowSpace G cm hpiv

theorem stabilizerMinDist_le_msgDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1) :
    stabilizerMinDist (checkStabilizerSubgroup (encodeSingleMessageHX cm piv)
      (encodeSingleMessageHZ G cm piv)) ≤ msgDegree cm := by
  obtain ⟨hnorm, hnot⟩ := mbqcLogicalZPauli_mem_normalizer_diff G cm hpiv
  have hle := stabilizerMinDist_le hnorm hnot
  have hw : pauliWeight (mbqcLogicalZPauli cm) = msgDegree cm := by
    rw [pauliWeight_def, pauliSymplecticWeight_def, msgDegree_def]
    simp [mbqcLogicalZPauli, mbqcLogicalZ_def]
  exact hw ▸ hle

theorem le_msgDegree_of_le_stabilizerMinDist {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv = 1)
    (hd : d ≤ stabilizerMinDist (checkStabilizerSubgroup (encodeSingleMessageHX cm piv)
      (encodeSingleMessageHZ G cm piv))) :
    d ≤ msgDegree cm :=
  le_trans hd (stabilizerMinDist_le_msgDegree G cm hpiv)

/-! ## Section 4: Hilbert-Space Graph State and Appendix A -/

/-- Product of Pauli-`Z` operators over a finite set of qubits `S`. -/
@[nolint defsWithUnderscore]
def finsetProdZ {N : ℕ} (S : Finset (Fin N)) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  diagBasisOp fun x ↦ ∏ k ∈ S, bitSpin (x k)

theorem finsetProdZ_def {N : ℕ} (S : Finset (Fin N)) :
    finsetProdZ S = diagBasisOp fun x ↦ ∏ k ∈ S, bitSpin (x k) := by rfl

@[simp]
theorem finsetProdZ_apply {N : ℕ} (S : Finset (Fin N)) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (finsetProdZ S ψ).ofLp x = (∏ k ∈ S, (bitSpin (x k) : ℂ)) * ψ.ofLp x := by
  rw [finsetProdZ_def, diagBasisOp_apply]; simp

@[simp]
theorem finsetProdZ_empty {N : ℕ} : finsetProdZ (∅ : Finset (Fin N)) = LinearMap.id := by
  ext ψ x; simp

theorem finsetProdZ_insert {N : ℕ} {k : Fin N} {S : Finset (Fin N)} (hk : k ∉ S) :
    finsetProdZ (insert k S) = pauliZOp k ∘ₗ finsetProdZ S := by
  ext ψ x; simp [Finset.prod_insert hk, pauliZOp_apply, mul_assoc]

/-- Product of controlled-Z gates `∏_{j ∈ S} CZ_{j, i}` incident to qubit `i`. -/
@[nolint defsWithUnderscore]
def finsetProdCZ {N : ℕ} (S : Finset (Fin N)) (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  diagBasisOp fun x ↦ ∏ j ∈ S, if x j && x i then (-1 : ℝ) else 1

theorem finsetProdCZ_def {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    finsetProdCZ S i = diagBasisOp fun x ↦ ∏ j ∈ S, if x j && x i then (-1 : ℝ) else 1 := by rfl

@[simp]
theorem finsetProdCZ_apply {N : ℕ} (S : Finset (Fin N)) (i : Fin N)
    (ψ : QubitSpace N) (x : Fin N → Bool) :
    (finsetProdCZ S i ψ).ofLp x =
      (∏ j ∈ S, if x j && x i then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rw [finsetProdCZ_def, diagBasisOp_apply]; congr 1; push_cast
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

@[simp]
theorem finsetProdCZ_empty {N : ℕ} (i : Fin N) :
    finsetProdCZ (∅ : Finset (Fin N)) i = LinearMap.id := by ext ψ x; simp

theorem finsetProdCZ_insert {N : ℕ} {j : Fin N} {S : Finset (Fin N)} (hj : j ∉ S) (i : Fin N) :
    finsetProdCZ (insert j S) i = czOp j i ∘ₗ finsetProdCZ S i := by
  ext ψ x; simp [Finset.prod_insert hj]

/-- Controlled-Z product decomposition:
`∏_{j ∈ S} CZ_{j, i} = (I - |1⟩⟨1|_i) + (∏_{j ∈ S} Z_j) ∘ |1⟩⟨1|_i`
(`I ⊗ |0⟩⟨0|_i + (∏_{j ∈ S} Z_j) ⊗ |1⟩⟨1|_i`). -/
theorem appendixA_cz_equation {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    finsetProdCZ S i =
      (LinearMap.id - binaryProjectorOp i) + finsetProdZ S ∘ₗ binaryProjectorOp i := by
  ext ψ x
  simp only [finsetProdCZ_apply, LinearMap.add_apply, PiLp.add_apply, LinearMap.sub_apply,
    PiLp.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, finsetProdZ_apply,
    binaryProjectorOp_apply]
  cases x i
  · simp
  · simp only [Bool.and_true, ↓reduceIte, sub_self, zero_add]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by cases x j <;> simp [bitSpin_false, bitSpin_true]

/-- Upper-triangular directed edge set `{(a, b) | a < b ∧ G.Adj a b}` of a graph `G`. -/
@[nolint defsWithUnderscore]
def graphUpperEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e ↦ e.1 < e.2 ∧ G.Adj e.1 e.2

theorem graphUpperEdges_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphUpperEdges G = Finset.univ.filter fun e ↦ e.1 < e.2 ∧ G.Adj e.1 e.2 := by rfl

/-- Entangling unitary `U_G = ∏_{a < b, (a,b) ∈ E} CZ_{a, b}` preparing a graph state. -/
@[nolint defsWithUnderscore]
def graphCZOp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp fun x ↦ ∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℝ) else 1

theorem graphCZOp_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphCZOp G =
      diagBasisOp fun x ↦ ∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℝ) else 1 := by
  rfl

@[simp]
theorem graphCZOp_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    (graphCZOp G ψ).ofLp x =
      (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rw [graphCZOp_def, diagBasisOp_apply]; congr 1; push_cast
  exact Finset.prod_congr rfl fun e _ ↦ by split_ifs <;> simp

private theorem norm_diagBasisOp_pm_one {N : ℕ} (f : (Fin N → Bool) → ℝ)
    (hf : ∀ x, |f x| = 1) (ψ : QubitSpace N) : ‖diagBasisOp f ψ‖ = ‖ψ‖ := by
  have hsq : ‖diagBasisOp f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, diagBasisOp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, hf, one_mul]
  nlinarith [norm_nonneg (diagBasisOp f ψ), norm_nonneg ψ]

theorem norm_graphCZOp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ψ : QubitSpace n) : ‖graphCZOp G ψ‖ = ‖ψ‖ := by
  rw [graphCZOp_def]
  refine norm_diagBasisOp_pm_one _ (fun x ↦ ?_) ψ
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun e _ ↦ by split_ifs <;> norm_num

theorem norm_finsetProdZ {N : ℕ} (S : Finset (Fin N)) (ψ : QubitSpace N) :
    ‖finsetProdZ S ψ‖ = ‖ψ‖ := by
  rw [finsetProdZ_def]
  refine norm_diagBasisOp_pm_one _ (fun x ↦ ?_) ψ
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun k _ ↦ by cases x k <;> simp [bitSpin_false, bitSpin_true]

/-- The graph state `|G⟩ = U_G |+⟩^{⊗ n}` associated with a simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def graphState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    QubitSpace n :=
  graphCZOp G (plusState (n := n))

theorem graphState_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphState G = graphCZOp G (plusState (n := n)) := by rfl

@[simp]
theorem graphState_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) :
    (graphState G).ofLp x =
      (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  simp [graphState_def]

theorem isNormalizedState_graphState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsNormalizedState (graphState G) := by
  rw [isNormalizedState_iff, graphState_def, norm_graphCZOp]
  exact isNormalizedState_plusState.norm_eq_one

private theorem bitFlip_cz_factor (a b : Bool) :
    (if (!a) && b then (-1 : ℂ) else 1) =
      (bitSpin b : ℂ) * (if a && b then (-1 : ℂ) else 1) := by
  cases a <;> cases b <;> simp [bitSpin_false, bitSpin_true]

private theorem prod_incident_edges_eq_prod_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (j : Fin n) (x : Fin n → Bool) :
    (∏ e ∈ graphUpperEdges G,
      if e.1 = j then (bitSpin (x e.2) : ℂ)
      else if e.2 = j then (bitSpin (x e.1) : ℂ) else 1) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.Adj j i), (bitSpin (x i) : ℂ) := by
  let E_inc := (graphUpperEdges G).filter fun e ↦ e.1 = j ∨ e.2 = j
  rw [← Finset.prod_filter_mul_prod_filter_not (graphUpperEdges G) (fun e ↦ e.1 = j ∨ e.2 = j)]
  have hother : (∏ e ∈ (graphUpperEdges G).filter (fun e ↦ ¬ (e.1 = j ∨ e.2 = j)),
      if e.1 = j then (bitSpin (x e.2) : ℂ)
      else if e.2 = j then (bitSpin (x e.1) : ℂ) else 1) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      have hnot := (Finset.mem_filter.mp he).2; push Not at hnot; simp [hnot.1, hnot.2]
  rw [hother, mul_one]
  refine Finset.prod_bij (fun e _ ↦ if e.1 = j then e.2 else e.1) ?_ ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hor⟩
    rcases Finset.mem_filter.mp heG with ⟨_, _, hadj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : e.1 = j
    · simpa [h1] using hadj
    · simpa [h1, hor.resolve_left h1] using hadj.symm
  · intro e₁ he₁ e₂ he₂ heq
    rcases Finset.mem_filter.mp he₁ with ⟨he₁G, hor₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂G, hor₂⟩
    have hlt₁ : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁G).2.1
    have hlt₂ : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂G).2.1
    by_cases h1 : e₁.1 = j <;> by_cases h2 : e₂.1 = j
    · simp only [h1, h2, ite_true] at heq; exact Prod.ext (h1.trans h2.symm) heq
    · have := hor₂.resolve_left h2; simp only [h1, h2, ite_true, ite_false] at heq; omega
    · have := hor₁.resolve_left h1; simp only [h1, h2, ite_true, ite_false] at heq; omega
    · simp only [h1, h2, ite_false] at heq
      exact Prod.ext heq ((hor₁.resolve_left h1).trans (hor₂.resolve_left h2).symm)
  · intro i hi
    have hadj : G.Adj j i := (Finset.mem_filter.mp hi).2
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · exact ⟨(j, i), by simp [graphUpperEdges_def, hlt, hadj], by simp⟩
    · exact ⟨(i, j), by simp [graphUpperEdges_def, hgt, hadj.symm], by simp [ne_of_lt hgt]⟩
  · intro e he
    have hor := (Finset.mem_filter.mp he).2
    by_cases h1 : e.1 = j
    · simp [h1]
    · simp [h1, hor.resolve_left h1]

/-- For every vertex `j`, the graph state `|G⟩` is a `+1` eigenvector of `X_j ∏_{i ∈ N_j} Z_i`. -/
theorem graphState_stabilizer_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (j : Fin n) :
    (pauliXOp j ∘ₗ finsetProdZ (Finset.univ.filter fun i : Fin n ↦ G.Adj j i))
      (graphState G) = graphState G := by
  ext x
  simp only [LinearMap.comp_apply, pauliXOp_apply, finsetProdZ_apply, graphState_apply]
  rw [← mul_assoc]
  congr 1
  let Nj : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ G.Adj j i
  have hZ : (∏ i ∈ Nj, (bitSpin (bitFlip j x i) : ℂ)) = ∏ i ∈ Nj, (bitSpin (x i) : ℂ) :=
    Finset.prod_congr rfl fun i hi ↦
      by rw [bitFlip_ne x (G.ne_of_adj (Finset.mem_filter.mp hi).2).symm]
  have hedge : ∀ e ∈ graphUpperEdges G,
      (if bitFlip j x e.1 && bitFlip j x e.2 then (-1 : ℂ) else 1) =
        (if e.1 = j then (bitSpin (x e.2) : ℂ)
         else if e.2 = j then (bitSpin (x e.1) : ℂ) else 1) *
          (if x e.1 && x e.2 then (-1 : ℂ) else 1) := by
    intro e he
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    by_cases h1 : e.1 = j
    · subst h1
      simp only [ite_true, bitFlip_same, bitFlip_ne x (ne_of_gt hlt)]
      exact bitFlip_cz_factor (x e.1) (x e.2)
    · by_cases h2 : e.2 = j
      · subst h2
        simp only [h1, ite_false, ite_true, bitFlip_ne x (ne_of_lt hlt), bitFlip_same]
        rw [Bool.and_comm (x e.1) (!x e.2), Bool.and_comm (x e.1) (x e.2)]
        exact bitFlip_cz_factor (x e.2) (x e.1)
      · simp [h1, h2, bitFlip_ne x h1, bitFlip_ne x h2]
  rw [hZ, Finset.prod_congr rfl hedge, Finset.prod_mul_distrib, ← mul_assoc,
    prod_incident_edges_eq_prod_neighbors G j x, ← Finset.prod_mul_distrib]
  have hcancel : (∏ i ∈ Nj, (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [bitSpin_false, bitSpin_true]
  rw [hcancel, one_mul]

/-- Coordinate vector of `graphState G` on `(Fin n → ZMod 2) → ℂ`, bridging `QubitSpace n`
with `Matrix.pauliHermOp` and `stabilizerCodespace`. -/
@[nolint defsWithUnderscore]
noncomputable def graphStateVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → ZMod 2) → ℂ :=
  fun y ↦ (graphState G).ofLp (fun i ↦ decide (y i ≠ 0))

theorem graphStateVec_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y : Fin n → ZMod 2) :
    graphStateVec G y = (graphState G).ofLp (fun i ↦ decide (y i ≠ 0)) := by rfl

theorem pauliHermOp_graphMessage_mulVec_graphStateVec {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (j : Fin n) :
    Matrix.pauliHermOp ((graphMessageHX n 0).row j)
      ((graphMessageHZ G (0 : Matrix (Fin n) (Fin 0) (ZMod 2))).row j) *ᵥ graphStateVec G =
      graphStateVec G := by
  let a : Fin n → ZMod 2 := (graphMessageHX n 0).row j
  let b : Fin n → ZMod 2 := (graphMessageHZ G (0 : Matrix (Fin n) (Fin 0) (ZMod 2))).row j
  have ha : ∀ i : Fin n, a i = if j = i then 1 else 0 := fun i ↦ by
    have h0 : Fin.castAdd 0 i = i := by ext; simp
    change graphMessageHX n 0 j i = if j = i then 1 else 0
    rw [← h0]; exact graphMessageHX_castAdd n 0 j i
  have hb : ∀ i : Fin n, b i = G.adjMatrix (ZMod 2) j i := fun i ↦ by
    have h0 : Fin.castAdd 0 i = i := by ext; simp
    change graphMessageHZ G (0 : Matrix (Fin n) (Fin 0) (ZMod 2)) j i = G.adjMatrix (ZMod 2) j i
    rw [← h0]; exact graphMessageHZ_castAdd G (0 : Matrix (Fin n) (Fin 0) (ZMod 2)) j i
  have hsum_ab : ∑ i : Fin n, (a i * b i).val = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [ha i, hb i]; by_cases h : j = i
      · subst h; simp [SimpleGraph.adjMatrix_apply]
      · simp [h]
  change Matrix.pauliHermOp a b *ᵥ graphStateVec G = graphStateVec G
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, hsum_ab, pow_zero, one_smul]
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.pauliOp_apply]
  have huniq : ∀ x : Fin n → ZMod 2, y = x + a ↔ x = y + a := fun x ↦ by
    constructor <;> intro h <;> ext i <;>
      rw [h, Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  simp_rw [huniq]
  rw [Finset.sum_eq_single (y + a) (fun x _ hne ↦ by simp [hne]) (by simp)]
  simp only [ite_true]
  change (-1 : ℂ) ^ (b ⬝ᵥ (y + a)).val * graphStateVec G (y + a) = graphStateVec G y
  have hba : b ⬝ᵥ a = 0 := by
    simp [dotProduct, ha, hb, SimpleGraph.adjMatrix_apply]
  rw [dotProduct_add, hba, add_zero]
  let xbool : Fin n → Bool := fun i ↦ decide (y i ≠ 0)
  have hflip : (fun i : Fin n ↦ decide ((y + a) i ≠ 0)) = bitFlip j xbool := by
    ext i; rw [Pi.add_apply, ha i, bitFlip_eval]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, xbool]; generalize y i = u; fin_cases u <;> decide
    · simp [hij, Ne.symm hij, xbool]
  have hphase : (-1 : ℂ) ^ (b ⬝ᵥ y).val =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.Adj j i), (bitSpin (xbool i) : ℂ) := by
    have hdot : b ⬝ᵥ y = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.Adj j i), y i := by
      simp only [dotProduct, hb, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hdot]
    refine Finset.induction_on (Finset.univ.filter fun i : Fin n ↦ G.Adj j i)
      (by simp) (fun k S hk ih ↦ ?_)
    rw [Finset.sum_insert hk, Finset.prod_insert hk, ← ih]
    have hv0 : (0 : ZMod 2).val = 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
    have hpow : ∀ u v : ZMod 2, (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
      intro u v
      fin_cases u <;> fin_cases v
      · change (-1 : ℂ) ^ ((0 : ZMod 2) + 0).val =
          (-1 : ℂ) ^ (0 : ZMod 2).val * (-1) ^ (0 : ZMod 2).val
        simp [hv0]
      · change (-1 : ℂ) ^ ((0 : ZMod 2) + 1).val =
          (-1 : ℂ) ^ (0 : ZMod 2).val * (-1) ^ (1 : ZMod 2).val
        simp [hv0, hv1]
      · change (-1 : ℂ) ^ ((1 : ZMod 2) + 0).val =
          (-1 : ℂ) ^ (1 : ZMod 2).val * (-1) ^ (0 : ZMod 2).val
        simp [hv0, hv1]
      · change (-1 : ℂ) ^ ((1 : ZMod 2) + 1).val =
          (-1 : ℂ) ^ (1 : ZMod 2).val * (-1) ^ (1 : ZMod 2).val
        rw [h11, hv1]; norm_num
    have hbit : (-1 : ℂ) ^ (y k).val = (bitSpin (xbool k) : ℂ) := by
      dsimp [xbool]; generalize y k = u
      fin_cases u
      · change (-1 : ℂ) ^ (0 : ZMod 2).val = (bitSpin (decide ((0 : ZMod 2) ≠ 0)) : ℂ)
        rw [hv0]; norm_num [bitSpin_false]
      · change (-1 : ℂ) ^ (1 : ZMod 2).val = (bitSpin (decide ((1 : ZMod 2) ≠ 0)) : ℂ)
        rw [hv1]; norm_num [bitSpin_true]
    rw [hpow, hbit]
  rw [hphase, graphStateVec_apply, graphStateVec_apply, hflip]
  have hstab := congrArg (fun ψ : QubitSpace n ↦ ψ.ofLp xbool) (graphState_stabilizer_eq G j)
  simp only [LinearMap.comp_apply, pauliXOp_apply, finsetProdZ_apply] at hstab
  have hZ : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.Adj j i),
      (bitSpin (bitFlip j xbool i) : ℂ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.Adj j i), (bitSpin (xbool i) : ℂ) :=
    Finset.prod_congr rfl fun i hi ↦
      by rw [bitFlip_ne xbool (G.ne_of_adj (Finset.mem_filter.mp hi).2).symm]
  rwa [hZ] at hstab

/-- Appends a single-qubit state `φ : Bool → ℂ` as the `(n + 1)`-th qubit of `ψ : QubitSpace n`.
-/
@[nolint defsWithUnderscore]
def appendQubit {n : ℕ} (ψ : QubitSpace n) (φ : Bool → ℂ) : QubitSpace (n + 1) :=
  WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦ ψ.ofLp (x ∘ Fin.castSucc) * φ (x (Fin.last n)))

@[simp]
theorem appendQubit_apply {n : ℕ} (ψ : QubitSpace n) (φ : Bool → ℂ) (x : Fin (n + 1) → Bool) :
    (appendQubit ψ φ).ofLp x = ψ.ofLp (x ∘ Fin.castSucc) * φ (x (Fin.last n)) := by rfl

private def splitLastEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun x := (x ∘ Fin.castSucc, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by ext i <;> simp

theorem norm_sq_appendQubit {n : ℕ} (ψ : QubitSpace n) (φ : Bool → ℂ) :
    ‖appendQubit ψ φ‖ ^ 2 = ‖ψ‖ ^ 2 * (‖φ false‖ ^ 2 + ‖φ true‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, appendQubit_apply, norm_mul, mul_pow]
  rw [← Equiv.sum_comp (splitLastEquiv n).symm, Fintype.sum_prod_type]
  simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool]
  have hcast : ∀ (y : Fin n → Bool) (b : Bool),
      ((Fin.snoc y b : Fin (n + 1) → Bool) ∘ Fin.castSucc) = y := fun y b ↦ by ext i; simp
  simp_rw [hcast, Fin.snoc_last, ← mul_add, ← Finset.sum_mul, add_comm (‖φ true‖ ^ 2)]

/-- Single-qubit message state `|φ_m⟩ = α|0⟩ + β|1⟩`. -/
@[nolint defsWithUnderscore]
def msgQubit (α β : ℂ) : Bool → ℂ := fun b ↦ if b then β else α

@[simp] theorem msgQubit_false (α β : ℂ) : msgQubit α β false = α := by rfl
@[simp] theorem msgQubit_true (α β : ℂ) : msgQubit α β true = β := by rfl

/-- The `(n + 1)`-vertex simple graph obtained by attaching a message vertex `Fin.last n`
to the cluster graph `G` with adjacency vector `cm : Fin n → ZMod 2`. -/
@[nolint defsWithUnderscore]
def graphWithMessage {n : ℕ} (G : SimpleGraph (Fin n)) (cm : Fin n → ZMod 2) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    Fin.lastCases
      (Fin.lastCases False (fun j ↦ cm j ≠ 0) v)
      (fun i ↦ Fin.lastCases (cm i ≠ 0) (fun j ↦ G.Adj i j) v)
      u
  symm := ⟨fun u v ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v <;>
      simp [G.adj_comm]⟩
  loopless := ⟨fun u ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> simp⟩

@[simp]
theorem graphWithMessage_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (cm : Fin n → ZMod 2) (i j : Fin n) :
    (graphWithMessage G cm).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  simp [graphWithMessage]

@[simp]
theorem graphWithMessage_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n))
    (cm : Fin n → ZMod 2) (i : Fin n) :
    (graphWithMessage G cm).Adj i.castSucc (Fin.last n) ↔ cm i ≠ 0 := by
  simp [graphWithMessage]

@[simp]
theorem graphWithMessage_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (cm : Fin n → ZMod 2) (j : Fin n) :
    (graphWithMessage G cm).Adj (Fin.last n) j.castSucc ↔ cm j ≠ 0 := by
  simp [graphWithMessage]

theorem graphWithMessage_adj_last_last {n : ℕ} (G : SimpleGraph (Fin n))
    (cm : Fin n → ZMod 2) : ¬ (graphWithMessage G cm).Adj (Fin.last n) (Fin.last n) := by
  simp [graphWithMessage]

@[nolint defsWithUnderscore]
instance instDecidableRelGraphWithMessage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) : DecidableRel (graphWithMessage G cm).Adj := fun u v ↦
  Fin.lastCases
    (Fin.lastCases
      (isFalse (graphWithMessage_adj_last_last G cm))
      (fun j ↦ decidable_of_iff' (cm j ≠ 0) (graphWithMessage_adj_last_castSucc G cm j)) v)
    (fun i ↦ Fin.lastCases
      (decidable_of_iff' (cm i ≠ 0) (graphWithMessage_adj_castSucc_last G cm i))
      (fun j ↦ decidable_of_iff' (G.Adj i j) (graphWithMessage_adj_castSucc_castSucc G cm i j)) v)
    u

/-- Entangled `(n + 1)`-qubit graph-message state prepared by applying all cluster and
message controlled-Z gates to `|+⟩^{⊗ n} ⊗ |φ_m⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def graphMessageState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) : QubitSpace (n + 1) :=
  graphCZOp (graphWithMessage G cm) (appendQubit (plusState (n := n)) (msgQubit α β))

theorem graphMessageState_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) :
    graphMessageState G cm α β =
      graphCZOp (graphWithMessage G cm) (appendQubit (plusState (n := n)) (msgQubit α β)) := by rfl

/-- Graph-message state evolution:
`|ψ_m⟩ = α |G⟩|0⟩_m + β (∏_{k ∈ N_m} Z_k |G⟩)|1⟩_m`. -/
theorem appendixA_state_evolution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) :
    graphMessageState G cm α β =
      α • appendQubit (graphState G) SingleQubitStabilizer.ket0.vec +
      β • appendQubit
        (finsetProdZ (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0) (graphState G))
        SingleQubitStabilizer.ket1.vec := by
  ext x
  simp only [graphMessageState_def, graphCZOp_apply, appendQubit_apply, plusState_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, finsetProdZ_apply, graphState_apply]
  let Nm : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0
  let E_G := graphUpperEdges (graphWithMessage G cm)
  have hpart :
      (∏ e ∈ graphUpperEdges G, if x e.1.castSucc && x e.2.castSucc then (-1 : ℂ) else 1) *
        (∏ k ∈ Nm, if x k.castSucc && x (Fin.last n) then (-1 : ℂ) else 1) =
      ∏ e ∈ E_G, if x e.1 && x e.2 then (-1 : ℂ) else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not E_G (fun e ↦ e.2 ≠ Fin.last n)]
    congr 1
    · refine Finset.prod_bij (fun e _ ↦ (e.1.castSucc, e.2.castSucc))
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨_, hlt, hadj⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.mpr hlt,
            (graphWithMessage_adj_castSucc_castSucc G cm e.1 e.2).mpr hadj⟩,
            Fin.castSucc_ne_last e.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective n (Prod.mk.inj h).1)
          (Fin.castSucc_injective n (Prod.mk.inj h).2))
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heG, hne2⟩
          rcases Finset.mem_filter.mp heG with ⟨_, hlt, hadj⟩
          have hne1 : e.1 ≠ Fin.last n := fun h1 ↦ not_lt.mpr (Fin.le_last e.2) (h1 ▸ hlt)
          refine ⟨(e.1.castPred hne1, e.2.castPred hne2), ?_,
            Prod.ext (Fin.castSucc_castPred e.1 hne1) (Fin.castSucc_castPred e.2 hne2)⟩
          have hlt_pred : e.1.castPred hne1 < e.2.castPred hne2 :=
            Fin.castSucc_lt_castSucc_iff.mp
              (by rwa [Fin.castSucc_castPred, Fin.castSucc_castPred])
          rw [← Fin.castSucc_castPred e.1 hne1, ← Fin.castSucc_castPred e.2 hne2] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_pred,
            (graphWithMessage_adj_castSucc_castSucc G cm _ _).mp hadj⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.prod_bij (fun k _ ↦ (k.castSucc, Fin.last n))
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_last k,
          (graphWithMessage_adj_castSucc_last G cm k).mpr (Finset.mem_filter.mp hk).2⟩,
          by simp⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective n (Prod.mk.inj h).1)
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heG, hnot⟩
          push Not at hnot
          rcases Finset.mem_filter.mp heG with ⟨_, hlt, hadj⟩
          have hne1 : e.1 ≠ Fin.last n := fun h1 ↦ not_lt.mpr (Fin.le_last e.2) (h1 ▸ hlt)
          refine ⟨e.1.castPred hne1, ?_, Prod.ext (Fin.castSucc_castPred e.1 hne1) hnot.symm⟩
          rw [← Fin.castSucc_castPred e.1 hne1, hnot] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (graphWithMessage_adj_castSucc_last G cm _).mp hadj⟩)
        (fun _ _ ↦ rfl)
  rw [← hpart]
  cases x (Fin.last n)
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false, Finset.prod_const_one, mul_one,
      msgQubit_false, SingleQubitStabilizer.vec_ket0_false, SingleQubitStabilizer.vec_ket1_false,
      mul_zero, add_zero, Function.comp_apply]
    ring
  · simp only [Bool.and_true, msgQubit_true, SingleQubitStabilizer.vec_ket0_true,
      SingleQubitStabilizer.vec_ket1_true, mul_zero, zero_add, mul_one, Function.comp_apply]
    have hZ : (∏ k ∈ Nm, if x k.castSucc then (-1 : ℂ) else 1) =
        ∏ k ∈ Nm, (bitSpin (x k.castSucc) : ℂ) :=
      Finset.prod_congr rfl fun k _ ↦ by cases x k.castSucc <;> simp [bitSpin_false, bitSpin_true]
    rw [hZ]; ring

theorem isNormalizedState_graphMessageState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    IsNormalizedState (graphMessageState G cm α β) := by
  rw [isNormalizedState_iff, graphMessageState_def, norm_graphCZOp]
  have hsq : ‖appendQubit (plusState (n := n)) (msgQubit α β)‖ ^ 2 = 1 := by
    rw [norm_sq_appendQubit, isNormalizedState_plusState.norm_sq_eq_one, one_mul]
    simpa [msgQubit_false, msgQubit_true] using hnorm
  nlinarith [norm_nonneg (appendQubit (plusState (n := n)) (msgQubit α β))]

/-- Post-measurement encoded state `α |G⟩ + (-1)^p β (∏_{k ∈ N_m} Z_k |G⟩)` for X-basis outcome
`p : Bool` (`false` for `|+⟩`, `true` for `|-⟩`). -/
@[nolint defsWithUnderscore]
noncomputable def mbqcEncodedState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) (p : Bool) : QubitSpace n :=
  α • graphState G +
    ((if p then (-1 : ℂ) else 1) * β) •
      finsetProdZ (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0) (graphState G)

theorem mbqcEncodedState_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) (p : Bool) :
    mbqcEncodedState G cm α β p =
      α • graphState G +
        ((if p then (-1 : ℂ) else 1) * β) •
          finsetProdZ (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0) (graphState G) := by rfl

private theorem inv_sqrt_two_mul_self :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
  norm_cast
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Repaired X-basis expansion of the graph-message state with the true `1 / √2` factor. -/
theorem appendixA_hadamard_x_expansion {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) :
    graphMessageState G cm α β =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        appendQubit (mbqcEncodedState G cm α β false) SingleQubitStabilizer.ketPlus.vec +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        appendQubit (mbqcEncodedState G cm α β true) SingleQubitStabilizer.ketMinus.vec := by
  rw [appendixA_state_evolution]
  ext x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, appendQubit_apply,
    mbqcEncodedState_def, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, one_div, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases x (Fin.last n)
  · simp only [SingleQubitStabilizer.vec_ket0_false, SingleQubitStabilizer.vec_ket1_false,
      SingleQubitStabilizer.vec_ketPlus_false, SingleQubitStabilizer.vec_ketMinus_false,
      mul_one, mul_zero, add_zero]
    linear_combination (2 * α * (graphState G).ofLp (x ∘ Fin.castSucc)) * hsq.symm
  · simp only [SingleQubitStabilizer.vec_ket0_true, SingleQubitStabilizer.vec_ket1_true,
      SingleQubitStabilizer.vec_ketPlus_true, SingleQubitStabilizer.vec_ketMinus_true,
      mul_zero, zero_add, mul_one]
    linear_combination
      (2 * β * (finsetProdZ (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0)
        (graphState G)).ofLp (x ∘ Fin.castSucc)) * hsq.symm

/-- Literal half-normalized X-basis expression using `/ 2` instead of `1 / √2`. -/
@[nolint defsWithUnderscore]
noncomputable def appendixALiteralHalfState {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) (α β : ℂ) : QubitSpace (n + 1) :=
  ((1 / 2 : ℝ) : ℂ) •
      appendQubit (mbqcEncodedState G cm α β false) SingleQubitStabilizer.ketPlus.vec +
    ((1 / 2 : ℝ) : ℂ) •
      appendQubit (mbqcEncodedState G cm α β true) SingleQubitStabilizer.ketMinus.vec

theorem appendixALiteralHalfState_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) :
    appendixALiteralHalfState G cm α β =
      ((1 / 2 : ℝ) : ℂ) •
        appendQubit (mbqcEncodedState G cm α β false) SingleQubitStabilizer.ketPlus.vec +
      ((1 / 2 : ℝ) : ℂ) •
        appendQubit (mbqcEncodedState G cm α β true) SingleQubitStabilizer.ketMinus.vec := by rfl

theorem appendixALiteralHalfState_eq_smul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) (α β : ℂ) :
    appendixALiteralHalfState G cm α β =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • graphMessageState G cm α β := by
  rw [appendixA_hadamard_x_expansion, appendixALiteralHalfState_def, smul_add, smul_smul,
    smul_smul, inv_sqrt_two_mul_self]

/-- Refutation of the literal `/ 2` normalization factor: for every normalized message state,
the literal expression has squared norm `1 / 2` and fails to equal `graphMessageState`. -/
theorem appendixA_literal_half_not_normalized {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖appendixALiteralHalfState G cm α β‖ ^ 2 = 1 / 2 ∧
      ¬ IsNormalizedState (appendixALiteralHalfState G cm α β) ∧
      appendixALiteralHalfState G cm α β ≠ graphMessageState G cm α β := by
  have hstate := isNormalizedState_graphMessageState G cm hnorm
  have hsq : ‖appendixALiteralHalfState G cm α β‖ ^ 2 = 1 / 2 := by
    rw [appendixALiteralHalfState_eq_smul, norm_smul, mul_pow, hstate.norm_sq_eq_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hsq, fun h ↦ by linarith [h.norm_sq_eq_one], fun heq ↦ ?_⟩
  have h1 : ‖appendixALiteralHalfState G cm α β‖ ^ 2 = 1 := by
    rw [heq]; exact hstate.norm_sq_eq_one
  linarith

theorem appendixA_literal_half_counterexample :
    ‖appendixALiteralHalfState (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) 1 0‖ ^ 2 = 1 / 2 ∧
      ¬ IsNormalizedState (appendixALiteralHalfState (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) 1 0) :=
  have h := appendixA_literal_half_not_normalized (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1)
    (α := 1) (β := 0) (by norm_num)
  ⟨h.1, h.2.1⟩

theorem inner_graphState_finsetProdZ_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv ≠ 0) :
    ⟪graphState G,
      finsetProdZ (Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0) (graphState G)⟫_ℂ = 0 := by
  let Nm : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0
  have hpiv_mem : piv ∈ Nm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpiv⟩
  have hinner : ⟪graphState G, finsetProdZ Nm (graphState G)⟫_ℂ =
      ∑ x : Fin n → Bool, (((1 / 2 : ℝ) : ℂ) ^ n) * ∏ k ∈ Nm, (bitSpin (x k) : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Complex.star_def, finsetProdZ_apply, graphState_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcz_prod :
        (starRingEnd ℂ (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1)) *
          (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1) = 1 := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e _ ↦ by split_ifs <;> simp
    have hsqrt : starRingEnd ℂ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) ^ n := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), ← inv_pow, ← one_div, Complex.ofReal_pow]
    rw [map_mul]
    linear_combination
      (((1 / 2 : ℝ) : ℂ) ^ n * ∏ k ∈ Nm, (bitSpin (x k) : ℂ)) * hcz_prod +
      ((starRingEnd ℂ (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1)) *
        (∏ e ∈ graphUpperEdges G, if x e.1 && x e.2 then (-1 : ℂ) else 1) *
        ∏ k ∈ Nm, (bitSpin (x k) : ℂ)) * hsqrt
  rw [hinner]
  have hneg : (∑ x : Fin n → Bool, (((1 / 2 : ℝ) : ℂ) ^ n) * ∏ k ∈ Nm, (bitSpin (x k) : ℂ)) =
      -(∑ x : Fin n → Bool, (((1 / 2 : ℝ) : ℂ) ^ n) * ∏ k ∈ Nm, (bitSpin (x k) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (bitFlipEquiv piv) _ _ fun x ↦ ?_
    simp only [bitFlipEquiv_apply, ← mul_neg]
    congr 1
    rw [← Finset.mul_prod_erase _ _ hpiv_mem, ← Finset.mul_prod_erase _ _ hpiv_mem, bitFlip_same]
    have herase : (∏ k ∈ Nm.erase piv, (bitSpin (bitFlip piv x k) : ℂ)) =
        ∏ k ∈ Nm.erase piv, (bitSpin (x k) : ℂ) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hk)]
    rw [herase, ← neg_mul]
    congr 1
    cases x piv <;> simp [bitSpin_false, bitSpin_true]
  have h2 : (2 : ℂ) *
      (∑ x : Fin n → Bool, (((1 / 2 : ℝ) : ℂ) ^ n) * ∏ k ∈ Nm, (bitSpin (x k) : ℂ)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem isNormalizedState_mbqcEncodedState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv ≠ 0)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (p : Bool) :
    IsNormalizedState (mbqcEncodedState G cm α β p) := by
  rw [isNormalizedState_iff]
  let Nm : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ cm i ≠ 0
  let s : ℂ := if p then -1 else 1
  have hs : ‖s‖ = 1 := by cases p <;> simp [s]
  have horth : ⟪α • graphState G, (s * β) • finsetProdZ Nm (graphState G)⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_graphState_finsetProdZ_eq_zero G cm hpiv,
      mul_zero, mul_zero]
  have hsq : ‖mbqcEncodedState G cm α β p‖ ^ 2 = 1 := by
    rw [mbqcEncodedState_def]
    change ‖α • graphState G + (s * β) • finsetProdZ Nm (graphState G)‖ ^ 2 = 1
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul, norm_mul, hs, one_mul, mul_pow, mul_pow,
      norm_finsetProdZ, (isNormalizedState_graphState G).norm_sq_eq_one, mul_one, mul_one]
    exact hnorm
  nlinarith [norm_nonneg (mbqcEncodedState G cm α β p)]

theorem norm_appendixA_x_branch {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cm : Fin n → ZMod 2) {piv : Fin n} (hpiv : cm piv ≠ 0)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (p : Bool) :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ) •
        appendQubit (mbqcEncodedState G cm α β p)
          (if p then SingleQubitStabilizer.ketMinus.vec
           else SingleQubitStabilizer.ketPlus.vec)‖ =
      1 / Real.sqrt 2 := by
  have henc := isNormalizedState_mbqcEncodedState G cm hpiv hnorm p
  have hket :
      ‖(if p then SingleQubitStabilizer.ketMinus.vec
        else SingleQubitStabilizer.ketPlus.vec) false‖ ^ 2 +
      ‖(if p then SingleQubitStabilizer.ketMinus.vec
        else SingleQubitStabilizer.ketPlus.vec) true‖ ^ 2 = 1 := by
    cases p <;> simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have happ : ‖appendQubit (mbqcEncodedState G cm α β p)
      (if p then SingleQubitStabilizer.ketMinus.vec
       else SingleQubitStabilizer.ketPlus.vec)‖ = 1 := by
    have hsq : ‖appendQubit (mbqcEncodedState G cm α β p)
        (if p then SingleQubitStabilizer.ketMinus.vec
         else SingleQubitStabilizer.ketPlus.vec)‖ ^ 2 = 1 := by
      rw [norm_sq_appendQubit, henc.norm_sq_eq_one, hket, mul_one]
    nlinarith [norm_nonneg (appendQubit (mbqcEncodedState G cm α β p)
      (if p then SingleQubitStabilizer.ketMinus.vec
       else SingleQubitStabilizer.ketPlus.vec))]
  rw [norm_smul, happ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

end Papers.arxiv_2501_12072
