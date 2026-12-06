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

public import Papers.arxiv_2501_12072.Defs
public import Papers.arxiv_2501_12072.MBQCEncoding
public import Papers.arxiv_2501_12072.BitmaskBridge
import Papers.arxiv_2501_12072.BareAncillaTheory

/-!
# Rate-Optimal Bare-Ancilla Graph Codes: `[[6,1,3]]` and `[[7,1,3]]`

Formalization of Appendix B (`app:rate-optimal-certificates`, `revised4_arxiv.tex:2168-2486`) of
`arXiv:2501.12072v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Appendix B.1 (`[[6,1,3]]` under `M_a`): 6-qubit cluster graph + message vertex `6` (Fig. 6(a)),
   MBQC and Table VI check matrices, distance 3, logical operators `X_6 = Z_0 X_3 Z_5` and
   `Z_6 = Z_0 Z_3 Z_4`, `κ = 17`, `S_u = 14`, Table VI ordered basis `seqs6`, ancilla-only fault
   tolerance (and failure of correlated two-qubit gate fault tolerance), safe degeneracy
   `Y_1^† Y_2 = g_1 g_2`, and verification plus coverage of all 9 Table VII hook errors.
2. Appendix B.2 (`[[7,1,3]]` under `M_c`): 7-qubit cluster graph + message vertex `7` (Fig. 6(b)),
   Table VIII check matrices, stabilizer rowspace equivalence with the MBQC graph-message
   encoding, distance 3, logical operators `X_7 = Z_0 X_5 Z_6` and `Z_7 = Z_3 Y_4 Y_5`, Table VIII
   ordered basis `seqs7`, full correlated two-qubit gate fault tolerance (`IsTwoQubitGateFT`) and
   ancilla-only fault tolerance, verification of all 42 Table IX hook errors, and verification of
   all 10 Table X safe degeneracies.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode PaperLib.QuantumCode _root_.Matrix

/-! ### 1. Appendix B.1: `[[6, 1, 3]]` Certificate under `M_a` (`revised4_arxiv.tex:2176-2324`) -/

section Code613

/-- Six-qubit cluster graph for the `[[6,1,3]]` MBQC construction (Fig. 6(a)). -/
@[nolint defsWithUnderscore]
def graph6 : SimpleGraph (Fin 6) where
  Adj i j :=
    let a := min i.1 j.1
    let b := max i.1 j.1
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4 ∨ b = 5)) ∨
    (a = 2 ∧ (b = 4 ∨ b = 5)) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5)
  symm := ⟨fun _ _ h ↦ by simpa [Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun i h ↦ by simp only [min_self, max_self] at h; omega⟩

@[nolint defsWithUnderscore]
instance instDecidableRelGraph6Adj : DecidableRel graph6.Adj := fun i j ↦
  inferInstanceAs (Decidable (let a := min i.1 j.1; let b := max i.1 j.1
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4 ∨ b = 5)) ∨
    (a = 2 ∧ (b = 4 ∨ b = 5)) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5)))

/-- Message-adjacency vector for the `[[6,1,3]]` construction (`{0, 3, 4}`). -/
@[nolint defsWithUnderscore]
def msg6 : Fin 6 → ZMod 2 := ![1, 0, 0, 1, 1, 0]

/-- `X` parity-check matrix of the `[[6,1,3]]` certificate (Table VI). -/
@[nolint defsWithUnderscore]
def hx613 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- `Z` parity-check matrix of the `[[6,1,3]]` certificate (Table VI). -/
@[nolint defsWithUnderscore]
def hz613 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  ![![1, 0, 1, 0, 1, 1], ![1, 1, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 1],
    ![0, 0, 0, 1, 0, 1], ![0, 1, 1, 1, 1, 0]]

private def hx613Nat : ℕ → ℕ
  | 0 => 0b000010 | 1 => 0b000100 | 2 => 0b001001 | 3 => 0b010001 | 4 => 0b100000 | _ => 0

private def hz613Nat : ℕ → ℕ
  | 0 => 0b110101 | 1 => 0b110011 | 2 => 0b101111 | 3 => 0b101000 | 4 => 0b011110 | _ => 0

private lemma hx613_bm :
    (fun m ↦ if h : m < 5 then bmOfVec (hx613.row ⟨m, h⟩) else 0) = hx613Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => simp [hx613Nat]

private lemma hz613_bm :
    (fun m ↦ if h : m < 5 then bmOfVec (hz613.row ⟨m, h⟩) else 0) = hz613Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => simp [hz613Nat]

private lemma skipPivot_zero_fin5 (i : Fin 5) : skipPivot (0 : Fin 6) i = i.succ :=
  Fin.ext (by rw [skipPivot_val]; simp)

theorem firstPivot?_msg6 : firstPivot? msg6 = some 0 := by
  rw [firstPivot?_def]; decide

theorem encodeSingleMessageHX_msg6 : encodeSingleMessageHX msg6 0 = hx613 := by
  ext i j
  rw [encodeSingleMessageHX_apply, skipPivot_zero_fin5]
  fin_cases i <;> fin_cases j <;> decide

theorem encodeSingleMessageHZ_graph6 : encodeSingleMessageHZ graph6 msg6 0 = hz613 := by
  ext i j
  rw [encodeSingleMessageHZ_apply, skipPivot_zero_fin5, SimpleGraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem algorithm1_graph6 :
    algorithm1 (by omega) graph6 (Matrix.of fun i (_ : Fin 1) ↦ msg6 i) =
      some (hx613, hz613) := by
  simpa [encodeSingleMessageHX_msg6, encodeSingleMessageHZ_graph6] using
    algorithm1_single_eq graph6 msg6 firstPivot?_msg6

theorem isSymplecticCheckPair_code613 : IsSymplecticCheckPair hx613 hz613 :=
  (algorithm1_sound (by omega) graph6 _ algorithm1_graph6).1

theorem linearIndependent_code613 :
    LinearIndependent (ZMod 2) (fun i : Fin 5 ↦ (hx613.row i, hz613.row i)) :=
  (algorithm1_sound (by omega) graph6 _ algorithm1_graph6).2.1

theorem isStabilizerSubgroup_code613 :
    IsStabilizerSubgroup (checkStabilizerSubgroup hx613 hz613) :=
  (algorithm1_sound (by omega) graph6 _ algorithm1_graph6).2.2.1

theorem finrank_stabilizerCodespace_code613 :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx613 hz613)) = 2 := by
  simpa only [pow_one] using (algorithm1_sound (by omega) graph6 _ algorithm1_graph6).2.2.2

theorem not_isCSSPair_code613 : ¬ IsCSSPair hx613 hz613 := by
  rw [isCSSPair_iff]; decide

theorem stabilizerMinDist_code613 :
    stabilizerMinDist (checkStabilizerSubgroup hx613 hz613) = 3 := by
  have hsyn : checkPairSyndrome hx613 hz613 (mbqcLogicalZ msg6).1 (mbqcLogicalZ msg6).2 = 0 := by
    rw [← encodeSingleMessageHX_msg6, ← encodeSingleMessageHZ_graph6]
    exact checkPairSyndrome_mbqcLogicalZ graph6 msg6 (by decide)
  have hnot : mbqcLogicalZ msg6 ∉ checkRowSpace hx613 hz613 := by
    rw [← encodeSingleMessageHX_msg6, ← encodeSingleMessageHZ_graph6]
    exact mbqcLogicalZ_not_mem_checkRowSpace graph6 msg6 (by decide)
  exact stabilizerMinDist_eq_three_of_witness isSymplecticCheckPair_code613
    linearIndependent_code613 hx613_bm hz613_bm (mbqcLogicalZ msg6).1 (mbqcLogicalZ msg6).2
    hsyn hnot (by rw [pauliSymplecticWeight_def, mbqcLogicalZ_def]; decide) (by decide)

/-- Logical operators `Z_6 = Z_0 Z_3 Z_4` and `X_6 = Z_0 X_3 Z_5` of the `[[6,1,3]]` code,
obtained from `mbqcLogicalZ` and `mbqcLogicalX` modulo stabilizer row `2` (or pivot `3`). -/
theorem logical_code613_eq :
    mbqcLogicalZ msg6 = seqPair [(0, .Z), (3, .Z), (4, .Z)] ∧
    ((mbqcLogicalX graph6 0).1 + hx613.row 2, (mbqcLogicalX graph6 0).2 + hz613.row 2) =
      seqPair [(0, .Z), (3, .X), (5, .Z)] ∧
    mbqcLogicalX graph6 3 = seqPair [(0, .Z), (3, .X), (5, .Z)] := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    (ext q
     simp only [mbqcLogicalZ_def, mbqcLogicalX_def, seqPair_def, seqX_cons, seqX_nil,
       seqZ_cons, seqZ_nil, PauliLabel.xBit_X, PauliLabel.xBit_Z, PauliLabel.zBit_X,
       PauliLabel.zBit_Z, Pi.add_apply, Matrix.row_apply, SimpleGraph.adjMatrix_apply]
     fin_cases q <;> decide)

theorem logical_code613_comm_anticomm :
    checkPairSyndrome hx613 hz613
      (seqX [(0, .Z), (3, .Z), (4, .Z)]) (seqZ [(0, .Z), (3, .Z), (4, .Z)]) = 0 ∧
    checkPairSyndrome hx613 hz613
      (seqX [(0, .Z), (3, .X), (5, .Z)]) (seqZ [(0, .Z), (3, .X), (5, .Z)]) = 0 ∧
    symplecticPairing
      (seqX ([(0, .Z), (3, .Z), (4, .Z)] : PauliSeq (Fin 6)))
      (seqZ [(0, .Z), (3, .Z), (4, .Z)])
      (seqX ([(0, .Z), (3, .X), (5, .Z)] : PauliSeq (Fin 6)))
      (seqZ [(0, .Z), (3, .X), (5, .Z)]) = 1 := by
  rw [← seqPair_fst ([(0, .Z), (3, .Z), (4, .Z)] : PauliSeq (Fin 6)),
    ← seqPair_snd ([(0, .Z), (3, .Z), (4, .Z)] : PauliSeq (Fin 6)),
    ← seqPair_fst ([(0, .Z), (3, .X), (5, .Z)] : PauliSeq (Fin 6)),
    ← seqPair_snd ([(0, .Z), (3, .X), (5, .Z)] : PauliSeq (Fin 6)),
    ← logical_code613_eq.1, ← logical_code613_eq.2.2]
  have h1 : checkPairSyndrome hx613 hz613 (mbqcLogicalZ msg6).1 (mbqcLogicalZ msg6).2 = 0 := by
    rw [← encodeSingleMessageHX_msg6, ← encodeSingleMessageHZ_graph6]
    exact checkPairSyndrome_mbqcLogicalZ graph6 msg6 (by decide)
  have h2 : checkPairSyndrome hx613 hz613
      (mbqcLogicalX graph6 3).1 (mbqcLogicalX graph6 3).2 = 0 := by
    rw [checkPairSyndrome_def, mbqcLogicalX_def]
    ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.row_apply,
      SimpleGraph.adjMatrix_apply, Pi.zero_apply]
    fin_cases i <;> decide
  have h3 : symplecticPairing (mbqcLogicalZ msg6).1 (mbqcLogicalZ msg6).2
      (mbqcLogicalX graph6 3).1 (mbqcLogicalX graph6 3).2 = 1 :=
    symplecticPairing_mbqcLogicalZ_mbqcLogicalX graph6 msg6 (by decide)
  exact ⟨h1, h2, h3⟩

theorem distinctSingleSyndromeCount_code613 : distinctSingleSyndromeCount hx613 hz613 = 17 := by
  rw [distinctSingleSyndromeCount_eq_bmKappa, hx613_bm, hz613_bm]; decide

theorem unusedSyndromeCount_code613 : unusedSyndromeCount hx613 hz613 = 14 := by
  rw [unusedSyndromeCount_def, distinctSingleSyndromeCount_code613]; decide

/-- Interaction-ordered stabilizer basis for the `[[6,1,3]]` certificate (Table VI). -/
@[nolint defsWithUnderscore]
def seqs6 : Fin 5 → PauliSeq (Fin 6)
  | 0 => [(0, .Z), (1, .X), (4, .Z), (2, .Z), (5, .Z)]
  | 1 => [(0, .Z), (1, .Z), (4, .Z), (2, .X), (5, .Z)]
  | 2 => [(0, .Y), (2, .Z), (3, .Y), (1, .Z), (5, .Z)]
  | 3 => [(0, .X), (3, .Z), (4, .X), (5, .Z)]
  | 4 => [(1, .Z), (5, .X), (3, .Z), (2, .Z), (4, .Z)]

theorem isOrderedBasis_code613 : IsOrderedBasis hx613 hz613 seqs6 :=
  isOrderedBasis_of_bm (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)

theorem isOneQubitAncillaFT_code613 : IsOneQubitAncillaFT hx613 hz613 seqs6 := by
  apply isOneQubitAncillaFT_of_bmCheckLookupFT
  rw [hx613_bm, hz613_bm]; decide

theorem not_isTwoQubitGateFT_code613 : ¬ IsTwoQubitGateFT hx613 hz613 seqs6 := by
  intro hft; have hbm := bmCheckLookupFT_of_isTwoQubitGateFT hft
  rw [hx613_bm, hz613_bm] at hbm; exact absurd hbm (by decide)

/-- Unique repeated single-qubit syndrome of `[[6,1,3]]` (`eq:six-safe-degeneracy`):
`s(Y_1) = s(Y_2) = 11101` with `Y_1^† Y_2 = g_1 g_2`. -/
theorem eq_six_safe_degeneracy :
    pauliLabelSyndrome hx613 hz613 1 .Y = synVecOfBits 5 0b11101 ∧
    pauliLabelSyndrome hx613 hz613 2 .Y = synVecOfBits 5 0b11101 ∧
    pauliLabelPair 1 .Y + pauliLabelPair 2 .Y =
      (hx613.row 0 + hx613.row 1, hz613.row 0 + hz613.row 1) := by
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
  · ext i; rw [pauliLabelSyndrome_apply_Y, synVecOfBits_apply]; fin_cases i <;> decide
  · ext i; rw [pauliLabelSyndrome_apply_Y, synVecOfBits_apply]; fin_cases i <;> decide
  · ext q
    simp only [Prod.fst_add, Pi.add_apply, pauliLabelPair_fst, PauliLabel.xBit_Y,
      Matrix.row_apply]
    fin_cases q <;> decide
  · ext q
    simp only [Prod.snd_add, Pi.add_apply, pauliLabelPair_snd, PauliLabel.zBit_Y,
      Matrix.row_apply]
    fin_cases q <;> decide

/-- Complete list of 9 ancilla-only hook errors and syndromes for `[[6,1,3]]`
(Table VII, `tab:errors_due_to_faults_6_1_3`, written in prefix representative form). -/
@[nolint defsWithUnderscore]
def table613HookRows : List (PauliSeq (Fin 6) × ℕ) :=
  [([(0, .Z), (1, .X)], 0b01011),
   ([(0, .Z), (1, .X), (4, .Z)], 0b01001),
   ([(0, .Z), (1, .Z)], 0b10110),
   ([(0, .Z), (1, .Z), (4, .Z)], 0b10100),
   ([(0, .Y), (2, .Z)], 0b10010),
   ([(0, .Y), (2, .Z), (3, .Y)], 0b10001),
   ([(0, .X), (3, .Z)], 0b11000),
   ([(1, .Z), (5, .X)], 0b01110),
   ([(1, .Z), (3, .Z), (5, .X)], 0b01010)]

theorem table613HookRows_verified :
    ∀ row ∈ table613HookRows,
      checkPairSyndrome hx613 hz613 (seqX row.1) (seqZ row.1) = synVecOfBits 5 row.2 := by
  apply checkPairSyndrome_eq_synVecOfBits_of_bmCheckSyndromeTable
  rw [hx613_bm, hz613_bm]; decide

private lemma row_mem_checkRowSpace_code613 (i : Fin 5) :
    (hx613.row i, hz613.row i) ∈ checkRowSpace hx613 hz613 := by
  rw [mem_checkRowSpace_iff]
  refine ⟨Pi.single i 1, Prod.ext ?_ ?_⟩ <;>
    (ext q; simp [Matrix.vecMul, dotProduct, Matrix.row_apply, Pi.single_apply])

private lemma ancillaHook_prefix_equiv_row {i : Fin 5} {k : ℕ} {row : PauliSeq (Fin 6) × ℕ}
    (hrow : row ∈ table613HookRows)
    (hpref : bmSeqPair ((seqs6 i).take k) = bmSeqPair row.1) :
    ancillaHookError (seqs6 i) k + seqPair row.1 ∈ checkRowSpace hx613 hz613 ∧
    checkPairSyndrome hx613 hz613 (ancillaHookError (seqs6 i) k).1
      (ancillaHookError (seqs6 i) k).2 = synVecOfBits 5 row.2 := by
  have heq : seqPair ((seqs6 i).take k) = seqPair row.1 := by
    rw [bmSeqPair_eq, bmSeqPair_eq] at hpref
    rcases Prod.mk.inj hpref with ⟨hx, hz⟩
    rw [seqPair_def, seqPair_def]
    exact Prod.ext (bmOfVec_inj hx) (bmOfVec_inj hz)
  have hsum : ancillaHookError (seqs6 i) k + seqPair row.1 = (hx613.row i, hz613.row i) := by
    rw [ancillaHookError_def, ← heq, add_comm, seqPair_take_add_drop]
    exact ((isOrderedBasis_def hx613 hz613 seqs6).mp isOrderedBasis_code613 i).2
  have hmem : ancillaHookError (seqs6 i) k + seqPair row.1 ∈ checkRowSpace hx613 hz613 := by
    rw [hsum]; exact row_mem_checkRowSpace_code613 i
  refine ⟨hmem, ?_⟩
  have hsyn0 : checkPairSyndrome hx613 hz613
      (ancillaHookError (seqs6 i) k + seqPair row.1).1
      (ancillaHookError (seqs6 i) k + seqPair row.1).2 = 0 :=
    checkPairSyndrome_eq_zero_of_mem_checkRowSpace isSymplecticCheckPair_code613 hmem
  rw [Prod.fst_add, Prod.snd_add, checkPairSyndrome_add] at hsyn0
  have hsyn_eq : checkPairSyndrome hx613 hz613 (ancillaHookError (seqs6 i) k).1
      (ancillaHookError (seqs6 i) k).2 =
      checkPairSyndrome hx613 hz613 (seqX row.1) (seqZ row.1) := by
    ext j
    have hj := congrFun hsyn0 j
    simp only [Pi.add_apply, Pi.zero_apply, seqPair_fst, seqPair_snd] at hj
    have hadd := congrArg (· + checkPairSyndrome hx613 hz613 (seqX row.1) (seqZ row.1) j) hj
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using hadd
  exact hsyn_eq.trans (table613HookRows_verified row hrow)

/-- Every uncorrectable ancilla-only hook error of `seqs6` is stabilizer-equivalent to one of the
9 prefix representatives in `table613HookRows` (with matching syndrome). -/
theorem table613HookRows_covers_uncorrectable :
    ∀ e ∈ Finset.univ.biUnion
        (fun i : Fin 5 ↦ uncorrectableAncillaHooks hx613 hz613 (seqs6 i)),
      ∃ row ∈ table613HookRows,
        e + seqPair row.1 ∈ checkRowSpace hx613 hz613 ∧
        checkPairSyndrome hx613 hz613 e.1 e.2 = synVecOfBits 5 row.2 := by
  intro e he
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨⟨k, hk, rfl⟩, hunc⟩ := mem_uncorrectableAncillaHooks_iff.mp hi
  have hrow : seqPair (seqs6 i) ∈ checkRowSpace hx613 hz613 := by
    rw [((isOrderedBasis_def hx613 hz613 seqs6).mp isOrderedBasis_code613 i).2]
    exact row_mem_checkRowSpace_code613 i
  have hk_not0 : k ≠ 0 := fun h0 ↦ by
    subst h0
    have h1 := (isUncorrectableError_def _ _ _).mp hunc |>.2 (seqPair (seqs6 i)) hrow
    simp only [ancillaHookError_zero] at h1
    have hz : ∀ x : Fin 6 → ZMod 2, x + x = 0 := fun x ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
    simp [hz] at h1
  have hk_not1 : k ≠ 1 := fun h1 ↦ by
    subst h1
    have hne : seqs6 i ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hgt := (isUncorrectableError_def _ _ _).mp hunc |>.2 (seqPair (seqs6 i)) hrow
    rw [← Prod.fst_add, ← Prod.snd_add, ancillaHookError_one_add_first hne,
      pauliSymplecticWeight_pauliLabelPair] at hgt; omega
  have hk_notlast : k ≠ (seqs6 i).length - 1 := fun hl ↦ by
    subst hl
    have hgt := (isUncorrectableError_def _ _ _).mp hunc |>.1
    rw [ancillaHookError_last (by omega), pauliSymplecticWeight_pauliLabelPair] at hgt; omega
  fin_cases i
  · have hk' : k = 2 ∨ k = 3 := by simp [seqs6] at hk hk_notlast; omega
    rcases hk' with rfl | rfl
    · exact ⟨([(0, .Z), (1, .X)], 0b01011), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
    · exact ⟨([(0, .Z), (1, .X), (4, .Z)], 0b01001), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
  · have hk' : k = 2 ∨ k = 3 := by simp [seqs6] at hk hk_notlast; omega
    rcases hk' with rfl | rfl
    · exact ⟨([(0, .Z), (1, .Z)], 0b10110), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
    · exact ⟨([(0, .Z), (1, .Z), (4, .Z)], 0b10100), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
  · have hk' : k = 2 ∨ k = 3 := by simp [seqs6] at hk hk_notlast; omega
    rcases hk' with rfl | rfl
    · exact ⟨([(0, .Y), (2, .Z)], 0b10010), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
    · exact ⟨([(0, .Y), (2, .Z), (3, .Y)], 0b10001), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
  · have hk' : k = 2 := by simp [seqs6] at hk hk_notlast; omega
    subst hk'
    exact ⟨([(0, .X), (3, .Z)], 0b11000), by simp [table613HookRows],
      ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
  · have hk' : k = 2 ∨ k = 3 := by simp [seqs6] at hk hk_notlast; omega
    rcases hk' with rfl | rfl
    · exact ⟨([(1, .Z), (5, .X)], 0b01110), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩
    · exact ⟨([(1, .Z), (3, .Z), (5, .X)], 0b01010), by simp [table613HookRows],
        ancillaHook_prefix_equiv_row (by simp [table613HookRows]) (by decide)⟩

end Code613

/-! ### 2. Appendix B.2: `[[7, 1, 3]]` Certificate under `M_c` (`revised4_arxiv.tex:2219-2486`) -/

section Code713

/-- Seven-qubit cluster graph for the `[[7,1,3]]` MBQC construction (Fig. 6(b)). -/
@[nolint defsWithUnderscore]
def graph7 : SimpleGraph (Fin 7) where
  Adj i j :=
    let a := min i.1 j.1
    let b := max i.1 j.1
    (a = 0 ∧ (b = 2 ∨ b = 5 ∨ b = 6)) ∨ (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 4)) ∨ (a = 3 ∧ b = 6) ∨ (a = 5 ∧ b = 6)
  symm := ⟨fun _ _ h ↦ by simpa [Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun i h ↦ by simp only [min_self, max_self] at h; omega⟩

@[nolint defsWithUnderscore]
instance instDecidableRelGraph7Adj : DecidableRel graph7.Adj := fun i j ↦
  inferInstanceAs (Decidable (let a := min i.1 j.1; let b := max i.1 j.1
    (a = 0 ∧ (b = 2 ∨ b = 5 ∨ b = 6)) ∨ (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 4)) ∨ (a = 3 ∧ b = 6) ∨ (a = 5 ∧ b = 6)))

/-- Message-adjacency vector for the `[[7,1,3]]` construction (all 7 data qubits). -/
@[nolint defsWithUnderscore]
def msg7 : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 1, 1, 1]

/-- `X` parity-check matrix of the `[[7,1,3]]` correlated certificate (Table VIII). -/
@[nolint defsWithUnderscore]
def hx713 : Matrix (Fin 6) (Fin 7) (ZMod 2) :=
  ![![0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1]]

/-- `Z` parity-check matrix of the `[[7,1,3]]` correlated certificate (Table VIII). -/
@[nolint defsWithUnderscore]
def hz713 : Matrix (Fin 6) (Fin 7) (ZMod 2) :=
  ![![1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 0]]

private def hx713Nat : ℕ → ℕ
  | 0 => 0b0101000 | 1 => 0b0011000 | 2 => 0b0000110
  | 3 => 0b0001001 | 4 => 0b0100010 | 5 => 0b1000100 | _ => 0

private def hz713Nat : ℕ → ℕ
  | 0 => 0b0000111 | 1 => 0b1000000 | 2 => 0b1000001
  | 3 => 0b0100010 | 4 => 0b0011001 | 5 => 0b0110010 | _ => 0

private lemma hx713_bm :
    (fun m ↦ if h : m < 6 then bmOfVec (hx713.row ⟨m, h⟩) else 0) = hx713Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => simp [hx713Nat]

private lemma hz713_bm :
    (fun m ↦ if h : m < 6 then bmOfVec (hz713.row ⟨m, h⟩) else 0) = hz713Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => simp [hz713Nat]

private lemma skipPivot_zero_fin6 (i : Fin 6) : skipPivot (0 : Fin 7) i = i.succ :=
  Fin.ext (by rw [skipPivot_val]; simp)

private def basisMat7 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![1, 0, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 1, 1, 1]]

private def basisMat7Inv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]

private lemma basisMat7_mul_hx713 : basisMat7 * hx713 = encodeSingleMessageHX msg7 0 := by
  ext i j
  rw [encodeSingleMessageHX_apply, skipPivot_zero_fin6, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma basisMat7_mul_hz713 : basisMat7 * hz713 = encodeSingleMessageHZ graph7 msg7 0 := by
  ext i j
  rw [encodeSingleMessageHZ_apply, skipPivot_zero_fin6, SimpleGraph.adjMatrix_apply,
    Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma basisMat7Inv_mul_basisMat7 : basisMat7Inv * basisMat7 = 1 := by
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> decide

private lemma basisMat7Inv_mul_encHX : basisMat7Inv * encodeSingleMessageHX msg7 0 = hx713 := by
  rw [← basisMat7_mul_hx713, ← Matrix.mul_assoc, basisMat7Inv_mul_basisMat7, Matrix.one_mul]

private lemma basisMat7Inv_mul_encHZ :
    basisMat7Inv * encodeSingleMessageHZ graph7 msg7 0 = hz713 := by
  rw [← basisMat7_mul_hz713, ← Matrix.mul_assoc, basisMat7Inv_mul_basisMat7, Matrix.one_mul]

/-- The Table VIII generator basis `(hx713, hz713)` spans the exact same stabilizer rowspace
as the MBQC single-message encoding of `(graph7, msg7)` with pivot `0`. -/
theorem checkRowSpace_code713_eq_mbqc :
    checkRowSpace hx713 hz713 =
      checkRowSpace (encodeSingleMessageHX msg7 0) (encodeSingleMessageHZ graph7 msg7 0) := by
  ext v
  simp only [mem_checkRowSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ᵥ* basisMat7Inv, Prod.ext ?_ ?_⟩
    · dsimp only; rw [Matrix.vecMul_vecMul, basisMat7Inv_mul_encHX]
    · dsimp only; rw [Matrix.vecMul_vecMul, basisMat7Inv_mul_encHZ]
  · rintro ⟨c, rfl⟩
    refine ⟨c ᵥ* basisMat7, Prod.ext ?_ ?_⟩
    · dsimp only; rw [Matrix.vecMul_vecMul, basisMat7_mul_hx713]
    · dsimp only; rw [Matrix.vecMul_vecMul, basisMat7_mul_hz713]

theorem isSymplecticCheckPair_code713 : IsSymplecticCheckPair hx713 hz713 := by
  rw [isSymplecticCheckPair_iff]
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem linearIndependent_code713 :
    LinearIndependent (ZMod 2) (fun i : Fin 6 ↦ (hx713.row i, hz713.row i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_encodeSingleMessage (piv := 0) graph7 msg7 (by decide))
  have hcX : c ᵥ* hx713 = 0 := by
    ext q
    have h1 := congrArg (fun p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) ↦ p.1 q) hc
    simpa [Prod.fst_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row_apply] using h1
  have hcZ : c ᵥ* hz713 = 0 := by
    ext q
    have h2 := congrArg (fun p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) ↦ p.2 q) hc
    simpa [Prod.snd_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row_apply] using h2
  have hcX' : (c ᵥ* basisMat7Inv) ᵥ* encodeSingleMessageHX msg7 0 = 0 := by
    rwa [Matrix.vecMul_vecMul, basisMat7Inv_mul_encHX]
  have hcZ' : (c ᵥ* basisMat7Inv) ᵥ* encodeSingleMessageHZ graph7 msg7 0 = 0 := by
    rwa [Matrix.vecMul_vecMul, basisMat7Inv_mul_encHZ]
  have hcb : c ᵥ* basisMat7Inv = 0 := by
    ext j
    refine hli (c ᵥ* basisMat7Inv) ?_ j
    refine Prod.ext ?_ ?_ <;> ext q
    · simpa [Prod.fst_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row_apply] using
        congrFun hcX' q
    · simpa [Prod.snd_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row_apply] using
        congrFun hcZ' q
  have hc0 : c = 0 := by
    have h := congrArg (· ᵥ* basisMat7) hcb
    rwa [Matrix.vecMul_vecMul, basisMat7Inv_mul_basisMat7, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h
  intro i; exact congrFun hc0 i

theorem isStabilizerSubgroup_code713 :
    IsStabilizerSubgroup (checkStabilizerSubgroup hx713 hz713) :=
  isStabilizerSubgroup_checkStabilizerSubgroup
    isSymplecticCheckPair_code713 linearIndependent_code713

theorem finrank_stabilizerCodespace_code713 :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx713 hz713)) = 2 := by
  have h := finrank_stabilizerCodespace_checkStabilizerSubgroup
    isSymplecticCheckPair_code713 linearIndependent_code713 (by decide)
  simpa using h

theorem not_isCSSPair_code713 : ¬ IsCSSPair hx713 hz713 := by
  rw [isCSSPair_iff]; decide

/-- Logical operators `X_7 = Z_0 X_5 Z_6` and `Z_7 = Z_3 Y_4 Y_5` (`eq:seven-logical-pair`):
both have zero syndrome, lie outside the stabilizer rowspace, and mutually anticommute. -/
theorem logical_code713_spec :
    checkPairSyndrome hx713 hz713
      (seqX [(0, .Z), (5, .X), (6, .Z)]) (seqZ [(0, .Z), (5, .X), (6, .Z)]) = 0 ∧
    seqPair [(0, .Z), (5, .X), (6, .Z)] ∉ checkRowSpace hx713 hz713 ∧
    checkPairSyndrome hx713 hz713
      (seqX [(3, .Z), (4, .Y), (5, .Y)]) (seqZ [(3, .Z), (4, .Y), (5, .Y)]) = 0 ∧
    seqPair [(3, .Z), (4, .Y), (5, .Y)] ∉ checkRowSpace hx713 hz713 ∧
    symplecticPairing
      (seqX ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7)))
      (seqZ [(3, .Z), (4, .Y), (5, .Y)])
      (seqX ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7)))
      (seqZ [(0, .Z), (5, .X), (6, .Z)]) = 1 := by
  have hX7bm := bmSeqPair_eq ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7))
  have hZ7bm := bmSeqPair_eq ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7))
  have hX7x : bmOfVec (seqX ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7))) =
      (bmSeqPair ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7))).1 := by rw [hX7bm]
  have hX7z : bmOfVec (seqZ ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7))) =
      (bmSeqPair ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7))).2 := by rw [hX7bm]
  have hZ7x : bmOfVec (seqX ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7))) =
      (bmSeqPair ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7))).1 := by rw [hZ7bm]
  have hZ7z : bmOfVec (seqZ ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7))) =
      (bmSeqPair ([(3, .Z), (4, .Y), (5, .Y)] : PauliSeq (Fin 7))).2 := by rw [hZ7bm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply bmOfVec_inj
    rw [← bmSynAux_eq_bmOfVec, hx713_bm, hz713_bm, bmOfVec_zero, hX7x, hX7z]; decide
  · rw [seqPair_def, ← bmInRowSpace_iff, hx713_bm, hz713_bm, hX7x, hX7z]; decide
  · apply bmOfVec_inj
    rw [← bmSynAux_eq_bmOfVec, hx713_bm, hz713_bm, bmOfVec_zero, hZ7x, hZ7z]; decide
  · rw [seqPair_def, ← bmInRowSpace_iff, hx713_bm, hz713_bm, hZ7x, hZ7z]; decide
  · rw [symplecticPairing_def]
    simp only [seqX_cons, seqX_nil, seqZ_cons, seqZ_nil, PauliLabel.xBit_X, PauliLabel.xBit_Z,
      PauliLabel.xBit_Y, PauliLabel.zBit_X, PauliLabel.zBit_Z, PauliLabel.zBit_Y,
      dotProduct, Pi.add_apply, Pi.zero_apply]
    decide

theorem stabilizerMinDist_code713 :
    stabilizerMinDist (checkStabilizerSubgroup hx713 hz713) = 3 :=
  stabilizerMinDist_eq_three_of_witness isSymplecticCheckPair_code713 linearIndependent_code713
    hx713_bm hz713_bm (seqX [(0, .Z), (5, .X), (6, .Z)]) (seqZ [(0, .Z), (5, .X), (6, .Z)])
    logical_code713_spec.1
    (seqPair_def ([(0, .Z), (5, .X), (6, .Z)] : PauliSeq (Fin 7)) ▸ logical_code713_spec.2.1)
    (by rw [pauliSymplecticWeight_seqPair_of_valid (by rw [isValidPauliSeq_def]; decide)]; rfl)
    (by decide)

theorem distinctSingleSyndromeCount_code713 : distinctSingleSyndromeCount hx713 hz713 = 21 := by
  rw [distinctSingleSyndromeCount_eq_bmKappa, hx713_bm, hz713_bm]; decide

theorem unusedSyndromeCount_code713 : unusedSyndromeCount hx713 hz713 = 42 := by
  rw [unusedSyndromeCount_def, distinctSingleSyndromeCount_code713]; decide

/-- Interaction-ordered stabilizer basis for the `[[7,1,3]]` certificate (Table VIII). -/
@[nolint defsWithUnderscore]
def seqs7 : Fin 6 → PauliSeq (Fin 7)
  | 0 => [(1, .Z), (3, .X), (0, .Z), (5, .X), (2, .Z)]
  | 1 => [(3, .X), (4, .X), (6, .Z)]
  | 2 => [(1, .X), (0, .Z), (6, .Z), (2, .X)]
  | 3 => [(0, .X), (3, .X), (1, .Z), (5, .Z)]
  | 4 => [(1, .X), (0, .Z), (3, .Z), (4, .Z), (5, .X)]
  | 5 => [(2, .X), (6, .X), (5, .Z), (1, .Z), (4, .Z)]

theorem isOrderedBasis_code713 : IsOrderedBasis hx713 hz713 seqs7 :=
  isOrderedBasis_of_bm (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)

private def vecOfBm {n : ℕ} (m : ℕ) (j : Fin n) : ZMod 2 :=
  if m.testBit j.1 then 1 else 0

private lemma bmOfVec_vecOfBm {n : ℕ} {m : ℕ} (hm : m < 2 ^ n) :
    bmOfVec (vecOfBm (n := n) m) = m := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < n
  · rw [bmOfVec_testBit _ ⟨j, hj⟩]
    simp only [vecOfBm]
    by_cases h : m.testBit j = true <;> simp [h]
  · rw [bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj)]
    have hlt : m < 2 ^ j :=
      lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    decide

private def lookup713_0 (b3 b2 b1 b0 : Bool) : ℕ × ℕ :=
  if b3 then
    if b2 then if b1 then (if b0 then (32, 13) else (0, 42)) else (if b0 then (0, 0) else (32, 4))
    else if b1 then (if b0 then (0, 8) else (0, 0)) else (if b0 then (0, 0) else (0, 1))
  else
    if b2 then if b1 then (if b0 then (68, 0) else (64, 0)) else (if b0 then (0, 34) else (32, 5))
    else if b1 then (if b0 then (0, 0) else (0, 16)) else (if b0 then (4, 0) else (0, 0))

private def lookup713_1 (b3 b2 b1 b0 : Bool) : ℕ × ℕ :=
  if b3 then
    if b2 then if b1 then (if b0 then (40, 13) else (8, 42)) else (if b0 then (1, 1) else (0, 0))
    else if b1 then (if b0 then (8, 8) else (48, 16)) else (if b0 then (33, 4) else (48, 0))
  else
    if b2 then if b1 then (if b0 then (0, 0) else (0, 18)) else (if b0 then (1, 0) else (0, 2))
    else if b1 then (if b0 then (0, 0) else (16, 80)) else (if b0 then (0, 32) else (8, 0))

private def lookup713_2 (b3 b2 b1 b0 : Bool) : ℕ × ℕ :=
  if b3 then
    if b2 then if b1 then (if b0 then (32, 50) else (0, 0)) else (if b0 then (0, 0) else (2, 34))
    else if b1 then (if b0 then (2, 16) else (32, 16)) else (if b0 then (2, 0) else (32, 0))
  else
    if b2 then if b1 then (if b0 then (68, 64) else (64, 64)) else (if b0 then (4, 4) else (0, 4))
    else if b1 then (if b0 then (0, 0) else (0, 80)) else (if b0 then (4, 64) else (0, 64))

private def lookup713_3 (b3 b2 b1 b0 : Bool) : ℕ × ℕ :=
  if b3 then
    if b2 then if b1 then (if b0 then (2, 18) else (32, 18)) else (if b0 then (2, 2) else (5, 65))
    else if b1 then (if b0 then (0, 0) else (40, 16)) else (if b0 then (32, 32) else (2, 32))
  else
    if b2 then if b1 then (if b0 then (0, 0) else (0, 0)) else (if b0 then (0, 36) else (5, 64))
    else if b1 then (if b0 then (0, 0) else (16, 16)) else (if b0 then (40, 24) else (16, 0))

private def lookup713 (s : ℕ) : ℕ × ℕ :=
  let b3 := s.testBit 3; let b2 := s.testBit 2; let b1 := s.testBit 1; let b0 := s.testBit 0
  if s.testBit 5 then
    if s.testBit 4 then lookup713_3 b3 b2 b1 b0 else lookup713_2 b3 b2 b1 b0
  else
    if s.testBit 4 then lookup713_1 b3 b2 b1 b0 else lookup713_0 b3 b2 b1 b0

private lemma lookup713_lt (s : ℕ) : (lookup713 s).1 < 128 ∧ (lookup713 s).2 < 128 := by
  have h0 : ∀ a b c d, (lookup713_0 a b c d).1 < 128 ∧ (lookup713_0 a b c d).2 < 128 := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h1 : ∀ a b c d, (lookup713_1 a b c d).1 < 128 ∧ (lookup713_1 a b c d).2 < 128 := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h2 : ∀ a b c d, (lookup713_2 a b c d).1 < 128 ∧ (lookup713_2 a b c d).2 < 128 := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h3 : ∀ a b c d, (lookup713_3 a b c d).1 < 128 ∧ (lookup713_3 a b c d).2 < 128 := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
  dsimp only [lookup713]
  split_ifs <;> first | exact h0 _ _ _ _ | exact h1 _ _ _ _ | exact h2 _ _ _ _ | exact h3 _ _ _ _

private def coeff713 (x : ℕ) : ℕ :=
  let c3 := x.testBit 0
  let c1 := x.testBit 4
  let c5 := x.testBit 6
  let c2 := xor (x.testBit 2) c5
  let c4 := xor (x.testBit 1) c2
  let c0 := xor (x.testBit 5) c4
  (if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
    (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)

private lemma coeff713_lt (x : ℕ) : coeff713 x < 64 := by
  dsimp only [coeff713]
  split_ifs <;> omega

private def inRowSpace713Fast (x z : ℕ) : Bool :=
  bmRowComboAux hx713Nat hz713Nat (coeff713 x) 6 == (x, z)

private lemma bmInRowSpace_of_inRowSpace713Fast {x z : ℕ}
    (h : inRowSpace713Fast x z = true) : bmInRowSpace 6 hx713Nat hz713Nat x z = true := by
  rw [inRowSpace713Fast, beq_iff_eq] at h
  change (if x == 0 && z == 0 then true else
    (List.range (2 ^ 6)).any fun c ↦
      let v := bmRowComboAux hx713Nat hz713Nat c 6
      v.1 == x && v.2 == z) = true
  split_ifs
  · rfl
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨coeff713 x, coeff713_lt x, congrArg Prod.fst h, congrArg Prod.snd h⟩

private def singleErrors7 : List (ℕ × ℕ) :=
  (0, 0) :: (List.range 7).flatMap fun q ↦ [(1 <<< q, 0), (0, 1 <<< q), (1 <<< q, 1 <<< q)]

private def seqTwoQubitHooks7 (seq : PauliSeq (Fin 7)) : List (ℕ × ℕ) :=
  (List.range seq.length).flatMap fun k ↦
    match seq[k]? with
    | none => []
    | some (q, _) =>
      let suf := bmSeqPair (seq.drop (k + 1))
      [suf, (suf.1 ^^^ (1 <<< q.1), suf.2), (suf.1, suf.2 ^^^ (1 <<< q.1)),
        (suf.1 ^^^ (1 <<< q.1), suf.2 ^^^ (1 <<< q.1))]

private def bmCheckLookup713 (errs : List (ℕ × ℕ)) : Bool :=
  errs.all fun e ↦
    let d := lookup713 (bmSynAux 7 hx713Nat hz713Nat e.1 e.2 6)
    inRowSpace713Fast (e.1 ^^^ d.1) (e.2 ^^^ d.2)

private lemma bmCheckLookup713_single : bmCheckLookup713 singleErrors7 = true := by decide

private lemma bmCheckLookup713_hooks (i : Fin 6) :
    bmCheckLookup713 (seqTwoQubitHooks7 (seqs7 i)) = true := by
  fin_cases i <;> decide

private lemma mem_bmSingleErrors7 {a b : Fin 7 → ZMod 2} (hle : pauliSymplecticWeight a b ≤ 1) :
    (bmOfVec a, bmOfVec b) ∈ singleErrors7 := by
  rcases pauliSymplecticWeight_le_one_iff.mp hle with ⟨rfl, rfl⟩ | ⟨q, p, hab⟩
  · simp [singleErrors7, bmOfVec_zero]
  · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
    simp only [singleErrors7, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false]
    right; refine ⟨q.1, q.2, ?_⟩
    cases p <;> simp [bmOfVec_single, bmOfVec_zero]

private lemma mem_bmSeqTwoQubitHooks7 {seq : PauliSeq (Fin 7)} {k : ℕ} (hk : k < seq.length)
    (qOp : Option PauliLabel) :
    (bmOfVec (twoQubitGateError seq k qOp).1, bmOfVec (twoQubitGateError seq k qOp).2) ∈
      seqTwoQubitHooks7 seq := by
  simp only [seqTwoQubitHooks7, List.mem_flatMap, List.mem_range]
  refine ⟨k, hk, ?_⟩
  rw [List.getElem?_eq_getElem hk]
  rcases hkp : seq[k] with ⟨q, p⟩
  rw [twoQubitGateError_of_lt hk, hkp, Prod.fst_add, Prod.snd_add, bmOfVec_add, bmOfVec_add]
  cases qOp with
  | none => simp [bmSeqPair_eq, bmOfVec_zero, Nat.zero_xor]
  | some qL => cases qL <;> simp [bmOfVec_single, bmOfVec_zero, bmSeqPair_eq, Nat.xor_comm]

private lemma inRowSpace713Fast_of_bmCheckLookup713 {errs : List (ℕ × ℕ)}
    (h : bmCheckLookup713 errs = true) {x z : ℕ} (hm : (x, z) ∈ errs) :
    inRowSpace713Fast (x ^^^ (lookup713 (bmSynAux 7 hx713Nat hz713Nat x z 6)).1)
      (z ^^^ (lookup713 (bmSynAux 7 hx713Nat hz713Nat x z 6)).2) = true :=
  List.all_eq_true.mp h (x, z) hm

private lemma lookup713_mem_rowSpace {e : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)}
    (hok : inRowSpace713Fast
      (bmOfVec e.1 ^^^ (lookup713 (bmSynAux 7 hx713Nat hz713Nat (bmOfVec e.1)
        (bmOfVec e.2) 6)).1)
      (bmOfVec e.2 ^^^ (lookup713 (bmSynAux 7 hx713Nat hz713Nat (bmOfVec e.1)
        (bmOfVec e.2) 6)).2) = true) :
    let d := lookup713 (bmOfVec (checkPairSyndrome hx713 hz713 e.1 e.2))
    e + (vecOfBm d.1, vecOfBm d.2) ∈ checkRowSpace hx713 hz713 := by
  have hok' := bmInRowSpace_of_inRowSpace713Fast hok
  have hsyn : bmSynAux 7 hx713Nat hz713Nat (bmOfVec e.1) (bmOfVec e.2) 6 =
      bmOfVec (checkPairSyndrome hx713 hz713 e.1 e.2) := by
    rw [← hx713_bm, ← hz713_bm]; exact bmSynAux_eq_bmOfVec hx713 hz713 e.1 e.2
  have hlt := lookup713_lt (bmOfVec (checkPairSyndrome hx713 hz713 e.1 e.2))
  rw [hsyn] at hok'
  rw [← bmOfVec_vecOfBm (n := 7) hlt.1, ← bmOfVec_vecOfBm (n := 7) hlt.2,
    ← bmOfVec_add, ← bmOfVec_add] at hok'
  exact (bmInRowSpace_iff hx713 hz713 _ _).mp (by rwa [hx713_bm, hz713_bm])

theorem isTwoQubitGateFT_code713 : IsTwoQubitGateFT hx713 hz713 seqs7 := by
  rw [isTwoQubitGateFT_def, hasLookupTableDecoder_def]
  let D : (Fin 6 → ZMod 2) → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) := fun σ ↦
    let d := lookup713 (bmOfVec σ)
    (vecOfBm d.1, vecOfBm d.2)
  refine ⟨D, ?_, fun e he ↦ lookup713_mem_rowSpace ?_⟩
  · refine Prod.ext ?_ ?_ <;>
      (ext j; simp [D, bmOfVec_zero, lookup713, lookup713_0, vecOfBm])
  · rcases he with h1 | h2
    · exact inRowSpace713Fast_of_bmCheckLookup713 bmCheckLookup713_single (mem_bmSingleErrors7 h1)
    · rw [twoQubitGateErrorSet_def] at h2
      obtain ⟨i, k, hk, qOp, rfl | rfl⟩ := h2
      · exact inRowSpace713Fast_of_bmCheckLookup713 (bmCheckLookup713_hooks i)
          (mem_bmSeqTwoQubitHooks7 hk qOp)
      · refine inRowSpace713Fast_of_bmCheckLookup713 bmCheckLookup713_single
          (mem_bmSingleErrors7 ?_)
        cases qOp with
        | none => simp
        | some qL =>
          change pauliSymplecticWeight (pauliLabelPair (seqs7 i)[k].1 qL).1
            (pauliLabelPair (seqs7 i)[k].1 qL).2 ≤ 1
          rw [pauliSymplecticWeight_pauliLabelPair]

theorem isOneQubitAncillaFT_code713 : IsOneQubitAncillaFT hx713 hz713 seqs7 := by
  apply isOneQubitAncillaFT_of_bmCheckLookupFT
  rw [hx713_bm, hz713_bm]; decide

/-- Complete list of 42 correlated hook errors and syndromes for `[[7,1,3]]`
(Table IX, `tab:errors_due_to_faults_7`, lines 2374–2452). -/
@[nolint defsWithUnderscore]
def table713HookRows : List (PauliSeq (Fin 7) × ℕ) :=
  [([(1, .Z), (3, .X)], 0b001000),
   ([(1, .Z), (3, .Y)], 0b111100),
   ([(1, .Z), (3, .Z)], 0b111110),
   ([(0, .X), (1, .Z), (3, .X)], 0b100010),
   ([(0, .Y), (1, .Z), (3, .X)], 0b100110),
   ([(0, .Z), (1, .Z), (3, .X)], 0b001100),
   ([(0, .Z), (1, .Z), (3, .X), (5, .X)], 0b001001),
   ([(0, .Z), (1, .Z), (3, .X), (5, .Y)], 0b101011),
   ([(0, .Z), (1, .Z), (3, .X), (5, .Z)], 0b101110),
   ([(3, .X), (4, .X)], 0b000001),
   ([(3, .X), (4, .Y)], 0b010001),
   ([(3, .X), (4, .Z)], 0b010010),
   ([(0, .X), (1, .X)], 0b001111),
   ([(0, .Y), (1, .X)], 0b001011),
   ([(0, .Z), (1, .X)], 0b100001),
   ([(0, .Z), (1, .X), (6, .X)], 0b111001),
   ([(0, .Z), (1, .X), (6, .Y)], 0b111000),
   ([(0, .Z), (1, .X), (6, .Z)], 0b100000),
   ([(0, .X), (3, .X)], 0b101000),
   ([(0, .X), (3, .Y)], 0b011100),
   ([(0, .X), (3, .Z)], 0b011110),
   ([(0, .X), (1, .X), (3, .X)], 0b001101),
   ([(0, .X), (1, .Y), (3, .X)], 0b000111),
   ([(0, .X), (1, .Z), (3, .X)], 0b100010),
   ([(0, .X), (1, .X)], 0b001111),
   ([(0, .Y), (1, .X)], 0b001011),
   ([(0, .Z), (1, .X)], 0b100001),
   ([(0, .Z), (1, .X), (3, .X)], 0b100011),
   ([(0, .Z), (1, .X), (3, .Y)], 0b010111),
   ([(0, .Z), (1, .X), (3, .Z)], 0b010101),
   ([(0, .Z), (1, .X), (3, .Z), (4, .X)], 0b010110),
   ([(0, .Z), (1, .X), (3, .Z), (4, .Y)], 0b000110),
   ([(0, .Z), (1, .X), (3, .Z), (4, .Z)], 0b000101),
   ([(2, .X), (6, .X)], 0b111000),
   ([(2, .X), (6, .Y)], 0b111001),
   ([(2, .X), (6, .Z)], 0b100001),
   ([(2, .X), (5, .X), (6, .X)], 0b111101),
   ([(2, .X), (5, .Y), (6, .X)], 0b011111),
   ([(2, .X), (5, .Z), (6, .X)], 0b011010),
   ([(1, .X), (2, .X), (5, .Z), (6, .X)], 0b111111),
   ([(1, .Y), (2, .X), (5, .Z), (6, .X)], 0b110101),
   ([(1, .Z), (2, .X), (5, .Z), (6, .X)], 0b010000)]

theorem table713_all_verified :
    ∀ row ∈ table713HookRows,
      checkPairSyndrome hx713 hz713 (seqX row.1) (seqZ row.1) = synVecOfBits 6 row.2 := by
  apply checkPairSyndrome_eq_synVecOfBits_of_bmCheckSyndromeTable
  rw [hx713_bm, hz713_bm]; decide

/-- All 10 safe equal-syndrome pairs for the `[[7,1,3]]` correlated certificate
(Table X, `tab:seven-safe-degeneracies`, lines 2469–2478), storing `(E, E', syn, g)`. -/
@[nolint defsWithUnderscore]
def table713SafeDegeneracies : List (PauliSeq (Fin 7) × PauliSeq (Fin 7) × ℕ × Fin 6) :=
  [([(6, .Z)], [(3, .X), (4, .X)], 0b000001, 1),
   ([(5, .X)], [(0, .Z), (1, .X), (3, .Z), (4, .Z)], 0b000101, 4),
   ([(2, .Z)], [(0, .Z), (1, .Z), (3, .X), (5, .X)], 0b001001, 0),
   ([(4, .Z)], [(1, .Z), (2, .X), (5, .Z), (6, .X)], 0b010000, 5),
   ([(2, .X)], [(0, .Z), (1, .X), (6, .Z)], 0b100000, 2),
   ([(2, .X), (6, .Z)], [(0, .Z), (1, .X)], 0b100001, 2),
   ([(5, .Z)], [(0, .X), (1, .Z), (3, .X)], 0b100010, 3),
   ([(0, .Y)], [(0, .Z), (1, .Z), (3, .X), (5, .Z)], 0b101110, 3),
   ([(2, .X), (6, .X)], [(0, .Z), (1, .X), (6, .Y)], 0b111000, 2),
   ([(2, .X), (6, .Y)], [(0, .Z), (1, .X), (6, .X)], 0b111001, 2)]

theorem table713SafeDegeneracies_verified :
    ∀ row ∈ table713SafeDegeneracies,
      checkPairSyndrome hx713 hz713 (seqX row.1) (seqZ row.1) = synVecOfBits 6 row.2.2.1 ∧
      checkPairSyndrome hx713 hz713 (seqX row.2.1) (seqZ row.2.1) = synVecOfBits 6 row.2.2.1 ∧
      seqPair row.1 + seqPair row.2.1 = (hx713.row row.2.2.2, hz713.row row.2.2.2) := by
  have h1 : ∀ row ∈ table713SafeDegeneracies.map (fun r ↦ (r.1, r.2.2.1)),
      checkPairSyndrome hx713 hz713 (seqX row.1) (seqZ row.1) = synVecOfBits 6 row.2 := by
    apply checkPairSyndrome_eq_synVecOfBits_of_bmCheckSyndromeTable
    rw [hx713_bm, hz713_bm]; decide
  have h2 : ∀ row ∈ table713SafeDegeneracies.map (fun r ↦ (r.2.1, r.2.2.1)),
      checkPairSyndrome hx713 hz713 (seqX row.1) (seqZ row.1) = synVecOfBits 6 row.2 := by
    apply checkPairSyndrome_eq_synVecOfBits_of_bmCheckSyndromeTable
    rw [hx713_bm, hz713_bm]; decide
  have hprod : table713SafeDegeneracies.all (fun r ↦
      let p1 := bmSeqPair r.1
      let p2 := bmSeqPair r.2.1
      (p1.1 ^^^ p2.1 == hx713Nat r.2.2.2.1) && (p1.2 ^^^ p2.2 == hz713Nat r.2.2.2.1)) = true := by
    decide
  intro row hmem
  refine ⟨h1 (row.1, row.2.2.1) (List.mem_map.mpr ⟨row, hmem, rfl⟩),
    h2 (row.2.1, row.2.2.1) (List.mem_map.mpr ⟨row, hmem, rfl⟩), ?_⟩
  have hp := List.all_eq_true.mp hprod row hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hxrow : hx713Nat row.2.2.2.1 = bmOfVec (hx713.row row.2.2.2) := by
    have := congrFun hx713_bm row.2.2.2.1
    simpa [row.2.2.2.2] using this.symm
  have hzrow : hz713Nat row.2.2.2.1 = bmOfVec (hz713.row row.2.2.2) := by
    have := congrFun hz713_bm row.2.2.2.1
    simpa [row.2.2.2.2] using this.symm
  rw [bmSeqPair_eq, bmSeqPair_eq, hxrow, hzrow] at hp
  dsimp only at hp
  rw [← bmOfVec_add, ← bmOfVec_add] at hp
  refine Prod.ext ?_ ?_
  · simpa only [Prod.fst_add, seqPair_fst] using bmOfVec_inj hp.1
  · simpa only [Prod.snd_add, seqPair_snd] using bmOfVec_inj hp.2

end Code713

end Papers.arxiv_2501_12072
