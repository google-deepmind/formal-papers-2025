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
public import Papers.arxiv_2501_12072.BitmaskBridge

/-!
# Bare-Ancilla Fault-Tolerance Theory: Hook-Error Bounds and Corollaries 3 & 5

Formalization of `revised4_arxiv.tex` §3.1–3.2 (`arXiv:2501.12072v4`), standard Lean axioms:
1. Lemma 2 (`lemma:one qubit error`, `lemma1_uncorrectableAncillaHooks_*`) and Lemma 4
   (`lemma:two qubit error`, `lemma2_uncorrectableTwoQubitHooks_*`).
2. Correlated prefix equivalence (`correlatedHookErrorPrefix_add_seqPair`,
   `twoQubitGateFT_iff_validErrorSet_correlatedHookErrorPrefix`).
3. Coset counts (`stabilizerCosetCount`, `_le_unusedSyndromeCount`), Corollaries 3 & 5
   (`cor:ancilla-only-count`, `cor:correlated-count`,
   `corollary1_ancillaOnly_cosetCount_le`, `corollary2_correlated_cosetCount_le`).
4. Sharp FT (`oneQubitAncillaFT_iff`, `twoQubitGateFT_iff`), basis invariance, bitmask helpers.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

private lemma zmod2_add_self_cancel_right {α : Type*} (x y : α → ZMod 2) : (x + y) + y = x := by
  ext i; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma zmod2_eq_of_add_eq_zero {α : Type*} {x y : α → ZMod 2} (h : x + y = 0) : x = y := by
  simpa [zmod2_add_self_cancel_right] using congrArg (· + y) h

private lemma zmod2_pair_add_self {ι : Type*} (x : (ι → ZMod 2) × (ι → ZMod 2)) : x + x = 0 :=
  Prod.ext (funext fun _ ↦ CharTwo.add_self_eq_zero _) (funext fun _ ↦ CharTwo.add_self_eq_zero _)

private lemma zmod2_pair_eq_add_of_add_eq {ι : Type*}
    {a b c : (ι → ZMod 2) × (ι → ZMod 2)} (h : a + b = c) : a + c = b := by
  rw [← h]; apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])

/-! ### 1. Lemma 2 (`lemma:one qubit error`): Uncorrectable Single-Qubit Ancilla Hook Errors
(`revised4_arxiv.tex:490-497`) -/

section Lemma1

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma pauliSymplecticWeight_add_self_zero (a b : ι → ZMod 2) :
    pauliSymplecticWeight (a + a) (b + b) = 0 := by
  simp [show a + a = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
    show b + b = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _]

omit [DecidableEq ι] in
private lemma not_isUncorrectableError_of_mem_checkRowSpace {HX HZ : Matrix r ι (ZMod 2)}
    {e : (ι → ZMod 2) × (ι → ZMod 2)} (he : e ∈ checkRowSpace HX HZ) :
    ¬ isUncorrectableError HX HZ e := by
  rw [isUncorrectableError_def]; intro hunc
  have h1 := hunc.2 e he; rw [pauliSymplecticWeight_add_self_zero] at h1; omega

private lemma not_isUncorrectableError_ancillaHook_one {HX HZ : Matrix r ι (ZMod 2)}
    {seq : PauliSeq ι} (hne : seq ≠ []) (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    ¬ isUncorrectableError HX HZ (ancillaHookError seq 1) := by
  rw [isUncorrectableError_def]; intro hunc; have h1 := hunc.2 (seqPair seq) hrow
  rw [← Prod.fst_add, ← Prod.snd_add, ancillaHookError_one_add_first hne,
    pauliSymplecticWeight_pauliLabelPair] at h1; omega

private lemma not_isUncorrectableError_ancillaHook_last {HX HZ : Matrix r ι (ZMod 2)}
    {seq : PauliSeq ι} (hpos : 0 < seq.length) :
    ¬ isUncorrectableError HX HZ (ancillaHookError seq (seq.length - 1)) := by
  rw [isUncorrectableError_def]; intro hunc; have h1 := hunc.1
  rw [ancillaHookError_last hpos, pauliSymplecticWeight_pauliLabelPair] at h1; omega

/-- Generators of weight `w ≤ 3` produce no uncorrectable single-qubit ancilla hook errors. -/
theorem lemma1_uncorrectableAncillaHooks_eq_empty_of_le_three
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) (hw : seq.length ≤ 3)
    (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    uncorrectableAncillaHooks HX HZ seq = ∅ := by
  ext e; simp only [Finset.notMem_empty, iff_false, mem_uncorrectableAncillaHooks_iff, not_and]
  rintro ⟨i, hi, rfl⟩; have hpos : 0 < seq.length := by omega
  rcases (show i = 0 ∨ i = 1 ∨ i = seq.length - 1 by omega) with rfl | rfl | rfl
  · rw [ancillaHookError_zero]; exact not_isUncorrectableError_of_mem_checkRowSpace hrow
  · exact not_isUncorrectableError_ancillaHook_one (List.ne_nil_of_length_pos hpos) hrow
  · exact not_isUncorrectableError_ancillaHook_last hpos

/-- Uncorrectable single-qubit ancilla hook bound (`lemma:one qubit error`,
`revised4_arxiv.tex:490-497`): for any generator `seq` of weight `w_g > 3` lying in the
stabilizer rowspace, `|U_g| ≤ w_g - 3`. -/
theorem lemma1_uncorrectableAncillaHooks_card_le
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) (hw : 3 < seq.length)
    (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    (uncorrectableAncillaHooks HX HZ seq).card ≤ seq.length - 3 := by
  classical
  have hpos : 0 < seq.length := by omega
  have hsub : uncorrectableAncillaHooks HX HZ seq ⊆
      (Finset.Ico 2 (seq.length - 1)).image (ancillaHookError seq) := by
    intro e he; obtain ⟨⟨i, hi, rfl⟩, hunc⟩ := mem_uncorrectableAncillaHooks_iff.mp he
    have hi0 : i ≠ 0 := fun h ↦ not_isUncorrectableError_of_mem_checkRowSpace hrow
      (by rwa [h, ancillaHookError_zero] at hunc)
    have hi1 : i ≠ 1 := fun h ↦ not_isUncorrectableError_ancillaHook_one
      (List.ne_nil_of_length_pos hpos) hrow (h ▸ hunc)
    have hil : i ≠ seq.length - 1 := fun h ↦
      not_isUncorrectableError_ancillaHook_last hpos (h ▸ hunc)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by rw [Nat.card_Ico]; omega))

end Lemma1

/-! ### 2. Lemma 4 (`lemma:two qubit error`): Uncorrectable Two-Qubit Gate Hook Errors
(`revised4_arxiv.tex:607-617`) -/

section Lemma2

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma pauliSymplecticWeight_single_site_le_one (q : ι) {a b : ι → ZMod 2}
    (ha : ∀ j ≠ q, a j = 0) (hb : ∀ j ≠ q, b j = 0) : pauliSymplecticWeight a b ≤ 1 := by
  classical
  rw [pauliSymplecticWeight_def]
  refine le_trans (Finset.card_le_card (t := {q}) fun j hj ↦ ?_) (by simp)
  rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
  by_contra hne; exact hj.2.elim (fun h ↦ h (ha j hne)) (fun h ↦ h (hb j hne))

private lemma twoQubitGateError_zero_add_seqPair_mem_e1
    {seq : PauliSeq ι} (hpos : 0 < seq.length) (qOp : Option PauliLabel) :
    twoQubitGateError seq 0 qOp + seqPair seq ∈ e1ErrorSet ι := by
  have hcons : seq = (seq[0]'hpos) :: seq.drop 1 := by simpa using List.drop_eq_getElem_cons hpos
  have hseq : seqPair seq = pauliLabelPair (seq[0]'hpos).1 (seq[0]'hpos).2 +
      seqPair (seq.drop 1) := by conv_lhs => rw [hcons, seqPair_cons]
  have hsum : twoQubitGateError seq 0 qOp + seqPair seq =
      Option.elim qOp 0 (pauliLabelPair (seq[0]'hpos).1) +
        pauliLabelPair (seq[0]'hpos).1 (seq[0]'hpos).2 := by
    rw [twoQubitGateError_of_lt hpos qOp, Nat.zero_add, hseq]
    apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])
  rw [mem_e1ErrorSet_iff, hsum]
  apply pauliSymplecticWeight_single_site_le_one (seq[0]'hpos).1 <;>
    intro j hj <;> cases qOp <;> simp [Pi.single_eq_of_ne hj]

private lemma not_isUncorrectableError_twoQubit_zero {HX HZ : Matrix r ι (ZMod 2)}
    {seq : PauliSeq ι} (hpos : 0 < seq.length) (hrow : seqPair seq ∈ checkRowSpace HX HZ)
    (qOp : Option PauliLabel) : ¬ isUncorrectableError HX HZ (twoQubitGateError seq 0 qOp) := by
  rw [isUncorrectableError_def]; intro hunc; have h1 := hunc.2 (seqPair seq) hrow
  have hle := mem_e1ErrorSet_iff.mp (twoQubitGateError_zero_add_seqPair_mem_e1 hpos qOp)
  simp only [Prod.fst_add, Prod.snd_add] at hle; omega

private lemma not_isUncorrectableError_twoQubit_last {HX HZ : Matrix r ι (ZMod 2)}
    {seq : PauliSeq ι} (hpos : 0 < seq.length) (qOp : Option PauliLabel) :
    ¬ isUncorrectableError HX HZ (twoQubitGateError seq (seq.length - 1) qOp) := by
  rw [isUncorrectableError_def]; intro hunc; have h1 := hunc.1
  rw [twoQubitGateError_of_lt (by omega) qOp, show seq.length - 1 + 1 = seq.length by omega,
    List.drop_length, seqPair_nil, add_zero] at h1
  cases qOp with | none => simp at h1 | some _ =>
    rw [Option.elim_some, pauliSymplecticWeight_pauliLabelPair] at h1; omega

omit [Fintype ι] in
/-- A two-qubit gate fault applying the original generator Pauli `seq[k].2` after gate `k`
coincides with the single-qubit ancilla hook error before gate `k`. -/
theorem twoQubitGateError_some_orig {seq : PauliSeq ι} {k : ℕ} (hk : k < seq.length) :
    twoQubitGateError seq k (some (seq[k]'hk).2) = ancillaHookError seq k := by
  rw [twoQubitGateError_of_lt hk, ancillaHookError_def, List.drop_eq_getElem_cons hk,
    Option.elim_some, seqPair_cons]

omit [Fintype ι] in
/-- A pure ancilla `X` fault after gate `k - 1` (`qOp = none`) coincides with the single-qubit
ancilla hook error before gate `k`. -/
theorem twoQubitGateError_pred_none {seq : PauliSeq ι} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < seq.length) :
    twoQubitGateError seq (k - 1) none = ancillaHookError seq k := by
  rw [twoQubitGateError_of_lt (by omega), ancillaHookError_def, show k - 1 + 1 = k by omega]; simp

/-- Generators of weight `w ≤ 2` produce no uncorrectable two-qubit gate hook errors. -/
theorem lemma2_uncorrectableTwoQubitHooks_eq_empty_of_le_two
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) (hw : seq.length ≤ 2)
    (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    uncorrectableTwoQubitHooks HX HZ seq = ∅ := by
  ext e; simp only [Finset.notMem_empty, iff_false, mem_uncorrectableTwoQubitHooks_iff, not_and]
  rintro ⟨k, hk, qOp, rfl⟩; have hpos : 0 < seq.length := by omega
  rcases (show k = 0 ∨ k = seq.length - 1 by omega) with rfl | rfl
  · exact not_isUncorrectableError_twoQubit_zero hpos hrow qOp
  · exact not_isUncorrectableError_twoQubit_last hpos qOp

/-- Sharp two-qubit gate hook bound (`lemma:two qubit error`): for `w_g ≥ 3`,
`|U_g^(2q)| ≤ 3 * (w_g - 2) - 1`. -/
theorem lemma2_uncorrectableTwoQubitHooks_card_le_sharp
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) (hw : 3 ≤ seq.length)
    (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    (uncorrectableTwoQubitHooks HX HZ seq).card ≤ 3 * (seq.length - 2) - 1 := by
  classical
  have hpos : 0 < seq.length := by omega
  let fiber : ℕ → Finset (Option PauliLabel) := fun k ↦ if hk : k < seq.length then
    if k = seq.length - 2 then
      ((Finset.univ : Finset (Option PauliLabel)).erase (some (seq[k]'hk).2)).erase none
    else (Finset.univ : Finset (Option PauliLabel)).erase (some (seq[k]'hk).2) else ∅
  let S := (Finset.Ico 1 (seq.length - 1)).biUnion fun k ↦ (fiber k).image (Prod.mk k)
  have hsub : uncorrectableTwoQubitHooks HX HZ seq ⊆
      S.image (fun p ↦ twoQubitGateError seq p.1 p.2) := by
    intro e he; obtain ⟨⟨k, hk, qOp, rfl⟩, hunc⟩ := mem_uncorrectableTwoQubitHooks_iff.mp he
    have hk0 : k ≠ 0 := fun h ↦ not_isUncorrectableError_twoQubit_zero hpos hrow qOp (h ▸ hunc)
    have hkl : k ≠ seq.length - 1 := fun h ↦
      not_isUncorrectableError_twoQubit_last hpos qOp (h ▸ hunc)
    by_cases hq : qOp = some (seq[k]'hk).2
    · subst hq; rw [twoQubitGateError_some_orig hk] at hunc ⊢
      have hk1 : k ≠ 1 := fun h ↦ not_isUncorrectableError_ancillaHook_one
        (List.ne_nil_of_length_pos hpos) hrow (h ▸ hunc)
      exact Finset.mem_image.mpr ⟨(k - 1, none), Finset.mem_biUnion.mpr ⟨k - 1,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr ⟨none, by simp [fiber,
          show k - 1 < seq.length by omega, show k - 1 ≠ seq.length - 2 by omega], rfl⟩⟩,
        twoQubitGateError_pred_none (by omega) hk⟩
    · refine Finset.mem_image.mpr ⟨(k, qOp), Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr ⟨qOp, ?_, rfl⟩⟩, rfl⟩
      by_cases hlast2 : k = seq.length - 2
      · have hqnone : qOp ≠ none := fun hqn ↦ by
          have heq : twoQubitGateError seq (seq.length - 2) none =
              ancillaHookError seq (seq.length - 1) := by
            simpa [show seq.length - 1 - 1 = seq.length - 2 by omega] using
              twoQubitGateError_pred_none (seq := seq) (k := seq.length - 1) (by omega) (by omega)
          subst hqn hlast2; exact not_isUncorrectableError_ancillaHook_last hpos (heq ▸ hunc)
        subst hlast2; simp [fiber, hk, hqnone, hq]
      · simp [fiber, hk, hlast2, hq]
  have hmem : seq.length - 2 ∈ Finset.Ico 1 (seq.length - 1) :=
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum : ∑ k ∈ Finset.Ico 1 (seq.length - 1), ((fiber k).image (Prod.mk k)).card ≤
      3 * (seq.length - 2) - 1 := by
    calc ∑ k ∈ Finset.Ico 1 (seq.length - 1), ((fiber k).image (Prod.mk k)).card
        ≤ ∑ k ∈ Finset.Ico 1 (seq.length - 1), (if k = seq.length - 2 then 2 else 3) := by
          refine Finset.sum_le_sum fun k hk ↦ le_trans Finset.card_image_le (le_of_eq ?_)
          have hklt : k < seq.length := (Finset.mem_Ico.mp hk).2.trans (by omega)
          have hu : (Finset.univ : Finset (Option PauliLabel)).card = 4 := by decide
          simp only [fiber, hklt, ↓reduceDIte]; split_ifs
          · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), hu]
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), hu]
      _ = 2 + ∑ _ ∈ (Finset.Ico 1 (seq.length - 1)).erase (seq.length - 2), 3 := by
          rw [← Finset.add_sum_erase _ _ hmem]; simp only [↓reduceIte]; congr 1
          exact Finset.sum_congr rfl fun _ hx ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1
      _ = 3 * (seq.length - 2) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hmem, Nat.card_Ico, smul_eq_mul]; omega
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (le_trans Finset.card_biUnion_le hsum))

/-- Uncorrectable two-qubit gate hook bound (`lemma:two qubit error`,
`revised4_arxiv.tex:607-617`): for any generator `seq` of weight `w_g ≥ 3` lying in the
stabilizer rowspace, `|U_g^(2q)| ≤ 3 * (w_g - 2)`. -/
theorem lemma2_uncorrectableTwoQubitHooks_card_le
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) (hw : 3 ≤ seq.length)
    (hrow : seqPair seq ∈ checkRowSpace HX HZ) :
    (uncorrectableTwoQubitHooks HX HZ seq).card ≤ 3 * (seq.length - 2) :=
  le_trans (lemma2_uncorrectableTwoQubitHooks_card_le_sharp HX HZ seq hw hrow) (Nat.sub_le _ 1)

end Lemma2

/-! ### 3. Sharp Fault-Tolerance Characterizations and Necessary Syndrome-Count Bounds -/

section SharpFT

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma row_mem_checkRowSpace [Finite r] (HX HZ : Matrix r ι (ZMod 2)) (i : r) :
    (HX.row i, HZ.row i) ∈ checkRowSpace HX HZ := by
  classical
  have : Fintype r := Fintype.ofFinite r
  rw [mem_checkRowSpace_iff]; refine ⟨Pi.single i 1, Prod.ext ?_ ?_⟩ <;>
    (ext q; simp only [Matrix.row_apply, Matrix.vecMul, dotProduct]
     rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne hji])
       (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)

omit [DecidableEq ι] in
private lemma hasLookupTableDecoder_union_iff (HX HZ : Matrix r ι (ZMod 2))
    (A B : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    HasLookupTableDecoder HX HZ (A ∪ B) ↔
      (∀ e ∈ A, checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e ∈ B, checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ A, ∀ e₂ ∈ A, checkPairSyndrome HX HZ e₁.1 e₁.2 =
        checkPairSyndrome HX HZ e₂.1 e₂.2 → e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ B, ∀ e₂ ∈ B, checkPairSyndrome HX HZ e₁.1 e₁.2 =
        checkPairSyndrome HX HZ e₂.1 e₂.2 → e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ B, ∀ e₂ ∈ A, checkPairSyndrome HX HZ e₁.1 e₁.2 =
        checkPairSyndrome HX HZ e₂.1 e₂.2 → e₁ + e₂ ∈ checkRowSpace HX HZ) := by
  rw [hasLookupTableDecoder_iff]; constructor
  · rintro ⟨hz, hp⟩; exact ⟨fun _ h ↦ hz _ (.inl h), fun _ h ↦ hz _ (.inr h),
      fun _ h1 _ h2 ↦ hp _ (.inl h1) _ (.inl h2), fun _ h1 _ h2 ↦ hp _ (.inr h1) _ (.inr h2),
      fun _ h1 _ h2 ↦ hp _ (.inr h1) _ (.inl h2)⟩
  · rintro ⟨hz1, hz2, h11, h22, h21⟩
    refine ⟨fun _ he ↦ he.elim (hz1 _) (hz2 _), fun _ h1 _ h2 hsyn ↦ ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h11 _ h1 _ h2 hsyn
    · rw [add_comm]; exact h21 _ h2 _ h1 hsyn.symm
    · exact h21 _ h1 _ h2 hsyn
    · exact h22 _ h1 _ h2 hsyn

/-- Sharp characterization of single-qubit ancilla fault tolerance (`IsOneQubitAncillaFT`),
exposing the exact missing hypotheses of `cor:ancilla-only-count`. -/
theorem oneQubitAncillaFT_iff (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) :
    IsOneQubitAncillaFT HX HZ seqs ↔
      (∀ e, pauliSymplecticWeight e.1 e.2 ≤ 1 →
        checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e ∈ oneQubitAncillaErrorSet seqs,
        checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ e₂, pauliSymplecticWeight e₁.1 e₁.2 ≤ 1 → pauliSymplecticWeight e₂.1 e₂.2 ≤ 1 →
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ oneQubitAncillaErrorSet seqs, ∀ e₂ ∈ oneQubitAncillaErrorSet seqs,
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ oneQubitAncillaErrorSet seqs, ∀ e₂, pauliSymplecticWeight e₂.1 e₂.2 ≤ 1 →
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) := by
  rw [isOneQubitAncillaFT_def, hasLookupTableDecoder_union_iff]
  simp only [Set.mem_ofPred_eq]; tauto

/-- Sharp characterization of two-qubit gate fault tolerance (`IsTwoQubitGateFT`), exposing the
exact missing hypotheses of `cor:correlated-count`. -/
theorem twoQubitGateFT_iff (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) :
    IsTwoQubitGateFT HX HZ seqs ↔
      (∀ e, pauliSymplecticWeight e.1 e.2 ≤ 1 →
        checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e ∈ twoQubitGateErrorSet seqs,
        checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ e₂, pauliSymplecticWeight e₁.1 e₁.2 ≤ 1 → pauliSymplecticWeight e₂.1 e₂.2 ≤ 1 →
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ twoQubitGateErrorSet seqs, ∀ e₂ ∈ twoQubitGateErrorSet seqs,
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ twoQubitGateErrorSet seqs, ∀ e₂, pauliSymplecticWeight e₂.1 e₂.2 ≤ 1 →
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) := by
  rw [isTwoQubitGateFT_def, hasLookupTableDecoder_union_iff]
  simp only [Set.mem_ofPred_eq]; tauto

/-- Two-qubit gate fault tolerance implies single-qubit ancilla fault tolerance for any valid
ordered basis of a symplectic check pair. -/
theorem isOneQubitAncillaFT_of_isTwoQubitGateFT [Finite r]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hsymp : IsSymplecticCheckPair HX HZ) (hord : IsOrderedBasis HX HZ seqs)
    (h2q : IsTwoQubitGateFT HX HZ seqs) :
    IsOneQubitAncillaFT HX HZ seqs := by
  have : Fintype r := Fintype.ofFinite r
  rw [isOrderedBasis_def] at hord; rw [isTwoQubitGateFT_def, hasLookupTableDecoder_iff] at h2q
  rw [isOneQubitAncillaFT_def, hasLookupTableDecoder_iff]
  have hmem : ∀ e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs :
      Set _), e ∈ checkRowSpace HX HZ ∨
        e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ twoQubitGateErrorSet seqs : Set _) := by
    rintro e (h1 | h2)
    · exact .inr (.inl h1)
    · rw [oneQubitAncillaErrorSet_def] at h2; obtain ⟨i, k, hk, rfl⟩ := h2
      by_cases hk0 : k = 0
      · subst hk0; left; rw [ancillaHookError_zero, (hord i).2]; exact row_mem_checkRowSpace HX HZ i
      · right; right; rw [twoQubitGateErrorSet_def]
        exact ⟨i, k - 1, by omega, none, .inl (twoQubitGateError_pred_none (by omega) hk).symm⟩
  refine ⟨fun e he hsyn ↦ (hmem e he).elim id (fun h ↦ h2q.1 e h hsyn), fun e₁ h1 e₂ h2 hsyn ↦ ?_⟩
  rcases hmem e₁ h1 with hr1 | hm1 <;> rcases hmem e₂ h2 with hr2 | hm2
  · exact Submodule.add_mem _ hr1 hr2
  · exact Submodule.add_mem _ hr1 (h2q.1 e₂ hm2
      (hsyn.symm.trans (checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp hr1)))
  · exact Submodule.add_mem _ (h2q.1 e₁ hm1
      (hsyn.trans (checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp hr2))) hr2
  · exact h2q.2 e₁ hm1 e₂ hm2 hsyn

/-- Necessary syndrome-count inequality (true direction of `cor:ancilla-only-count` and
`cor:correlated-count`): any finset `U` of uncorrectable errors decoded alongside all weight `≤ 1`
errors must map to at most `S_u` distinct extra syndromes. -/
theorem card_extraSyndromes_le_unusedSyndromeCount [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} {E : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (h1 : { e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ⊆ E) (hdec : HasLookupTableDecoder HX HZ E)
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2)))
    (hUE : ∀ e ∈ U, e ∈ E) (hUunc : ∀ e ∈ U, isUncorrectableError HX HZ e) :
    (U.image (fun e ↦ checkPairSyndrome HX HZ e.1 e.2)).card ≤ unusedSyndromeCount HX HZ := by
  classical
  rw [hasLookupTableDecoder_iff] at hdec
  have hsub : U.image (fun e ↦ checkPairSyndrome HX HZ e.1 e.2) ⊆
      (Finset.univ.erase (0 : r → ZMod 2)) \ singleErrorSyndromeFinset HX HZ := by
    intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨e, heU, rfl⟩
    have hunc := (isUncorrectableError_def _ _ _).mp (hUunc e heU)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩,
      fun hmem ↦ ?_⟩
    · have hgt := hunc.2 e (hdec.1 e (hUE e heU) h0)
      rw [pauliSymplecticWeight_add_self_zero] at hgt; omega
    · obtain ⟨_, q, p, hqp⟩ := mem_singleErrorSyndromeFinset_iff.mp hmem
      have hgt := hunc.2 (e + pauliLabelPair q p) (hdec.2 e (hUE e heU) (pauliLabelPair q p)
        (h1 (le_of_eq (pauliSymplecticWeight_pauliLabelPair q p)))
        (pauliLabelSyndrome_def HX HZ q p ▸ hqp).symm)
      rw [← Prod.fst_add, ← Prod.snd_add, zmod2_pair_eq_add_of_add_eq rfl,
        pauliSymplecticWeight_pauliLabelPair] at hgt; omega
  refine le_trans (Finset.card_le_card hsub) (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset fun _ hs ↦ Finset.mem_erase.mpr
      ⟨(mem_singleErrorSyndromeFinset_iff.mp hs).1, Finset.mem_univ _⟩, unusedSyndromeCount_def,
    distinctSingleSyndromeCount_def, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card]

/-- Necessary unused-syndrome count inequality for single-qubit ancilla fault tolerance. -/
theorem card_oneQubitAncillaHookSyndromes_le_unusedSyndromeCount [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι} (hft : IsOneQubitAncillaFT HX HZ seqs) :
    ((Finset.univ.biUnion fun i : r ↦ uncorrectableAncillaHooks HX HZ (seqs i)).image
      (fun e ↦ checkPairSyndrome HX HZ e.1 e.2)).card ≤ unusedSyndromeCount HX HZ := by
  classical
  refine card_extraSyndromes_le_unusedSyndromeCount Set.subset_union_left
    ((isOneQubitAncillaFT_def HX HZ seqs).mp hft) _ ?_ ?_ <;>
    intro _ he <;> rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩ <;>
    obtain ⟨⟨k, hk, rfl⟩, hunc⟩ := mem_uncorrectableAncillaHooks_iff.mp hi
  · right; rw [oneQubitAncillaErrorSet_def]; exact ⟨i, k, hk, rfl⟩
  · exact hunc

/-- Necessary unused-syndrome count inequality for two-qubit gate fault tolerance. -/
theorem card_twoQubitGateHookSyndromes_le_unusedSyndromeCount [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι} (hft : IsTwoQubitGateFT HX HZ seqs) :
    ((Finset.univ.biUnion fun i : r ↦ uncorrectableTwoQubitHooks HX HZ (seqs i)).image
      (fun e ↦ checkPairSyndrome HX HZ e.1 e.2)).card ≤ unusedSyndromeCount HX HZ := by
  classical
  refine card_extraSyndromes_le_unusedSyndromeCount Set.subset_union_left
    ((isTwoQubitGateFT_def HX HZ seqs).mp hft) _ ?_ ?_ <;>
    intro _ he <;> rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩ <;>
    obtain ⟨⟨k, hk, qOp, rfl⟩, hunc⟩ := mem_uncorrectableTwoQubitHooks_iff.mp hi
  · right; rw [twoQubitGateErrorSet_def]; exact ⟨i, k, hk, qOp, .inl rfl⟩
  · exact hunc

omit [DecidableEq ι] in
/-- Basis-invariance of syndrome kernel: two check pairs with the same `checkRowSpace` have the
same zero-syndrome vectors. -/
theorem checkPairSyndrome_eq_zero_iff_of_checkRowSpace_eq [Finite r]
    {HX HZ HX' HZ' : Matrix r ι (ZMod 2)}
    (hrow : checkRowSpace HX' HZ' = checkRowSpace HX HZ) (a b : ι → ZMod 2) :
    checkPairSyndrome HX' HZ' a b = 0 ↔ checkPairSyndrome HX HZ a b = 0 := by
  have : Fintype r := Fintype.ofFinite r
  have hchar : ∀ (A B : Matrix r ι (ZMod 2)), checkPairSyndrome A B a b = 0 ↔
      ∀ v ∈ checkRowSpace A B, symplecticPairing v.1 v.2 a b = 0 := fun A B ↦ by
    refine ⟨fun h0 v hv ↦ ?_, fun hall ↦ funext fun i ↦ ?_⟩
    · rw [mem_checkRowSpace_iff] at hv; obtain ⟨c, rfl⟩ := hv; rw [symplecticPairing_def]
      have hdot : ∀ (M : Matrix r ι (ZMod 2)) (u : ι → ZMod 2),
          dotProduct (c ᵥ* M) u = ∑ i : r, c i * dotProduct (M.row i) u := fun M u ↦ by
        simp only [dotProduct, Matrix.vecMul, Matrix.row_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]; rw [Finset.sum_comm]
      rw [hdot A b, hdot B a, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← mul_add, ← symplecticPairing_def, ← checkPairSyndrome_apply_eq_symplecticPairing,
        congrFun h0 i, Pi.zero_apply, mul_zero]
    · rw [checkPairSyndrome_apply_eq_symplecticPairing]
      exact hall (A.row i, B.row i) (row_mem_checkRowSpace A B i)
  rw [hchar HX' HZ', hchar HX HZ, hrow]

omit [DecidableEq ι] in
/-- Basis-invariance of syndrome collisions: two check pairs generating the same `checkRowSpace`
assign equal syndromes to the exact same pairs of errors. -/
theorem checkPairSyndrome_eq_iff_of_checkRowSpace_eq [Finite r]
    {HX HZ HX' HZ' : Matrix r ι (ZMod 2)} (hrow : checkRowSpace HX' HZ' = checkRowSpace HX HZ)
    (e₁ e₂ : (ι → ZMod 2) × (ι → ZMod 2)) :
    checkPairSyndrome HX' HZ' e₁.1 e₁.2 = checkPairSyndrome HX' HZ' e₂.1 e₂.2 ↔
      checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 := by
  have heq0 : ∀ (A B : Matrix r ι (ZMod 2)),
      checkPairSyndrome A B e₁.1 e₁.2 = checkPairSyndrome A B e₂.1 e₂.2 ↔
        checkPairSyndrome A B (e₁.1 + e₂.1) (e₁.2 + e₂.2) = 0 := fun A B ↦ by
    rw [checkPairSyndrome_add]
    exact ⟨fun h ↦ h ▸ funext fun _ ↦ CharTwo.add_self_eq_zero _, zmod2_eq_of_add_eq_zero⟩
  rw [heq0 HX' HZ', heq0 HX HZ, checkPairSyndrome_eq_zero_iff_of_checkRowSpace_eq hrow]

end SharpFT

/-! ### 4. Correlated Prefix Hook-Error Correspondence (`revised4_arxiv.tex:594-603`) -/

section CorrelatedPrefix

private def pauliXor : Option PauliLabel → PauliLabel → Option PauliLabel
  | none, p => some p
  | some .X, .X | some .Z, .Z | some .Y, .Y => none
  | some .X, .Z | some .Z, .X => some .Y
  | some .X, .Y | some .Y, .X => some .Z
  | some .Z, .Y | some .Y, .Z => some .X

private lemma pauliXor_eq_some_of_ne {qOp : Option PauliLabel} {p : PauliLabel}
    (hq : qOp ≠ some p) : ∃ R : PauliLabel, pauliXor qOp p = some R := by
  cases qOp with | none => exact ⟨p, rfl⟩ | some qL =>
    cases qL <;> cases p <;> first | exact absurd rfl hq | exact ⟨_, rfl⟩

private lemma pauliLabelPair_add_op {ι : Type*} [DecidableEq ι]
    (q : ι) (qOp : Option PauliLabel) (p : PauliLabel) :
    Option.elim qOp 0 (pauliLabelPair q) + pauliLabelPair q p =
      Option.elim (pauliXor qOp p) 0 (pauliLabelPair q) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  cases qOp with | none => simp [pauliXor] | some qL =>
    cases qL <;> cases p <;> (apply Prod.ext <;> ext j <;> by_cases hj : j = q <;>
      simp [pauliXor, hj, Pi.single_eq_of_ne, h11])

private lemma option_pauliLabelPair_mem_e1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (qOp : Option PauliLabel) : Option.elim qOp 0 (pauliLabelPair q) ∈ e1ErrorSet ι := by
  rw [mem_e1ErrorSet_iff]; cases qOp with
  | none => simp | some _ => rw [Option.elim_some, pauliSymplecticWeight_pauliLabelPair]

/-- Adding the generator `seqPair seq` maps the prefix correlated hook error `E_{t, R}`
(`2 ≤ t ≤ seq.length`, Eq. 5) to a post-gate two-qubit fault error after gate `t - 1`. -/
theorem correlatedHookErrorPrefix_add_seqPair {ι : Type*} [DecidableEq ι]
    {seq : PauliSeq ι} {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ seq.length) (R : PauliLabel) :
    ∃ qOp' : Option PauliLabel,
      correlatedHookErrorPrefix seq t R + seqPair seq = twoQubitGateError seq (t - 1) qOp' := by
  have hlt : t - 1 < seq.length := by omega
  refine ⟨pauliXor (some R) (seq[t - 1]'hlt).2, ?_⟩
  rw [correlatedHookErrorPrefix_def, List.getElem?_eq_getElem hlt, twoQubitGateError_of_lt hlt]
  have hseq : seqPair seq = seqPair (seq.take (t - 1)) + (pauliLabelPair (seq[t - 1]'hlt).1
      (seq[t - 1]'hlt).2 + seqPair (seq.drop (t - 1 + 1))) := by
    rw [← seqPair_cons, ← List.drop_eq_getElem_cons hlt, seqPair_take_add_drop]
  rw [hseq, ← pauliLabelPair_add_op (seq[t - 1]'hlt).1 (some R) (seq[t - 1]'hlt).2]
  apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Option.elim_some] <;> (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])

/-- Adding the generator `seqPair seq` maps a post-gate fault error `twoQubitGateError seq k qOp`
with `qOp ≠ some (seq[k]).2` to a prefix correlated hook error `E_{k+1, R}`. -/
theorem twoQubitGateError_add_seqPair {ι : Type*} [DecidableEq ι]
    {seq : PauliSeq ι} {k : ℕ} (hk : k < seq.length) {qOp : Option PauliLabel}
    (hq : qOp ≠ some (seq[k]'hk).2) :
    ∃ R : PauliLabel,
      twoQubitGateError seq k qOp + seqPair seq = correlatedHookErrorPrefix seq (k + 1) R := by
  obtain ⟨R, hR⟩ := pauliXor_eq_some_of_ne hq; refine ⟨R, ?_⟩
  rw [twoQubitGateError_of_lt hk, correlatedHookErrorPrefix_def, show k + 1 - 1 = k by omega,
    List.getElem?_eq_getElem hk]; dsimp only
  have hseq : seqPair seq = seqPair (seq.take k) +
      (pauliLabelPair (seq[k]'hk).1 (seq[k]'hk).2 + seqPair (seq.drop (k + 1))) := by
    rw [← seqPair_cons, ← List.drop_eq_getElem_cons hk, seqPair_take_add_drop]
  have hop := pauliLabelPair_add_op (seq[k]'hk).1 qOp (seq[k]'hk).2
  rw [hR, Option.elim_some] at hop; rw [hseq, ← hop]
  apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])

/-- `ValidErrorSet` is invariant under replacing errors by stabilizer-equivalent
representatives modulo `checkRowSpace HX HZ` when `(HX, HZ)` is symplectic. -/
theorem validErrorSet_iff_of_equiv_mod_checkRowSpace {r ι : Type*} [Fintype ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    {E₁ E₂ : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (h12 : ∀ e ∈ E₁, ∃ e' ∈ E₂, e + e' ∈ checkRowSpace HX HZ)
    (h21 : ∀ e ∈ E₂, ∃ e' ∈ E₁, e + e' ∈ checkRowSpace HX HZ) :
    ValidErrorSet HX HZ E₁ ↔ ValidErrorSet HX HZ E₂ := by
  have imp : ∀ A B : Set ((ι → ZMod 2) × (ι → ZMod 2)),
      (∀ e ∈ A, ∃ e' ∈ B, e + e' ∈ checkRowSpace HX HZ) →
      ValidErrorSet HX HZ B → ValidErrorSet HX HZ A := fun A B hAB hB ↦ by
    rw [validErrorSet_def] at hB ⊢; intro e₁ h1 e₂ h2 hsyn
    obtain ⟨e₁', h1', hs1⟩ := hAB e₁ h1; obtain ⟨e₂', h2', hs2⟩ := hAB e₂ h2
    have hse : ∀ x y : (ι → ZMod 2) × (ι → ZMod 2), x + y ∈ checkRowSpace HX HZ →
        checkPairSyndrome HX HZ x.1 x.2 = checkPairSyndrome HX HZ y.1 y.2 := fun x y hxy ↦ by
      have h0 := checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp hxy
      change checkPairSyndrome HX HZ (x.1 + y.1) (x.2 + y.2) = 0 at h0
      exact zmod2_eq_of_add_eq_zero (checkPairSyndrome_add HX HZ x.1 x.2 y.1 y.2 ▸ h0)
    have hs12 := hB e₁' h1' e₂' h2' ((hse _ _ hs1).symm.trans (hsyn.trans (hse _ _ hs2)))
    have heq : (e₁ + e₁') + (e₁' + e₂') + (e₂ + e₂') = e₁ + e₂ := by
      apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
        (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])
    exact heq ▸ Submodule.add_mem _ (Submodule.add_mem _ hs1 hs12) hs2
  exact ⟨imp _ _ h21, imp _ _ h12⟩

/-- Two-qubit gate fault tolerance holds iff `Valid_S(E_1 ∪ {E_{t, R}})` holds over
all interior prefix correlated hook errors `E_{t, R}` (`2 ≤ t ≤ w_g - 1`, Eq. 5). -/
theorem twoQubitGateFT_iff_validErrorSet_correlatedHookErrorPrefix
    {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hsymp : IsSymplecticCheckPair HX HZ) (hord : IsOrderedBasis HX HZ seqs) :
    IsTwoQubitGateFT HX HZ seqs ↔
      ValidErrorSet HX HZ (e1ErrorSet ι ∪ { e | ∃ (i : r) (t : ℕ),
        2 ≤ t ∧ t ≤ (seqs i).length - 1 ∧
          ∃ R : PauliLabel, e = correlatedHookErrorPrefix (seqs i) t R }) := by
  have : Fintype r := Fintype.ofFinite r
  have hord' := (isOrderedBasis_def HX HZ seqs).mp hord
  rw [isTwoQubitGateFT_iff_isBACFaultTolerant, isBACFaultTolerant_def,
    and_iff_right (.inl zero_mem_e1ErrorSet)]
  refine validErrorSet_iff_of_equiv_mod_checkRowSpace hsymp ?_ ?_
  · rintro e (h1 | h2)
    · exact ⟨e, .inl h1, zmod2_pair_add_self e ▸ Submodule.zero_mem _⟩
    · rw [twoQubitGateErrorSet_def] at h2; obtain ⟨i, k, hk, qOp, rfl | rfl⟩ := h2
      · have hrowi := (hord' i).2 ▸ row_mem_checkRowSpace HX HZ i
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨_, .inl (twoQubitGateError_zero_add_seqPair_mem_e1 hk qOp),
            by rwa [zmod2_pair_eq_add_of_add_eq rfl]⟩
        · by_cases hkl : k = (seqs i).length - 1
          · refine ⟨twoQubitGateError (seqs i) k qOp, .inl ?_,
              zmod2_pair_add_self _ ▸ Submodule.zero_mem _⟩
            rw [twoQubitGateError_of_lt hk, List.drop_eq_nil_of_le (by omega),
              seqPair_nil, add_zero]; exact option_pauliLabelPair_mem_e1 _ qOp
          · by_cases hq : qOp = some ((seqs i)[k]'hk).2
            · subst hq; rw [twoQubitGateError_some_orig hk]
              by_cases hk1 : k = 1
              · subst hk1; refine ⟨ancillaHookError (seqs i) 1 + seqPair (seqs i),
                  .inl (mem_e1ErrorSet_iff.mpr ?_), by rwa [zmod2_pair_eq_add_of_add_eq rfl]⟩
                rw [ancillaHookError_one_add_first (List.ne_nil_of_length_pos (by omega)),
                  pauliSymplecticWeight_pauliLabelPair]
              · rw [← twoQubitGateError_pred_none (by omega) hk]
                obtain ⟨R, hR⟩ := twoQubitGateError_add_seqPair
                  (by omega : k - 1 < (seqs i).length) (qOp := none) (by simp)
                exact ⟨_, .inr ⟨i, k - 1 + 1, by omega, by omega, R, rfl⟩,
                  by rwa [zmod2_pair_eq_add_of_add_eq hR]⟩
            · obtain ⟨R, hR⟩ := twoQubitGateError_add_seqPair hk hq
              exact ⟨_, .inr ⟨i, k + 1, by omega, by omega, R, rfl⟩,
                by rwa [zmod2_pair_eq_add_of_add_eq hR]⟩
      · exact ⟨_, .inl (option_pauliLabelPair_mem_e1 _ qOp),
          zmod2_pair_add_self _ ▸ Submodule.zero_mem _⟩
  · rintro e (h1 | ⟨i, t, ht1, ht2, R, rfl⟩)
    · exact ⟨e, .inl h1, zmod2_pair_add_self e ▸ Submodule.zero_mem _⟩
    · obtain ⟨qOp', hq'⟩ := correlatedHookErrorPrefix_add_seqPair (seq := seqs i) ht1 (by omega) R
      exact ⟨twoQubitGateError (seqs i) (t - 1) qOp',
        .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨i, t - 1, by omega, qOp', .inl rfl⟩),
        by rw [zmod2_pair_eq_add_of_add_eq hq', (hord' i).2]; exact row_mem_checkRowSpace HX HZ i⟩

end CorrelatedPrefix

/-! ### 5. Stabilizer Coset Counts and Corollaries 3 & 5 (`cor:ancilla-only-count`,
`cor:correlated-count`, `revised4_arxiv.tex:511-563, 625-671`) -/

section CosetBounds

/-- Number of distinct stabilizer cosets `E · S` represented by a finite error set `U`. -/
@[nolint defsWithUnderscore]
noncomputable def stabilizerCosetCount {r ι : Type*} (HX HZ : Matrix r ι (ZMod 2))
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2))) : ℕ := by
  classical
  exact (U.image (QuotientAddGroup.mk :
    _ → ((ι → ZMod 2) × (ι → ZMod 2)) ⧸ (checkRowSpace HX HZ).toAddSubgroup)).card

theorem stabilizerCosetCount_eq_card_image {r ι : Type*} (HX HZ : Matrix r ι (ZMod 2))
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2)))
    [DecidableEq (((ι → ZMod 2) × (ι → ZMod 2)) ⧸ (checkRowSpace HX HZ).toAddSubgroup)] :
    stabilizerCosetCount HX HZ U = (U.image (QuotientAddGroup.mk :
      _ → ((ι → ZMod 2) × (ι → ZMod 2)) ⧸ (checkRowSpace HX HZ).toAddSubgroup)).card := by
  unfold stabilizerCosetCount; convert rfl

theorem stabilizerCosetCount_le_card {r ι : Type*} (HX HZ : Matrix r ι (ZMod 2))
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2))) : stabilizerCosetCount HX HZ U ≤ U.card := by
  classical
  rw [stabilizerCosetCount_eq_card_image]; exact Finset.card_image_le

/-- Under `Valid_S(E)`, distinct stabilizer cosets represented in `U ⊆ E` receive distinct
syndromes. -/
theorem stabilizerCosetCount_le_card_syndrome_image {r ι : Type*} [Fintype r] [Fintype ι]
    {HX HZ : Matrix r ι (ZMod 2)} {E : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (hval : ValidErrorSet HX HZ E)
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2))) (hUE : ∀ e ∈ U, e ∈ E) :
    stabilizerCosetCount HX HZ U ≤
      (U.image (fun e : (ι → ZMod 2) × (ι → ZMod 2) ↦ checkPairSyndrome HX HZ e.1 e.2)).card := by
  classical
  rw [stabilizerCosetCount_eq_card_image]
  let mk := (QuotientAddGroup.mk :
    _ → ((ι → ZMod 2) × (ι → ZMod 2)) ⧸ (checkRowSpace HX HZ).toAddSubgroup)
  let syn := fun e : (ι → ZMod 2) × (ι → ZMod 2) ↦ checkPairSyndrome HX HZ e.1 e.2
  let f : (r → ZMod 2) → _ := fun σ ↦ if h : ∃ e ∈ U, syn e = σ then mk h.choose else 0
  refine le_trans (Finset.card_le_card (t := (U.image syn).image f) fun x hx ↦ ?_)
    Finset.card_image_le
  obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨syn e, Finset.mem_image.mpr ⟨e, heU, rfl⟩, ?_⟩
  have hex : ∃ e' ∈ U, syn e' = syn e := ⟨e, heU, rfl⟩
  dsimp only [f]; rw [dite_eq_left hex]
  have hrow := (validErrorSet_def HX HZ E).mp hval hex.choose (hUE _ hex.choose_spec.1) e
    (hUE e heU) hex.choose_spec.2
  exact QuotientAddGroup.eq.mpr
    (by simpa [neg_eq_iff_add_eq_zero.mpr (zmod2_pair_add_self hex.choose)] using hrow)

/-- General coset capacity bound: any uncorrectable finset `U ⊆ E` with `E_1 ⊆ E` and
`Valid_S(E)` occupies at most `S_u` distinct stabilizer cosets. -/
theorem stabilizerCosetCount_le_unusedSyndromeCount {r ι : Type*} [Fintype r] [Fintype ι]
    [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} {E : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (h1 : e1ErrorSet ι ⊆ E) (hval : ValidErrorSet HX HZ E)
    (U : Finset ((ι → ZMod 2) × (ι → ZMod 2)))
    (hUE : ∀ e ∈ U, e ∈ E) (hUunc : ∀ e ∈ U, isUncorrectableError HX HZ e) :
    stabilizerCosetCount HX HZ U ≤ unusedSyndromeCount HX HZ :=
  le_trans (stabilizerCosetCount_le_card_syndrome_image hval U hUE)
    (card_extraSyndromes_le_unusedSyndromeCount (fun _ he ↦ h1 (mem_e1ErrorSet_iff.mpr he))
      ((hasLookupTableDecoder_iff_validErrorSet (h1 zero_mem_e1ErrorSet)).mpr hval) U hUE hUunc)

private lemma cosetCount_biUnion_le {r ι : Type*} [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {F : r → Finset ((ι → ZMod 2) × (ι → ZMod 2))}
    {bound : r → ℕ}
    (hval : ValidErrorSet HX HZ (e1ErrorSet ι ∪ ((Finset.univ.biUnion F : Finset _) : Set _)))
    (hFunc : ∀ i e, e ∈ F i → isUncorrectableError HX HZ e)
    (hcard : ∀ i, (F i).card ≤ bound i) :
    stabilizerCosetCount HX HZ (Finset.univ.biUnion F) ≤
      min (nFreeSyndromes HX HZ) (∑ i : r, bound i) := by
  classical
  refine le_min ?_ (le_trans (stabilizerCosetCount_le_card HX HZ _)
    (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ ↦ hcard i)))
  rw [nFreeSyndromes_eq_unusedSyndromeCount]
  exact stabilizerCosetCount_le_unusedSyndromeCount Set.subset_union_left hval _
    (fun _ he ↦ .inr he) fun e he ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he; hFunc i e hi

/-- Ancilla-only coset count bound (`cor:ancilla-only-count`, `revised4_arxiv.tex:511-563`):
under `Valid_S(E_1 ∪ U_a) = 1`, `N_a ≤ min N_free (∑_g max(w_g - 3, 0))`. -/
theorem corollary1_ancillaOnly_cosetCount_le {r ι : Type*} [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hrow : ∀ i : r, seqPair (seqs i) ∈ checkRowSpace HX HZ)
    (hval : ValidErrorSet HX HZ (e1ErrorSet ι ∪
      ((Finset.univ.biUnion fun i : r ↦ uncorrectableAncillaHooks HX HZ (seqs i)) : Set _))) :
    stabilizerCosetCount HX HZ
        (Finset.univ.biUnion fun i : r ↦ uncorrectableAncillaHooks HX HZ (seqs i)) ≤
      min (nFreeSyndromes HX HZ)
        (∑ i : r, if 3 < (seqs i).length then (seqs i).length - 3 else 0) :=
  cosetCount_biUnion_le hval (fun _ _ hi ↦ (mem_uncorrectableAncillaHooks_iff.mp hi).2) fun i ↦ by
    split_ifs with hw
    · exact lemma1_uncorrectableAncillaHooks_card_le HX HZ (seqs i) hw (hrow i)
    · rw [lemma1_uncorrectableAncillaHooks_eq_empty_of_le_three _ _ _ (by omega) (hrow i)]; rfl

/-- Correlated two-qubit gate coset count bound (`cor:correlated-count`,
`revised4_arxiv.tex:625-671`): under `Valid_S(E_1 ∪ U_c) = 1`,
`N_c ≤ min N_free (∑_g 3 * max(w_g - 2, 0))`. -/
theorem corollary2_correlated_cosetCount_le {r ι : Type*} [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hrow : ∀ i : r, seqPair (seqs i) ∈ checkRowSpace HX HZ)
    (hval : ValidErrorSet HX HZ (e1ErrorSet ι ∪
      ((Finset.univ.biUnion fun i : r ↦ uncorrectableTwoQubitHooks HX HZ (seqs i)) : Set _))) :
    stabilizerCosetCount HX HZ
        (Finset.univ.biUnion fun i : r ↦ uncorrectableTwoQubitHooks HX HZ (seqs i)) ≤
      min (nFreeSyndromes HX HZ)
        (∑ i : r, if 3 ≤ (seqs i).length then 3 * ((seqs i).length - 2) else 0) :=
  cosetCount_biUnion_le hval (fun _ _ hi ↦ (mem_uncorrectableTwoQubitHooks_iff.mp hi).2) fun i ↦ by
    split_ifs with hw
    · exact lemma2_uncorrectableTwoQubitHooks_card_le HX HZ (seqs i) hw (hrow i)
    · rw [lemma2_uncorrectableTwoQubitHooks_eq_empty_of_le_two _ _ _ (by omega) (hrow i)]; rfl

end CosetBounds

/-! ### 6. Reusable Bitmask Distance and Basis Helpers -/

theorem stabilizerMinDist_eq_three_of_witness {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {hxNat hzNat : ℕ → ℕ}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hxbm : (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0) = hxNat)
    (hzbm : (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) = hzNat)
    (a b : Fin n → ZMod 2) (hsyn : checkPairSyndrome HX HZ a b = 0)
    (hnot : (a, b) ∉ checkRowSpace HX HZ) (hwt : pauliSymplecticWeight a b = 3)
    (hdist : bmCheckMinDist3 n r hxNat hzNat = true) :
    stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3 := by
  refine le_antisymm ?_ (le_stabilizerMinDist_three_of_bmCheckMinDist3 hsymp hli
    ⟨a, b, hsyn, hnot⟩ (by rwa [hxbm, hzbm]))
  let U : pauliGroup (Fin n) := ⟨pauliHermUnitary a b, pauliHermUnitary_mem_pauliGroup a b⟩
  have hle := stabilizerMinDist_le (S := checkStabilizerSubgroup HX HZ) (U := U)
    (by rw [mem_normalizer_checkStabilizerSubgroup_iff hsymp hli]
        simpa [U, pauliSymplecticRepr_pauliHermUnitary] using hsyn)
    (by rw [mem_center_sup_checkStabilizerSubgroup_iff]
        simpa [U, pauliSymplecticRepr_pauliHermUnitary] using hnot)
  rwa [pauliWeight_def, pauliSymplecticRepr_pauliHermUnitary, hwt] at hle

theorem isOrderedBasis_of_bm {n r : ℕ} {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)}
    {seqs : Fin r → PauliSeq (Fin n)}
    (hnd : ∀ i : Fin r, ((seqs i).map Prod.fst).Nodup)
    (hbm : ∀ i : Fin r, bmSeqPair (seqs i) = (bmOfVec (HX.row i), bmOfVec (HZ.row i))) :
    IsOrderedBasis HX HZ seqs := by
  rw [isOrderedBasis_def]; intro i
  refine ⟨(isValidPauliSeq_def _).mpr (hnd i), Prod.ext (bmOfVec_inj ?_) (bmOfVec_inj ?_)⟩
  · simpa [seqPair_fst] using congrArg Prod.fst ((bmSeqPair_eq (seqs i)).symm.trans (hbm i))
  · simpa [seqPair_snd] using congrArg Prod.snd ((bmSeqPair_eq (seqs i)).symm.trans (hbm i))

end Papers.arxiv_2501_12072
