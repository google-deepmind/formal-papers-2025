module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01414.TuringOutputSimulation
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Prod

/-!
# Output Transducer Reachability and Equivalence of Recursive Function Classes

Completes the Turing-machine characterization of general recursive partial functions in Section
III.B of Gkekas, Mitsiou, Souldatos, and Karagiannidis, *On the Computability of Finding
Capacity-Achieving Codes* (`arXiv:2511.01414v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `outputTM_reaches`: end-to-end reachability of `outputTM` from `coreOutputWord y` to
  `tmOutputInv y` in its accepting state.
- `isGeneralRecursive_of_partrec`: completeness $R_\mu \subseteq R(\mathbb{N})$ chaining
  `inputTM`, `simTM0` on Mathlib's `PartrecToTM2` / `TM2to1` / `TM1to0` compiler, and `outputTM`.
- `isGeneralRecursive_iff_partrec`, `isGeneralRecursive_iff_isMuRecTuple`: equivalences
  `IsGeneralRecursive f ↔ Partrec f` and `IsGeneralRecursive f ↔ IsMuRecTuple f`.

## Source correspondence & errata

From `main.tex` (`arXiv:2511.01414v2`), Section III.B.
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! #### 1. End-to-End Reachability of `outputTM` -/

private lemma coreOutputWord_eq (y : ℕ) :
    coreOutputWord y = symHead 0 :: bitsWord (natToBits y).reverse := by
  change symHead 0 :: (natToBits y).reverse.map (fun b ↦ symTail (if b then 2 else 1)) =
    symHead 0 :: (natToBits y).reverse.map bitTok
  refine congrArg (symHead 0 :: ·) (List.map_congr_left fun b _ ↦ ?_)
  cases b <;> rfl

private lemma outputTM_init_step (y : ℕ) :
    TMReaches outputTM ⟨tapeOfWord .blank (coreOutputWord y), outputTM.q₀⟩
      ⟨shiftedTape 1 (tapeFrame (natToBits y).reverse (digitsList 0)), Sum.inl ⟨1, by decide⟩⟩ := by
  rw [coreOutputWord_eq, ← shiftedTape_zero]
  have hs := outputStep_right_to (Sum.inl ⟨0, by decide⟩) (Sum.inl ⟨1, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (w := symHead 0 :: bitsWord (natToBits y).reverse)
    (i := 0) (j := 1) (by simp) .blank rfl rfl rfl
  have hset0 : (symHead 0 :: bitsWord (natToBits y).reverse).set 0 .blank =
      .blank :: bitsWord (natToBits y).reverse := rfl
  have htf : tapeFrame (natToBits y).reverse (digitsList 0) =
      (.blank :: bitsWord (natToBits y).reverse) ++ [.blank] := by
    change ((.blank :: bitsWord (natToBits y).reverse) ++ [.blank]) ++ [] = _; simp
  rw [hset0] at hs
  rw [htf, shiftedTape_append_blank]
  exact hs

private lemma decBitsList_length (bs : List Bool) : (decBitsList bs).length = bs.length := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    cases b <;> simp [decBitsList_append_true, decBitsList_append_false, ih]

private lemma outputTM_loop (k acc : ℕ) (bs : List Bool)
    (hlen : bs.length = (natToBits (k + acc)).length) (hval : bitsValAux 0 bs = k) :
    TMReaches outputTM
      ⟨shiftedTape 1 (tapeFrame bs (digitsList acc)), Sum.inl ⟨1, by decide⟩⟩
      ⟨shiftedTape 1 (tapeFrame (List.replicate (natToBits (k + acc)).length false)
        (digitsList (k + acc))), Sum.inl ⟨1, by decide⟩⟩ := by
  induction k generalizing acc bs with
  | zero =>
    have hall : ∀ b ∈ bs, b = false := ((bitsValAux_eq_zero_iff 0 bs).mp hval).2
    have hbs_rep : bs = List.replicate (natToBits (0 + acc)).length false :=
      List.ext_getElem (by simpa using hlen) fun i hi₁ hi₂ ↦ by
        simp [hall bs[i] (List.getElem_mem hi₁)]
    rw [hbs_rep]; simp only [Nat.zero_add]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hex : ∃ b ∈ bs, b = true := by
      by_contra h
      push Not at h
      have h0 := (bitsValAux_eq_zero_iff 0 bs).mpr
        ⟨rfl, fun b hb ↦ by cases b <;> [rfl; exact absurd rfl (h _ hb)]⟩
      omega
    have h1 : 1 ≤ (decBitsList bs).length := by
      rcases hex with ⟨b, hb, _⟩
      rw [decBitsList_length]
      exact List.length_pos_of_mem hb
    have hdec := outputTM_dec_to_digits bs hex (digitsList acc)
    obtain ⟨pref, x, suf, hdig, hinc⟩ := outputTM_inc_digits (decBitsList bs) acc
    have hinc' := tmReaches_pos_eq (bs.length + 2) (bs.length + 2 + 2 * pref.length)
      hinc (by rw [decBitsList_length]) (by rw [decBitsList_length]; push_cast; omega)
    have hret := tmReaches_pos_eq (bs.length + 2 + 2 * pref.length) 1
      (outputTM_return_to_bits (decBitsList bs) h1 pref x suf)
      (by rw [decBitsList_length]; push_cast; omega) rfl
    rw [← hdig] at hinc' hret
    have hval' : bitsValAux 0 (decBitsList bs) = k := by
      have := bitsValAux_decBitsList hex; omega
    have hlen' : (decBitsList bs).length = (natToBits (k + (acc + 1))).length := by
      rw [decBitsList_length, hlen]; congr 2; omega
    have hrest := ih (acc + 1) (decBitsList bs) hlen' hval'
    have heq_sum : k + (acc + 1) = k + 1 + acc := by omega
    rw [heq_sum] at hrest
    exact hdec.trans (hinc'.trans (hret.trans hrest))

private lemma tapeFrame_replicate_false (L : ℕ) (ds : List GammaR) :
    tapeFrame (List.replicate L false) ds =
      [.blank] ++ List.replicate L (bitTok false) ++ [.blank] ++ pairEncode ds := by
  change [.blank] ++ (List.replicate L false).map bitTok ++ [.blank] ++ pairEncode ds = _
  simp [List.map_replicate]

private lemma getElem_prefix_rep (hdr : GammaR) (n : ℕ) (suf : List GammaR) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (hk : k < ([hdr] ++ List.replicate n (bitTok false) ++ suf).length) :
    ([hdr] ++ List.replicate n (bitTok false) ++ suf)[k]'hk = bitTok false := by
  have h1 : ([hdr] ++ List.replicate n (bitTok false) ++ suf)[k]'hk =
      ([hdr] ++ List.replicate n (bitTok false))[k]'(by simp; omega) :=
    List.getElem_append_left (by simp; omega)
  rcases k with _ | k'
  · omega
  · rw [h1]; simp

private lemma outputTM_erase_zero_bits (m : ℕ) (ds : List GammaR) (hds : ds ≠ []) :
    TMReaches outputTM
      ⟨shiftedTape 1 (tapeFrame (List.replicate (m + 1) false) ds), Sum.inl ⟨1, by decide⟩⟩
      ⟨shiftedTape (m + 4)
        ([.mark] ++ List.replicate (m + 2) (bitTok false) ++ pairEncode ds),
        Sum.inl ⟨37, by decide⟩⟩ := by
  let w0 := [.blank] ++ List.replicate (m + 1) (bitTok false) ++ [.blank] ++ pairEncode ds
  have hw0_len : w0.length = m + 3 + (pairEncode ds).length := by simp [w0]; omega
  rw [tapeFrame_replicate_false]
  have hbit1 : w0[1]'(by omega) = bitTok false := by simp [w0, List.replicate_succ]
  have hd1 : outputTM.delta (Sum.inl ⟨1, by decide⟩) (bitTok false) =
      some (Sum.inl ⟨2, by decide⟩, bitTok false, .right) := rfl
  have hs1 := outputStep_right_stay (Sum.inl ⟨1, by decide⟩) (Sum.inl ⟨2, by decide⟩)
    (inl_not_mem_accept _ (by decide)) w0 (i := 1) (j := 2) (by omega)
    (bitTok false) hbit1 hd1 rfl
  have hd2 : outputTM.delta (Sum.inl ⟨2, by decide⟩) (bitTok false) =
      some (Sum.inl ⟨2, by decide⟩, bitTok false, .right) := rfl
  have hwalk2 := walk_right_shifted outputTM (Sum.inl ⟨2, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (fun s ↦ decide (s = bitTok false))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; exact hd2)
    w0 2 (m + 2) (by omega) (by omega) (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq, w0, List.append_assoc]
      exact getElem_prefix_rep .blank (m + 1) ([.blank] ++ pairEncode ds) k (by omega) (by omega) _)
  have hw0_sp : w0 = ([GammaR.blank] ++ List.replicate (m + 1) (bitTok false)) ++
      (GammaR.blank :: pairEncode ds) := by simp [w0, List.append_assoc]
  have hlen_p : m + 2 = ([GammaR.blank] ++ List.replicate (m + 1) (bitTok false)).length := by
    simp
  have hsep : w0[m + 2]'(by omega) = .blank :=
    (getElem_congr hw0_sp hlen_p (by omega) (by rw [← hw0_sp, ← hlen_p]; omega)).trans
      (getElem_append_head _ _ _ _)
  let w1 := [.blank] ++ List.replicate (m + 2) (bitTok false) ++ pairEncode ds
  have hset_turn : w0.set (m + 2) (bitTok false) = w1 := by
    rw [hw0_sp, hlen_p, set_append_head]
    simp [w1, List.replicate_succ', List.append_assoc]
  have hs_turn := outputStep_left_to (Sum.inl ⟨2, by decide⟩) (Sum.inl ⟨35, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (i := m + 2) (j := m + 1) (by omega)
    (bitTok false) (by rw [hsep]; rfl) hset_turn (by omega)
  have hd35 : outputTM.delta (Sum.inl ⟨35, by decide⟩) (bitTok false) =
      some (Sum.inl ⟨35, by decide⟩, bitTok false, .left) := rfl
  have hwalk_l := walk_left_shifted outputTM (Sum.inl ⟨35, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (fun s ↦ decide (s = bitTok false))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; exact hd35)
    w1 0 (m + 1) (by omega) (by simp [w1]; omega) (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq, w1]
      exact getElem_prefix_rep .blank (m + 2) (pairEncode ds) k hk1 (by omega) _)
  let w_sent := [.mark] ++ List.replicate (m + 2) (bitTok false) ++ pairEncode ds
  have hs0 := outputStep_right_to (Sum.inl ⟨35, by decide⟩) (Sum.inr (⟨0, by decide⟩, .blank))
    (inl_not_mem_accept _ (by decide)) (w := w1) (w' := w_sent) (i := 0) (j := 1)
    (by simp [w1]) .mark rfl rfl rfl
  have hd0 : outputTM.delta (Sum.inr (⟨0, by decide⟩, .blank)) (bitTok false) =
      some (Sum.inr (⟨0, by decide⟩, .blank), bitTok false, .right) := rfl
  have hwalk0 := walk_right_shifted outputTM (Sum.inr (⟨0, by decide⟩, .blank))
    (inr_not_mem_accept _) (fun s ↦ decide (s = bitTok false))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; exact hd0)
    w_sent 1 (m + 3) (by omega) (by simp [w_sent]) (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq, w_sent]
      exact getElem_prefix_rep .mark (m + 2) (pairEncode ds) k hk1 (by omega) _)
  obtain ⟨d₀, ds', rfl⟩ : ∃ d₀ ds', ds = d₀ :: ds' := by
    cases ds with | nil => exact absurd rfl hds | cons d₀ ds' => exact ⟨d₀, ds', rfl⟩
  have hpe_cons : pairEncode (d₀ :: ds') = .mark :: d₀ :: pairEncode ds' := rfl
  have hmk : w_sent[m + 3]'(by simp [w_sent, hpe_cons]; omega) = .mark := by
    change ([GammaR.mark] ++ List.replicate (m + 2) (bitTok false) ++
      (GammaR.mark :: d₀ :: pairEncode ds'))[m + 3]'(by simp; omega) = .mark
    rw [List.getElem_append_right (by simp)]; simp
  have hs_end := outputStep_right_stay (Sum.inr (⟨0, by decide⟩, .blank))
    (Sum.inl ⟨37, by decide⟩) (inr_not_mem_accept _) w_sent
    (i := m + 3) (j := m + 4) (by simp [w_sent, hpe_cons]; omega) .mark hmk rfl (by omega)
  exact hs1.trans (hwalk2.trans (hs_turn.trans (hwalk_l.trans (hs0.trans (hwalk0.trans hs_end)))))

private lemma outputTM_seek_pairs_end (P : List GammaR) (d₀ : GammaR) (ds' : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (P.length + 1) (P ++ pairEncode (d₀ :: ds')), Sum.inl ⟨37, by decide⟩⟩
      ⟨shiftedTape (P.length + 1 + 2 * ds'.length)
        (P ++ pairEncode (d₀ :: ds') ++ [.blank, .mark]),
        Sum.inr (⟨10, by decide⟩, .blank)⟩ := by
  have hloop : ∀ (a : List GammaR) (x : GammaR) (b : List GammaR),
      TMReaches outputTM
        ⟨shiftedTape (P.length + 1 + 2 * a.length) (P ++ pairEncode (a ++ [x] ++ b)),
          Sum.inl ⟨37, by decide⟩⟩
        ⟨shiftedTape (P.length + 1 + 2 * (a ++ b).length)
          (P ++ pairEncode (a ++ [x] ++ b) ++ [.blank, .mark]),
          Sum.inr (⟨10, by decide⟩, .blank)⟩ := by
    intro a x b; induction b generalizing a x with
    | nil =>
      let w := P ++ pairEncode (a ++ [x] ++ [])
      have hw_sp : w = (P ++ pairEncode a ++ [GammaR.mark]) ++ (x :: []) := by
        dsimp only [w]; rw [pairEncode_split]; simp [List.append_assoc]; rfl
      have hlen_p : P.length + 1 + 2 * a.length = (P ++ pairEncode a ++ [GammaR.mark]).length := by
        simp [pairEncode_length]; omega
      have hlen_w : w.length = P.length + 2 + 2 * a.length := by
        rw [hw_sp]; simp [pairEncode_length]; omega
      have hx_get : w[P.length + 1 + 2 * a.length]'(by omega) = x :=
        (getElem_congr hw_sp hlen_p (by omega) (by simp)).trans (getElem_append_head _ _ _ _)
      have hs1 := outputStep_right_stay (Sum.inl ⟨37, by decide⟩) (Sum.inl ⟨36, by decide⟩)
        (inl_not_mem_accept _ (by decide)) w (i := P.length + 1 + 2 * a.length)
        (j := P.length + 2 + 2 * a.length) (by omega) x hx_get rfl (by omega)
      have hs2 := outputStep_right_end_to (Sum.inl ⟨36, by decide⟩) (Sum.inl ⟨39, by decide⟩)
        (inl_not_mem_accept _ (by decide)) (w := w) (i := P.length + 2 + 2 * a.length)
        (j := P.length + 3 + 2 * a.length) hlen_w.symm .blank rfl rfl (by omega)
      have hset3 : ((w ++ [GammaR.blank]) ++ [GammaR.blank]).set (P.length + 3 + 2 * a.length)
          GammaR.mark = w ++ [GammaR.blank, GammaR.mark] := by
        have hlen_wb : P.length + 3 + 2 * a.length = (w ++ [GammaR.blank]).length := by
          simp [hlen_w]; omega
        rw [hlen_wb, List.set_append_right _ _ le_rfl]; simp [List.append_assoc]
      have hs3 := outputStep_left_to (Sum.inl ⟨39, by decide⟩) (Sum.inl ⟨40, by decide⟩)
        (inl_not_mem_accept _ (by decide)) (w := (w ++ [GammaR.blank]) ++ [GammaR.blank])
        (w' := w ++ [GammaR.blank, GammaR.mark])
        (i := P.length + 3 + 2 * a.length) (j := P.length + 2 + 2 * a.length)
        (by simp [hlen_w]; omega) .mark
        (by
          have hi : P.length + 3 + 2 * a.length = (w ++ [GammaR.blank]).length := by
            simp [hlen_w]; omega
          simp [hi]; rfl)
        hset3 (by push_cast; omega)
      rw [shiftedTape_append_blank] at hs3
      have hget_b : (w ++ [.blank, .mark])[P.length + 2 + 2 * a.length]'(by simp [hlen_w]) =
          .blank := by rw [List.getElem_append_right (by omega)]; simp [hlen_w]
      have hs4 := outputStep_left_stay (Sum.inl ⟨40, by decide⟩)
        (Sum.inr (⟨10, by decide⟩, .blank)) (inl_not_mem_accept _ (by decide))
        (w ++ [.blank, .mark]) (i := P.length + 2 + 2 * a.length)
        (j := P.length + 1 + 2 * (a ++ []).length) (by simp [hlen_w])
        .blank hget_b rfl (by simp; omega)
      exact hs1.trans (hs2.trans (hs3.trans hs4))
    | cons y b ih =>
      let w := P ++ pairEncode (a ++ [x] ++ (y :: b))
      have hw_sp1 : w =
          (P ++ pairEncode a ++ [GammaR.mark]) ++ (x :: .mark :: y :: pairEncode b) := by
        dsimp only [w]; rw [pairEncode_split]; simp [List.append_assoc]; rfl
      have hw_sp2 : w = (P ++ pairEncode a ++ [.mark, x]) ++ (.mark :: y :: pairEncode b) := by
        rw [hw_sp1]; simp [List.append_assoc]
      have hlen1 : P.length + 1 + 2 * a.length = (P ++ pairEncode a ++ [GammaR.mark]).length := by
        simp [pairEncode_length]; omega
      have hlen2 : P.length + 2 + 2 * a.length =
          (P ++ pairEncode a ++ [GammaR.mark, x]).length := by
        simp [pairEncode_length]; omega
      have hlen_w : w.length = P.length + 4 + 2 * a.length + 2 * b.length := by
        rw [hw_sp1]; simp [pairEncode_length]; omega
      have hx_get : w[P.length + 1 + 2 * a.length]'(by omega) = x :=
        (getElem_congr hw_sp1 hlen1 (by omega) (by simp)).trans (getElem_append_head _ _ _ _)
      have hmk_get : w[P.length + 2 + 2 * a.length]'(by omega) = .mark :=
        (getElem_congr hw_sp2 hlen2 (by omega) (by simp)).trans (getElem_append_head _ _ _ _)
      have hs1 := outputStep_right_stay (Sum.inl ⟨37, by decide⟩) (Sum.inl ⟨36, by decide⟩)
        (inl_not_mem_accept _ (by decide)) w (i := P.length + 1 + 2 * a.length)
        (j := P.length + 2 + 2 * a.length) (by omega) x hx_get rfl (by omega)
      have hs2 := outputStep_right_stay (Sum.inl ⟨36, by decide⟩) (Sum.inl ⟨37, by decide⟩)
        (inl_not_mem_accept _ (by decide)) w (i := P.length + 2 + 2 * a.length)
        (j := P.length + 1 + 2 * (a ++ [x]).length) (by omega) .mark hmk_get rfl (by simp; omega)
      have hrest := ih (a ++ [x]) y
      dsimp only [w] at hs1 hs2
      have hrest' : TMReaches outputTM
          ⟨shiftedTape (P.length + 1 + 2 * (a ++ [x]).length)
            (P ++ pairEncode (a ++ [x] ++ (y :: b))),
            Sum.inl ⟨37, by decide⟩⟩
          ⟨shiftedTape (P.length + 1 + 2 * (a ++ (y :: b)).length)
            (P ++ pairEncode (a ++ [x] ++ (y :: b)) ++ [GammaR.blank, GammaR.mark]),
            Sum.inr (⟨10, by decide⟩, GammaR.blank)⟩ := by
        convert hrest using 2
        · simp only [List.cons_append, List.nil_append, List.append_assoc]
        · simp only [List.cons_append, List.nil_append, List.append_assoc,
            List.length_append, List.length_cons]
      exact hs1.trans (hs2.trans hrest')
  simpa using hloop [] d₀ ds'

private def st1819 (b : Bool) : OutputQ :=
  Sum.inr (⟨if b then 19 else 18, by cases b <;> decide⟩, .blank)

private def st2016 (b : Bool) : OutputQ :=
  Sum.inr (⟨if b then 16 else 20, by cases b <;> decide⟩, .blank)

private lemma outputTM_scan_marks_left_1819 (b : Bool) (n : ℕ) (w : List GammaR) (i0 : ℕ)
    (hi0 : n ≤ i0 + 1) (hiw : i0 < w.length)
    (hmk : ∀ j (hj : j < n), w[i0 - j]'(by omega) = .mark) :
    TMReaches outputTM
      ⟨shiftedTape i0 w, st1819 b⟩
      ⟨shiftedTape ((i0 : ℤ) - n) w, st1819 (b ^^ (n % 2 == 1))⟩ := by
  induction n generalizing b i0 with
  | zero =>
    simp only [CharP.cast_eq_zero, sub_zero, Nat.zero_mod, Nat.reduceBEq, Bool.bne_false]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hd : outputTM.delta (st1819 b) .mark = some (st1819 (!b), .mark, .left) := by
      cases b <;> rfl
    have hk0 : w[i0]'hiw = .mark := hmk 0 (Nat.zero_lt_succ n)
    have hs_raw := tmStep_left_at outputTM (inr_not_mem_accept _) w i0 hiw
      (by rw [hk0]; exact hd)
    have hset : w.set i0 .mark = w := by
      rw [← hk0]; exact List.set_getElem_self (h := hiw)
    rw [hset] at hs_raw
    cases n with
    | zero =>
      simp only [Nat.zero_add] at hs_raw ⊢
      exact hs_raw
    | succ n' =>
      have hi1 : (i0 : ℤ) - 1 = ((i0 - 1 : ℕ) : ℤ) := by omega
      rw [hi1] at hs_raw
      have hrest := ih (!b) (i0 - 1) (by omega) (by omega)
        (fun j hj ↦ by
          have hidx : i0 - 1 - j = i0 - (j + 1) := by omega
          exact (getElem_congr rfl hidx (by omega) (by omega)).trans (hmk (j + 1) (by omega)))
      have hpos : (((i0 - 1 : ℕ) : ℤ) - (n' + 1 : ℕ)) = (i0 : ℤ) - (n' + 2 : ℕ) := by omega
      have hpar : ((!b) ^^ ((n' + 1) % 2 == 1)) = (b ^^ ((n' + 2) % 2 == 1)) := by
        rcases Nat.mod_two_eq_zero_or_one n' with h | h <;> cases b <;> simp [Nat.add_mod, h]
      rw [hpos, hpar] at hrest
      exact hs_raw.trans hrest

private lemma outputTM_scan_marks_right (b : Bool) (n : ℕ) (w : List GammaR) (i0 : ℕ)
    (hiw : i0 + n ≤ w.length)
    (hmk : ∀ j (hj : j < n), w[i0 + j]'(by omega) = .mark) :
    TMReaches outputTM
      ⟨shiftedTape i0 w, st2016 b⟩
      ⟨shiftedTape (i0 + n) w, st2016 (b ^^ (n % 2 == 1))⟩ := by
  induction n generalizing b i0 with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero, Nat.zero_mod, Nat.reduceBEq, Bool.bne_false]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hd : outputTM.delta (st2016 b) .mark = some (st2016 (!b), .mark, .right) := by
      cases b <;> rfl
    have hs := outputStep_right_stay (st2016 b) (st2016 (!b)) (inr_not_mem_accept _) w
      (i := i0) (j := i0 + 1) (by omega) .mark (hmk 0 (Nat.zero_lt_succ n)) hd rfl
    have hrest := ih (!b) (i0 + 1) (by omega)
      (fun j hj ↦ by
        have hidx : i0 + 1 + j = i0 + (j + 1) := by omega
        exact (getElem_congr rfl hidx (by omega) (by omega)).trans (hmk (j + 1) (by omega)))
    have hpos : ((i0 + 1 : ℕ) : ℤ) + (n : ℕ) = (i0 : ℤ) + ((n + 1 : ℕ) : ℤ) := by omega
    have hpar : ((!b) ^^ (n % 2 == 1)) = (b ^^ ((n + 1) % 2 == 1)) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [Nat.add_mod, h]
    rw [hpos, hpar] at hrest
    exact hs.trans hrest

private def leadingMarks : List GammaR → ℕ
  | [] => 0
  | x :: xs => if x = .mark then leadingMarks xs + 1 else 0

private def trailingMarks (a : List GammaR) : ℕ :=
  leadingMarks a.reverse

private lemma leadingMarks_le (l : List GammaR) : leadingMarks l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    dsimp only [leadingMarks]
    split_ifs
    · simp; omega
    · simp

private lemma trailingMarks_le (a : List GammaR) : trailingMarks a ≤ a.length := by
  simpa [trailingMarks] using leadingMarks_le a.reverse

private lemma trailingMarks_append_singleton (a : List GammaR) (z : GammaR) :
    trailingMarks (a ++ [z]) = if z = .mark then trailingMarks a + 1 else 0 := by
  simp [trailingMarks, leadingMarks]

private lemma pairEncode_trailing_mark (a : List GammaR) (r : ℕ) (hr : r < 2 * trailingMarks a) :
    (pairEncode a)[(pairEncode a).length - 1 - r]'(by
      simp only [pairEncode_length]; have := trailingMarks_le a; omega) = .mark := by
  induction a using List.reverseRecOn generalizing r with
  | nil => simp [trailingMarks, leadingMarks] at hr
  | append_singleton a' z ih =>
    by_cases hz : z = .mark
    · subst hz
      rw [trailingMarks_append_singleton] at hr; simp only [ite_true] at hr
      have htm_a := trailingMarks_le a'
      have hpe : pairEncode (a' ++ [.mark]) = pairEncode a' ++ [.mark, .mark] := by
        have : a' ++ [.mark] = a' ++ [.mark] ++ [] := by simp
        rw [this, pairEncode_split]; simp; rfl
      have hcongr : (pairEncode (a' ++ [.mark]))[(pairEncode (a' ++ [.mark])).length - 1 - r]'(by
          simp only [pairEncode_length]; have := trailingMarks_le (a' ++ [.mark]); omega) =
          (pairEncode a' ++ [.mark, .mark])[(pairEncode a').length + 2 - 1 - r]'(by
            simp; omega) :=
        getElem_congr hpe (by simp [pairEncode_length]; omega) _ _
      rw [hcongr]
      rcases r with _ | _ | r'
      · rw [List.getElem_append_right (by omega)]; simp
      · rw [List.getElem_append_right (by omega)]; simp
      · have hr' : r' < 2 * trailingMarks a' := by omega
        rw [List.getElem_append_left (by simp only [pairEncode_length]; omega)]
        convert ih r' hr' using 2
        simp only [pairEncode_length]; omega
    · rw [trailingMarks_append_singleton, ite_eq_right (fun h ↦ absurd h hz)] at hr; omega

private lemma prefA_before_trailing_ne_mark (m : ℕ) (a' : List GammaR) :
    let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
    let prefA := P ++ pairEncode a'
    let k := trailingMarks a'
    have hlt : prefA.length - 1 - 2 * k < prefA.length := by
      have := trailingMarks_le a'
      simp [prefA, P, pairEncode_length]
    prefA[prefA.length - 1 - 2 * k]'hlt ≠ .mark := by
  dsimp only
  let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
  have hP_len : P.length = m + 3 := by simp [P]
  induction a' using List.reverseRecOn with
  | nil =>
    have hpe : pairEncode [] = [] := rfl
    have hk : trailingMarks [] = 0 := rfl
    simp only [hpe, List.append_nil, hk, mul_zero, Nat.sub_zero]
    have heq : P[P.length - 1]'(by omega) = bitTok false := by
      have hidx : P.length - 1 = 1 + (m + 1) := by omega
      dsimp only [P]
      rw [getElem_congr rfl hidx (by simp; omega) (by simp; omega),
        List.getElem_append_right (by simp)]
      simp
    exact ne_of_eq_of_ne heq (bitTok_ne_mark false)
  | append_singleton a'' z ih =>
    have hpe : pairEncode (a'' ++ [z]) = pairEncode a'' ++ [.mark, z] := by
      have : a'' ++ [z] = a'' ++ [z] ++ [] := by simp
      rw [this, pairEncode_split]; simp; rfl
    have hpe_full : P ++ pairEncode (a'' ++ [z]) = (P ++ pairEncode a'') ++ [.mark, z] := by
      rw [hpe, ← List.append_assoc]
    have hlen : (P ++ pairEncode (a'' ++ [z])).length = (P ++ pairEncode a'').length + 2 := by
      simp [pairEncode_length]; omega
    by_cases hz : z = .mark
    · have htm : trailingMarks (a'' ++ [z]) = trailingMarks a'' + 1 := by
        simp [trailingMarks_append_singleton, hz]
      have hidx : (P ++ pairEncode (a'' ++ [z])).length - 1 - 2 * trailingMarks (a'' ++ [z]) =
          (P ++ pairEncode a'').length - 1 - 2 * trailingMarks a'' := by omega
      have hlt2 : (P ++ pairEncode a'').length - 1 - 2 * trailingMarks a'' <
          (P ++ pairEncode a'').length := by
        have := trailingMarks_le a''; simp [P, pairEncode_length]
      have heq : (P ++ pairEncode (a'' ++ [z]))[(P ++ pairEncode (a'' ++ [z])).length - 1 -
          2 * trailingMarks (a'' ++ [z])]'(by
            have := trailingMarks_le (a'' ++ [z]); simp [P, pairEncode_length]) =
          (P ++ pairEncode a'')[(P ++ pairEncode a'').length - 1 - 2 * trailingMarks a'']'hlt2 :=
        (getElem_congr hpe_full hidx (by simp [hpe_full]; omega) (by simp; omega)).trans
          (List.getElem_append_left hlt2)
      rw [heq]; exact ih
    · have htm : trailingMarks (a'' ++ [z]) = 0 := by simp [trailingMarks_append_singleton, hz]
      have hidx : (P ++ pairEncode (a'' ++ [z])).length - 1 - 2 * trailingMarks (a'' ++ [z]) =
          ((P ++ pairEncode a'') ++ [.mark, z]).length - 1 := by simp [hlen, htm]; omega
      have heq : (P ++ pairEncode (a'' ++ [z]))[(P ++ pairEncode (a'' ++ [z])).length - 1 -
          2 * trailingMarks (a'' ++ [z])]'(by
            have := trailingMarks_le (a'' ++ [z]); simp [P, pairEncode_length]) = z := by
        refine (getElem_congr hpe_full hidx _ (by simp)).trans ?_
        have hsub : ((P ++ pairEncode a'') ++ [GammaR.mark, z]).length - 1 -
            (P ++ pairEncode a'').length = 1 := by simp; omega
        simp [List.getElem_append_right]
      rw [heq]; exact hz

private lemma outputTM_shift_pre (m g : ℕ) (a : List GammaR) (x : GammaR) (suf : List GammaR) :
    let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
    let w4 := P ++ pairEncode a ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)
    TMReaches outputTM
      ⟨shiftedTape (P.length + 2 * a.length + 1)
        (P ++ pairEncode (a ++ [x]) ++ List.replicate g .blank ++ [.mark] ++ suf),
        Sum.inr (⟨10, by decide⟩, .blank)⟩
      ⟨shiftedTape (P ++ pairEncode a).length w4, Sum.inr (⟨14, by decide⟩, .blank)⟩ := by
  dsimp only
  let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
  have hP_len : P.length = m + 3 := by simp [P]
  let prefP := P ++ pairEncode a
  have hp_len : prefP.length = m + 3 + 2 * a.length := by simp [prefP, hP_len, pairEncode_length]
  have hpe_sp : P ++ pairEncode (a ++ [x]) ++ List.replicate g .blank ++ [.mark] ++ suf =
      prefP ++ [.mark, x] ++ List.replicate g .blank ++ [.mark] ++ suf := by
    have : a ++ [x] = a ++ [x] ++ [] := by simp
    rw [this, pairEncode_split]; simp [prefP, List.append_assoc]; rfl
  rw [hpe_sp]
  let w0 := prefP ++ [.mark, x] ++ List.replicate g .blank ++ [.mark] ++ suf
  have hw0_len : w0.length = prefP.length + 3 + g + suf.length := by simp [w0]; omega
  have hx_get : w0[prefP.length + 1]'(by omega) = x := by
    have heq : w0 = (prefP ++ [.mark]) ++ (x :: (List.replicate g .blank ++ [.mark] ++ suf)) := by
      simp [w0, List.append_assoc]
    exact (getElem_congr heq (by simp) (by omega) (by simp)).trans (getElem_append_head _ _ _ _)
  have hset1 : w0.set (prefP.length + 1) .blank =
      prefP ++ [.mark, .blank] ++ List.replicate g .blank ++ [.mark] ++ suf := by
    have heq : w0 = (prefP ++ [.mark]) ++ (x :: (List.replicate g .blank ++ [.mark] ++ suf)) := by
      simp [w0, List.append_assoc]
    rw [heq, ← show (prefP ++ [GammaR.mark]).length = prefP.length + 1 by simp, set_append_head]
    simp [List.append_assoc]
  have hs1_raw := outputStep_left_to (Sum.inr (⟨10, by decide⟩, .blank))
    (Sum.inr (⟨11, by decide⟩, x)) (inr_not_mem_accept _) (w := w0)
    (i := prefP.length + 1) (j := prefP.length) (by omega) .blank (by rw [hx_get]; rfl) hset1
    (by omega)
  let w1 := prefP ++ [.mark, .blank] ++ List.replicate g .blank ++ [.mark] ++ suf
  have hpos_eq : ((prefP.length + 1 : ℕ) : ℤ) = (P.length : ℤ) + 2 * (a.length : ℤ) + 1 := by
    simp [prefP, pairEncode_length]
  have hs1 : TMReaches outputTM
      ⟨shiftedTape ((P.length : ℤ) + 2 * (a.length : ℤ) + 1) w0,
        Sum.inr (⟨10, by decide⟩, .blank)⟩
      ⟨shiftedTape (prefP.length : ℕ) w1, Sum.inr (⟨11, by decide⟩, x)⟩ := by
    rw [← hpos_eq]; exact hs1_raw
  have hmk_get : w1[prefP.length]'(by simp [w1]) = .mark := by
    have heq : w1 = prefP ++ (.mark :: .blank :: (List.replicate g .blank ++ [.mark] ++ suf)) := by
      simp [w1, List.append_assoc]
    exact (getElem_congr heq rfl (by simp [w1]) (by simp)).trans (getElem_append_head _ _ _ _)
  let w2 := prefP ++ List.replicate (g + 2) .blank ++ [.mark] ++ suf
  have hset2 : w1.set prefP.length .blank = w2 := by
    have heq : w1 = prefP ++ (.mark :: .blank :: (List.replicate g .blank ++ [.mark] ++ suf)) := by
      simp [w1, List.append_assoc]
    rw [heq, set_append_head]
    have hrep2 : List.replicate (g + 2) GammaR.blank =
        [.blank, .blank] ++ List.replicate g .blank := by
      rw [show g + 2 = 2 + g by omega, List.replicate_add]; rfl
    simp [w2, hrep2, List.append_assoc]
  have hs2 := outputStep_right_to (Sum.inr (⟨11, by decide⟩, x))
    (Sum.inr (⟨12, by decide⟩, x)) (inr_not_mem_accept _)
    (i := prefP.length) (j := prefP.length + 1) (by simp [w1]) .blank
    (by rw [hmk_get]; rfl) hset2 rfl
  have hwalk_r := walk_right_shifted outputTM (Sum.inr (⟨12, by decide⟩, x))
    (inr_not_mem_accept _) (fun s ↦ decide (s = .blank))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; rfl)
    w2 (prefP.length + 1) (prefP.length + g + 2) (by omega) (by simp [w2]; omega)
    (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq, w2]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]; simp)
  have hmk_sent : w2[prefP.length + g + 2]'(by simp [w2]; omega) = .mark := by
    have heq : w2 = (prefP ++ List.replicate (g + 2) .blank) ++ (.mark :: suf) := by
      simp [w2, List.append_assoc]
    exact (getElem_congr heq (by simp; omega) (by simp [w2]; omega) (by simp)).trans
      (getElem_append_head _ _ _ _)
  let w3 := prefP ++ List.replicate (g + 2) .blank ++ [x] ++ suf
  have hset3 : w2.set (prefP.length + g + 2) x = w3 := by
    have heq : w2 = (prefP ++ List.replicate (g + 2) .blank) ++ (.mark :: suf) := by
      simp [w2, List.append_assoc]
    rw [heq, ← show (prefP ++ List.replicate (g + 2) GammaR.blank).length = prefP.length + g + 2 by
      simp; omega, set_append_head]; simp [w3, List.append_assoc]
  have hs3 := outputStep_left_to (Sum.inr (⟨12, by decide⟩, x))
    (Sum.inr (⟨13, by decide⟩, .blank)) (inr_not_mem_accept _)
    (i := prefP.length + g + 2) (j := prefP.length + g + 1) (by simp [w2]; omega) x
    (by rw [hmk_sent]; rfl) hset3 (by omega)
  have hb_prev : w3[prefP.length + g + 1]'(by simp [w3]; omega) = .blank := by
    have heq : w3 = (prefP ++ List.replicate (g + 1) .blank) ++ (.blank :: x :: suf) := by
      dsimp only [w3]; rw [show g + 2 = (g + 1) + 1 by omega, List.replicate_succ']
      simp [List.append_assoc]
    exact (getElem_congr heq (by simp; omega) (by simp [w3]; omega) (by simp)).trans
      (getElem_append_head _ _ _ _)
  let w4 := prefP ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)
  have hset4 : w3.set (prefP.length + g + 1) .mark = w4 := by
    have heq : w3 = (prefP ++ List.replicate (g + 1) .blank) ++ (.blank :: x :: suf) := by
      dsimp only [w3]; rw [show g + 2 = (g + 1) + 1 by omega, List.replicate_succ']
      simp [List.append_assoc]
    rw [heq, ← show (prefP ++ List.replicate (g + 1) GammaR.blank).length = prefP.length + g + 1 by
      simp; omega, set_append_head]; simp [w4, List.append_assoc]
  have hs4 := outputStep_left_to (Sum.inr (⟨13, by decide⟩, .blank))
    (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _)
    (i := prefP.length + g + 1) (j := prefP.length + g) (by simp [w3]; omega) .mark
    (by rw [hb_prev]; rfl) hset4 (by omega)
  have hwalk_l := walk_left_shifted outputTM (Sum.inr (⟨14, by decide⟩, .blank))
    (inr_not_mem_accept _) (fun s ↦ decide (s = .blank))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; rfl)
    w4 prefP.length (prefP.length + g) (by omega) (by simp [w4]; omega)
    (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq, w4]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]; simp)
  exact hs1.trans (hs2.trans (hwalk_r.trans (hs3.trans (hs4.trans hwalk_l))))

private lemma outputTM_shift_last_right (m g : ℕ) (x : GammaR) (suf : List GammaR) :
    let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
    TMReaches outputTM
      ⟨shiftedTape (P.length + 1)
        (P ++ pairEncode [x] ++ List.replicate g .blank ++ [.mark] ++ suf),
        Sum.inr (⟨10, by decide⟩, .blank)⟩
      ⟨shiftedTape 0 (P ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)),
        Sum.inl ⟨41, by decide⟩⟩ := by
  dsimp only
  let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
  have hP_len : P.length = m + 3 := by simp [P]
  have hpre := outputTM_shift_pre m g [] x suf
  dsimp only at hpre; simp only [List.length_nil] at hpre
  let w4 := P ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)
  have hw4_eq : w4 = ([.mark] ++ List.replicate (m + 2) (bitTok false)) ++
      (List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)) := by simp [w4, P, List.append_assoc]
  have hb_m3 : w4[m + 3]'(by simp [hw4_eq]; omega) = .blank := by
    have heq : w4 = ([.mark] ++ List.replicate (m + 2) (bitTok false)) ++
        (.blank :: (List.replicate g .blank ++ [.mark] ++ (x :: suf))) := by
      simp [hw4_eq, List.replicate_succ, List.append_assoc]
    exact (getElem_congr heq (by simp) (by simp [hw4_eq]; omega) (by simp)).trans
      (getElem_append_head _ _ _ _)
  have hs_b14 := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
    (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _) w4
    (i := m + 3) (j := m + 2) (by simp [hw4_eq]; omega) .blank hb_m3 rfl (by push_cast; omega)
  have hbt_get : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2),
      w4[k]'(by simp [hw4_eq]; omega) = bitTok false := by
    intro k hk1 hk2
    have h1 : w4[k]'(by simp [hw4_eq]; omega) =
        ([.mark] ++ List.replicate (m + 2) (bitTok false))[k]'(by simp; omega) := by
      simp only [hw4_eq]; exact List.getElem_append_left (by simp; omega)
    rw [h1, List.getElem_append_right (by simp; omega)]; simp
  have hd14_bt : outputTM.delta (Sum.inr (⟨14, by decide⟩, .blank)) (bitTok false) =
      some (Sum.inr (⟨15, by decide⟩, .blank), bitTok false, .left) := rfl
  have hs_m2 := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
    (Sum.inr (⟨15, by decide⟩, .blank)) (inr_not_mem_accept _) w4
    (i := m + 2) (j := m + 1) (by simp [hw4_eq])
    (bitTok false) (hbt_get (m + 2) (by omega) le_rfl) hd14_bt (by push_cast; omega)
  have hd15_bt : outputTM.delta (Sum.inr (⟨15, by decide⟩, .blank)) (bitTok false) =
      some (Sum.inr (⟨17, by decide⟩, .blank), bitTok false, .left) := rfl
  have hs_m1 := outputStep_left_stay (Sum.inr (⟨15, by decide⟩, .blank))
    (Sum.inr (⟨17, by decide⟩, .blank)) (inr_not_mem_accept _) w4
    (i := m + 1) (j := m) (by simp [hw4_eq]; omega)
    (bitTok false) (hbt_get (m + 1) (by omega) (by omega)) hd15_bt (by push_cast; omega)
  have hd17_bt : outputTM.delta (Sum.inr (⟨17, by decide⟩, .blank)) (bitTok false) =
      some (Sum.inr (⟨17, by decide⟩, .blank), bitTok false, .left) := rfl
  have hwalk_bt := walk_left_shifted outputTM (Sum.inr (⟨17, by decide⟩, .blank))
    (inr_not_mem_accept _) (fun s ↦ decide (s = bitTok false))
    (fun s hs ↦ by simp only [decide_eq_true_eq] at hs; subst hs; exact hd17_bt)
    w4 0 m (by omega) (by simp [hw4_eq]; omega)
    (fun k hk hk1 hk2 ↦ by simp only [decide_eq_true_eq]; exact hbt_get k hk1 (by omega))
  have hw0 : w4[0]'(by simp [hw4_eq]) = .mark := rfl
  have hs_0_raw := tmStep_left_at outputTM (inr_not_mem_accept _)
    (q := Sum.inr (⟨17, by decide⟩, .blank)) (q' := Sum.inr (⟨17, by decide⟩, .blank))
    (s' := .mark) w4 0 (by simp [hw4_eq]) (by rw [hw0]; rfl)
  have hset0 : w4.set 0 .mark = w4 := by
    rw [← hw0]; exact List.set_getElem_self (h := by simp [hw4_eq])
  have hs_0 : TMReaches outputTM
      ⟨shiftedTape ((0 : ℕ) : ℤ) w4, Sum.inr (⟨17, by decide⟩, .blank)⟩
      ⟨shiftedTape (-1) w4, Sum.inr (⟨17, by decide⟩, .blank)⟩ := by
    have hneg1 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
    rwa [hset0, hneg1] at hs_0_raw
  have hs_neg := tmStep_right_from_neg1 outputTM (inr_not_mem_accept _)
    (q := Sum.inr (⟨17, by decide⟩, .blank)) (q' := Sum.inl ⟨41, by decide⟩) w4 rfl
  have hpre' : TMReaches outputTM
      ⟨shiftedTape (P.length + 1)
        (P ++ pairEncode [x] ++ List.replicate g .blank ++ [.mark] ++ suf),
        Sum.inr (⟨10, by decide⟩, .blank)⟩
      ⟨shiftedTape (m + 3) w4, Sum.inr (⟨14, by decide⟩, .blank)⟩ := by
    have hpe_nil : pairEncode [] = [] := rfl
    convert hpre using 2
    · rfl
    · dsimp only [w4, P]
      simp only [hpe_nil, List.append_nil, List.append_assoc]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      push_cast; omega
  exact hpre'.trans (hs_b14.trans (hs_m2.trans (hs_m1.trans (hwalk_bt.trans (hs_0.trans hs_neg)))))

private lemma outputTM_shift_next_right (m g : ℕ) (a' : List GammaR) (y x : GammaR)
    (suf : List GammaR) :
    let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
    TMReaches outputTM
      ⟨shiftedTape (P.length + 2 * (a' ++ [y]).length + 1)
        (P ++ pairEncode (a' ++ [y] ++ [x]) ++ List.replicate g .blank ++ [.mark] ++ suf),
        Sum.inr (⟨10, by decide⟩, .blank)⟩
      ⟨shiftedTape (P.length + 2 * a'.length + 1)
        (P ++ pairEncode (a' ++ [y]) ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)),
        Sum.inr (⟨10, by decide⟩, .blank)⟩ := by
  dsimp only
  let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
  have hP_len : P.length = m + 3 := by simp [P]
  have hpre := outputTM_shift_pre m g (a' ++ [y]) x suf
  dsimp only at hpre
  let prefP := P ++ pairEncode (a' ++ [y])
  let prefA := P ++ pairEncode a'
  let w4 := prefP ++ List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf)
  have ha_len : prefA.length = P.length + 2 * a'.length := by simp [prefA, pairEncode_length]
  have hw4_sp : w4 = prefA ++ [.mark, y] ++ List.replicate (g + 1) .blank ++ [.mark] ++
      (x :: suf) := by
    have : a' ++ [y] = a' ++ [y] ++ [] := by simp
    dsimp only [w4, prefP]
    rw [this, pairEncode_split]; simp [prefA, List.append_assoc]; rfl
  have hp_eq : prefP.length = prefA.length + 2 := by
    simp [prefP, prefA, pairEncode_length]; omega
  have hy_get : w4[prefA.length + 1]'(by simp [hw4_sp]) = y := by
    have heq : w4 = (prefA ++ [.mark]) ++
        (y :: (List.replicate (g + 1) .blank ++ [.mark] ++ (x :: suf))) := by
      simp [hw4_sp, List.append_assoc]
    exact (getElem_congr heq (by simp) (by simp [hw4_sp])
      (by simp)).trans (getElem_append_head _ _ _ _)
  have hmk_y : w4[prefA.length]'(by simp [hw4_sp]) = .mark := by
    have heq : w4 = prefA ++ (.mark :: y :: (List.replicate (g + 1) .blank ++ [.mark] ++
        (x :: suf))) := by simp [hw4_sp, List.append_assoc]
    exact (getElem_congr heq rfl (by simp [hw4_sp])
      (by simp)).trans (getElem_append_head _ _ _ _)
  have hb_p : w4[prefP.length]'(by simp [hw4_sp]; omega) = .blank := by
    have heq : w4 = (prefA ++ [.mark, y]) ++
        (.blank :: (List.replicate g .blank ++ [.mark] ++ (x :: suf))) := by
      simp [hw4_sp, List.replicate_succ, List.append_assoc]
    exact (getElem_congr heq (by simp [hp_eq]) (by simp [hw4_sp]; omega)
      (by simp)).trans (getElem_append_head _ _ _ _)
  have hy_reach : TMReaches outputTM
      ⟨shiftedTape prefP.length w4, Sum.inr (⟨14, by decide⟩, .blank)⟩
      ⟨shiftedTape (prefA.length + 1) w4, Sum.inr (⟨10, by decide⟩, .blank)⟩ := by
    let k := trailingMarks a'
    have hk_le : 2 * k < prefA.length := by
      have := trailingMarks_le a'
      simp [prefA, hP_len, pairEncode_length]; omega
    have hk_le_a : 2 * k < m + 3 + 2 * a'.length := by
      simpa [prefA, hP_len, pairEncode_length] using hk_le
    have hscan_trail : ∀ (p : Bool) (extra : ℕ) (hex_len : prefA.length + extra ≤ w4.length)
        (hex_mk : ∀ j (hj : j < extra),
          w4[prefA.length + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hex_len) = .mark),
        TMReaches outputTM
          ⟨shiftedTape (prefA.length - 1) w4, st1819 p⟩
          ⟨shiftedTape (prefA.length + extra) w4,
            st2016 (false ^^ ((2 * k + extra) % 2 == 1))⟩ := by
      intro p extra hex_len hex_mk
      have htm_a := trailingMarks_le a'
      have hscan_l := outputTM_scan_marks_left_1819 p (2 * k) w4 (prefA.length - 1)
        (by omega) (by omega)
        (fun j hj ↦ by
          have hj_2a : j < 2 * a'.length := by dsimp only [k] at hj; omega
          have hpe_idx : prefA.length - 1 - j = P.length + ((pairEncode a').length - 1 - j) := by
            simp [prefA, hP_len, pairEncode_length]; omega
          have hw_eq : w4[prefA.length - 1 - j]'(by omega) =
              (pairEncode a')[(pairEncode a').length - 1 - j]'(by
                simp [pairEncode_length]; omega) := by
            have h1 : w4[prefA.length - 1 - j]'(by omega) =
                prefA[prefA.length - 1 - j]'(by omega) := by
              simp only [hw4_sp, List.append_assoc]; exact List.getElem_append_left (by omega)
            rw [h1]; simp only [prefA, hpe_idx]
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
          rw [hw_eq]; exact pairEncode_trailing_mark a' j hj)
      have hpar_l : (p ^^ ((2 * k) % 2 == 1)) = p := by simp
      have hpos_l : ((prefA.length - 1 : ℕ) : ℤ) - (2 * k : ℕ) =
          ((prefA.length - 1 - 2 * k : ℕ) : ℤ) := by omega
      rw [hpar_l, hpos_l] at hscan_l
      have hs_stop_ne : w4[prefA.length - 1 - 2 * k]'(by omega) ≠ .mark := by
        have h1 : w4[prefA.length - 1 - 2 * k]'(by omega) =
            prefA[prefA.length - 1 - 2 * k]'(by omega) := by
          simp only [hw4_sp, List.append_assoc]; exact List.getElem_append_left (by omega)
        rw [h1]; exact prefA_before_trailing_ne_mark m a'
      let s_stop := w4[prefA.length - 1 - 2 * k]'(by omega)
      have hd_stop : outputTM.delta (st1819 p) s_stop =
          some (st2016 false, s_stop, .right) := by
        cases p <;> cases h : s_stop <;> first | exact absurd h hs_stop_ne | rfl
      have hs_turn_r := outputStep_right_stay (st1819 p) (st2016 false)
        (inr_not_mem_accept _) w4 (i := prefA.length - 1 - 2 * k)
        (j := prefA.length - 2 * k) (by omega) s_stop rfl hd_stop (by omega)
      have hscan_r := outputTM_scan_marks_right false (2 * k + extra) w4 (prefA.length - 2 * k)
        (by omega)
        (fun j hj ↦ by
          by_cases hj_hi : 2 * k ≤ j
          · have hidx : prefA.length - 2 * k + j = prefA.length + (j - 2 * k) := by omega
            exact (getElem_congr rfl hidx (by omega) (by omega)).trans
              (hex_mk (j - 2 * k) (by omega))
          · have hr_2a : 2 * k - 1 - j < 2 * a'.length := by dsimp only [k] at hj_hi; omega
            have hidx : prefA.length - 2 * k + j = prefA.length - 1 - (2 * k - 1 - j) := by omega
            have hpe_idx : prefA.length - 1 - (2 * k - 1 - j) =
                P.length + ((pairEncode a').length - 1 - (2 * k - 1 - j)) := by
              simp [prefA, hP_len, pairEncode_length]; omega
            have hw_eq : w4[prefA.length - 2 * k + j]'(by omega) =
                (pairEncode a')[(pairEncode a').length - 1 - (2 * k - 1 - j)]'(by
                  simp [pairEncode_length]; omega) := by
              have h1 : w4[prefA.length - 2 * k + j]'(by omega) =
                  prefA[prefA.length - 2 * k + j]'(by omega) := by
                simp only [hw4_sp, List.append_assoc]; exact List.getElem_append_left (by omega)
              rw [h1]; simp only [prefA, hidx, hpe_idx]
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simp only [Nat.add_sub_cancel_left]
            rw [hw_eq]; exact pairEncode_trailing_mark a' (2 * k - 1 - j) (by omega))
      have hpos_r : ((prefA.length - 2 * k : ℕ) : ℤ) + ((2 * k + extra : ℕ) : ℤ) =
          (prefA.length : ℤ) + (extra : ℤ) := by omega
      have hp1 : ((prefA.length - 1 : ℕ) : ℤ) = (prefA.length : ℤ) - 1 := by
        simp [prefA, hP_len]; omega
      rw [hpos_r] at hscan_r
      rw [hp1] at hscan_l
      exact hscan_l.trans (hs_turn_r.trans hscan_r)
    by_cases hy_b : y = .blank
    · subst hy_b
      have hs_y := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
        (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _) w4
        (i := prefP.length) (j := prefA.length + 1) (by simp [hw4_sp]; omega)
        .blank hb_p rfl (by omega)
      have hs_m := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
        (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _) w4
        (i := prefA.length + 1) (j := prefA.length) (by simp [hw4_sp])
        .blank hy_get rfl (by omega)
      have hs_m0 := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
        (Sum.inr (⟨18, by decide⟩, .blank)) (inr_not_mem_accept _) w4
        (i := prefA.length) (j := prefA.length - 1) (by simp [hw4_sp])
        .mark hmk_y rfl (by omega)
      have htr := hscan_trail false 1 (by simp [hw4_sp]) (fun j hj ↦ by
        have : j = 0 := by omega
        subst this; exact hmk_y)
      have hpar_r : (false ^^ ((2 * k + 1) % 2 == 1)) = true := by simp [Nat.add_mod]
      have hst18 : st1819 false = Sum.inr (⟨18, by decide⟩, .blank) := rfl
      have hp1 : (prefA.length : ℤ) - 1 = ((prefA.length - 1 : ℕ) : ℤ) := by
        simp [prefA, hP_len]; omega
      have hp2 : (prefA.length : ℤ) + ((1 : ℕ) : ℤ) = ((prefA.length + 1 : ℕ) : ℤ) := by omega
      rw [hpar_r, hst18, hp1, hp2] at htr
      have hs_b16 := outputStep_left_stay (st2016 true)
        (Sum.inr (⟨21, by decide⟩, .blank)) (inr_not_mem_accept _) w4
        (i := prefA.length + 1) (j := prefA.length) (by simp [hw4_sp])
        .blank hy_get rfl (by omega)
      have hs_21 := outputStep_right_stay (Sum.inr (⟨21, by decide⟩, .blank))
        (Sum.inr (⟨10, by decide⟩, .blank)) (inr_not_mem_accept _) w4
        (i := prefA.length) (j := prefA.length + 1) (by simp [hw4_sp])
        .mark hmk_y rfl rfl
      exact hs_y.trans (hs_m.trans (hs_m0.trans (htr.trans (hs_b16.trans hs_21))))
    · by_cases hy_m : y = .mark
      · subst hy_m
        have hs_b14' := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
          (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefP.length) (j := prefA.length + 1) (by simp [hw4_sp]; omega)
          .blank hb_p rfl (by omega)
        have hs_y := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
          (Sum.inr (⟨18, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefA.length + 1) (j := prefA.length) (by simp [hw4_sp])
          .mark hy_get rfl (by omega)
        have hs_m := outputStep_left_stay (Sum.inr (⟨18, by decide⟩, .blank))
          (Sum.inr (⟨19, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefA.length) (j := prefA.length - 1) (by simp [hw4_sp])
          .mark hmk_y rfl (by omega)
        have htr := hscan_trail true 2 (by simp [hw4_sp]) (fun j hj ↦ by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact hmk_y
          · exact hy_get)
        have hpar_r : (false ^^ ((2 * k + 2) % 2 == 1)) = false := by simp
        have hst19 : st1819 true = Sum.inr (⟨19, by decide⟩, .blank) := rfl
        have hp1 : (prefA.length : ℤ) - 1 = ((prefA.length - 1 : ℕ) : ℤ) := by
          simp [prefA, hP_len]; omega
        have hp2 : (prefA.length : ℤ) + ((2 : ℕ) : ℤ) = ((prefA.length + 2 : ℕ) : ℤ) := by omega
        rw [hpar_r, hst19, hp1, hp2] at htr
        have hb_after : w4[prefA.length + 2]'(by simp [hw4_sp]) = .blank := by
          have heq : w4 = (prefA ++ [.mark, .mark]) ++
              (.blank :: (List.replicate g .blank ++ [.mark] ++ (x :: suf))) := by
            rw [hw4_sp, show g + 1 = 1 + g by omega, List.replicate_add]; simp [List.append_assoc]
          exact (getElem_congr heq (by simp) (by simp [hw4_sp]) (by simp)).trans
            (getElem_append_head _ _ _ _)
        have hs_b20 := outputStep_left_stay (st2016 false)
          (Sum.inr (⟨10, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefA.length + 2) (j := prefA.length + 1) (by simp [hw4_sp])
          .blank hb_after (by
            change outputTM.delta (Sum.inr (⟨20, by decide⟩, .blank)) .blank =
              some (Sum.inr (⟨10, by decide⟩, .blank), .blank, .left)
            rfl) (by omega)
        exact hs_b14'.trans (hs_y.trans (hs_m.trans (htr.trans hs_b20)))
      · have hs_b14 := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
          (Sum.inr (⟨14, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefP.length) (j := prefA.length + 1) (by simp [hw4_sp]; omega)
          .blank hb_p rfl (by omega)
        have hd_y : outputTM.delta (Sum.inr (⟨14, by decide⟩, .blank)) y =
            some (Sum.inr (⟨15, by decide⟩, .blank), y, .left) := by
          cases y with
          | blank => exact absurd rfl hy_b
          | mark => exact absurd rfl hy_m
          | _ => rfl
        have hs_y' := outputStep_left_stay (Sum.inr (⟨14, by decide⟩, .blank))
          (Sum.inr (⟨15, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefA.length + 1) (j := prefA.length) (by simp [hw4_sp]) y hy_get hd_y (by omega)
        have hs_m' := outputStep_right_stay (Sum.inr (⟨15, by decide⟩, .blank))
          (Sum.inr (⟨10, by decide⟩, .blank)) (inr_not_mem_accept _) w4
          (i := prefA.length) (j := prefA.length + 1) (by simp [hw4_sp]) .mark hmk_y rfl rfl
        exact hs_b14.trans (hs_y'.trans hs_m')
  have hw4_fin : w4 = P ++ pairEncode (a' ++ [y]) ++ List.replicate (g + 1) .blank ++ [.mark] ++
      (x :: suf) := rfl
  rw [hw4_fin, ha_len] at hy_reach
  exact hpre.trans hy_reach

private lemma outputTM_cleanup_marks (m g : ℕ) (ds : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape 0
        ([.mark] ++ List.replicate (m + 2) (bitTok false) ++ List.replicate g .blank ++ [.mark] ++
          ds),
        Sum.inl ⟨41, by decide⟩⟩
      ⟨tapeOfWord .blank ds, Sum.inl ⟨38, by decide⟩⟩ := by
  let mid := List.replicate (m + 2) (bitTok false) ++ List.replicate g .blank
  let w0 := [.mark] ++ mid ++ [.mark] ++ ds
  let w1 := [.blank] ++ mid ++ [.mark] ++ ds
  have hs1 := outputStep_right_to (Sum.inl ⟨41, by decide⟩) (Sum.inl ⟨43, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (w := w0) (w' := w1) (i := 0) (j := 1)
    (by simp [w0]) .blank rfl (by simp [w0, w1]) rfl
  have herase_mid : ∀ (pref_b rest_m : List GammaR), (∀ s ∈ rest_m, s ≠ .mark) →
      TMReaches outputTM
        ⟨shiftedTape pref_b.length (pref_b ++ rest_m ++ [.mark] ++ ds), Sum.inl ⟨43, by decide⟩⟩
        ⟨shiftedTape (pref_b.length + rest_m.length)
          (pref_b ++ List.replicate rest_m.length .blank ++ [.mark] ++ ds),
          Sum.inl ⟨43, by decide⟩⟩ := by
    intro pref_b rest_m; induction rest_m generalizing pref_b with
    | nil =>
      intro _; simp only [List.append_nil, List.length_nil, List.replicate_zero]
      exact Relation.ReflTransGen.refl
    | cons s rest_m ih =>
      intro hne
      have hs_ne : s ≠ GammaR.mark := hne s (List.mem_cons_self ..)
      have hd : outputTM.delta (Sum.inl ⟨43, by decide⟩) s =
          some (Sum.inl ⟨43, by decide⟩, GammaR.blank, .right) := by
        cases s with | mark => exact absurd rfl hs_ne | _ => rfl
      have hw_sp : pref_b ++ (s :: rest_m) ++ [GammaR.mark] ++ ds =
          pref_b ++ (s :: (rest_m ++ [GammaR.mark] ++ ds)) := by simp [List.append_assoc]
      have hs_get : (pref_b ++ (s :: rest_m) ++ [GammaR.mark] ++ ds)[pref_b.length]'(by simp) =
          s :=
        (getElem_congr hw_sp rfl (by simp) (by simp)).trans (getElem_append_head _ _ _ _)
      have hset : (pref_b ++ (s :: rest_m) ++ [GammaR.mark] ++ ds).set pref_b.length GammaR.blank =
          (pref_b ++ [GammaR.blank]) ++ rest_m ++ [GammaR.mark] ++ ds := by
        rw [hw_sp, set_append_head]; simp [List.append_assoc]
      have hst := outputStep_right_to (Sum.inl ⟨43, by decide⟩) (Sum.inl ⟨43, by decide⟩)
        (inl_not_mem_accept _ (by decide)) (i := pref_b.length)
        (j := (pref_b ++ [GammaR.blank]).length)
        (by simp) GammaR.blank (by rw [hs_get]; exact hd) hset (by simp)
      have hrest := ih (pref_b ++ [GammaR.blank]) (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz))
      have hlen_end : ((pref_b ++ [GammaR.blank]).length : ℤ) + rest_m.length =
          (pref_b.length : ℤ) + (s :: rest_m).length := by simp; omega
      have hlist_end :
          (pref_b ++ [GammaR.blank]) ++ List.replicate rest_m.length GammaR.blank ++
            [GammaR.mark] ++ ds =
          pref_b ++ List.replicate (s :: rest_m).length GammaR.blank ++ [GammaR.mark] ++ ds := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hlen_end, hlist_end] at hrest
      exact hst.trans hrest
  have hmid_ne : ∀ s ∈ mid, s ≠ GammaR.mark := by
    intro s hs
    rcases List.mem_append.mp hs with hs1' | hs2'
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs1'; exact bitTok_ne_mark false
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs2'; intro h; cases h
  have hmid_reach := herase_mid [GammaR.blank] mid hmid_ne
  simp only [List.length_singleton] at hmid_reach
  let w2 := [GammaR.blank] ++ List.replicate mid.length GammaR.blank ++ [GammaR.mark] ++ ds
  have hw2_sp : w2 =
      ([GammaR.blank] ++ List.replicate mid.length GammaR.blank) ++ (GammaR.mark :: ds) := by
    simp [w2, List.append_assoc]
  have hmk : w2[1 + mid.length]'(by simp [w2]; omega) = GammaR.mark := by
    have hlen_b : 1 + mid.length =
        ([GammaR.blank] ++ List.replicate mid.length GammaR.blank).length := by simp; omega
    exact (getElem_congr hw2_sp hlen_b (by simp [w2]; omega) (by simp)).trans
      (getElem_append_head _ _ _ _)
  let w3 := List.replicate (2 + mid.length) GammaR.blank ++ ds
  have hset3 : w2.set (1 + mid.length) GammaR.blank = w3 := by
    have hlen_b : 1 + mid.length =
        ([GammaR.blank] ++ List.replicate mid.length GammaR.blank).length := by simp; omega
    rw [hw2_sp, hlen_b, set_append_head]
    have hrep : List.replicate (2 + mid.length) GammaR.blank =
        [GammaR.blank] ++ List.replicate mid.length GammaR.blank ++ [GammaR.blank] := by
      rw [show 2 + mid.length = 1 + mid.length + 1 by omega, List.replicate_add,
        List.replicate_add]; simp
    simp [w3, hrep, List.append_assoc]
  have hs_last := outputStep_right_to (Sum.inl ⟨43, by decide⟩) (Sum.inl ⟨38, by decide⟩)
    (inl_not_mem_accept _ (by decide)) (i := 1 + mid.length) (j := 2 + mid.length)
    (by simp [w2]; omega) GammaR.blank (by rw [hmk]; rfl) hset3 (by omega)
  have hfin : shiftedTape (↑(2 + mid.length)) w3 = tapeOfWord GammaR.blank ds := by
    dsimp only [w3]; rw [shiftedTape_prepend_blanks, shiftedTape_zero]
  rw [hfin] at hs_last
  exact hs1.trans (hmid_reach.trans hs_last)

/-- `outputTM` converts `coreOutputWord y` into `tmOutputInv y` and halts in its unique accepting
state `Sum.inl ⟨38, by decide⟩`. -/
theorem outputTM_reaches (y : ℕ) :
    TMReaches outputTM ⟨tapeOfWord .blank (coreOutputWord y), outputTM.q₀⟩
      ⟨tapeOfWord .blank (tmOutputInv y), Sum.inl ⟨38, by decide⟩⟩ := by
  have hinit := outputTM_init_step y
  have hloop := outputTM_loop y 0 (natToBits y).reverse (by simp) (bitsValAux_natToBits y)
  simp only [Nat.add_zero] at hloop
  cases y with
  | zero =>
    have hbits0 : (natToBits 0).length = 0 := by simp [natToBits_zero]
    rw [hbits0] at hloop
    have htf0 : tapeFrame (List.replicate 0 false) (digitsList 0) = [.blank, .blank] := rfl
    rw [htf0] at hloop
    have hs_halt := outputStep_right_stay (Sum.inl ⟨1, by decide⟩) (Sum.inl ⟨38, by decide⟩)
      (inl_not_mem_accept _ (by decide)) [.blank, .blank] (i := 1) (j := 2) (by simp)
      .blank rfl rfl rfl
    have hfin0 : shiftedTape ((2 : ℕ) : ℤ) [.blank, .blank] =
        tapeOfWord .blank (tmOutputInv 0) := by
      have hrep : shiftedTape ((2 : ℕ) : ℤ) (List.replicate 2 GammaR.blank ++ tmOutputInv 0) =
          tapeOfWord .blank (tmOutputInv 0) := by
        rw [shiftedTape_prepend_blanks, shiftedTape_zero]
      exact hrep
    rw [hfin0] at hs_halt
    exact hinit.trans (hloop.trans hs_halt)
  | succ y' =>
    have hpos : 1 ≤ (natToBits (y' + 1)).length := by simp [natToBits_succ]
    obtain ⟨m, hm⟩ : ∃ m, (natToBits (y' + 1)).length = m + 1 :=
      ⟨(natToBits (y' + 1)).length - 1, by omega⟩
    rw [hm] at hloop
    have hds_ne : digitsList (y' + 1) ≠ [] := by
      change (decOptList (y' / 2502)).map equivGammaROpt.symm ++
        [equivGammaROpt.symm (some ⟨y' % 2502, Nat.mod_lt y' (by decide)⟩)] ≠ []
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    obtain ⟨d₀, ds', hds_eq⟩ : ∃ d₀ ds', digitsList (y' + 1) = d₀ :: ds' := by
      cases h : digitsList (y' + 1) with
      | nil => exact absurd h hds_ne
      | cons d₀ ds' => exact ⟨d₀, ds', rfl⟩
    have herase := outputTM_erase_zero_bits m (digitsList (y' + 1)) hds_ne
    let P := [.mark] ++ List.replicate (m + 2) (bitTok false)
    have hP_len : P.length = m + 3 := by simp [P]
    have hseek := outputTM_seek_pairs_end P d₀ ds'
    rw [← hds_eq, hP_len] at hseek
    have hunpack : ∀ (a suf : List GammaR) (g : ℕ) (hg : 1 ≤ g) (ha_ne : a ≠ []),
        TMReaches outputTM
          ⟨shiftedTape (P.length + 2 * (a.length - 1) + 1)
            (P ++ pairEncode a ++ List.replicate g .blank ++ [.mark] ++ suf),
            Sum.inr (⟨10, by decide⟩, .blank)⟩
          ⟨shiftedTape 0 (P ++ List.replicate (g + a.length) .blank ++ [.mark] ++ (a ++ suf)),
            Sum.inl ⟨41, by decide⟩⟩ := by
      intro a; induction a using List.reverseRecOn with
      | nil => intro _ _ _ ha_ne; exact absurd rfl ha_ne
      | append_singleton a' x ih =>
        intro suf g hg _
        have hassoc : (a' ++ [x]) ++ suf = a' ++ (x :: suf) := by simp [List.append_assoc]
        cases a' using List.reverseRecOn with
        | nil =>
          have hstep := outputTM_shift_last_right m g x suf
          dsimp only at hstep
          have hlen_g : g + ([] ++ [x]).length = g + 1 := by simp
          rw [hassoc, hlen_g]
          convert hstep using 2 <;> simp [P]
        | append_singleton a'' y =>
          have hstep := outputTM_shift_next_right m g a'' y x suf
          dsimp only at hstep
          have hstep' : TMReaches outputTM
              ⟨shiftedTape (P.length + 2 * (((a'' ++ [y]) ++ [x]).length - 1) + 1)
                (P ++ pairEncode ((a'' ++ [y]) ++ [x]) ++ List.replicate g .blank ++
                  [.mark] ++ suf),
                Sum.inr (⟨10, by decide⟩, .blank)⟩
              ⟨shiftedTape (P.length + 2 * ((a'' ++ [y]).length - 1) + 1)
                (P ++ pairEncode (a'' ++ [y]) ++ List.replicate (g + 1) .blank ++
                  [.mark] ++ (x :: suf)),
                Sum.inr (⟨10, by decide⟩, .blank)⟩ := by
            convert hstep using 2 <;>
              (simp only [P, List.append_assoc]; congr 1;
               simp only [List.length_append, List.length_cons,
                 List.length_nil, List.length_replicate]; push_cast; omega)
          have hrest := ih (x :: suf) (g + 1) (by omega)
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          have hlen_g : g + ((a'' ++ [y]) ++ [x]).length = g + 1 + (a'' ++ [y]).length := by
            simp; omega
          rw [hassoc, hlen_g]; exact hstep'.trans hrest
    have hunp_all := hunpack (digitsList (y' + 1)) [] 1 le_rfl hds_ne
    have hds_len : (digitsList (y' + 1)).length = ds'.length + 1 := by simp [hds_eq]
    have hseek' := tmReaches_pos_eq (m + 4) (P.length + 2 * ((digitsList (y' + 1)).length - 1) + 1)
      hseek (by simp; omega) (by simp [hds_len]; omega)
    have hunp_all' : TMReaches outputTM
        ⟨shiftedTape (P.length + 2 * ((digitsList (y' + 1)).length - 1) + 1)
          (P ++ pairEncode (digitsList (y' + 1)) ++ [.blank, .mark]),
          Sum.inr (⟨10, by decide⟩, .blank)⟩
        ⟨shiftedTape 0
          (P ++ List.replicate (1 + (digitsList (y' + 1)).length) .blank ++ [.mark] ++
            digitsList (y' + 1)),
          Sum.inl ⟨41, by decide⟩⟩ := by
      convert hunp_all using 2 <;> simp [List.append_assoc]
    have hclean := outputTM_cleanup_marks m (1 + (digitsList (y' + 1)).length) (digitsList (y' + 1))
    have hclean' : TMReaches outputTM
        ⟨shiftedTape 0
          (P ++ List.replicate (1 + (digitsList (y' + 1)).length) .blank ++ [.mark] ++
            digitsList (y' + 1)),
          Sum.inl ⟨41, by decide⟩⟩
        ⟨tapeOfWord .blank (tmOutputInv (y' + 1)), Sum.inl ⟨38, by decide⟩⟩ := by
      rw [← digitsList_eq_tmOutputInv (y' + 1)]; exact hclean
    exact hinit.trans (hloop.trans (herase.trans (hseek'.trans (hunp_all'.trans hclean'))))

/-! #### 2. Completeness Direction (`IsGeneralRecursive` from `Partrec`) -/

private def mapStmt1 {Γ₁ Γ₂ Λ σ : Type} (e : Γ₁ ≃ Γ₂) :
    Turing.TM1.Stmt Γ₁ Λ σ → Turing.TM1.Stmt Γ₂ Λ σ
  | .move d q => .move d (mapStmt1 e q)
  | .write f q => .write (fun s v ↦ e (f (e.symm s) v)) (mapStmt1 e q)
  | .load f q => .load (fun s v ↦ f (e.symm s) v) (mapStmt1 e q)
  | .branch p q₁ q₂ => .branch (fun s v ↦ p (e.symm s) v) (mapStmt1 e q₁) (mapStmt1 e q₂)
  | .goto l => .goto (fun s v ↦ l (e.symm s) v)
  | .halt => .halt

private lemma mapStmt1_supportsStmt {Γ₁ Γ₂ Λ σ : Type} (e : Γ₁ ≃ Γ₂) {S : Finset Λ}
    {q : Turing.TM1.Stmt Γ₁ Λ σ} (h : Turing.TM1.SupportsStmt S q) :
    Turing.TM1.SupportsStmt S (mapStmt1 e q) := by
  induction q with
  | move _ _ ih | write _ _ ih | load _ _ ih => exact ih h
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | goto _ => intro s v; exact h (e.symm s) v
  | halt => trivial

private lemma mapStmt1_supports {Γ₁ Γ₂ Λ σ : Type} [Inhabited Λ] (e : Γ₁ ≃ Γ₂)
    {M : Λ → Turing.TM1.Stmt Γ₁ Λ σ} {S : Finset Λ} (h : Turing.TM1.Supports M S) :
    Turing.TM1.Supports (fun l ↦ mapStmt1 e (M l)) S :=
  ⟨h.1, fun l hl ↦ mapStmt1_supportsStmt e (h.2 l hl)⟩

private abbrev Γ₂Core : Type :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')

private noncomputable def eCore : Γ₂Core ≃ GammaCore :=
  equivCore.trans (Equiv.swap default (equivCore default))

private noncomputable def pointedEquivCore : Turing.PointedMap Γ₂Core GammaCore :=
  ⟨eCore, by
    change Equiv.swap default (equivCore default) (equivCore default) = default
    exact Equiv.swap_apply_right _ _⟩

private lemma trInit_map_eCore (v : List ℕ) :
    (Turing.TM2to1.trInit (Γ := fun _ ↦ Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList v)).map (embedCore ∘ eCore) =
      coreInputWord (encodeList3 v).reverse := by
  rw [← trInit_core_word v]
  refine List.map_congr_left fun c hc ↦ ?_
  have hne_both : c ≠ default ∧ equivCore c ≠ default := by
    unfold Turing.TM2to1.trInit at hc
    rcases hrev : (Turing.PartrecToTM2.trList v).reverse with _ | ⟨g₀, gs⟩
    · rw [hrev] at hc; dsimp only [List.map, List.headI, List.tail] at hc
      rw [List.mem_singleton.mp hc]
      refine ⟨(by intro h; cases h), fun h ↦ ?_⟩
      have h1 : (equivCore (true, default)).1 = (default : GammaCore).1 := congrArg Prod.fst h
      cases h1
    · rw [hrev] at hc; dsimp only [List.map, List.headI, List.tail] at hc
      cases List.mem_cons.mp hc with
      | inl hc0 =>
        rw [hc0]; refine ⟨(by intro h; cases h), fun h ↦ ?_⟩
        have h1 : (equivCore (true, Function.update (fun _ ↦ none)
            Turing.PartrecToTM2.K'.main (some g₀))).1 = (default : GammaCore).1 :=
          congrArg Prod.fst h
        cases h1
      | inr hc' =>
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hc'
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h2 := congrFun (congrArg Prod.snd h) Turing.PartrecToTM2.K'.main; simp at h2
        · have h2 : (equivCore (false, Function.update (fun _ ↦ none)
              Turing.PartrecToTM2.K'.main (some g))).2 1 = (default : GammaCore).2 1 :=
            congrFun (congrArg Prod.snd h) 1
          cases h2
  have heq2 : equivCore c ≠ equivCore default := fun h ↦ hne_both.1 (equivCore.injective h)
  change embedCore (Equiv.swap default (equivCore default) (equivCore c)) = embedCore (equivCore c)
  rw [Equiv.swap_apply_of_ne_of_ne hne_both.2 heq2]

private lemma mapStmt1_stepAux {Λ σ : Type} (q : Turing.TM1.Stmt Γ₂Core Λ σ)
    (v : σ) (T : Turing.Tape Γ₂Core) :
    Turing.TM1.stepAux (mapStmt1 eCore q) v (T.map pointedEquivCore) =
      let c := Turing.TM1.stepAux q v T
      ⟨c.l, c.var, c.Tape.map pointedEquivCore⟩ := by
  have hf_eq : pointedEquivCore.f = eCore := rfl
  induction q generalizing v T with
  | move d q ih =>
    simp only [mapStmt1, Turing.TM1.stepAux]; rw [← Turing.Tape.map_move pointedEquivCore, ih]
  | write f q ih =>
    simp only [mapStmt1, Turing.TM1.stepAux, Turing.Tape.map_fst]
    rw [hf_eq, Equiv.symm_apply_apply, ← hf_eq, ← Turing.Tape.map_write (f := pointedEquivCore), ih]
  | load f q ih =>
    simp only [mapStmt1, Turing.TM1.stepAux, Turing.Tape.map_fst]
    rw [hf_eq, Equiv.symm_apply_apply, ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [mapStmt1, Turing.TM1.stepAux, Turing.Tape.map_fst]
    rw [hf_eq, Equiv.symm_apply_apply]; cases p T.head v <;> simp [ih₁, ih₂]
  | goto l =>
    simp only [mapStmt1, Turing.TM1.stepAux, Turing.Tape.map_fst]
    rw [hf_eq, Equiv.symm_apply_apply]
  | halt => rfl

private lemma mapStmt1_respects {Λ σ : Type} (M₁ : Λ → Turing.TM1.Stmt Γ₂Core Λ σ) :
    StateTransition.Respects (Turing.TM1.step M₁)
      (Turing.TM1.step (fun l ↦ mapStmt1 eCore (M₁ l)))
      (fun c₁ c₂ ↦ (⟨c₁.l, c₁.var, c₁.Tape.map pointedEquivCore⟩ :
        Turing.TM1.Cfg GammaCore Λ σ) = c₂) :=
  StateTransition.fun_respects.2 fun ⟨l, v, T⟩ ↦ by
    rcases l with - | l
    · rfl
    · exact Relation.TransGen.single (by simp [Turing.TM1.step, mapStmt1_stepAux])

private lemma tmStep_of_accept {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) (t : ℤ → GammaR) {q : Q} (h : q ∈ M.accept) :
    tmStep M ⟨t, q⟩ = none :=
  tmStep_eq_none_of_mem_accept M h

private lemma tmStep_of_not_accept {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) (t : ℤ → GammaR) {q : Q} (h : q ∉ M.accept) :
    tmStep M ⟨t, q⟩ = match M.delta q (t 0) with
      | none => none
      | some (q', s', .left) => some ⟨fun n ↦ if n = 1 then s' else t (n - 1), q'⟩
      | some (q', s', .right) => some ⟨fun n ↦ if n = -1 then s' else t (n + 1), q'⟩ := by
  change (if q ∈ M.accept then none else _) = _
  split_ifs
  rcases M.delta q (t 0) with _ | ⟨q', s', d⟩
  · rfl
  · cases d <;> rfl

private lemma seqTM_reaches_inr_inv {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR)
    {t₀ t₂ : ℤ → GammaR} {q₁ : Q₁} {q₂ : Q₂}
    (hr : TMReaches (seqTM M₁ M₂) ⟨t₀, .inl (.inl q₁)⟩ ⟨t₂, .inr q₂⟩) :
    ∃ (t₁ : ℤ → GammaR) (qf₁ : Q₁), qf₁ ∈ M₁.accept ∧ TMReaches M₁ ⟨t₀, q₁⟩ ⟨t₁, qf₁⟩ := by
  have hgen : ∀ c₁ c₂, TMReaches (seqTM M₁ M₂) c₁ c₂ →
      ∀ q₁, c₁.state = .inl (.inl q₁) → (∃ q₂, c₂.state = .inr q₂) →
      ∃ (t₁ : ℤ → GammaR) (qf₁ : Q₁), qf₁ ∈ M₁.accept ∧ TMReaches M₁ ⟨c₁.tape, q₁⟩ ⟨t₁, qf₁⟩ := by
    intro c₁ c₂ hr'
    induction hr' using Relation.ReflTransGen.head_induction_on with
    | refl => rintro q₁ hq₁ ⟨_, hq₂⟩; rw [hq₁] at hq₂; cases hq₂
    | @head a b hstep hrest ih =>
      intro q₁ hq₁ hq₂
      by_cases hacc : q₁ ∈ M₁.accept
      · exact ⟨a.tape, q₁, hacc, Relation.ReflTransGen.refl⟩
      · have hnotacc : (Sum.inl (Sum.inl q₁) : (Q₁ ⊕ Unit) ⊕ Q₂) ∉ (seqTM M₁ M₂).accept := by
          change Sum.inl (Sum.inl q₁) ∉
            M₂.accept.map ⟨Sum.inr, Sum.inr_injective⟩
          simp
        rcases a with ⟨ta, qa⟩; dsimp only at hq₁; subst hq₁
        rw [tmStep_of_not_accept (seqTM M₁ M₂) ta hnotacc] at hstep
        have hdelta : (seqTM M₁ M₂).delta (.inl (.inl q₁)) (ta 0) =
            (M₁.delta q₁ (ta 0)).map fun (q₁', s', d) ↦ (.inl (.inl q₁'), s', d) := by
          change (if q₁ ∈ M₁.accept then _ else _) = _; split <;> [contradiction; rfl]
        rw [hdelta] at hstep
        rcases hd : M₁.delta q₁ (ta 0) with _ | ⟨q₁', s', d⟩
        · rw [hd] at hstep; cases hstep
        · rw [hd] at hstep
          have hstep1 : tmStep M₁ ⟨ta, q₁⟩ = some ⟨b.tape, q₁'⟩ := by
            rw [tmStep_of_not_accept M₁ ta hacc, hd]
            cases d <;> simp only [Option.map_some, Option.some.injEq] at hstep ⊢ <;>
              subst hstep <;> rfl
          have hb_q : b.state = .inl (.inl q₁') := by
            cases d <;> simp only [Option.map_some, Option.some.injEq] at hstep ⊢ <;>
              subst hstep <;> rfl
          obtain ⟨t₁, qf₁, hqf₁, hr₁⟩ := ih q₁' hb_q hq₂
          exact ⟨t₁, qf₁, hqf₁, Relation.ReflTransGen.head hstep1 hr₁⟩
  exact hgen ⟨t₀, .inl (.inl q₁)⟩ ⟨t₂, .inr q₂⟩ hr q₁ rfl ⟨q₂, rfl⟩

private def padTM {Q : Type} {_ : Fintype Q} {_ : DecidableEq Q}
    (M : TextbookTM Q GammaR SigmaR) (k : ℕ) : TextbookTM (Q ⊕ Fin k) GammaR SigmaR where
  blank := M.blank
  embedInput := M.embedInput
  q₀ := .inl M.q₀
  accept := M.accept.map Function.Embedding.inl
  delta q s := match q with
    | .inl q₁ => (M.delta q₁ s).map fun (q₁', s', d) ↦ (.inl q₁', s', d)
    | .inr _ => none

private lemma padTM_step_inl {Q : Type} {_ : Fintype Q} {_ : DecidableEq Q}
    (M : TextbookTM Q GammaR SigmaR) (k : ℕ) (ta : ℤ → GammaR) (qa : Q) :
    tmStep (padTM M k) ⟨ta, .inl qa⟩ =
      (tmStep M ⟨ta, qa⟩).map fun c ↦ ⟨c.tape, .inl c.state⟩ := by
  have hacc : (Sum.inl qa : Q ⊕ Fin k) ∈ (padTM M k).accept ↔ qa ∈ M.accept := by
    change Sum.inl qa ∈ M.accept.map Function.Embedding.inl ↔ qa ∈ M.accept
    exact Finset.mem_map' _
  by_cases h : qa ∈ M.accept
  · rw [tmStep_of_accept (padTM M k) ta (hacc.mpr h), tmStep_of_accept M ta h]; rfl
  · rw [tmStep_of_not_accept (padTM M k) ta (mt hacc.mp h), tmStep_of_not_accept M ta h]
    have hdelta : (padTM M k).delta (.inl qa) (ta 0) =
        (M.delta qa (ta 0)).map fun (q₁', s', d) ↦ (.inl q₁', s', d) := rfl
    rw [hdelta]
    rcases M.delta qa (ta 0) with _ | ⟨q', s', d⟩
    · rfl
    · cases d <;> rfl

private lemma padTM_reaches_iff {Q : Type} {_ : Fintype Q} {_ : DecidableEq Q}
    (M : TextbookTM Q GammaR SigmaR) (k : ℕ) (t₀ t₁ : ℤ → GammaR) (q₀ q₁ : Q) :
    TMReaches (padTM M k) ⟨t₀, .inl q₀⟩ ⟨t₁, .inl q₁⟩ ↔ TMReaches M ⟨t₀, q₀⟩ ⟨t₁, q₁⟩ := by
  constructor
  · intro hr
    have hgen : ∀ c₁ c₂, TMReaches (padTM M k) c₁ c₂ →
        ∀ q₁ q₂, c₁.state = .inl q₁ → c₂.state = .inl q₂ →
        TMReaches M ⟨c₁.tape, q₁⟩ ⟨c₂.tape, q₂⟩ := by
      intro c₁ c₂ hr'
      induction hr' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro q₁ q₂ hq₁ hq₂; rw [hq₁] at hq₂; injection hq₂ with h; subst h
        exact Relation.ReflTransGen.refl
      | @head a b hstep hrest ih =>
        intro q₁ q₂ hq₁ hq₂
        rcases a with ⟨ta, qa⟩; dsimp only at hq₁; subst hq₁
        rw [padTM_step_inl] at hstep
        rcases hs : tmStep M ⟨ta, q₁⟩ with _ | ⟨tb, qb⟩
        · rw [hs] at hstep; cases hstep
        · rw [hs] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact Relation.ReflTransGen.head hs (ih qb q₂ rfl hq₂)
    exact hgen ⟨t₀, .inl q₀⟩ ⟨t₁, .inl q₁⟩ hr q₀ q₁ rfl rfl
  · intro hr
    have hgen : ∀ c₁ c₂, TMReaches M c₁ c₂ →
        TMReaches (padTM M k) ⟨c₁.tape, .inl c₁.state⟩ ⟨c₂.tape, .inl c₂.state⟩ := by
      intro c₁ c₂ hr'
      induction hr' using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hstep hrest ih =>
        rcases a with ⟨ta, qa⟩
        have hstep' : tmStep (padTM M k) ⟨ta, .inl qa⟩ = some ⟨b.tape, .inl b.state⟩ := by
          rw [padTM_step_inl, hstep]; rfl
        exact Relation.ReflTransGen.head hstep' ih
    exact hgen ⟨t₀, q₀⟩ ⟨t₁, q₁⟩ hr

private noncomputable def padAndReindex {Q : Type} {_ : Fintype Q} {_ : DecidableEq Q}
    (M : TextbookTM Q GammaR SigmaR) (n : ℕ) :
    Σ' (m : ℕ) (hn : n < m) (M' : TextbookTM (Fin m) GammaR SigmaR)
      (e : Q ⊕ Fin (n + 1) ≃ Fin m),
      M'.q₀ = ⟨n, hn⟩ ∧ e.symm M'.q₀ = .inl M.q₀ ∧
      M'.accept = (M.accept.map Function.Embedding.inl).map e.toEmbedding ∧
      ∀ x y, TMReaches M' x y ↔
        TMReaches (padTM M (n + 1)) ⟨x.tape, e.symm x.state⟩ ⟨y.tape, e.symm y.state⟩ :=
  let m := Fintype.card (Q ⊕ Fin (n + 1))
  have hn : n < m := by simp [m]; omega
  let e₀ : Q ⊕ Fin (n + 1) ≃ Fin m := Fintype.equivFin (Q ⊕ Fin (n + 1))
  let e : Q ⊕ Fin (n + 1) ≃ Fin m := e₀.trans (Equiv.swap (e₀ (.inl M.q₀)) ⟨n, hn⟩)
  have hq0 : (reindexTM e (padTM M (n + 1))).q₀ = ⟨n, hn⟩ := by
    change e (.inl M.q₀) = ⟨n, hn⟩; dsimp only [e]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  ⟨m, hn, reindexTM e (padTM M (n + 1)), e, hq0,
    by rw [hq0]; exact (Equiv.symm_apply_eq e).mpr hq0.symm, rfl,
    fun x y ↦ by
      have h := tmReaches_reindexTM_iff e (padTM M (n + 1)) x.tape y.tape (e.symm x.state) y.state
      rw [Equiv.apply_symm_apply] at h; exact h⟩

/-- Every `Partrec` partial function `f : PartFn n` is general recursive
(`IsGeneralRecursive f`). -/
theorem isGeneralRecursive_of_partrec {n : ℕ} {f : PartFn n} (hf : Partrec f) :
    IsGeneralRecursive f := by
  let fVec : List.Vector ℕ n →. ℕ := fun v ↦ f fun i ↦ v.get i
  have hf_vec : Partrec fVec := hf.comp Primrec.vector_get'.to_comp
  have hf' : Nat.Partrec' fVec := (Nat.Partrec'.part_iff (f := fVec)).mpr hf_vec
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code hf'
  let : Inhabited Turing.PartrecToTM2.Λ' := ⟨Turing.PartrecToTM2.trNormal c .halt⟩
  let M₂ := Turing.PartrecToTM2.tr
  let S_code := Turing.PartrecToTM2.codeSupp c .halt
  have hS_code : Turing.TM2.Supports M₂ S_code := Turing.PartrecToTM2.tr_supports c .halt
  let M₁ := Turing.TM2to1.tr M₂
  let S₂ := Turing.TM2to1.trSupp M₂ S_code
  have hS₂ : Turing.TM1.Supports M₁ S₂ := Turing.TM2to1.tr_supports (M := M₂) hS_code
  let M₁' := fun l ↦ mapStmt1 eCore (M₁ l)
  have hS₂' : Turing.TM1.Supports M₁' S₂ := mapStmt1_supports eCore hS₂
  let M₀ := Turing.TM1to0.tr M₁'
  let S₀ := Turing.TM1to0.trStmts M₁' S₂
  have hS₀ : Turing.TM0.Supports M₀ ↑S₀ := Turing.TM1to0.tr_supports M₁' hS₂'
  let M_sim := simTM0 M₀ ↑S₀ hS₀
  let M_23 := seqTM M_sim outputTM
  let M_total := seqTM inputTM M_23
  let pad := padAndReindex M_total n
  let m := pad.1; have hn : n < m := pad.2.1; let M_reidx := pad.2.2.1; let e := pad.2.2.2.1
  have hq0_reidx : M_reidx.q₀ = ⟨n, hn⟩ := pad.2.2.2.2.1
  have hq0_symm := pad.2.2.2.2.2.1
  have hacc_reidx := pad.2.2.2.2.2.2.1
  have hreidx_iff := pad.2.2.2.2.2.2.2
  refine ⟨m, hn, M_reidx, embedInputR_injective, embedInputR_ne_blankR, hq0_reidx, fun x ↦ ?_⟩
  let L_in := Turing.TM2to1.trInit (Γ := fun _ ↦ Turing.PartrecToTM2.Γ')
    Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList (List.ofFn x))
  let Λ₁ := Turing.TM2to1.Λ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')
    Turing.PartrecToTM2.Λ' (Option Turing.PartrecToTM2.Γ')
  have hinit_eq :
      (⟨(Turing.TM1.init (Λ := Λ₁) (σ := Option Turing.PartrecToTM2.Γ') L_in).l,
        (Turing.TM1.init (Λ := Λ₁) (σ := Option Turing.PartrecToTM2.Γ') L_in).var,
        (Turing.TM1.init (Λ := Λ₁) (σ := Option Turing.PartrecToTM2.Γ') L_in).Tape.map
          pointedEquivCore⟩ :
        Turing.TM1.Cfg GammaCore Λ₁ (Option Turing.PartrecToTM2.Γ')) =
      Turing.TM1.init (Λ := Λ₁) (σ := Option Turing.PartrecToTM2.Γ') (L_in.map eCore) := by
    simp [Turing.TM1.init, Turing.Tape.map_mk₁ pointedEquivCore]; rfl
  have hfx_eq : fVec (List.Vector.ofFn x) = f x := by
    dsimp only [fVec]; congr 1; funext i; exact List.Vector.get_ofFn x i
  have hinit_tm2 : Turing.TM2.init Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList (List.ofFn x)) = Turing.PartrecToTM2.init c (List.ofFn x) := by
    simp only [Turing.TM2.init, Turing.PartrecToTM2.init]; congr 1; funext k; cases k <;> rfl
  have hv_x : c.eval (List.ofFn x) = pure <$> f x := by
    have hv := hc (List.Vector.ofFn x); change c.eval (List.Vector.ofFn x).toList = _ at hv
    rw [List.Vector.toList_ofFn, hfx_eq] at hv; exact hv
  have hdom_equiv :
      (StateTransition.eval (Turing.TM0.step M₀) (Turing.TM0.init (L_in.map eCore))).Dom ↔
        (f x).Dom := by
    have h0 : (StateTransition.eval (Turing.TM0.step M₀)
        (Turing.TM0.init (L_in.map eCore))).Dom ↔ (Turing.TM0.eval M₀ (L_in.map eCore)).Dom := by
      simp [Turing.TM0.eval]
    have h1 : (Turing.TM0.eval M₀ (L_in.map eCore)).Dom ↔
        (Turing.TM1.eval M₁' (L_in.map eCore)).Dom := by rw [Turing.TM1to0.tr_eval]
    have h2 : (Turing.TM1.eval M₁' (L_in.map eCore)).Dom ↔
        (StateTransition.eval (Turing.TM1.step M₁')
          (Turing.TM1.init (L_in.map eCore))).Dom := by simp [Turing.TM1.eval]
    have h3 : (StateTransition.eval (Turing.TM1.step M₁')
        (Turing.TM1.init (σ := Option Turing.PartrecToTM2.Γ') (L_in.map eCore))).Dom ↔
        (StateTransition.eval (Turing.TM1.step M₁)
          (Turing.TM1.init (σ := Option Turing.PartrecToTM2.Γ') L_in)).Dom :=
      StateTransition.tr_eval_dom (mapStmt1_respects M₁) hinit_eq
    have h4 : (StateTransition.eval (Turing.TM1.step M₁) (Turing.TM1.init L_in)).Dom ↔
        (Turing.TM1.eval M₁ L_in).Dom := by
      simp only [Turing.TM1.eval, Part.dom_iff_mem, Part.mem_map_iff]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨_, c, hc, rfl⟩, fun ⟨_, c, hc, _⟩ ↦ ⟨c, hc⟩⟩
    have h5 := Turing.TM2to1.tr_eval_dom M₂ Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList (List.ofFn x))
    have h6 : (Turing.TM2.eval M₂ Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList (List.ofFn x))).Dom ↔
        (StateTransition.eval (Turing.TM2.step M₂)
          (Turing.PartrecToTM2.init c (List.ofFn x))).Dom := by
      simp only [Turing.TM2.eval, hinit_tm2, Part.dom_iff_mem, Part.mem_map_iff]
      exact ⟨fun ⟨_, c', hc', _⟩ ↦ ⟨c', hc'⟩, fun ⟨c', hc'⟩ ↦ ⟨_, c', hc', rfl⟩⟩
    have h7 : (StateTransition.eval (Turing.TM2.step M₂)
        (Turing.PartrecToTM2.init c (List.ofFn x))).Dom ↔ (c.eval (List.ofFn x)).Dom := by
      rw [Turing.PartrecToTM2.tr_eval]; simp
    have h8 : (c.eval (List.ofFn x)).Dom ↔ (f x).Dom := by
      rw [Part.dom_iff_mem, Part.dom_iff_mem, hv_x]
      exact ⟨fun ⟨w, hw⟩ ↦ let ⟨a, ha, _⟩ := (Part.mem_map_iff _).mp hw; ⟨a, ha⟩,
        fun ⟨a, ha⟩ ↦ ⟨_, (Part.mem_map_iff _).mpr ⟨a, ha, rfl⟩⟩⟩
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))))
  have hin : TMReaches inputTM
      ⟨tapeOfWord .blank ((tmInput (List.ofFn x)).map embedInputR), inputTM.q₀⟩
      ⟨tapeOfWord .blank (L_in.map (embedCore ∘ eCore)), 18⟩ := by
    have h := inputTM_reaches (List.ofFn x)
    rw [← trInit_map_eCore (List.ofFn x)] at h; dsimp only [L_in]; exact h
  refine ⟨fun hdom ↦ ?_, fun hndom qf hqf w hr ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    have hy_code : [y] ∈ c.eval (List.ofFn x) := by
      rw [hv_x]; exact (Part.mem_map_iff _).mpr ⟨y, hy, rfl⟩
    have hy_tm2 : Turing.PartrecToTM2.halt [y] ∈
        StateTransition.eval (Turing.TM2.step M₂)
          (Turing.PartrecToTM2.init c (List.ofFn x)) := by
      rw [Turing.PartrecToTM2.tr_eval]; exact (Part.mem_map_iff _).mpr ⟨[y], hy_code, rfl⟩
    have htr_init := Turing.TM2to1.trCfg_init (Λ := Turing.PartrecToTM2.Λ')
      (Γ := fun _ ↦ Turing.PartrecToTM2.Γ') (σ := Option Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList (List.ofFn x))
    rw [hinit_tm2] at htr_init
    obtain ⟨c₁, htr1, hc₁⟩ := StateTransition.tr_eval (Turing.TM2to1.tr_respects M₂)
      htr_init hy_tm2
    rcases htr1 with ⟨L₁, hL₁⟩
    let L_out := Turing.TM2to1.trInit (Γ := fun _ ↦ Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [y])
    have hc₁_tape : Turing.Tape.mk' ∅ (Turing.TM2to1.addBottom L₁) = Turing.Tape.mk₁ L_out := by
      have hinit2_aux : ∀ c_init : Turing.TM1.Cfg Γ₂Core Λ₁ (Option Turing.PartrecToTM2.Γ'),
          Turing.TM2to1.TrCfg (Turing.TM2.init Turing.PartrecToTM2.K'.main
            (Turing.PartrecToTM2.trList [y])) c_init →
          Turing.Tape.mk' ∅ (Turing.TM2to1.addBottom L₁) = c_init.Tape := by
        rintro c_init ⟨L₂, hL₂⟩
        have hL_eq : L₁ = L₂ := by
          refine Turing.ListBlank.ext fun i ↦ funext fun k ↦ ?_
          have hk1 := congrArg (fun lb ↦ lb.nth i) (hL₁ k)
          have hk2 := congrArg (fun lb ↦ lb.nth i) (hL₂ k)
          cases k <;>
            (have h := hk1.trans hk2.symm
             rw [Turing.ListBlank.nth_map, Turing.ListBlank.nth_map] at h; exact h)
        exact congrArg (fun L ↦ Turing.Tape.mk' ∅ (Turing.TM2to1.addBottom L)) hL_eq
      exact hinit2_aux _ (Turing.TM2to1.trCfg_init (Λ := Turing.PartrecToTM2.Λ')
        (Γ := fun _ ↦ Turing.PartrecToTM2.Γ') (σ := Option Turing.PartrecToTM2.Γ')
        Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [y]))
    let c₁' : Turing.TM1.Cfg GammaCore Λ₁ (Option Turing.PartrecToTM2.Γ') :=
      ⟨Option.map Turing.TM2to1.Λ'.normal none, none,
        (Turing.Tape.mk' ∅ (Turing.TM2to1.addBottom L₁)).map pointedEquivCore⟩
    have hc₁' : c₁' ∈ StateTransition.eval (Turing.TM1.step M₁')
        (Turing.TM1.init (Λ := Λ₁) (σ := Option Turing.PartrecToTM2.Γ') (L_in.map eCore)) := by
      obtain ⟨b₂, rfl, hb₂⟩ := StateTransition.tr_eval (mapStmt1_respects M₁) hinit_eq hc₁
      exact hb₂
    obtain ⟨c₀, htr0, hc₀⟩ := StateTransition.tr_eval (Turing.TM1to0.tr_respects M₁') rfl hc₁'
    have hc₀_tape : c₀.Tape = Turing.Tape.mk₁ (L_out.map eCore) := by
      dsimp only [Turing.TM1to0.trCfg, c₁'] at htr0
      rw [← htr0, hc₁_tape, Turing.Tape.map_mk₁ pointedEquivCore]; rfl
    have hsim := simTM0_reaches M₀ ↑S₀ hS₀ (L_in.map eCore) hc₀
    rw [hc₀_tape, tapeToZ_mk₁] at hsim
    simp only [List.map_map] at hsim; dsimp only [L_out] at hsim
    rw [trInit_map_eCore [y]] at hsim
    have hcore_y : coreInputWord (encodeList3 [y]).reverse = coreOutputWord y := by
      change coreInputWord
        ((natToBits y).map (fun (b : Bool) ↦ if b then (2 : Fin 3) else 1) ++ [0]).reverse =
        coreOutputWord y
      rw [List.reverse_append, ← List.map_reverse, List.reverse_singleton, List.singleton_append]
      change symHead 0 :: List.map symTail (List.map _ (natToBits y).reverse) =
        symHead 0 :: List.map _ (natToBits y).reverse
      rw [List.map_map]; exact congrArg _ (List.map_congr_left fun b _ ↦ by cases b <;> rfl)
    rw [hcore_y] at hsim
    have h23 := seqTM_reaches M_sim outputTM hsim (Finset.mem_singleton_self _) (outputTM_reaches y)
    have htot := seqTM_reaches inputTM M_23 hin (by decide) h23
    have hpad_reach : TMReaches M_reidx
        ⟨tapeOfWord .blank ((tmInput (List.ofFn x)).map embedInputR), M_reidx.q₀⟩
        ⟨tapeOfWord .blank (tmOutputInv y), e (.inl (.inr (.inr (Sum.inl ⟨38, by decide⟩))))⟩ := by
      rw [hreidx_iff, hq0_symm, Equiv.symm_apply_apply]
      exact (padTM_reaches_iff M_total (n + 1) _ _ _ _).mpr htot
    have hqf_mem : e (.inl (.inr (.inr (Sum.inl ⟨38, by decide⟩)))) ∈ M_reidx.accept := by
      rw [hacc_reidx]
      refine Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨_, ?_, rfl⟩, rfl⟩
      exact Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩, rfl⟩
    refine ⟨e (.inl (.inr (.inr (Sum.inl ⟨38, by decide⟩)))), hqf_mem,
      tmOutputInv y, tmOutputInv_getLast? y, hpad_reach, ?_⟩
    rw [tmOutput_tmOutputInv]; exact hy
  · have hr' := (hreidx_iff _ _).mp hr
    rw [hacc_reidx] at hqf
    rcases Finset.mem_map.mp hqf with ⟨q₀, hq₀, hqe⟩
    rcases Finset.mem_map.mp hq₀ with ⟨q₁, hq₁, rfl⟩
    rw [hq0_symm, (Equiv.symm_apply_eq e).mpr hqe.symm] at hr'
    have hr'' := (padTM_reaches_iff M_total (n + 1) _ _ _ _).mp hr'
    have hq0_23 : M_23.q₀ ∉ M_23.accept := by
      intro h; rcases Finset.mem_map.mp h with ⟨_, _, h'⟩; cases h'
    obtain ⟨qf₂₃, _, hqf₂₃, hr₂₃⟩ :=
      seqTM_reaches_inv_of_reaches inputTM M_23 hin (by decide) hq0_23 hr'' hq₁
    obtain ⟨qf_out, _, rfl⟩ := Finset.mem_map.mp hqf₂₃
    obtain ⟨t_mid, qf_sim, hqf_sim, hr_sim⟩ := seqTM_reaches_inr_inv M_sim outputTM hr₂₃
    cases Finset.mem_singleton.mp hqf_sim
    simp only [← List.map_map] at hr_sim
    exact hndom (hdom_equiv.mp (simTM0_reaches_inv M₀ ↑S₀ hS₀ (L_in.map eCore) t_mid hr_sim))

/-- Equivalence of general recursive partial functions (`IsGeneralRecursive`) and Mathlib's
partial recursive functions (`Partrec`). -/
theorem isGeneralRecursive_iff_partrec {n : ℕ} (f : PartFn n) : IsGeneralRecursive f ↔ Partrec f :=
  ⟨partrec_of_isGeneralRecursive, isGeneralRecursive_of_partrec⟩

/-- Equivalence of general recursive partial functions (`IsGeneralRecursive`) and tuple
$\mu$-recursive partial functions (`IsMuRecTuple`). -/
theorem isGeneralRecursive_iff_isMuRecTuple {n : ℕ} (f : PartFn n) :
    IsGeneralRecursive f ↔ IsMuRecTuple f :=
  (isGeneralRecursive_iff_partrec f).trans isMuRecTuple_iff_partrec.symm

end Papers.arxiv_2511_01414
