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

public import Papers.arxiv_2511_01414.TuringAndNormalForm
public import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Shifted-Tape Combinators, Core `TM0` Simulator, and Input Codec Transducer

This module provides the Turing-machine simulation infrastructure for the completeness direction
$R_\mu \subseteq R(\mathbb{N})$ in Section III.B of Gkekas, Mitsiou, Souldatos, and Karagiannidis,
*On the Computability of Finding Capacity-Achieving Codes* (`arXiv:2511.01414v2`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shifted-tape algebra and combinators**: `shiftedTape`, `walk_right_shifted`,
  `walk_left_shifted`, `reindexTM`, and `seqTM` for composing multi-pass `TextbookTM` transducers
  and simulators over `(GammaR, SigmaR)`.
- **Core `TM0` simulator (`simTM0`)**: faithful step-by-step simulation of any finitely supported
  Mathlib `Turing.TM0.Machine` over `GammaCore` on a `TextbookTM` over `(GammaR, SigmaR)`,
  together with forward (`simTM0_reaches`) and inverse (`simTM0_reaches_inv`) reachability.
- **Input codec transducer (`inputTM`)**: a 19-state `TextbookTM` decoding `tmInput` words into
  the `TM2to1.trInit` stack-tape word `coreInputWord (encodeList3 v).reverse` (`inputTM_reaches`).

## Main declarations

- `shiftedTape`, `walk_right_shifted`, `walk_left_shifted`: shifted tape representation and
  multi-step scan lemmas.
- `reindexTM`, `seqTM`: state-space reindexing and sequential composition of `TextbookTM`s.
- `simTM0`, `simTM0_reaches`, `simTM0_reaches_inv`: `TextbookTM` simulator of finitely supported
  `TM0` machines over `GammaCore`.
- `inputTM`, `inputTM_reaches`: `TextbookTM` transducer decoding `tmInput` words to `TM2to1.trInit`
  format.

## Source correspondence

From `main.tex` (`arXiv:2511.01414v2`), Section III.B:
- Input codec transducer and core `TM0` simulation supporting $R_\mu \subseteq R(\mathbb{N})$:
  `simTM0`, `inputTM`, `seqTM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

section Simulation

/-! #### 1. Shifted Tape Algebra and Machine Combinators -/

/-- Two-way tape `tapeOfWord .blank w` shifted by `ofs : ℤ`. -/
def shiftedTape (ofs : ℤ) (w : List GammaR) (n : ℤ) : GammaR :=
  tapeOfWord .blank w (n + ofs)

lemma shiftedTape_zero (w : List GammaR) : shiftedTape 0 w = tapeOfWord .blank w := by
  funext n; simp [shiftedTape]

lemma shiftedTape_head {ofs : ℤ} {w : List GammaR} (h0 : 0 ≤ ofs)
    (hlt : ofs.toNat < w.length) : shiftedTape ofs w 0 = w[ofs.toNat] := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp [shiftedTape, tapeOfWord_ofNat_lt _ _ (by simpa using hlt)]

lemma shiftedTape_head_ge {ofs : ℤ} {w : List GammaR} (h0 : 0 ≤ ofs)
    (hle : w.length ≤ ofs.toNat) : shiftedTape ofs w 0 = .blank := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp [shiftedTape, tapeOfWord_ofNat_ge _ _ (by simpa using hle)]

lemma shiftedTape_head_neg {ofs : ℤ} {w : List GammaR} (hn : ofs < 0) :
    shiftedTape ofs w 0 = .blank := by
  dsimp only [shiftedTape]; rw [zero_add, tapeOfWord_of_lt_zero _ _ hn]

private lemma shiftedTape_step_aux {ofs : ℤ} {w : List GammaR} {s' : GammaR} {d : ℤ}
    (h0 : 0 ≤ ofs) (hlt : ofs.toNat < w.length) :
    (fun n : ℤ ↦ if n = -d then s' else shiftedTape ofs w (n + d)) =
      shiftedTape (ofs + d) (w.set ofs.toNat s') := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at hlt ⊢
  funext n
  split_ifs with hn
  · subst hn
    have h1 : -d + ((k : ℤ) + d) = (k : ℤ) := by omega
    rw [shiftedTape, h1, tapeOfWord_ofNat_lt _ _ (by simpa using hlt)]; simp
  · have hsum : n + d + (k : ℤ) = n + ((k : ℤ) + d) := by omega
    simp only [shiftedTape, hsum]
    rcases lt_or_ge (n + ((k : ℤ) + d)) 0 with hlt0 | hge0
    · rw [tapeOfWord_of_lt_zero _ _ hlt0, tapeOfWord_of_lt_zero _ _ hlt0]
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hge0
      rw [hj]
      by_cases hjlt : j < w.length
      · have hne : k ≠ j := by omega
        rw [tapeOfWord_ofNat_lt _ _ hjlt, tapeOfWord_ofNat_lt _ _ (by simpa using hjlt),
          List.getElem_set_of_ne hne]
      · rw [tapeOfWord_ofNat_ge _ _ (Nat.le_of_not_lt hjlt),
          tapeOfWord_ofNat_ge _ _ (by simpa using Nat.le_of_not_lt hjlt)]

lemma shiftedTape_right {ofs : ℤ} {w : List GammaR} {s' : GammaR}
    (h0 : 0 ≤ ofs) (hlt : ofs.toNat < w.length) :
    (fun n : ℤ ↦ if n = -1 then s' else shiftedTape ofs w (n + 1)) =
      shiftedTape (ofs + 1) (w.set ofs.toNat s') :=
  shiftedTape_step_aux (d := 1) h0 hlt

lemma shiftedTape_left {ofs : ℤ} {w : List GammaR} {s' : GammaR}
    (h0 : 0 ≤ ofs) (hlt : ofs.toNat < w.length) :
    (fun n : ℤ ↦ if n = 1 then s' else shiftedTape ofs w (n - 1)) =
      shiftedTape (ofs - 1) (w.set ofs.toNat s') := by
  simpa [sub_eq_add_neg] using shiftedTape_step_aux (d := -1) h0 hlt

lemma shiftedTape_append_blank (ofs : ℤ) (w : List GammaR) :
    shiftedTape ofs (w ++ [.blank]) = shiftedTape ofs w := by
  funext n; simp [shiftedTape, tapeOfWord_append_blank]

lemma shiftedTape_append_blanks (ofs : ℤ) (w : List GammaR) (k : ℕ) :
    shiftedTape ofs (w ++ List.replicate k .blank) = shiftedTape ofs w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, shiftedTape_append_blank, ih]

lemma shiftedTape_cons_blank (ofs : ℤ) (w : List GammaR) :
    shiftedTape (ofs + 1) (.blank :: w) = shiftedTape ofs w := by
  funext n
  rcases lt_or_ge (n + ofs) 0 with hlt | hge
  · rcases eq_or_lt_of_le (by omega : n + (ofs + 1) ≤ 0) with heq | hlt1
    · have h0 : n + (ofs + 1) = (0 : ℕ) := by omega
      rw [shiftedTape, shiftedTape, h0,
        tapeOfWord_ofNat_lt _ _ (by simp : 0 < (GammaR.blank :: w).length),
        tapeOfWord_of_lt_zero _ _ hlt]; rfl
    · simp [shiftedTape, tapeOfWord_of_lt_zero _ _ hlt1, tapeOfWord_of_lt_zero _ _ hlt]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hge
    have hk1 : n + (ofs + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    simp only [shiftedTape, hk, hk1]
    by_cases hlt : k < w.length
    · rw [tapeOfWord_ofNat_lt _ _ (by simp [hlt]), tapeOfWord_ofNat_lt _ _ hlt]; rfl
    · rw [tapeOfWord_ofNat_ge _ _ (by simp; omega),
        tapeOfWord_ofNat_ge _ _ (Nat.le_of_not_lt hlt)]

lemma shiftedTape_prepend_blanks (w : List GammaR) (k : ℕ) :
    shiftedTape k (List.replicate k .blank ++ w) = shiftedTape 0 w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [List.replicate_succ, List.cons_append, h1, shiftedTape_cons_blank, ih]

private lemma tmStep_eq {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) (c : TMTotalState Q Γ) :
    tmStep M c =
      if c.state ∈ M.accept then none
      else match M.delta c.state (c.tape 0) with
        | none => none
        | some (q', s', .left) => some ⟨fun n ↦ if n = 1 then s' else c.tape (n - 1), q'⟩
        | some (q', s', .right) => some ⟨fun n ↦ if n = -1 then s' else c.tape (n + 1), q'⟩ := rfl

lemma tmStep_left {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {t : ℤ → GammaR} {q q' : Q} {s' : GammaR}
    (hacc : q ∉ M.accept) (hdelta : M.delta q (t 0) = some (q', s', .left)) :
    TMReaches M ⟨t, q⟩ ⟨fun n ↦ if n = 1 then s' else t (n - 1), q'⟩ :=
  Relation.ReflTransGen.single (by simp [tmStep_eq, hacc, hdelta])

lemma tmStep_right {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {t : ℤ → GammaR} {q q' : Q} {s' : GammaR}
    (hacc : q ∉ M.accept) (hdelta : M.delta q (t 0) = some (q', s', .right)) :
    TMReaches M ⟨t, q⟩ ⟨fun n ↦ if n = -1 then s' else t (n + 1), q'⟩ :=
  Relation.ReflTransGen.single (by simp [tmStep_eq, hacc, hdelta])

lemma tmStep_right_at {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {q q' : Q} (hq : q ∉ M.accept)
    (w : List GammaR) (i : ℕ) (hi : i < w.length) {s' : GammaR}
    (hd : M.delta q w[i] = some (q', s', .right)) :
    TMReaches M ⟨shiftedTape i w, q⟩ ⟨shiftedTape (i + 1) (w.set i s'), q'⟩ := by
  have hh : shiftedTape (i : ℤ) w 0 = w[i] := by
    have h := shiftedTape_head (ofs := (i : ℤ)) (w := w) (by omega) (by simpa using hi)
    have hidx : (i : ℤ).toNat = i := Int.toNat_natCast _
    simp only [hidx] at h; exact h
  have hs := tmStep_right M hq (t := shiftedTape i w) (by rw [hh]; exact hd)
  have hsr := shiftedTape_right (ofs := (i : ℤ)) (w := w) (s' := s') (by omega) (by simpa using hi)
  have hcast : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by omega
  simp only [Int.toNat_natCast, hcast] at hsr
  rwa [hsr] at hs

lemma tmStep_left_at {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {q q' : Q} (hq : q ∉ M.accept)
    (w : List GammaR) (i : ℕ) (hi : i < w.length) {s' : GammaR}
    (hd : M.delta q w[i] = some (q', s', .left)) :
    TMReaches M ⟨shiftedTape i w, q⟩ ⟨shiftedTape ((i : ℤ) - 1) (w.set i s'), q'⟩ := by
  have hh : shiftedTape (i : ℤ) w 0 = w[i] := by
    have h := shiftedTape_head (ofs := (i : ℤ)) (w := w) (by omega) (by simpa using hi)
    have hidx : (i : ℤ).toNat = i := Int.toNat_natCast _
    simp only [hidx] at h; exact h
  have hs := tmStep_left M hq (t := shiftedTape i w) (by rw [hh]; exact hd)
  have hsl := shiftedTape_left (ofs := (i : ℤ)) (w := w) (s' := s') (by omega) (by simpa using hi)
  simp only [Int.toNat_natCast] at hsl
  rwa [hsl] at hs

lemma tmStep_right_at_end {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {q q' : Q} (hq : q ∉ M.accept)
    (w : List GammaR) {s' : GammaR} (hd : M.delta q .blank = some (q', s', .right)) :
    TMReaches M ⟨shiftedTape w.length w, q⟩ ⟨shiftedTape (w.length + 1) (w ++ [s']), q'⟩ := by
  have hs := tmStep_right_at M hq (w ++ [GammaR.blank]) w.length (by simp) (by simpa using hd)
  rw [shiftedTape_append_blank] at hs
  have hset : (w ++ [GammaR.blank]).set w.length s' = w ++ [s'] := by
    rw [List.set_append_right _ _ le_rfl]; simp
  rwa [hset] at hs

lemma tmStep_left_at_end {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {q q' : Q} (hq : q ∉ M.accept)
    (w : List GammaR) (hd : M.delta q .blank = some (q', .blank, .left)) :
    TMReaches M ⟨shiftedTape w.length w, q⟩ ⟨shiftedTape ((w.length : ℤ) - 1) w, q'⟩ := by
  have hs := tmStep_left_at M hq (w ++ [GammaR.blank]) w.length (by simp) (by simpa using hd)
  have hset : (w ++ [GammaR.blank]).set w.length .blank = w ++ [GammaR.blank] := by
    rw [List.set_append_right _ _ le_rfl]; simp
  rwa [shiftedTape_append_blank, hset, shiftedTape_append_blank] at hs

lemma tmStep_right_from_neg1 {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) {q q' : Q} (hq : q ∉ M.accept)
    (w : List GammaR) (hd : M.delta q .blank = some (q', .blank, .right)) :
    TMReaches M ⟨shiftedTape (-1) w, q⟩ ⟨shiftedTape 0 w, q'⟩ := by
  have hs := tmStep_right_at M hq (GammaR.blank :: w) 0 (by simp) (by simpa using hd)
  have hcons_neg : shiftedTape (0 : ℕ) (GammaR.blank :: w) = shiftedTape (-1) w := by
    simpa using shiftedTape_cons_blank (-1) w
  have hcons_zero : shiftedTape ((0 : ℕ) + 1) ((GammaR.blank :: w).set 0 .blank) =
      shiftedTape 0 w := by
    simpa using shiftedTape_cons_blank 0 w
  rwa [hcons_neg, hcons_zero] at hs

lemma walk_right_shifted {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) (q : Q) (hq : q ∉ M.accept) (p : GammaR → Bool)
    (hstep : ∀ s, p s = true → M.delta q s = some (q, s, .right))
    (w : List GammaR) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length)
    (hp : ∀ k (hk : k < w.length), i ≤ k → k < j → p w[k] = true) :
    TMReaches M ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w, q⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing i with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    have hilt : i < w.length := by omega
    have h1 := tmStep_right_at M hq w i hilt (hstep w[i] (hp i hilt le_rfl (by omega)))
    rw [List.set_getElem_self] at h1
    have hadd : i + (d + 1) = i + 1 + d := by omega
    rw [hadd]
    exact h1.trans (ih (i + 1) (by omega) (by omega)
      (fun k hk hk1 hk2 ↦ hp k hk (by omega) (by omega)))

lemma walk_left_shifted {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TextbookTM Q GammaR SigmaR) (q : Q) (hq : q ∉ M.accept) (p : GammaR → Bool)
    (hstep : ∀ s, p s = true → M.delta q s = some (q, s, .left))
    (w : List GammaR) (j i : ℕ) (hji : j ≤ i) (hi : i < w.length)
    (hp : ∀ k (hk : k < w.length), j < k → k ≤ i → p w[k] = true) :
    TMReaches M ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w, q⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    have hlt : j + (d + 1) < w.length := hi
    have h1 := tmStep_left_at M hq w (j + (d + 1)) hlt
      (hstep w[j + (d + 1)] (hp (j + (d + 1)) hlt (by omega) le_rfl))
    have hcast : ((j + (d + 1) : ℕ) : ℤ) - 1 = ((j + d : ℕ) : ℤ) := by omega
    rw [List.set_getElem_self, hcast] at h1
    exact h1.trans (ih (by omega) (by omega) (fun k hk hk1 hk2 ↦ hp k hk hk1 (by omega)))

/-- Reindex the finite control state space of a `TextbookTM` along an equivalence `e : Q₁ ≃ Q₂`. -/
def reindexTM {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (e : Q₁ ≃ Q₂) (M : TextbookTM Q₁ GammaR SigmaR) : TextbookTM Q₂ GammaR SigmaR where
  blank := M.blank
  embedInput := M.embedInput
  delta q s := (M.delta (e.symm q) s).map fun (q', s', d) ↦ (e q', s', d)
  q₀ := e M.q₀
  accept := M.accept.map e.toEmbedding

lemma tmStep_reindexTM {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (e : Q₁ ≃ Q₂) (M : TextbookTM Q₁ GammaR SigmaR)
    (c : TMTotalState Q₁ GammaR) :
    tmStep (reindexTM e M) ⟨c.tape, e c.state⟩ =
      (tmStep M c).map fun c' ↦ ⟨c'.tape, e c'.state⟩ := by
  rcases c with ⟨t, q⟩
  rw [tmStep_eq, tmStep_eq]; dsimp only [reindexTM]
  have hmem : e q ∈ M.accept.map e.toEmbedding ↔ q ∈ M.accept := by simp
  simp only [hmem, Equiv.symm_apply_apply]
  split_ifs with hacc
  · rfl
  · rcases M.delta q (t 0) with _ | ⟨q', s', d⟩ <;> [rfl; cases d <;> rfl]

lemma tmReaches_reindexTM_iff {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (e : Q₁ ≃ Q₂) (M : TextbookTM Q₁ GammaR SigmaR)
    (t₁ t₂ : ℤ → GammaR) (q₁ : Q₁) (q₂ : Q₂) :
    TMReaches (reindexTM e M) ⟨t₁, e q₁⟩ ⟨t₂, q₂⟩ ↔ TMReaches M ⟨t₁, q₁⟩ ⟨t₂, e.symm q₂⟩ := by
  constructor
  · intro hr
    have haux : ∀ c₁ c₂, TMReaches (reindexTM e M) c₁ c₂ →
        TMReaches M ⟨c₁.tape, e.symm c₁.state⟩ ⟨c₂.tape, e.symm c₂.state⟩ := by
      intro c₁ c₂ hr'
      induction hr' with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b_mid c_end _ hstep ih =>
        have hstep' : tmStep (reindexTM e M) ⟨b_mid.tape, e (e.symm b_mid.state)⟩ = some c_end := by
          simpa using hstep
        rw [tmStep_reindexTM e M ⟨b_mid.tape, e.symm b_mid.state⟩] at hstep'
        rcases Option.map_eq_some_iff.mp hstep' with ⟨b', hb', rfl⟩
        exact ih.tail (by simpa using hb')
    simpa using haux ⟨t₁, e q₁⟩ ⟨t₂, q₂⟩ hr
  · intro hr
    have haux : ∀ c₁ c₂, TMReaches M c₁ c₂ →
        TMReaches (reindexTM e M) ⟨c₁.tape, e c₁.state⟩ ⟨c₂.tape, e c₂.state⟩ := by
      intro c₁ c₂ hr'
      induction hr' with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b_mid c_end _ hstep ih => refine ih.tail ?_; rw [tmStep_reindexTM, hstep]; rfl
    simpa using haux ⟨t₁, q₁⟩ ⟨t₂, e.symm q₂⟩ hr

/-- Sequential composition of two `TextbookTM`s sharing `blank` and `embedInput`. -/
def seqTM {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR) :
    TextbookTM ((Q₁ ⊕ Unit) ⊕ Q₂) GammaR SigmaR where
  blank := M₁.blank
  embedInput := M₁.embedInput
  delta q s := match q with
    | .inl (.inl q₁) =>
      if q₁ ∈ M₁.accept then some (.inl (.inr ()), s, .right)
      else (M₁.delta q₁ s).map fun (q', s', d) ↦ (.inl (.inl q'), s', d)
    | .inl (.inr ()) => some (.inr M₂.q₀, s, .left)
    | .inr q₂ => (M₂.delta q₂ s).map fun (q', s', d) ↦ (.inr q', s', d)
  q₀ := .inl (.inl M₁.q₀)
  accept := M₂.accept.map ⟨Sum.inr, Sum.inr_injective⟩

private lemma seqTM_reaches_prefix {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR)
    {t₀ t₁ : ℤ → GammaR} {qf₁ : Q₁}
    (hr₁ : TMReaches M₁ ⟨t₀, M₁.q₀⟩ ⟨t₁, qf₁⟩) (hqf₁ : qf₁ ∈ M₁.accept) :
    TMReaches (seqTM M₁ M₂) ⟨t₀, (seqTM M₁ M₂).q₀⟩ ⟨t₁, .inr M₂.q₀⟩ := by
  have hlift₁ : ∀ c₁ c₂, TMReaches M₁ c₁ c₂ →
      TMReaches (seqTM M₁ M₂) ⟨c₁.tape, .inl (.inl c₁.state)⟩
        ⟨c₂.tape, .inl (.inl c₂.state)⟩ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b_mid c_end _ hstep ih =>
      have hnb : b_mid.state ∉ M₁.accept := fun hb ↦ by
        rw [tmStep_eq_none_of_mem_accept M₁ hb] at hstep; cases hstep
      refine ih.tail ?_
      rw [tmStep_eq] at hstep ⊢
      rw [ite_eq_right (fun h ↦ absurd h hnb)] at hstep
      have hnotacc : (Sum.inl (Sum.inl b_mid.state) : (Q₁ ⊕ Unit) ⊕ Q₂) ∉
          (seqTM M₁ M₂).accept := by simp [seqTM]
      rw [ite_eq_right (fun h ↦ absurd h hnotacc)]
      dsimp only [seqTM]; rw [ite_eq_right (fun h ↦ absurd h hnb)]
      rcases hd : M₁.delta b_mid.state (b_mid.tape 0) with _ | ⟨q', s', d⟩
      · rw [hd] at hstep; cases hstep
      · cases d <;> (rw [hd] at hstep; injection hstep with hstep'; subst hstep'; rfl)
  have hbridge : TMReaches (seqTM M₁ M₂) ⟨t₁, .inl (.inl qf₁)⟩ ⟨t₁, .inr M₂.q₀⟩ := by
    have hs1 : tmStep (seqTM M₁ M₂) ⟨t₁, .inl (.inl qf₁)⟩ =
        some ⟨fun n ↦ if n = -1 then t₁ 0 else t₁ (n + 1), .inl (.inr ())⟩ := by
      simp [tmStep_eq, seqTM, hqf₁]
    have hs2 : tmStep (seqTM M₁ M₂)
        ⟨fun n ↦ if n = -1 then t₁ 0 else t₁ (n + 1), .inl (.inr ())⟩ =
        some ⟨t₁, .inr M₂.q₀⟩ := by
      simp only [tmStep_eq, seqTM, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
        and_false, exists_false, ↓reduceIte, Option.some.injEq]
      refine TMTotalState.ext (funext fun n ↦ ?_) rfl
      by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [h1, h0]
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2
  exact (hlift₁ ⟨t₀, M₁.q₀⟩ ⟨t₁, qf₁⟩ hr₁).trans hbridge

private lemma seqTM_reaches_suffix {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR)
    {t₁ t₂ : ℤ → GammaR} {q₂ qf₂ : Q₂} (hr₂ : TMReaches M₂ ⟨t₁, q₂⟩ ⟨t₂, qf₂⟩) :
    TMReaches (seqTM M₁ M₂) ⟨t₁, .inr q₂⟩ ⟨t₂, .inr qf₂⟩ := by
  have haux : ∀ c₁ c₂, TMReaches M₂ c₁ c₂ →
      TMReaches (seqTM M₁ M₂) ⟨c₁.tape, .inr c₁.state⟩ ⟨c₂.tape, .inr c₂.state⟩ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b_mid c_end _ hstep ih =>
      have hnb : b_mid.state ∉ M₂.accept := fun hb ↦ by
        rw [tmStep_eq_none_of_mem_accept M₂ hb] at hstep; cases hstep
      refine ih.tail ?_
      rw [tmStep_eq] at hstep ⊢
      rw [ite_eq_right (fun h ↦ absurd h hnb)] at hstep
      have hnotacc : (Sum.inr b_mid.state : (Q₁ ⊕ Unit) ⊕ Q₂) ∉ (seqTM M₁ M₂).accept := by
        simpa [seqTM] using hnb
      rw [ite_eq_right (fun h ↦ absurd h hnotacc)]
      dsimp only [seqTM]
      rcases hd : M₂.delta b_mid.state (b_mid.tape 0) with _ | ⟨q', s', d⟩
      · rw [hd] at hstep; cases hstep
      · cases d <;> (rw [hd] at hstep; injection hstep with hstep'; subst hstep'; rfl)
  exact haux ⟨t₁, q₂⟩ ⟨t₂, qf₂⟩ hr₂

lemma seqTM_reaches {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR)
    {t₀ t₁ t₂ : ℤ → GammaR} {qf₁ : Q₁} {qf₂ : Q₂}
    (hr₁ : TMReaches M₁ ⟨t₀, M₁.q₀⟩ ⟨t₁, qf₁⟩) (hqf₁ : qf₁ ∈ M₁.accept)
    (hr₂ : TMReaches M₂ ⟨t₁, M₂.q₀⟩ ⟨t₂, qf₂⟩) :
    TMReaches (seqTM M₁ M₂) ⟨t₀, (seqTM M₁ M₂).q₀⟩ ⟨t₂, .inr qf₂⟩ :=
  (seqTM_reaches_prefix M₁ M₂ hr₁ hqf₁).trans (seqTM_reaches_suffix M₁ M₂ hr₂)

lemma seqTM_reaches_inv_of_reaches {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : TextbookTM Q₁ GammaR SigmaR) (M₂ : TextbookTM Q₂ GammaR SigmaR)
    {t₀ t₁ t₂ : ℤ → GammaR} {qf₁ : Q₁} {qf : (Q₁ ⊕ Unit) ⊕ Q₂}
    (hr₁ : TMReaches M₁ ⟨t₀, M₁.q₀⟩ ⟨t₁, qf₁⟩) (hqf₁ : qf₁ ∈ M₁.accept)
    (hq₀₂ : M₂.q₀ ∉ M₂.accept)
    (hr : TMReaches (seqTM M₁ M₂) ⟨t₀, (seqTM M₁ M₂).q₀⟩ ⟨t₂, qf⟩)
    (hqf : qf ∈ (seqTM M₁ M₂).accept) :
    ∃ qf₂ : Q₂, qf = .inr qf₂ ∧ qf₂ ∈ M₂.accept ∧ TMReaches M₂ ⟨t₁, M₂.q₀⟩ ⟨t₂, qf₂⟩ := by
  have hr_mid := seqTM_reaches_prefix M₁ M₂ hr₁ hqf₁
  rcases Relation.ReflTransGen.total_of_right_unique
      (fun _ _ _ hab hac ↦ Option.some.inj (hab.symm.trans hac)) hr hr_mid with h1 | h2
  · have heq := tmReaches_eq_of_mem_accept (seqTM M₁ M₂) h1 hqf
    have hq_eq : (Sum.inr M₂.q₀ : (Q₁ ⊕ Unit) ⊕ Q₂) = qf := congrArg TMTotalState.state heq
    rw [← hq_eq] at hqf
    exact absurd (by simpa [seqTM] using hqf) hq₀₂
  · have haux : ∀ c₁ c₂, TMReaches (seqTM M₁ M₂) c₁ c₂ → ∀ q₂, c₁.state = .inr q₂ →
        ∃ q₂', c₂.state = .inr q₂' ∧ TMReaches M₂ ⟨c₁.tape, q₂⟩ ⟨c₂.tape, q₂'⟩ := by
      intro c₁ c₂ hr'
      induction hr' with
      | refl => intro q₂ hq; exact ⟨q₂, hq, Relation.ReflTransGen.refl⟩
      | @tail b_mid c_end _ hstep ih =>
        intro q₂ hq
        obtain ⟨q_mid, hq_mid, hr_mid'⟩ := ih q₂ hq
        have hnotacc : b_mid.state ∉ (seqTM M₁ M₂).accept := fun ha ↦ by
          rw [tmStep_eq_none_of_mem_accept _ ha] at hstep; cases hstep
        rcases b_mid with ⟨tb, (q₁ | ⟨⟩) | qm⟩
        · cases hq_mid
        · cases hq_mid
        · injection hq_mid with hq_mid
          subst hq_mid
          rw [tmStep_eq] at hstep
          rw [ite_eq_right (fun h ↦ absurd h hnotacc)] at hstep
          dsimp only [seqTM] at hstep
          have hqm : qm ∉ M₂.accept := fun h ↦ hnotacc (by simpa [seqTM] using h)
          rcases hd : M₂.delta qm (tb 0) with _ | ⟨q', s', d⟩
          · rw [hd] at hstep; cases hstep
          · rw [hd] at hstep
            cases d <;> (
              simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
              exact ⟨q', rfl, hr_mid'.tail (by simp [tmStep_eq, hqm, hd])⟩)
    obtain ⟨qf₂, rfl, hr₂⟩ := haux ⟨t₁, .inr M₂.q₀⟩ ⟨t₂, qf⟩ h2 M₂.q₀ rfl
    exact ⟨qf₂, rfl, by simpa [seqTM] using hqf, hr₂⟩

/-! #### 2. Core `TM0` Simulator and `ToPartrec.Code` Bridge -/

/-- Equivalence between the four `PartrecToTM2` stack names `K'` and `Fin 4`. -/
def equivK' : Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
  invFun | 0 => .main | 1 => .rev | 2 => .aux | 3 => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> first | rfl | omega

/-- Equivalence between the four `PartrecToTM2` stack symbols `Γ'` and `Fin 4`. -/
def equivΓ' : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun | .cons => 0 | .consₗ => 1 | .bit0 => 2 | .bit1 => 3
  invFun | 0 => .cons | 1 => .consₗ | 2 => .bit0 | 3 => .bit1
  left_inv g := by cases g <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> first | rfl | omega

/-- Equivalence between the `TM2to1` alphabet over `(K', Γ')` and `GammaCore`. -/
def equivCore :
    Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ') ≃ GammaCore where
  toFun p := (p.1, fun i ↦ (p.2 (equivK'.symm i)).map equivΓ')
  invFun c := (c.1, fun k ↦ (c.2 (equivK' k)).map equivΓ'.symm)
  left_inv p := by
    rcases p with ⟨b, f⟩
    apply Prod.ext
    · rfl
    · funext k; cases k <;> simp [equivK']
  right_inv c := by
    rcases c with ⟨b, f⟩
    apply Prod.ext
    · rfl
    · funext i; dsimp only; simp [Option.map_map]

/-- Embedding of `GammaCore` into `GammaR` sending `default` to `GammaR.blank`. -/
def embedCore (c : GammaCore) : GammaR :=
  if c = default then .blank else .sym c

/-- Left-inverse projection from `GammaR` onto `GammaCore`. -/
def projCore : GammaR → GammaCore
  | .sym c => c
  | _ => default

private lemma projCore_embedCore (c : GammaCore) : projCore (embedCore c) = c := by
  dsimp only [embedCore]; by_cases hc : c = default <;> simp [hc, projCore]

private lemma embedCore_default : embedCore default = .blank := rfl

/-- View a Mathlib `Turing.Tape GammaCore` as a two-way tape `ℤ → GammaR`. -/
def tapeToZ (T : Turing.Tape GammaCore) (n : ℤ) : GammaR :=
  embedCore (T.nth n)

private lemma tapeToZ_write (T : Turing.Tape GammaCore) (a : GammaCore) :
    tapeToZ (T.write a) = fun n ↦ if n = 0 then embedCore a else tapeToZ T n := by
  funext n; simp only [tapeToZ, Turing.Tape.write_nth]; split_ifs <;> rfl

private lemma tapeToZ_move_left (T : Turing.Tape GammaCore) :
    tapeToZ (T.move .left) = fun n ↦ tapeToZ T (n - 1) := by
  funext n; simp [tapeToZ, Turing.Tape.move_left_nth]

private lemma tapeToZ_move_right (T : Turing.Tape GammaCore) :
    tapeToZ (T.move .right) = fun n ↦ tapeToZ T (n + 1) := by
  funext n; simp [tapeToZ, Turing.Tape.move_right_nth]

lemma tapeToZ_mk₁ (L : List GammaCore) :
    tapeToZ (Turing.Tape.mk₁ L) = tapeOfWord .blank (L.map embedCore) := by
  funext n
  rcases lt_or_ge n 0 with hlt | hge
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    have hn : n = Int.negSucc k := by omega
    rw [tapeToZ, hn]
    simp [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.nth, embedCore_default]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
    simp only [tapeToZ, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk'_nth_nat,
      Turing.ListBlank.nth_mk, List.getI_eq_getElem?_getD]
    by_cases hk : k < L.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some,
        tapeOfWord_ofNat_lt _ _ (by simpa using hk), List.getElem_map]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none, embedCore_default,
        tapeOfWord_ofNat_ge _ _ (by simpa using Nat.le_of_not_lt hk)]

/-- Single-step transition lookup for a finitely supported `TM0` machine restricted to `S₀`. -/
noncomputable def stepCore {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (q : S₀) (a : GammaCore) :
    Option (S₀ × Turing.TM0.Stmt GammaCore) :=
  match h : M₀ q.1 a with
  | none => none
  | some (q', stmt) => some (⟨q', hS₀.2 (Option.mem_def.mpr h) q.2⟩, stmt)

private lemma stepCore_eq_none {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (q : S₀) (a : GammaCore) :
    stepCore M₀ S₀ hS₀ q a = none ↔ M₀ q.1 a = none := by
  dsimp only [stepCore]; split <;> rename_i h <;> simp [h]

private lemma stepCore_eq_some {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (q : S₀) (a : GammaCore)
    {q' : Λ₀} {stmt : Turing.TM0.Stmt GammaCore} (hm : M₀ q.1 a = some (q', stmt)) :
    ∃ hq' : q' ∈ S₀, stepCore M₀ S₀ hS₀ q a = some (⟨q', hq'⟩, stmt) := by
  refine ⟨hS₀.2 (Option.mem_def.mpr hm) q.2, ?_⟩
  dsimp only [stepCore]; split <;> rename_i h
  · rw [hm] at h; cases h
  · rw [hm] at h; injection h with h1; cases h1; rfl

/-- Step-by-step `TextbookTM` simulator of a finitely supported `TM0` machine over `GammaCore`. -/
noncomputable def simTM0 {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) :
    TextbookTM ((Fin S₀.card × Fin 3) ⊕ Unit) GammaR SigmaR :=
  let eS : Fin S₀.card ≃ S₀ := (Finset.equivFin S₀).symm
  { blank := .blank
    embedInput := embedInputR
    q₀ := .inl (eS.symm ⟨default, hS₀.1⟩, 0)
    accept := {.inr ()}
    delta := fun q s ↦ match q with
      | .inr () => none
      | .inl (q, 1) => some (.inl (q, 0), s, .left)
      | .inl (_q, 2) => some (.inr (), s, .left)
      | .inl (q, 0) =>
        match stepCore M₀ S₀ hS₀ (eS q) (projCore s) with
        | none => some (.inl (q, 2), s, .right)
        | some (q', .write a) => some (.inl (eS.symm q', 1), embedCore a, .right)
        | some (q', .move .left) => some (.inl (eS.symm q', 0), s, .left)
        | some (q', .move .right) => some (.inl (eS.symm q', 0), s, .right) }

private lemma simTM0_step {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (q : S₀) (T : Turing.Tape GammaCore) :
    let eS : Fin S₀.card ≃ S₀ := (Finset.equivFin S₀).symm
    (M₀ q.1 T.head = none ∧
      TMReaches (simTM0 M₀ S₀ hS₀) ⟨tapeToZ T, .inl (eS.symm q, 0)⟩ ⟨tapeToZ T, .inr ()⟩) ∨
    (∃ (q' : S₀) (T' : Turing.Tape GammaCore)
      (b : TMTotalState ((Fin S₀.card × Fin 3) ⊕ Unit) GammaR),
      Turing.TM0.step M₀ ⟨q.1, T⟩ = some ⟨q'.1, T'⟩ ∧
      tmStep (simTM0 M₀ S₀ hS₀) ⟨tapeToZ T, .inl (eS.symm q, 0)⟩ = some b ∧
      TMReaches (simTM0 M₀ S₀ hS₀) b ⟨tapeToZ T', .inl (eS.symm q', 0)⟩) := by
  dsimp only
  let eS : Fin S₀.card ≃ S₀ := (Finset.equivFin S₀).symm
  have hproj : projCore (tapeToZ T 0) = T.head := by
    simpa [tapeToZ] using projCore_embedCore T.head
  have hnotacc : (Sum.inl (eS.symm q, (0 : Fin 3)) :
      (Fin S₀.card × Fin 3) ⊕ Unit) ∉ (simTM0 M₀ S₀ hS₀).accept := by simp [simTM0]
  have hsub : eS (eS.symm q) = q := eS.apply_symm_apply q
  rcases hm : M₀ q.1 T.head with _ | ⟨q', stmt⟩
  · left
    refine ⟨rfl, ?_⟩
    have hsc := (stepCore_eq_none M₀ S₀ hS₀ (eS (eS.symm q)) T.head).mpr (by rwa [hsub])
    have hd1 : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm q, 0)) (tapeToZ T 0) =
        some (.inl (eS.symm q, 2), tapeToZ T 0, .right) := by
      dsimp only [simTM0]; rw [hproj, hsc]
    let tmid : ℤ → GammaR := fun n ↦ if n = -1 then tapeToZ T 0 else tapeToZ T (n + 1)
    have hnotacc2 : (Sum.inl (eS.symm q, (2 : Fin 3)) :
        (Fin S₀.card × Fin 3) ⊕ Unit) ∉ (simTM0 M₀ S₀ hS₀).accept := by simp [simTM0]
    have hd2 : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm q, 2)) (tmid 0) =
        some (.inr (), tmid 0, .left) := rfl
    have hs2 := tmStep_left (simTM0 M₀ S₀ hS₀) hnotacc2 hd2
    have htape : (fun n : ℤ ↦ if n = 1 then tmid 0 else tmid (n - 1)) = tapeToZ T := by
      funext n; dsimp only [tmid]
      by_cases h1n : n = 1 <;> by_cases h0n : n = 0 <;> simp [h1n, h0n]
    rw [htape] at hs2
    exact (tmStep_right (simTM0 M₀ S₀ hS₀) hnotacc hd1).trans hs2
  · right
    obtain ⟨hq', hsc⟩ := stepCore_eq_some M₀ S₀ hS₀ (eS (eS.symm q)) T.head (by rwa [hsub])
    cases stmt with
    | move d =>
      cases d with
      | left =>
        have hd : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm q, 0)) (tapeToZ T 0) =
            some (.inl (eS.symm ⟨q', hq'⟩, 0), tapeToZ T 0, .left) := by
          dsimp only [simTM0]; rw [hproj, hsc]
        have hs : tmStep (simTM0 M₀ S₀ hS₀) ⟨tapeToZ T, .inl (eS.symm q, 0)⟩ =
            some ⟨tapeToZ (T.move .left), .inl (eS.symm ⟨q', hq'⟩, 0)⟩ := by
          simp only [tmStep_eq, ite_eq_right (fun h ↦ absurd h hnotacc), hd, tapeToZ_move_left]
          refine congrArg some (TMTotalState.ext (funext fun n ↦ ?_) rfl)
          by_cases h1n : n = 1 <;> simp [h1n]
        exact ⟨⟨q', hq'⟩, T.move .left, _, by simp [Turing.TM0.step, hm], hs,
          Relation.ReflTransGen.refl⟩
      | right =>
        have hd : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm q, 0)) (tapeToZ T 0) =
            some (.inl (eS.symm ⟨q', hq'⟩, 0), tapeToZ T 0, .right) := by
          dsimp only [simTM0]; rw [hproj, hsc]
        have hs : tmStep (simTM0 M₀ S₀ hS₀) ⟨tapeToZ T, .inl (eS.symm q, 0)⟩ =
            some ⟨tapeToZ (T.move .right), .inl (eS.symm ⟨q', hq'⟩, 0)⟩ := by
          simp only [tmStep_eq, ite_eq_right (fun h ↦ absurd h hnotacc), hd, tapeToZ_move_right]
          refine congrArg some (TMTotalState.ext (funext fun n ↦ ?_) rfl)
          by_cases h1n : n = -1 <;> simp [h1n]
        exact ⟨⟨q', hq'⟩, T.move .right, _, by simp [Turing.TM0.step, hm], hs,
          Relation.ReflTransGen.refl⟩
    | write a =>
      have hd1 : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm q, 0)) (tapeToZ T 0) =
          some (.inl (eS.symm ⟨q', hq'⟩, 1), embedCore a, .right) := by
        dsimp only [simTM0]; rw [hproj, hsc]
      let tmid : ℤ → GammaR := fun n ↦ if n = -1 then embedCore a else tapeToZ T (n + 1)
      have hs1 : tmStep (simTM0 M₀ S₀ hS₀) ⟨tapeToZ T, .inl (eS.symm q, 0)⟩ =
          some ⟨tmid, .inl (eS.symm ⟨q', hq'⟩, 1)⟩ := by
        simp [tmStep_eq, ite_eq_right (fun h ↦ absurd h hnotacc), hd1, tmid]
      have hnotacc1 : (Sum.inl (eS.symm ⟨q', hq'⟩, (1 : Fin 3)) :
          (Fin S₀.card × Fin 3) ⊕ Unit) ∉ (simTM0 M₀ S₀ hS₀).accept := by simp [simTM0]
      have hd2 : (simTM0 M₀ S₀ hS₀).delta (.inl (eS.symm ⟨q', hq'⟩, 1)) (tmid 0) =
          some (.inl (eS.symm ⟨q', hq'⟩, 0), tmid 0, .left) := rfl
      have hs2 := tmStep_left (simTM0 M₀ S₀ hS₀) hnotacc1 hd2
      have htape : (fun n : ℤ ↦ if n = 1 then tmid 0 else tmid (n - 1)) = tapeToZ (T.write a) := by
        rw [tapeToZ_write]; funext n; dsimp only [tmid]
        by_cases h1n : n = 1 <;> by_cases h0n : n = 0 <;> simp [h1n, h0n]
      rw [htape] at hs2
      exact ⟨⟨q', hq'⟩, T.write a, _, by simp [Turing.TM0.step, hm], hs1, hs2⟩

lemma simTM0_reaches {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (l_in : List GammaCore)
    {c_end : Turing.TM0.Cfg GammaCore Λ₀}
    (heval : c_end ∈ StateTransition.eval (Turing.TM0.step M₀) (Turing.TM0.init l_in)) :
    TMReaches (simTM0 M₀ S₀ hS₀)
      ⟨tapeOfWord .blank (l_in.map embedCore), (simTM0 M₀ S₀ hS₀).q₀⟩
      ⟨tapeToZ c_end.Tape, .inr ()⟩ := by
  let eS : Fin S₀.card ≃ S₀ := (Finset.equivFin S₀).symm
  obtain ⟨hreach, hhalt⟩ := StateTransition.mem_eval.mp heval
  have hstep_sim : ∀ c₁ c₂ : Turing.TM0.Cfg GammaCore Λ₀,
      Relation.ReflTransGen (fun a b ↦ b ∈ Turing.TM0.step M₀ a) c₁ c₂ →
      ∀ (hq₁ : c₁.q ∈ S₀),
      ∃ hq₂ : c₂.q ∈ S₀,
        TMReaches (simTM0 M₀ S₀ hS₀)
          ⟨tapeToZ c₁.Tape, .inl (eS.symm ⟨c₁.q, hq₁⟩, 0)⟩
          ⟨tapeToZ c₂.Tape, .inl (eS.symm ⟨c₂.q, hq₂⟩, 0)⟩ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => intro hq₁; exact ⟨hq₁, Relation.ReflTransGen.refl⟩
    | @tail b_mid c_end _ hstep ih =>
      intro hq₁
      obtain ⟨hq_mid, hr_mid⟩ := ih hq₁
      rcases b_mid with ⟨qb, Tb⟩
      rcases simTM0_step M₀ S₀ hS₀ ⟨qb, hq_mid⟩ Tb with
        ⟨hm_none, _⟩ | ⟨q', T', b, hst, hs1, hr1⟩
      · simp [Turing.TM0.step, hm_none] at hstep
      · have hceq : (⟨q'.1, T'⟩ : Turing.TM0.Cfg GammaCore Λ₀) = c_end := by
          rw [Option.mem_def] at hstep; exact Option.some.inj (hst.symm.trans hstep)
        subst hceq
        exact ⟨q'.2, hr_mid.trans (Relation.ReflTransGen.head hs1 hr1)⟩
  obtain ⟨hq_end, hr_main⟩ := hstep_sim (Turing.TM0.init l_in) c_end hreach hS₀.1
  have hinit_tape : tapeToZ (Turing.TM0.init (Λ := Λ₀) l_in).Tape =
      tapeOfWord .blank (l_in.map embedCore) := tapeToZ_mk₁ l_in
  have hinit_q : (⟨(Turing.TM0.init (Λ := Λ₀) l_in).q, hS₀.1⟩ : S₀) = ⟨default, hS₀.1⟩ := rfl
  rw [hinit_tape, hinit_q] at hr_main
  rcases c_end with ⟨q_end, T_end⟩
  rcases simTM0_step M₀ S₀ hS₀ ⟨q_end, hq_end⟩ T_end with ⟨_, hr_fin⟩ | ⟨q', T', _, hst, _⟩
  · exact hr_main.trans hr_fin
  · rw [hhalt] at hst; cases hst

lemma simTM0_reaches_inv {Λ₀ : Type} [Inhabited Λ₀]
    (M₀ : Turing.TM0.Machine GammaCore Λ₀) (S₀ : Finset Λ₀)
    (hS₀ : Turing.TM0.Supports M₀ S₀) (l_in : List GammaCore) (t_end : ℤ → GammaR)
    (hr : TMReaches (simTM0 M₀ S₀ hS₀)
      ⟨tapeOfWord .blank (l_in.map embedCore), (simTM0 M₀ S₀ hS₀).q₀⟩ ⟨t_end, .inr ()⟩) :
    (StateTransition.eval (Turing.TM0.step M₀) (Turing.TM0.init l_in)).Dom := by
  let eS : Fin S₀.card ≃ S₀ := (Finset.equivFin S₀).symm
  have hiter : ∀ c₁ c₂, TMReaches (simTM0 M₀ S₀ hS₀) c₁ c₂ →
      ∃ k : ℕ, (fun o ↦ o.bind (tmStep (simTM0 M₀ S₀ hS₀)))^[k] (some c₁) = some c₂ := by
    intro c₁ c₂ hr'
    induction hr' with
    | refl => exact ⟨0, rfl⟩
    | @tail b_mid c_end _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]; exact hstep⟩
  have hnone_iter : ∀ r : ℕ,
      (fun o ↦ o.bind (tmStep (simTM0 M₀ S₀ hS₀)))^[r + 1] (some ⟨t_end, .inr ()⟩) = none := by
    intro r
    have h1 : (some ⟨t_end, .inr ()⟩ : Option _).bind (tmStep (simTM0 M₀ S₀ hS₀)) = none := by
      simp [tmStep_eq, simTM0]
    rw [Function.iterate_succ_apply, h1]
    clear h1
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hstrong : ∀ k : ℕ, ∀ (q : S₀) (T : Turing.Tape GammaCore),
      (fun o ↦ o.bind (tmStep (simTM0 M₀ S₀ hS₀)))^[k]
        (some ⟨tapeToZ T, .inl (eS.symm q, 0)⟩) = some ⟨t_end, .inr ()⟩ →
      (StateTransition.eval (Turing.TM0.step M₀) ⟨q.1, T⟩).Dom := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q T hk
      rcases simTM0_step M₀ S₀ hS₀ q T with ⟨hm_none, _⟩ | ⟨q', T', b, hst, hs0, hr1⟩
      · exact Part.dom_iff_mem.mpr ⟨⟨q.1, T⟩, StateTransition.mem_eval.mpr
          ⟨Relation.ReflTransGen.refl, by simp [Turing.TM0.step, hm_none]⟩⟩
      · cases k with
        | zero => simp at hk
        | succ k' =>
          have hk' : (fun o ↦ o.bind (tmStep (simTM0 M₀ S₀ hS₀)))^[k'] (some b) =
              some ⟨t_end, .inr ()⟩ := by
            rwa [Function.iterate_succ_apply, Option.bind_some, hs0] at hk
          obtain ⟨d, hd⟩ := hiter b ⟨tapeToZ T', .inl (eS.symm q', 0)⟩ hr1
          have hd_le : d ≤ k' := by
            by_contra hlt
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k' + 1 ≤ d)
            have hd_eq : k' + 1 + r = (r + 1) + k' := by omega
            rw [hd_eq, Function.iterate_add_apply, hk', hnone_iter] at hd
            cases hd
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd_le
          rw [add_comm, Function.iterate_add_apply, hd] at hk'
          have hdom' := ih m (by omega) q' T' hk'
          exact (congrArg Part.Dom (StateTransition.reaches_eval
            (Relation.ReflTransGen.single hst))).mpr hdom'
  obtain ⟨k, hk⟩ := hiter _ _ hr
  have heq_init : (⟨(⟨default, hS₀.1⟩ : S₀).1, Turing.Tape.mk₁ l_in⟩ :
      Turing.TM0.Cfg GammaCore Λ₀) = Turing.TM0.init l_in := rfl
  rw [← heq_init]
  exact hstrong k ⟨default, hS₀.1⟩ (Turing.Tape.mk₁ l_in) (by rwa [tapeToZ_mk₁])

/-! #### 3. Input Codec Transducer (`inputTM`) -/

/-- Map ternary codec tokens `0, 1, 2` to `PartrecToTM2.Γ'` symbols `.cons, .bit0, .bit1`. -/
def fin3ToΓ' : Fin 3 → Turing.PartrecToTM2.Γ'
  | 0 => .cons | 1 => .bit0 | 2 => .bit1

/-- Left inverse of `fin3ToΓ'` on `{.cons, .bit0, .bit1}`. -/
def γ'ToFin3 : Turing.PartrecToTM2.Γ' → Fin 3
  | .cons => 0 | .consₗ => 0 | .bit0 => 1 | .bit1 => 2

private lemma fin3ToΓ'_γ'ToFin3 {g : Turing.PartrecToTM2.Γ'} (hg : g ≠ .consₗ) :
    fin3ToΓ' (γ'ToFin3 g) = g := by
  cases g with
  | cons => rfl
  | consₗ => exact absurd rfl hg
  | bit0 => rfl
  | bit1 => rfl

lemma trPosNum_eq (p : PosNum) :
    (Turing.PartrecToTM2.trPosNum p).map γ'ToFin3 =
      (natToBits (p : ℕ)).map (fun b ↦ if b then 2 else 1) := by
  induction p with
  | one =>
    have h1 : ((PosNum.one : PosNum) : ℕ) = 0 + 1 := rfl
    rw [h1, natToBits_succ, natToBits_zero]; rfl
  | bit0 p ih =>
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    have hcast : ((p.bit0 : PosNum) : ℕ) = (2 * (p : ℕ) - 1) + 1 := by
      have : ((p.bit0 : PosNum) : ℕ) = 2 * (p : ℕ) := by rw [PosNum.cast_bit0]; omega
      omega
    rw [hcast, natToBits_succ]
    have hsub : 2 * (p : ℕ) - 1 + 1 = 2 * (p : ℕ) := by omega
    rw [hsub, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
    simp [Turing.PartrecToTM2.trPosNum, γ'ToFin3, ih]
  | bit1 p ih =>
    have hcast : ((p.bit1 : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by rw [PosNum.cast_bit1]; omega
    rw [hcast, natToBits_succ]
    have hmod : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
    rw [hmod, hdiv]
    simp [Turing.PartrecToTM2.trPosNum, γ'ToFin3, ih]

lemma trNat_eq (n : ℕ) :
    (Turing.PartrecToTM2.trNat n).map γ'ToFin3 =
      (natToBits n).map (fun b ↦ if b then 2 else 1) := by
  dsimp only [Turing.PartrecToTM2.trNat]
  rcases hn : (n : Num) with _ | p
  · have hn0 : n = 0 := by simpa using congrArg ((↑) : Num → ℕ) hn
    subst hn0; simp [natToBits_zero, Turing.PartrecToTM2.trNum]
  · have hnp : n = (p : ℕ) := by simpa using congrArg ((↑) : Num → ℕ) hn
    subst hnp; exact trPosNum_eq p

lemma trList_eq_map_encodeList3 (v : List ℕ) :
    (Turing.PartrecToTM2.trList v).map γ'ToFin3 = encodeList3 v := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    have henc : encodeList3 (a :: as) =
        (natToBits a).map (fun b ↦ if b then 2 else 1) ++ 0 :: encodeList3 as := rfl
    rw [henc]
    simp [Turing.PartrecToTM2.trList, trNat_eq, ih, γ'ToFin3]

/-- Core tape symbol representing the empty `TM2to1` stack bottom. -/
def symEmptyHead : GammaR := embedCore (equivCore (true, fun _ ↦ none))

/-- Core tape symbol representing the stack-bottom cell carrying `d : Fin 3`. -/
def symHead (d : Fin 3) : GammaR :=
  embedCore (equivCore (true, Function.update (fun _ ↦ none) .main (some (fin3ToΓ' d))))

/-- Core tape symbol representing an interior stack cell carrying `d : Fin 3`. -/
def symTail (d : Fin 3) : GammaR :=
  embedCore (equivCore (false, Function.update (fun _ ↦ none) .main (some (fin3ToΓ' d))))

/-- Expected `GammaR` word placed on the tape by `TM2to1.trInit` for reversed ternary tokens. -/
def coreInputWord : List (Fin 3) → List GammaR
  | [] => [symEmptyHead]
  | d₀ :: ds => symHead d₀ :: ds.map symTail

lemma trInit_core_word (v : List ℕ) :
    (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList v)).map
      (embedCore ∘ equivCore) = coreInputWord (encodeList3 v).reverse := by
  have hrev : (encodeList3 v).reverse = (Turing.PartrecToTM2.trList v).reverse.map γ'ToFin3 := by
    rw [← trList_eq_map_encodeList3 v, List.map_reverse]
  rw [hrev]
  rcases hlist : (Turing.PartrecToTM2.trList v).reverse with _ | ⟨g₀, gs⟩
  · dsimp only [Turing.TM2to1.trInit]; rw [hlist]; rfl
  · have hg₀_mem : g₀ ∈ Turing.PartrecToTM2.trList v :=
      List.mem_reverse.mp (by rw [hlist]; exact List.mem_cons_self)
    have hg₀ : fin3ToΓ' (γ'ToFin3 g₀) = g₀ :=
      fin3ToΓ'_γ'ToFin3 (Turing.PartrecToTM2.trList_ne_consₗ v g₀ hg₀_mem)
    let Γ₂ := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')
    have hlhs : (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v)).map (embedCore ∘ equivCore) =
        embedCore (equivCore ((true, Function.update (fun _ ↦ none) .main (some g₀)) : Γ₂)) ::
          gs.map (fun g ↦ embedCore (equivCore ((false,
            Function.update (fun _ ↦ none) .main (some g)) : Γ₂))) := by
      rw [Turing.TM2to1.trInit, hlist]
      exact congrArg _ List.map_map
    rw [hlhs]
    simp only [List.map_cons, List.map_map, Function.comp_def, coreInputWord, symHead, symTail, hg₀]
    refine congrArg _ (List.map_congr_left fun g hg ↦ ?_)
    have hg_mem : g ∈ Turing.PartrecToTM2.trList v :=
      List.mem_reverse.mp (by rw [hlist]; exact List.mem_cons_of_mem _ hg)
    rw [fin3ToΓ'_γ'ToFin3 (Turing.PartrecToTM2.trList_ne_consₗ v g hg_mem)]

/-- Six non-blank core input symbols produced by `inputTM` (`symHead 0..2`, `symTail 0..2`). -/
def tok6 : Fin 6 → GammaR
  | 0 => symHead 0 | 1 => symHead 1 | 2 => symHead 2
  | 3 => symTail 0 | 4 => symTail 1 | 5 => symTail 2

private lemma symHead_eq_sym (d : Fin 3) :
    symHead d = .sym (true, fun i ↦ (Function.update (fun _ ↦ none)
      Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d)) (equivK'.symm i)).map equivΓ') := by
  have hne : equivCore (true, Function.update (fun _ ↦ none)
      Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d))) ≠ default := by
    intro h
    have h1 : (equivCore (true, Function.update (fun _ ↦ none)
        Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d)))).1 = (default : GammaCore).1 :=
      congrArg Prod.fst h
    cases h1
  dsimp only [symHead, embedCore]
  rw [ite_eq_right (fun h ↦ absurd h hne)]; rfl

private lemma symTail_eq_sym (d : Fin 3) :
    symTail d = .sym (false, fun i ↦ (Function.update (fun _ ↦ none)
      Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d)) (equivK'.symm i)).map equivΓ') := by
  have hne : equivCore (false, Function.update (fun _ ↦ none)
      Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d))) ≠ default := by
    intro h
    have h2 : (equivCore (false, Function.update (fun _ ↦ none)
        Turing.PartrecToTM2.K'.main (some (fin3ToΓ' d)))).2 1 = (default : GammaCore).2 1 :=
      congrFun (congrArg Prod.snd h) 1
    cases h2
  dsimp only [symTail, embedCore]
  rw [ite_eq_right (fun h ↦ absurd h hne)]; rfl

private lemma tok6_ne_blank (i : Fin 6) : tok6 i ≠ .blank := by
  fin_cases i <;>
    (dsimp only [tok6]; first | (rw [symHead_eq_sym]; intro h; cases h) |
      (rw [symTail_eq_sym]; intro h; cases h))

private lemma tok6_ne_mark (i : Fin 6) : tok6 i ≠ .mark := by
  fin_cases i <;>
    (dsimp only [tok6]; first | (rw [symHead_eq_sym]; intro h; cases h) |
      (rw [symTail_eq_sym]; intro h; cases h))

private lemma tok6_injective : Function.Injective tok6 := by
  intro i₁ i₂ h
  have h1 : ∀ i : Fin 6, (if i.1 < 3 then true else false,
      (Function.update (fun _ ↦ none) Turing.PartrecToTM2.K'.main
        (some (fin3ToΓ' ⟨i.1 % 3, by omega⟩)) .main).map equivΓ') =
      match tok6 i with | .sym c => (c.1, c.2 0) | _ => (false, none) := by
    intro i; fin_cases i
    · dsimp only [tok6]; rw [symHead_eq_sym]; rfl
    · dsimp only [tok6]; rw [symHead_eq_sym]; rfl
    · dsimp only [tok6]; rw [symHead_eq_sym]; rfl
    · dsimp only [tok6]; rw [symTail_eq_sym]; rfl
    · dsimp only [tok6]; rw [symTail_eq_sym]; rfl
    · dsimp only [tok6]; rw [symTail_eq_sym]; rfl
  have hmid : (match tok6 i₁ with | .sym c => (c.1, c.2 0) | _ => (false, none)) =
      (match tok6 i₂ with | .sym c => (c.1, c.2 0) | _ => (false, none)) := by rw [h]
  have heq := (h1 i₁).trans (hmid.trans (h1 i₂).symm)
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | rfl | (exfalso; revert heq; decide)

/-- Partial inverse of `tok6` used by `inputTM` to identify core input tokens. -/
def tok6Idx (s : GammaR) : Option (Fin 6) :=
  if s = tok6 0 then some 0 else if s = tok6 1 then some 1
  else if s = tok6 2 then some 2 else if s = tok6 3 then some 3
  else if s = tok6 4 then some 4 else if s = tok6 5 then some 5 else none

private lemma tok6Idx_tok6 (i : Fin 6) : tok6Idx (tok6 i) = some i := by
  dsimp only [tok6Idx]
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact congrArg some (tok6_injective h0.symm)
  · exact congrArg some (tok6_injective h1.symm)
  · exact congrArg some (tok6_injective h2.symm)
  · exact congrArg some (tok6_injective h3.symm)
  · exact congrArg some (tok6_injective h4.symm)
  · exact congrArg some (tok6_injective h5.symm)
  · exfalso; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h4 rfl
    · exact h5 rfl
    · omega

/-- Nineteen-state `TextbookTM` transducer decoding `tmInput` words into `coreInputWord`. -/
def inputTM : TextbookTM (Fin 19) GammaR SigmaR where
  blank := .blank
  embedInput := embedInputR
  q₀ := 0
  accept := {18}
  delta q s :=
    match q.1 with
    | 0 =>
      if s = .blank then some (1, symEmptyHead, .right)
      else if s = embedInputR .zero then some (2, .mark, .right)
      else if s = embedInputR .one then some (3, .mark, .right)
      else none
    | 1 => some (18, .blank, .left)
    | 2 =>
      if s = embedInputR .zero then some (4, tok6 0, .right)
      else if s = embedInputR .one then some (4, tok6 1, .right)
      else none
    | 3 => if s = embedInputR .zero then some (4, tok6 2, .right) else none
    | 4 =>
      if s = .blank then some (7, .blank, .left)
      else if s = embedInputR .zero then some (5, .mark, .right)
      else if s = embedInputR .one then some (6, .mark, .right)
      else none
    | 5 =>
      if s = embedInputR .zero then some (4, tok6 3, .right)
      else if s = embedInputR .one then some (4, tok6 4, .right)
      else none
    | 6 => if s = embedInputR .zero then some (4, tok6 5, .right) else none
    | 7 => if s = .blank then some (8, .blank, .right) else some (7, s, .left)
    | 8 => if s = .mark then some (9, .blank, .right) else none
    | 9 =>
      if s = .mark then some (9, .mark, .right)
      else if s = .blank then some (16, .blank, .left)
      else (tok6Idx s).map fun i ↦ (⟨10 + i.1, by omega⟩, .mark, .left)
    | 10 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 0, .right) else none
    | 11 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 1, .right) else none
    | 12 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 2, .right) else none
    | 13 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 3, .right) else none
    | 14 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 4, .right) else none
    | 15 => if s = .mark then some (q, .mark, .left)
            else if s = .blank then some (8, tok6 5, .right) else none
    | 16 => if s = .mark then some (16, .blank, .left)
            else if s = .blank then some (17, .blank, .left) else none
    | 17 => if s = .blank then some (18, .blank, .right) else some (17, s, .left)
    | _ => none

private lemma list_getElem_mid (a b c : List GammaR) (x : GammaR) :
    (a ++ b ++ (x :: c))[a.length + b.length]'(by simp) = x := by
  induction a with
  | nil => simp
  | cons y a ih => simp [Nat.succ_add]

private lemma list_set_mid (a b c : List GammaR) (x s' : GammaR) :
    (a ++ b ++ (x :: c)).set (a.length + b.length) s' = a ++ b ++ (s' :: c) := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega)]
  have h : a.length + b.length - a.length = b.length := Nat.add_sub_cancel_left _ _
  simp [h, List.append_assoc]

private lemma inputTM_decode_pair (q₀ q₁ q₂ : Fin 19) (b₁ b₂ : SigmaR) (out : GammaR)
    (hq₀ : q₀ ∉ inputTM.accept) (hq₁ : q₁ ∉ inputTM.accept)
    (hd₁ : inputTM.delta q₀ (embedInputR b₁) = some (q₁, .mark, .right))
    (hd₂ : inputTM.delta q₁ (embedInputR b₂) = some (q₂, out, .right))
    (pref suf : List GammaR) :
    TMReaches inputTM
      ⟨shiftedTape pref.length (pref ++ [embedInputR b₁, embedInputR b₂] ++ suf), q₀⟩
      ⟨shiftedTape (pref ++ [.mark, out]).length ((pref ++ [.mark, out]) ++ suf), q₂⟩ := by
  let w0 := pref ++ [embedInputR b₁, embedInputR b₂] ++ suf
  have hw0 : w0[pref.length]'(by simp [w0]) = embedInputR b₁ := by simp [w0]
  have hs1 := tmStep_right_at inputTM hq₀ w0 pref.length (by simp [w0]) (by rw [hw0]; exact hd₁)
  have hset1 : w0.set pref.length .mark = pref ++ [.mark, embedInputR b₂] ++ suf := by
    simp only [w0, List.append_assoc, List.set_append_right _ _ le_rfl]; simp
  rw [hset1] at hs1
  let w1 := pref ++ [.mark, embedInputR b₂] ++ suf
  have hw1 : w1[pref.length + 1]'(by simp [w1]) = embedInputR b₂ := by simp [w1]
  have hs2 := tmStep_right_at inputTM hq₁ w1 (pref.length + 1) (by simp [w1])
    (by rw [hw1]; exact hd₂)
  have hset2 : w1.set (pref.length + 1) out = (pref ++ [.mark, out]) ++ suf := by
    simp only [w1, List.append_assoc,
      List.set_append_right _ _ (by omega : pref.length ≤ pref.length + 1)]; simp
  have hlen : ((pref.length + 1 : ℕ) : ℤ) + 1 = ((pref ++ [.mark, out]).length : ℤ) := by
    simp; omega
  rw [hset2, hlen] at hs2
  exact hs1.trans hs2

private lemma inputTM_erase_marks (pref : List GammaR) (hpref : 1 ≤ pref.length) (k : ℕ) :
    TMReaches inputTM
      ⟨shiftedTape ((pref.length - 1) + k) (pref ++ List.replicate k .mark), 16⟩
      ⟨shiftedTape (pref.length - 1) (pref ++ List.replicate k .blank), 16⟩ := by
  induction k with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero, List.replicate_zero, List.append_nil]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    let w := pref ++ List.replicate (k + 1) .mark
    have hw : w[(pref.length - 1) + (k + 1)]'(by simp [w]; omega) = .mark := by
      simp only [w,
        List.getElem_append_right (by omega : pref.length ≤ (pref.length - 1) + (k + 1)),
        List.getElem_replicate]
    have hs1 := tmStep_left_at inputTM (q := 16) (by decide) w ((pref.length - 1) + (k + 1))
      (by simp [w]; omega) (q' := 16) (s' := .blank) (by rw [hw]; rfl)
    have hset : w.set ((pref.length - 1) + (k + 1)) .blank =
        (pref ++ List.replicate k .mark) ++ [.blank] := by
      simp only [w,
        List.set_append_right _ _ (by omega : pref.length ≤ (pref.length - 1) + (k + 1))]
      have hsub_idx : (pref.length - 1) + (k + 1) - pref.length = k := by omega
      have hrep : (List.replicate (k + 1) GammaR.mark).set k .blank =
          List.replicate k .mark ++ [.blank] := by
        rw [List.replicate_succ', List.set_append_right _ _ (by simp)]; simp
      rw [hsub_idx, hrep, List.append_assoc]
    have hstart : (((pref.length - 1) + (k + 1) : ℕ) : ℤ) =
        (pref.length : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : (((pref.length - 1) + (k + 1) : ℕ) : ℤ) - 1 =
        (pref.length : ℤ) - 1 + (k : ℤ) := by omega
    rw [hset, hsub, hstart, shiftedTape_append_blank] at hs1
    refine hs1.trans (ih.trans ?_)
    have hrep_b : pref ++ List.replicate (k + 1) .blank =
        (pref ++ List.replicate k .blank) ++ [.blank] := by
      simp [List.replicate_succ', ← List.append_assoc]
    rw [hrep_b, shiftedTape_append_blank]

/-- `inputTM` decodes any `tmInput v` word into `coreInputWord (encodeList3 v).reverse` and accepts
in state `18`. -/
lemma inputTM_reaches (v : List ℕ) :
    TMReaches inputTM ⟨tapeOfWord .blank ((tmInput v).map embedInputR), 0⟩
      ⟨tapeOfWord .blank (coreInputWord (encodeList3 v).reverse), 18⟩ := by
  have hemb_ne : embedInputR .zero ≠ embedInputR .one := fun h ↦ by
    have := embedInputR_injective h; cases this
  have hemb_blank : ∀ b, embedInputR b ≠ .blank := embedInputR_ne_blankR
  have hflat : (tmInput v).map embedInputR =
      (encodeList3 v).reverse.flatMap fun d ↦
        match d with
        | 0 => [embedInputR .zero, embedInputR .zero]
        | 1 => [embedInputR .zero, embedInputR .one]
        | 2 => [embedInputR .one, embedInputR .zero] := by
    have htmInput : tmInput v = (encodeList3 v).reverse.flatMap (fun d ↦
        match d with
        | 0 => [.zero, .zero]
        | 1 => [.zero, .one]
        | 2 => [.one, .zero]) := rfl
    rw [htmInput, List.map_flatMap]
    refine List.flatMap_congr fun d _ ↦ ?_
    rcases d with ⟨_ | _ | _ | k, hk⟩ <;> first | rfl | omega
  rw [hflat]
  rcases hrev : (encodeList3 v).reverse with _ | ⟨d₀, ds⟩
  · simp only [List.flatMap_nil, coreInputWord]
    have h1 := tmStep_right_at_end inputTM (q := 0) (by decide) [] (q' := 1) (s' := symEmptyHead)
      (by simp [inputTM])
    have h2 := tmStep_left_at_end inputTM (q := 1) (by decide) [symEmptyHead] rfl
    have hres : TMReaches inputTM ⟨shiftedTape 0 [], 0⟩ ⟨shiftedTape 0 [symEmptyHead], 18⟩ :=
      h1.trans h2
    rwa [shiftedTape_zero, shiftedTape_zero] at hres
  · let encTok : Fin 3 → List GammaR := fun d ↦
      match d with
      | 0 => [embedInputR .zero, embedInputR .zero]
      | 1 => [embedInputR .zero, embedInputR .one]
      | 2 => [embedInputR .one, embedInputR .zero]
    let xs : List GammaR := coreInputWord (d₀ :: ds)
    let w_dec : List GammaR := xs.flatMap fun x ↦ [.mark, x]
    have hxs_def : xs = tok6 ⟨d₀.1, Nat.lt_trans d₀.2 (by decide)⟩ ::
        ds.map (fun d ↦ tok6 ⟨d.1 + 3, Nat.add_lt_add_right d.2 3⟩) := by
      dsimp only [xs, coreInputWord]
      refine congrArg₂ (· :: ·) ?_ (List.map_congr_left fun d _ ↦ ?_)
      · fin_cases d₀ <;> rfl
      · fin_cases d <;> rfl
    have hlen_flat : ∀ l : List GammaR, (l.flatMap fun x ↦ [.mark, x]).length = 2 * l.length := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]; omega
    have hw_dec_len : w_dec.length = 2 * xs.length := hlen_flat xs
    have hxs_tok : ∀ k (hk : k < xs.length), ∃ i : Fin 6, xs[k] = tok6 i := by
      have hgen : ∀ l : List GammaR,
          l = tok6 ⟨d₀.1, by omega⟩ :: ds.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩) →
          ∀ k (hk : k < l.length), ∃ i : Fin 6, l[k] = tok6 i := by
        rintro l rfl k hk
        cases k with
        | zero => exact ⟨⟨d₀.1, by omega⟩, rfl⟩
        | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff, List.length_map] at hk
          simp only [List.getElem_cons_succ, List.getElem_map]
          exact ⟨⟨ds[k].1 + 3, by omega⟩, rfl⟩
      exact hgen xs hxs_def
    have hw_dec_ne_blank : ∀ k (hk : k < w_dec.length), w_dec[k] ≠ .blank := by
      intro k hk
      have hk' : k < 2 * xs.length := by rwa [hw_dec_len] at hk
      obtain ⟨i, hi⟩ := hxs_tok (k / 2) (by omega)
      have hget : w_dec[k] = if k % 2 = 0 then .mark else tok6 i := by
        have hgen : ∀ (l : List GammaR) (m : ℕ) (hm : m < (l.flatMap fun x ↦ [.mark, x]).length),
            (l.flatMap fun x ↦ [.mark, x])[m] =
              if m % 2 = 0 then .mark else l[m / 2]'(by rw [hlen_flat l] at hm; omega) := by
          intro l; induction l with
          | nil => intro m hm; simp at hm
          | cons y ys ihl =>
            intro m hm; rcases m with _ | _ | m
            · rfl
            · rfl
            · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                List.getElem_cons_succ]
              rw [ihl m (by rw [hlen_flat (y :: ys)] at hm; rw [hlen_flat ys]; simp at hm ⊢; omega)]
              have hm1 : (m + 2) % 2 = m % 2 := by omega
              have hm2 : (m + 2) / 2 = m / 2 + 1 := by omega
              simp [hm1, hm2]
        rw [hgen xs k hk, hi]
      rw [hget]; split_ifs
      · intro h; cases h
      · exact tok6_ne_blank i
    have hhead_step : TMReaches inputTM
        ⟨shiftedTape 0 ([] ++ encTok d₀ ++ ds.flatMap encTok), 0⟩
        ⟨shiftedTape [GammaR.mark, tok6 ⟨d₀.1, by omega⟩].length
          ([GammaR.mark, tok6 ⟨d₀.1, by omega⟩] ++ ds.flatMap encTok), 4⟩ := by
      rcases d₀ with ⟨_ | _ | _ | k, hk⟩
      · exact inputTM_decode_pair 0 2 4 .zero .zero (tok6 0) (by decide) (by decide)
          (by simp [inputTM, hemb_blank .zero]) (by simp [inputTM]) [] (ds.flatMap encTok)
      · exact inputTM_decode_pair 0 2 4 .zero .one (tok6 1) (by decide) (by decide)
          (by simp [inputTM, hemb_blank .zero]) (by simp [inputTM, hemb_ne.symm]) []
          (ds.flatMap encTok)
      · exact inputTM_decode_pair 0 3 4 .one .zero (tok6 2) (by decide) (by decide)
          (by simp [inputTM, hemb_blank .one, hemb_ne.symm]) (by simp [inputTM]) []
          (ds.flatMap encTok)
      · omega
    have hpass1_tail : ∀ (pref : List GammaR) (rem : List (Fin 3)),
        let suf := rem.flatMap encTok
        let xs_rem := rem.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩)
        let w_end := pref ++ xs_rem.flatMap (fun x ↦ [.mark, x])
        TMReaches inputTM ⟨shiftedTape pref.length (pref ++ suf), 4⟩
          ⟨shiftedTape w_end.length w_end, 4⟩ := by
      intro pref rem; induction rem generalizing pref with
      | nil =>
        dsimp only; simp only [List.flatMap_nil, List.map_nil, List.append_nil]
        exact Relation.ReflTransGen.refl
      | cons d rem ih =>
        dsimp only
        have hstep2 : TMReaches inputTM
            ⟨shiftedTape pref.length (pref ++ encTok d ++ rem.flatMap encTok), 4⟩
            ⟨shiftedTape (pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]).length
              ((pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]) ++ rem.flatMap encTok), 4⟩ := by
          rcases d with ⟨_ | _ | _ | k, hk⟩
          · exact inputTM_decode_pair 4 5 4 .zero .zero (tok6 3) (by decide) (by decide)
              (by simp [inputTM, hemb_blank .zero]) (by simp [inputTM]) pref (rem.flatMap encTok)
          · exact inputTM_decode_pair 4 5 4 .zero .one (tok6 4) (by decide) (by decide)
              (by simp [inputTM, hemb_blank .zero]) (by simp [inputTM, hemb_ne.symm]) pref
              (rem.flatMap encTok)
          · exact inputTM_decode_pair 4 6 4 .one .zero (tok6 5) (by decide) (by decide)
              (by simp [inputTM, hemb_blank .one, hemb_ne.symm]) (by simp [inputTM]) pref
              (rem.flatMap encTok)
          · omega
        have hres : TMReaches inputTM
            ⟨shiftedTape pref.length (pref ++ encTok d ++ rem.flatMap encTok), 4⟩
            ⟨shiftedTape ((pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]) ++
              (rem.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩)).flatMap (fun x ↦ [.mark, x])).length
              ((pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]) ++
              (rem.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩)).flatMap (fun x ↦ [.mark, x])), 4⟩ :=
          hstep2.trans (ih (pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]))
        have heq_l : pref ++ encTok d ++ rem.flatMap encTok =
            pref ++ List.flatMap encTok (d :: rem) := List.append_assoc _ _ _
        have heq_r : (pref ++ [.mark, tok6 ⟨d.1 + 3, by omega⟩]) ++
            (rem.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩)).flatMap (fun x ↦ [.mark, x]) =
            pref ++ List.flatMap (fun x ↦ [.mark, x])
              (List.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩) (d :: rem)) := by
          simp [List.append_assoc]
        rwa [heq_l, heq_r] at hres
    have hpass1 : TMReaches inputTM
        ⟨tapeOfWord .blank (encTok d₀ ++ ds.flatMap encTok), 0⟩
        ⟨shiftedTape w_dec.length w_dec, 4⟩ := by
      have h0 : tapeOfWord .blank (encTok d₀ ++ ds.flatMap encTok) =
          shiftedTape ([] : List GammaR).length ([] ++ encTok d₀ ++ ds.flatMap encTok) := by
        simp [shiftedTape_zero]
      rw [h0]
      have ht := hpass1_tail [.mark, tok6 ⟨d₀.1, by omega⟩] ds; dsimp only at ht
      have hw : [.mark, tok6 ⟨d₀.1, by omega⟩] ++
          (ds.map (fun d ↦ tok6 ⟨d.1 + 3, by omega⟩)).flatMap (fun x ↦ [.mark, x]) = w_dec := by
        simp [w_dec, hxs_def]
      rw [hw] at ht; exact hhead_step.trans ht
    have hgoHome : TMReaches inputTM ⟨shiftedTape w_dec.length w_dec, 4⟩
        ⟨shiftedTape 0 w_dec, 8⟩ := by
      have hs1 := tmStep_left_at_end inputTM (q := 4) (by decide) w_dec rfl
      have hsub1 : (w_dec.length : ℤ) - 1 = ((w_dec.length - 1 : ℕ) : ℤ) := by
        have : 1 ≤ w_dec.length := by rw [hw_dec_len, hxs_def]; simp; omega
        omega
      rw [hsub1] at hs1
      have hwalk := walk_left_shifted inputTM 7 (by decide) (fun s ↦ decide (s ≠ .blank))
        (fun s hs ↦ by simp at hs; simp [inputTM, hs]) w_dec 0 (w_dec.length - 1)
        (Nat.zero_le _) (by rw [hw_dec_len, hxs_def]; simp)
        (fun k hk _ _ ↦ by simp [hw_dec_ne_blank k hk])
      have hw0 : w_dec[0]'(by rw [hw_dec_len, hxs_def]; simp) = .mark := by
        simp [w_dec, hxs_def]
      have hs2 := tmStep_left_at inputTM (q := 7) (by decide) w_dec 0
        (by rw [hw_dec_len, hxs_def]; simp) (q' := 7) (s' := .mark) (by rw [hw0]; rfl)
      rw [← hw0, List.set_getElem_self] at hs2
      have hs3 : TMReaches inputTM ⟨shiftedTape ((0 : ℕ) - 1) w_dec, 7⟩
          ⟨shiftedTape 0 w_dec, 8⟩ := by
        simpa using tmStep_right_from_neg1 inputTM (q := 7) (by decide) w_dec rfl
      exact hs1.trans (hwalk.trans (hs2.trans hs3))
    let compactTape : ℕ → List GammaR := fun j ↦
      xs.take j ++ List.replicate j .mark ++ (xs.drop j).flatMap fun x ↦ [.mark, x]
    have hcompact_step : ∀ j (hj : j < xs.length),
        TMReaches inputTM ⟨shiftedTape j (compactTape j), 8⟩
          ⟨shiftedTape (j + 1) (compactTape (j + 1)), 8⟩ := by
      intro j hj
      obtain ⟨i, hi⟩ := hxs_tok j hj
      have hdrop : xs.drop j = tok6 i :: xs.drop (j + 1) := by
        rw [← List.cons_getElem_drop_succ (h := hj), hi]
      have hlen1_raw : (xs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
      have htake_succ : xs.take (j + 1) = xs.take j ++ [tok6 i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, hi]; simp
      generalize hp : xs.take j = pref at hlen1_raw htake_succ
      let tail := (xs.drop (j + 1)).flatMap fun x ↦ [.mark, x]
      have hct : compactTape j =
          pref ++ [] ++ (.mark :: (List.replicate j .mark ++ [tok6 i] ++ tail)) := by
        have hrep_shift : ∀ (n : ℕ) (l : List GammaR),
            List.replicate n GammaR.mark ++ (.mark :: l) =
              .mark :: (List.replicate n .mark ++ l) := by
          intro n l; induction n with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
        dsimp only [compactTape, tail]
        rw [hp, hdrop]
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
        exact congrArg (pref ++ ·) (hrep_shift j (tok6 i :: tail))
      have hj_lt : j < (compactTape j).length := by rw [hct]; simp [hlen1_raw]
      have hct_j : (compactTape j)[j]'hj_lt = .mark := by
        have h := list_getElem_mid pref [] (List.replicate j .mark ++ [tok6 i] ++ tail) .mark
        simp only [hlen1_raw, List.length_nil, Nat.add_zero] at h
        simpa [hct] using h
      have hs1 := tmStep_right_at inputTM (q := 8) (by decide) (compactTape j) j hj_lt
        (q' := 9) (s' := .blank) (by rw [hct_j]; rfl)
      let w1 : List GammaR :=
        pref ++ (.blank :: List.replicate j .mark) ++ (tok6 i :: tail)
      have hset1 : (compactTape j).set j .blank = w1 := by
        have h := list_set_mid pref [] (List.replicate j .mark ++ [tok6 i] ++ tail) .mark .blank
        simp only [hlen1_raw, List.length_nil, Nat.add_zero] at h
        simpa [hct, w1, List.append_assoc] using h
      rw [hset1] at hs1
      have hwalk_r := walk_right_shifted inputTM 9 (by decide) (fun s ↦ s == .mark)
        (fun s hs ↦ by rw [beq_iff_eq.mp hs]; rfl) w1 (j + 1) (2 * j + 1)
        (by omega) (by simp [w1, hlen1_raw]; omega)
        (fun k hk hk1 hk2 ↦ by
          simp only [w1, List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          obtain ⟨d, hd⟩ : ∃ d, k - pref.length = d + 1 := ⟨k - j - 1, by omega⟩
          rw [List.getElem_append_left (by simp [hlen1_raw]; omega)]
          simp only [hd, List.getElem_cons_succ, List.getElem_replicate, beq_self_eq_true])
      have h2j_lt : 2 * j + 1 < w1.length := by simp [w1, hlen1_raw]; omega
      have hw1_tok : w1[2 * j + 1]'h2j_lt = tok6 i := by
        have h := list_getElem_mid pref (.blank :: List.replicate j .mark) tail (tok6 i)
        have hlen_ab :
            pref.length + (GammaR.blank :: List.replicate j .mark).length = 2 * j + 1 := by
          simp [hlen1_raw]; omega
        simp only [hlen_ab] at h
        simpa [w1] using h
      have hd2 : inputTM.delta 9 w1[2 * j + 1] = some (⟨10 + i.1, by omega⟩, .mark, .left) := by
        rw [hw1_tok]
        change (if tok6 i = GammaR.mark then some ((9 : Fin 19), GammaR.mark, HeadMove.right)
          else if tok6 i = GammaR.blank then some (16, GammaR.blank, HeadMove.left)
          else (tok6Idx (tok6 i)).map fun idx : Fin 6 ↦
            ((⟨10 + idx.1, by omega⟩ : Fin 19), GammaR.mark, HeadMove.left)) = _
        rw [ite_eq_right (fun h ↦ absurd h (tok6_ne_mark i)),
          ite_eq_right (fun h ↦ absurd h (tok6_ne_blank i)), tok6Idx_tok6]
        rfl
      have hs2 := tmStep_left_at inputTM (q := 9) (by decide) w1 (2 * j + 1) h2j_lt hd2
      let w2 : List GammaR :=
        pref ++ (.blank :: (List.replicate (j + 1) .mark ++ tail))
      have hset2 : w1.set (2 * j + 1) .mark = w2 := by
        have h := list_set_mid pref (.blank :: List.replicate j .mark) tail (tok6 i) .mark
        have hlen_ab :
            pref.length + (GammaR.blank :: List.replicate j .mark).length = 2 * j + 1 := by
          simp [hlen1_raw]; omega
        simp only [hlen_ab] at h
        simpa [w1, w2, List.replicate_succ', List.append_assoc] using h
      have hsub2 : ((2 * j + 1 : ℕ) : ℤ) - 1 = ((2 * j : ℕ) : ℤ) := by omega
      rw [hset2, hsub2] at hs2
      let qCarry : Fin 19 := ⟨10 + i.1, by omega⟩
      have hqCarry_ne : qCarry ∉ inputTM.accept := by
        intro h; simp only [qCarry, inputTM, Finset.mem_singleton, Fin.ext_iff] at h; omega
      have hqCarry_delta : ∀ s, inputTM.delta qCarry s =
          if s = .mark then some (qCarry, .mark, .left)
          else if s = .blank then some (8, tok6 i, .right) else none := by
        intro s
        rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> first | rfl | omega
      have hwalk_l := walk_left_shifted inputTM qCarry hqCarry_ne (fun s ↦ s == .mark)
        (fun s hs ↦ by rw [beq_iff_eq.mp hs]; simp [hqCarry_delta])
        w2 j (2 * j) (by omega) (by simp [w2, hlen1_raw]; omega)
        (fun k hk hk1 hk2 ↦ by
          simp only [w2]
          rw [List.getElem_append_right (by omega)]
          obtain ⟨d, hd⟩ : ∃ d, k - pref.length = d + 1 := ⟨k - j - 1, by omega⟩
          simp only [hd, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp; omega)]
          simp)
      have hj_w2 : j < w2.length := by simp [w2, hlen1_raw]
      have hw2_j : w2[j]'hj_w2 = .blank := by
        have h := list_getElem_mid pref [] (List.replicate (j + 1) .mark ++ tail) .blank
        simp only [hlen1_raw, List.length_nil, Nat.add_zero] at h
        simpa [w2] using h
      have hs3 := tmStep_right_at inputTM hqCarry_ne w2 j hj_w2 (q' := 8) (s' := tok6 i)
        (by rw [hw2_j, hqCarry_delta]; simp)
      have hset3 : w2.set j (tok6 i) = compactTape (j + 1) := by
        have h := list_set_mid pref [] (List.replicate (j + 1) .mark ++ tail) .blank (tok6 i)
        simp only [hlen1_raw, List.length_nil, Nat.add_zero] at h
        simpa [w2, compactTape, htake_succ, tail, List.append_assoc] using h
      rw [hset3] at hs3
      exact hs1.trans (hwalk_r.trans (hs2.trans (hwalk_l.trans hs3)))
    have hcompact : TMReaches inputTM ⟨shiftedTape 0 w_dec, 8⟩
        ⟨shiftedTape xs.length (xs ++ List.replicate xs.length .mark), 8⟩ := by
      have hloop : ∀ k (hk : k ≤ xs.length),
          TMReaches inputTM ⟨shiftedTape 0 (compactTape 0), 8⟩
            ⟨shiftedTape k (compactTape k), 8⟩ := by
        intro k; induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih => intro hk; exact (ih (Nat.le_of_lt hk)).trans (hcompact_step k hk)
      have h0 : compactTape 0 = w_dec := by simp [compactTape, w_dec]
      have hend : compactTape xs.length = xs ++ List.replicate xs.length .mark := by
        simp [compactTape]
      simpa [h0, hend] using hloop xs.length le_rfl
    obtain ⟨m, hm_len⟩ : ∃ m, xs.length = m + 1 := ⟨xs.length - 1, by rw [hxs_def]; simp⟩
    have hcleanup : TMReaches inputTM
        ⟨shiftedTape xs.length (xs ++ List.replicate xs.length .mark), 8⟩
        ⟨tapeOfWord .blank xs, 18⟩ := by
      rw [hm_len]
      let wc0 := xs ++ List.replicate (m + 1) .mark
      have hwc0 : wc0[m + 1]'(by simp [wc0, hm_len]) = .mark := by
        simp [wc0, List.getElem_append_right (by omega : xs.length ≤ m + 1)]
      have hs1 := tmStep_right_at inputTM (q := 8) (by decide) wc0 (m + 1)
        (by simp [wc0, hm_len]) (by rw [hwc0]; rfl)
      let wc1 : List GammaR := xs ++ .blank :: List.replicate m .mark
      have hset1 : wc0.set (m + 1) .blank = wc1 := by
        simp only [wc0, wc1, List.set_append_right _ _ (by omega : xs.length ≤ m + 1),
          hm_len, Nat.sub_self, List.replicate_succ, List.set_cons_zero]
      rw [hset1] at hs1
      have hwalk_r := walk_right_shifted inputTM 9 (by decide) (fun s ↦ s == .mark)
        (fun s hs ↦ by rw [beq_iff_eq.mp hs]; rfl) wc1 (m + 2) (2 * m + 2)
        (by omega) (by simp [wc1, hm_len]; omega)
        (fun k hk hk1 hk2 ↦ by
          simp only [wc1]; rw [List.getElem_append_right (by omega)]
          obtain ⟨d, hd⟩ : ∃ d, k - xs.length = d + 1 := ⟨k - xs.length - 1, by omega⟩
          simp only [hd, List.getElem_cons_succ, List.getElem_replicate, beq_self_eq_true])
      have hwc1_len : wc1.length = 2 * m + 2 := by simp [wc1, hm_len]; omega
      have hs2 := tmStep_left_at_end inputTM (q := 9) (by decide) wc1 rfl
      rw [hwc1_len] at hs2
      have hsub2 : ((2 * m + 2 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) := by omega
      rw [hsub2] at hs2
      have herase := inputTM_erase_marks (xs ++ [GammaR.blank]) (by simp) m
      have herase_len1 : ((xs ++ [GammaR.blank]).length : ℤ) - 1 + (m : ℤ) =
          ((2 * m + 1 : ℕ) : ℤ) := by simp [hm_len]; omega
      have herase_len2 : ((xs ++ [GammaR.blank]).length : ℤ) - 1 =
          ((m + 1 : ℕ) : ℤ) := by simp [hm_len]
      have herase_w1 : (xs ++ [GammaR.blank]) ++ List.replicate m .mark = wc1 := by simp [wc1]
      have herase_w2 : (xs ++ [GammaR.blank]) ++ List.replicate m .blank =
          xs ++ List.replicate (m + 1) .blank := by simp [List.replicate_succ, List.append_assoc]
      rw [herase_len1, herase_len2, herase_w1, herase_w2] at herase
      let wc2 := xs ++ List.replicate (m + 1) .blank
      have hwc2 : wc2[m + 1]'(by simp [wc2, hm_len]) = .blank := by
        simp [wc2, List.getElem_append_right (by omega : xs.length ≤ m + 1)]
      have hs3 := tmStep_left_at inputTM (q := 16) (by decide) wc2 (m + 1)
        (by simp [wc2, hm_len]) (by rw [hwc2]; rfl)
      have hset3 : wc2.set (m + 1) .blank = wc2 := by
        simp only [wc2, List.set_append_right _ _ (by omega : xs.length ≤ m + 1),
          hm_len, Nat.sub_self, List.replicate_succ, List.set_cons_zero]
      have hsub3 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hset3, hsub3] at hs3
      dsimp only [wc2] at hs3
      rw [shiftedTape_append_blanks (m : ℤ) xs (m + 1)] at hs3
      have hwalk_l := walk_left_shifted inputTM 17 (by decide) (fun s ↦ decide (s ≠ .blank))
        (fun s hs ↦ by simp at hs; simp [inputTM, hs]) xs 0 m (Nat.zero_le _) (by omega)
        (fun k hk _ _ ↦ by obtain ⟨i, hi⟩ := hxs_tok k hk; simp [hi, tok6_ne_blank i])
      obtain ⟨i₀, hi₀⟩ := hxs_tok 0 (by omega)
      have hs4 := tmStep_left_at inputTM (q := 17) (by decide) xs 0 (by omega) (q' := 17)
        (s' := tok6 i₀) (by rw [hi₀]; simp [inputTM, tok6_ne_blank i₀])
      rw [← hi₀, List.set_getElem_self] at hs4
      have hs5 : TMReaches inputTM ⟨shiftedTape ((0 : ℕ) - 1) xs, 17⟩
          ⟨tapeOfWord .blank xs, 18⟩ := by
        simpa [shiftedTape_zero] using tmStep_right_from_neg1 inputTM (q := 17) (by decide) xs rfl
      exact hs1.trans (hwalk_r.trans (hs2.trans (herase.trans (hs3.trans
        (hwalk_l.trans (hs4.trans hs5))))))
    exact hpass1.trans (hgoHome.trans (hcompact.trans hcleanup))

end Simulation

end Papers.arxiv_2511_01414
