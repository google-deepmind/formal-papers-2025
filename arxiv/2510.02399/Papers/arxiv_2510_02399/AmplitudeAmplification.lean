module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02399.AmplitudeAmplificationCore
public import Papers.arxiv_2510_02399.SelectFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification (`QSearch`, Theorem `thm:amplitude_amplification`)

This module constructs the 6-slot (`2` unamplified + `4` amplified) gate-level quantum amplitude
amplification circuit `qsearchCircuit` and proves Theorem `thm:amplitude_amplification`
(Brassard–Høyer–Mosca–Tapp 2002; `main.tex:406-420`) unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2510_02399.qsearchCircuit`: 6-slot (`2` unamplified + `4` random-iteration
  amplified) quantum amplitude amplification circuit with reversible first-match selector.

## Main results

- `Papers.arxiv_2510_02399.measureProb_qsearchCircuit`: exact success probability
  $1 - (1 - a)^2 (1 - p_{\text{trial}})^4$, zero false-positive soundness, and sub-event scaling
  bound $(2 + 16 (2^p)^2) \Pr_0[E]$.
- `Papers.arxiv_2510_02399.amplitudeAmplification`: Theorem `thm:amplitude_amplification`
  (`main.tex:406-420`) with exact $O(\sqrt{T})$ calls to $\mathcal{A}$, $\mathcal{A}^{-1}$,
  and oracle $\chi$, exact probability $0$ when $a = 0$, and probability $> 8/9 \ge 2/3$ when
  $T \ge 1/a$.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Finset Real

/-! ### 6-slot `qsearchCircuit` and Theorem `thm:amplitude_amplification` -/

/-- Total qubit width of the 6-slot QSearch circuit (`2` unamplified + `4` amplified slots,
`6` slot flags, `m`-bit output register, `1` output flag, `1` selector bit, `7` MCX ancillas). -/
@[expose] def qsearchWidth (p m ancChi : ℕ) : ℕ :=
  2 * m + 4 * trialWidth p m ancChi + 6 + m + 1 + 1 + 7

/-- Wire embedding for slot `s : Fin 6` output register `Fin m ↪ Fin (qsearchWidth p m ancChi)`. -/
@[expose] def qsearchSlotOut (p m ancChi : ℕ) (s : Fin 6) :
    Fin m ↪ Fin (qsearchWidth p m ancChi) :=
  match hsval : s.val with
  | 0 => blockEmb 0 (by unfold qsearchWidth; omega)
  | 1 => blockEmb m (by unfold qsearchWidth; omega)
  | k + 2 =>
    (trialRegA p m ancChi).trans
      (blockEmb (2 * m + k * trialWidth p m ancChi) (by
        have hs : s.val < 6 := s.isLt
        have hk : k + 1 ≤ 4 := by omega
        unfold qsearchWidth; nlinarith))

/-- Wire embedding for the `6` slot flag qubits. -/
@[expose] def qsearchSlotFlag (p m ancChi : ℕ) : Fin 6 ↪ Fin (qsearchWidth p m ancChi) :=
  blockEmb (2 * m + 4 * trialWidth p m ancChi) (by unfold qsearchWidth; omega)

/-- Wire index of the `s`-th slot flag qubit in `qsearchCircuit`. -/
theorem qsearchSlotFlag_apply_val (p m ancChi : ℕ) (s : Fin 6) :
    (qsearchSlotFlag p m ancChi s).val = s.val + (2 * m + 4 * trialWidth p m ancChi) := by
  simp [qsearchSlotFlag]

/-- Wire embedding for the `m`-bit output register `o` of `qsearchCircuit`. -/
@[expose] def qsearchOutReg (p m ancChi : ℕ) : Fin m ↪ Fin (qsearchWidth p m ancChi) :=
  blockEmb (2 * m + 4 * trialWidth p m ancChi + 6) (by unfold qsearchWidth; omega)

/-- Wire index of the output success flag `f` of `qsearchCircuit`. -/
@[expose] def qsearchOutFlag (p m ancChi : ℕ) : Fin (qsearchWidth p m ancChi) :=
  ⟨2 * m + 4 * trialWidth p m ancChi + 6 + m, by unfold qsearchWidth; omega⟩

/-- Wire index of the selector workspace bit `winBit`. -/
private def qsearchWinBit (p m ancChi : ℕ) : Fin (qsearchWidth p m ancChi) :=
  ⟨2 * m + 4 * trialWidth p m ancChi + 6 + m + 1, by unfold qsearchWidth; omega⟩

/-- Wire embedding of the `7` MCX ancilla qubits of the 6-slot selector. -/
private def qsearchMcxAnc (p m ancChi : ℕ) : Fin 7 ↪ Fin (qsearchWidth p m ancChi) :=
  blockEmb (2 * m + 4 * trialWidth p m ancChi + 6 + m + 2) (by unfold qsearchWidth; omega)

/-- Wire embedding for the `j`-th amplified trial block (`j : Fin 4`). -/
@[expose] def qsearchAmpBlock (p m ancChi : ℕ) (j : Fin 4) :
    Fin (trialWidth p m ancChi) ↪ Fin (qsearchWidth p m ancChi) :=
  blockEmb (2 * m + j.val * trialWidth p m ancChi) (by
    have hj : j.val + 1 ≤ 4 := j.isLt
    unfold qsearchWidth; nlinarith)

/-- Every wire of `qsearchSlotOut p m ancChi s` lies strictly before the slot flag register. -/
theorem qsearchSlotOut_val_lt (p m ancChi : ℕ) (s : Fin 6) (i : Fin m) :
    (qsearchSlotOut p m ancChi s i).val < 2 * m + 4 * trialWidth p m ancChi := by
  have hi : p + i.val < trialWidth p m ancChi := by rw [trialWidth_eq_add]; omega
  fin_cases s <;>
    simp only [qsearchSlotOut, Function.Embedding.trans_apply, blockEmb_apply_val,
      trialRegA_apply_val] <;>
    omega

private noncomputable def qsearchStage3 (p m ancChi : ℕ) : Circuit (qsearchWidth p m ancChi) :=
  selectFirstCircuit (qsearchSlotOut p m ancChi) (qsearchSlotFlag p m ancChi)
    (qsearchOutReg p m ancChi) (qsearchOutFlag p m ancChi)
    (qsearchWinBit p m ancChi) (qsearchMcxAnc p m ancChi)
    (fun a i j h ↦ by
      have hlt := qsearchSlotOut_val_lt p m ancChi a i
      have := congrArg Fin.val h; simp [qsearchOutReg] at this; omega)
    (fun a i h ↦ by
      have hlt := qsearchSlotOut_val_lt p m ancChi a i
      have := congrArg Fin.val h; simp [qsearchWinBit] at this; omega)
    (fun a h ↦ by
      have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchWinBit] at this; omega)
    (fun a b h ↦ by
      have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchMcxAnc] at this; omega)
    (fun i h ↦ by have := congrArg Fin.val h; simp [qsearchOutReg, qsearchWinBit] at this; omega)
    (by intro h; have := congrArg Fin.val h; simp [qsearchOutFlag, qsearchWinBit] at this)
    (fun b h ↦ by have := congrArg Fin.val h; simp [qsearchWinBit, qsearchMcxAnc] at this; omega)

/-- Full 6-slot QSearch quantum circuit (`2` unamplified copies of `A` + `4` random-iteration
amplified trials + `flagAt` computation + 6-slot reversible first-match selector). -/
noncomputable def qsearchCircuit {p m ancChi : ℕ} (A : Circuit m)
    (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (flagAt : Fin 6 → Circuit (qsearchWidth p m ancChi)) :
    Circuit (qsearchWidth p m ancChi) :=
  let trial := qsearchTrialCircuit A ctrlSchiAt
  let stage1 : Circuit (qsearchWidth p m ancChi) :=
    A.mapWires (blockEmb 0 (by unfold qsearchWidth; omega)) ++
    A.mapWires (blockEmb m (by unfold qsearchWidth; omega)) ++
    (List.finRange 4).flatMap fun j ↦ trial.mapWires (qsearchAmpBlock p m ancChi j)
  let stage2 : Circuit (qsearchWidth p m ancChi) :=
    (List.finRange 6).flatMap flagAt
  stage1 ++ stage2 ++ qsearchStage3 p m ancChi

/-- Gate count bound for `qsearchCircuit`. -/
theorem length_qsearchCircuit_le {p m ancChi sChi sFlag : ℕ} (A : Circuit m)
    (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (flagAt : Fin 6 → Circuit (qsearchWidth p m ancChi))
    (hsChi : ∀ r, (ctrlSchiAt r).length = sChi)
    (hsFlag : ∀ s, (flagAt s).length ≤ sFlag) :
    (qsearchCircuit A ctrlSchiAt flagAt).length ≤
      2 * A.length +
        4 * (p + A.length + (2 ^ p - 1) * (sChi + 2 * A.length + 4 * m + 2)) +
        6 * sFlag + 6 * (m + 55) := by
  unfold qsearchCircuit
  simp only [List.length_append, length_mapWires, List.length_flatMap]
  have hamp :
      ((List.finRange 4).map fun _ ↦ (qsearchTrialCircuit A ctrlSchiAt).length).sum =
      4 * (p + A.length + (2 ^ p - 1) * (sChi + 2 * A.length + 4 * m + 2)) := by
    rw [length_qsearchTrialCircuit A ctrlSchiAt hsChi]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have hfl : ((List.finRange 6).map fun s ↦ (flagAt s).length).sum ≤ 6 * sFlag := by
    have hle := List.sum_le_sum (l := List.finRange 6)
      (f := fun s ↦ (flagAt s).length) (g := fun _ ↦ sFlag) (fun s _ ↦ hsFlag s)
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hle ⊢
    omega
  rw [hamp]
  have hsel : (qsearchStage3 p m ancChi).length ≤ 6 * (m + 8 * 6 + 7) :=
    length_selectFirstCircuit_le _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private theorem isOver_qsearchStage3 (p m ancChi : ℕ) :
    (qsearchStage3 p m ancChi).IsOver ElementaryGateSet :=
  isOver_selectFirstCircuit _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Structured `QueryOp` representation of `qsearchCircuit` parameterized by `Aops`, `invTag`,
`ctrlSchiOps`, and `flagOps`. -/
noncomputable def qsearchOps {p m ancChi : ℕ} {Tag : Type*}
    (Aops : List (QueryOp m Tag)) (invTag : Tag → Tag)
    (ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag))
    (flagOps : Fin 6 → List (QueryOp (qsearchWidth p m ancChi) Tag)) :
    List (QueryOp (qsearchWidth p m ancChi) Tag) :=
  let trial := qsearchTrialOps Aops invTag ctrlSchiOps
  let stage1 :=
    QueryOp.mapWires (blockEmb 0 (by unfold qsearchWidth; omega)) Aops ++
    QueryOp.mapWires (blockEmb m (by unfold qsearchWidth; omega)) Aops ++
    (List.finRange 4).flatMap fun j ↦ QueryOp.mapWires (qsearchAmpBlock p m ancChi j) trial
  let stage2 := (List.finRange 6).flatMap flagOps
  stage1 ++ stage2 ++ QueryOp.ofElemCircuit (qsearchStage3 p m ancChi)

theorem toCircuit_qsearchOps {p m ancChi : ℕ} {Tag : Type*}
    {A : Circuit m} {Aops : List (QueryOp m Tag)} (hA : QueryOp.toCircuit Aops = A)
    (invTag : Tag → Tag)
    {ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi)}
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ r, QueryOp.toCircuit (ctrlSchiOps r) = ctrlSchiAt r)
    {flagAt : Fin 6 → Circuit (qsearchWidth p m ancChi)}
    {flagOps : Fin 6 → List (QueryOp (qsearchWidth p m ancChi) Tag)}
    (hflag : ∀ s, QueryOp.toCircuit (flagOps s) = flagAt s) :
    QueryOp.toCircuit (qsearchOps Aops invTag ctrlSchiOps flagOps) =
      qsearchCircuit A ctrlSchiAt flagAt := by
  unfold qsearchOps qsearchCircuit
  simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_mapWires, hA,
    QueryOp.toCircuit_flatMap, toCircuit_qsearchTrialOps hA invTag hSchi, hflag,
    QueryOp.toCircuit_ofElemCircuit]

theorem allElemOver_qsearchOps {p m ancChi : ℕ} {Tag : Type*}
    {Aops : List (QueryOp m Tag)} (hA : QueryOp.AllElemOver ElementaryGateSet Aops)
    (invTag : Tag → Tag)
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ r, QueryOp.AllElemOver ElementaryGateSet (ctrlSchiOps r))
    {flagOps : Fin 6 → List (QueryOp (qsearchWidth p m ancChi) Tag)}
    (hflag : ∀ s, QueryOp.AllElemOver ElementaryGateSet (flagOps s)) :
    QueryOp.AllElemOver ElementaryGateSet (qsearchOps Aops invTag ctrlSchiOps flagOps) := by
  unfold qsearchOps
  simp only [QueryOp.allElemOver_append, QueryOp.allElemOver_flatMap]
  refine ⟨⟨⟨⟨QueryOp.allElemOver_mapWires _ hA, QueryOp.allElemOver_mapWires _ hA⟩,
    fun j _ ↦ QueryOp.allElemOver_mapWires _ (allElemOver_qsearchTrialOps hA invTag hSchi)⟩,
    fun s _ ↦ hflag s⟩, QueryOp.allElemOver_ofElemCircuit (isOver_qsearchStage3 p m ancChi)⟩

theorem allCallsSat_qsearchOps {p m ancChi : ℕ} {Tag : Type*}
    {Aops : List (QueryOp m Tag)}
    {P : Tag → Circuit (qsearchWidth p m ancChi) → Prop}
    {P_A : Tag → Circuit m → Prop} (invTag : Tag → Tag)
    (hPA : ∀ (e : Fin m ↪ Fin (qsearchWidth p m ancChi)) t C,
      P_A t C → P t (C.mapWires e))
    (hPAInv : ∀ (e : Fin m ↪ Fin (qsearchWidth p m ancChi)) t C,
      P_A t C → P (invTag t) ((circuitInv C).mapWires e))
    (hA : QueryOp.AllCallsSat P_A Aops)
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ (r : Fin p) (j : Fin 4),
      QueryOp.AllCallsSat (fun t C ↦ P t (C.mapWires (qsearchAmpBlock p m ancChi j)))
        (ctrlSchiOps r))
    {flagOps : Fin 6 → List (QueryOp (qsearchWidth p m ancChi) Tag)}
    (hflag : ∀ s, QueryOp.AllCallsSat P (flagOps s)) :
    QueryOp.AllCallsSat P (qsearchOps Aops invTag ctrlSchiOps flagOps) := by
  unfold qsearchOps
  simp only [QueryOp.allCallsSat_append, QueryOp.allCallsSat_flatMap]
  refine ⟨⟨⟨⟨QueryOp.allCallsSat_mapWires _ (hPA _) hA,
    QueryOp.allCallsSat_mapWires _ (hPA _) hA⟩,
    fun j _ ↦ ?_⟩, fun s _ ↦ hflag s⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩
  refine QueryOp.allCallsSat_mapWires (qsearchAmpBlock p m ancChi j) (fun _ _ h ↦ h) ?_
  refine allCallsSat_qsearchTrialOps invTag (fun t C ht ↦ ?_) (fun t C ht ↦ ?_) hA
    (fun r ↦ hSchi r j)
  · rw [mapWires_mapWires]; exact hPA _ t C ht
  · rw [mapWires_mapWires]; exact hPAInv _ t C ht

theorem callCountPred_qsearchOps {p m ancChi : ℕ} {Tag : Type*}
    (pred : Tag → Bool) (Aops : List (QueryOp m Tag)) (invTag : Tag → Tag)
    (ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag))
    (flagOps : Fin 6 → List (QueryOp (qsearchWidth p m ancChi) Tag))
    {sChi sFlag : ℕ}
    (hsChi : ∀ r, QueryOp.callCountPred pred (ctrlSchiOps r) = sChi)
    (hsFlag : ∀ s, QueryOp.callCountPred pred (flagOps s) = sFlag) :
    QueryOp.callCountPred pred (qsearchOps Aops invTag ctrlSchiOps flagOps) =
      2 * QueryOp.callCountPred pred Aops +
        4 * (QueryOp.callCountPred pred Aops +
          (2 ^ p - 1) * (sChi + QueryOp.callCountPred (fun t ↦ pred (invTag t)) Aops +
            QueryOp.callCountPred pred Aops)) +
        6 * sFlag := by
  unfold qsearchOps
  simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_mapWires,
    QueryOp.callCountPred_ofElemCircuit, add_zero, QueryOp.callCountPred_flatMap,
    callCountPred_qsearchTrialOps pred Aops invTag ctrlSchiOps hsChi]
  have h1 :
      ((List.finRange 4).map fun _ ↦
        QueryOp.callCountPred pred Aops +
          (2 ^ p - 1) * (sChi + QueryOp.callCountPred (fun t ↦ pred (invTag t)) Aops +
            QueryOp.callCountPred pred Aops)).sum =
      4 * (QueryOp.callCountPred pred Aops +
        (2 ^ p - 1) * (sChi + QueryOp.callCountPred (fun t ↦ pred (invTag t)) Aops +
          QueryOp.callCountPred pred Aops)) := by
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  have h2 : ((List.finRange 6).map fun s ↦ QueryOp.callCountPred pred (flagOps s)).sum =
      6 * sFlag := by
    have hmap : ((List.finRange 6).map fun s ↦ QueryOp.callCountPred pred (flagOps s)) =
        (List.finRange 6).map fun _ ↦ sFlag := List.map_congr_left fun s _ ↦ hsFlag s
    rw [hmap]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  rw [h1, h2]
  omega

/-- Product-of-amplitudes lemma for 6 independent circuits on disjoint blocks followed by a
classical flag+selector bijection: gives exact success probability `1 - (1 - a)^2 (1 - P_trial)^4`,
exact soundness (`outFlag = true → χ(outReg) = true`), and sub-event union bound
`≤ 2 * Pr_A[E] + 4 * Pr_trial[E]`. -/
theorem measureProb_qsearchCircuit {p m ancChi : ℕ} (A : Circuit m)
    (χ : (Fin m → Bool) → Bool) (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (flagAt : Fin 6 → Circuit (qsearchWidth p m ancChi))
    (hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi)))))
    (hflag : ∀ (s : Fin 6) (x : Fin (qsearchWidth p m ancChi) → Bool),
      x (qsearchSlotFlag p m ancChi s) = false →
      Circuit.eval (flagAt s) (ket x) =
        ket (Function.update x (qsearchSlotFlag p m ancChi s)
          (χ (x ∘ qsearchSlotOut p m ancChi s)))) :
    let W := qsearchWidth p m ancChi
    let ψ := Circuit.run (qsearchCircuit A ctrlSchiAt flagAt) (zeroBits W)
    let a := measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ)
    let pt := measureProb
      (Circuit.run (qsearchTrialCircuit A ctrlSchiAt) (zeroBits (trialWidth p m ancChi)))
      (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ goodSet χ)
    measureProb ψ (univ.filter fun y ↦ y (qsearchOutFlag p m ancChi) = true) =
        1 - (1 - a) ^ 2 * (1 - pt) ^ 4 ∧
    measureProb ψ (univ.filter fun y ↦
        y (qsearchOutFlag p m ancChi) = true ∧ χ (y ∘ qsearchOutReg p m ancChi) = false) = 0 ∧
    ∀ E : Finset (Fin m → Bool), E ⊆ goodSet χ →
      measureProb ψ (univ.filter fun y ↦
          y (qsearchOutFlag p m ancChi) = true ∧ y ∘ qsearchOutReg p m ancChi ∈ E) ≤
        (2 + 16 * (2 ^ p : ℝ) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E := by
  intro W ψ a pt
  let wT := trialWidth p m ancChi
  let trial := qsearchTrialCircuit A ctrlSchiAt
  let b0 : Fin m ↪ Fin W := blockEmb 0 (by unfold W qsearchWidth; omega)
  let b1 : Fin m ↪ Fin W := blockEmb m (by unfold W qsearchWidth; omega)
  let bA : Fin 4 → Fin wT ↪ Fin W := qsearchAmpBlock p m ancChi
  -- Helper: split a basis state `z` of the first `2m + 4 wT` qubits from `(z0, z1, t0, t1, t2, t3)`
  let pack6 : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) → (Fin W → Bool) :=
    fun ⟨z0, z1, ts⟩ q ↦
      if h0 : q.val < m then z0 ⟨q.val, h0⟩
      else if h1 : q.val < 2 * m then z1 ⟨q.val - m, by omega⟩
      else if h2 : q.val < 2 * m + 4 * wT then
        if hw : 0 < wT then
          ts ⟨(q.val - 2 * m) / wT, Nat.div_lt_of_lt_mul (by omega)⟩
            ⟨(q.val - 2 * m) % wT, Nat.mod_lt _ hw⟩
        else false
      else false
  have hpack6_b0 (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
      pack6 u ∘ b0 = u.1 := by
    ext i; simp [pack6, b0, i.isLt]
  have hpack6_b1 (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
      pack6 u ∘ b1 = u.2.1 := by
    ext i
    have h1 : ¬(i.val + m < m) := by omega
    have h2 : i.val + m < 2 * m := by omega
    simp only [Function.comp_apply, pack6, b1, blockEmb_apply_val, h1, h2, ↓reduceDIte,
      Nat.add_sub_cancel]
  have hpack6_bA (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) (j : Fin 4) :
      pack6 u ∘ bA j = u.2.2 j := by
    ext i
    have hw : 0 < wT := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have h1 : ¬(i.val + (2 * m + j.val * wT) < m) := by omega
    have h2 : ¬(i.val + (2 * m + j.val * wT) < 2 * m) := by omega
    have h3 : i.val + (2 * m + j.val * wT) < 2 * m + 4 * wT := by
      have hj : j.val + 1 ≤ 4 := j.isLt; have hi : i.val < wT := i.isLt; nlinarith
    have hsub : i.val + (2 * m + j.val * wT) - 2 * m = i.val + j.val * wT := by omega
    have hdiv : (i.val + j.val * wT) / wT = j.val := by
      rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt i.isLt, zero_add]
    have hmod : (i.val + j.val * wT) % wT = i.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    rcases u with ⟨z0, z1, ts⟩
    dsimp only [wT] at h1 h2 h3 hsub hdiv hmod
    simp only [Function.comp_apply, pack6, bA, qsearchAmpBlock, blockEmb_apply_val, wT, h1, h2, h3,
      hw, ↓reduceDIte, hsub, hdiv, hmod]
  have hpack6_tail (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool))
      {q : Fin W} (hq : 2 * m + 4 * wT ≤ q.val) : pack6 u q = false := by
    have h1 : ¬q.val < m := by omega
    have h2 : ¬q.val < 2 * m := by omega
    have h3 : ¬q.val < 2 * m + 4 * wT := by omega
    simp [pack6, h1, h2, h3]
  have hpack6_inj : Function.Injective pack6 := by
    rintro ⟨z0, z1, ts⟩ ⟨z0', z1', ts'⟩ h
    have h0 : z0 = z0' := by
      have hb := congrArg (· ∘ b0) h
      simpa only [hpack6_b0] using hb
    have h1 : z1 = z1' := by
      have hb := congrArg (· ∘ b1) h
      simpa only [hpack6_b1] using hb
    have h2 : ts = ts' := funext fun j ↦ by
      have hb := congrArg (· ∘ bA j) h
      simpa only [hpack6_bA] using hb
    subst h0; subst h1; subst h2; rfl
  -- Stage 1 output state: tensor product of the 6 independent circuits
  let amp6 : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) → ℂ :=
    fun ⟨z0, z1, ts⟩ ↦
      (Circuit.run A (zeroBits m)).ofLp z0 *
      (Circuit.run A (zeroBits m)).ofLp z1 *
      ∏ j : Fin 4, (Circuit.run trial (zeroBits wT)).ofLp (ts j)
  let stage1 : Circuit W :=
    A.mapWires b0 ++ A.mapWires b1 ++ (List.finRange 4).flatMap fun j ↦ trial.mapWires (bA j)
  have hstage1 :
      Circuit.eval stage1 (ket (zeroBits W)) = ∑ u, amp6 u • ket (pack6 u) := by
    -- Compute coordinate-by-coordinate via `Circuit.matrix_mapWires` and `matrix_flatMap_mapWires`
    let L : List (Fin wT ↪ Fin W) := (List.finRange 4).map bA
    have hflat : ((List.finRange 4).flatMap fun j ↦ trial.mapWires (bA j)) =
        L.flatMap (Circuit.mapWires · trial) := by
      simp [L, List.flatMap_map]
    have hpair : L.Pairwise fun e e' ↦ ∀ i i', e i ≠ e' i' := by
      simp only [L, List.pairwise_map]
      refine List.Pairwise.imp (fun {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) i₁ i₂ heq ↦ ?_)
        (List.nodup_finRange 4)
      have hval := congrArg Fin.val heq
      simp only [bA, qsearchAmpBlock, blockEmb_apply_val] at hval
      have hdiv : (i₁.val + j₁.val * wT) / wT = (i₂.val + j₂.val * wT) / wT := by
        congr 1; linarith
      have hw : 0 < wT := lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
      rw [Nat.add_mul_div_right _ _ hw, Nat.add_mul_div_right _ _ hw,
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, zero_add, zero_add] at hdiv
      exact hne (Fin.ext hdiv)
    -- Step 1: evaluate `A.mapWires b0 ++ A.mapWires b1` then `L.flatMap`
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
    rw [Circuit.eval_append, Circuit.eval_append, hflat]
    -- Expand `stage1` action at coordinate `y`
    have hstep01 :
        Circuit.eval (A.mapWires b1) (Circuit.eval (A.mapWires b0) (ket (zeroBits W))) =
          ∑ z0 : Fin m → Bool, ∑ z1 : Fin m → Bool,
            ((Circuit.run A (zeroBits m)).ofLp z0 * (Circuit.run A (zeroBits m)).ofLp z1) •
              ket (glue b1 z1 (glue b0 z0 (zeroBits W))) := by
      rw [eval_mapWires_ket, show zeroBits W ∘ b0 = zeroBits m from rfl, embedKet_eq_sum, map_sum]
      refine sum_congr rfl fun z0 _ ↦ ?_
      rw [map_smul, eval_mapWires_ket]
      have hcomp1 : glue b0 z0 (zeroBits W) ∘ b1 = zeroBits m := by
        ext i
        refine glue_of_not b0 _ _ fun j h ↦ ?_
        have := congrArg Fin.val h; simp [b0, b1] at this; omega
      rw [hcomp1, embedKet_eq_sum, smul_sum]
      refine sum_congr rfl fun z1 _ ↦ ?_
      rw [smul_smul]; rfl
    rw [hstep01, map_sum]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Circuit.eval_ket_apply,
      Circuit.matrix_flatMap_mapWires trial L hpair]
    by_cases htail : ∀ q : Fin W, 2 * m + 4 * wT ≤ q.val → y q = false
    · let uY : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) :=
        (y ∘ b0, y ∘ b1, fun j ↦ y ∘ bA j)
      have hy_eq : y = pack6 uY := by
        ext q
        by_cases h0 : q.val < m
        · have hq : q = b0 ⟨q.val, h0⟩ := Fin.ext (by simp [b0])
          simp [pack6, uY, h0, ← hq]
        · by_cases h1 : q.val < 2 * m
          · have hq : q = b1 ⟨q.val - m, by omega⟩ := Fin.ext (by simp [b1]; omega)
            simp [pack6, uY, h0, h1, ← hq]
          · by_cases h2 : q.val < 2 * m + 4 * wT
            · have hw : 0 < wT := by omega
              let j : Fin 4 := ⟨(q.val - 2 * m) / wT, Nat.div_lt_of_lt_mul (by omega)⟩
              let i : Fin wT := ⟨(q.val - 2 * m) % wT, Nat.mod_lt _ hw⟩
              have hq : q = bA j i := Fin.ext <| by
                simp only [bA, qsearchAmpBlock, blockEmb_apply_val, j, i]
                have hdm := Nat.div_add_mod (q.val - 2 * m) wT
                rw [mul_comm] at hdm
                dsimp only [wT] at hdm ⊢
                omega
              simp only [pack6, h0, h1, h2, hw, ↓reduceDIte, uY, Function.comp_apply]
              exact congrArg y hq
            · rw [hpack6_tail uY (by omega)]
              exact htail q (by omega)
      -- RHS selects the unique `u = uY`
      rw [sum_eq_single uY]
      · simp only [hy_eq, ↓reduceIte, mul_one]
        -- LHS selects the unique `z0 = uY.1` and `z1 = uY.2.1`
        rw [sum_eq_single uY.1]
        · rw [sum_eq_single uY.2.1]
          · have hoff : ∀ q, (∀ e ∈ L, ∀ i, e i ≠ q) →
                pack6 uY q = glue b1 uY.2.1 (glue b0 uY.1 (zeroBits W)) q := by
              intro q hq
              by_cases h0 : q.val < m
              · have hq0 : q = b0 ⟨q.val, h0⟩ := Fin.ext (by simp [b0])
                rw [hq0, glue_of_not b1 _ _ (fun i h ↦ by
                  have := congrArg Fin.val h; simp [b0, b1] at this; omega),
                  glue_apply_emb b0]
                exact congrFun (hpack6_b0 uY) ⟨q.val, h0⟩
              · by_cases h1 : q.val < 2 * m
                · have hq1 : q = b1 ⟨q.val - m, by omega⟩ := Fin.ext (by simp [b1]; omega)
                  rw [hq1, glue_apply_emb b1]
                  exact congrFun (hpack6_b1 uY) ⟨q.val - m, by omega⟩
                · by_cases h2 : q.val < 2 * m + 4 * wT
                  · exfalso
                    have hw : 0 < wT := by omega
                    let j : Fin 4 := ⟨(q.val - 2 * m) / wT, Nat.div_lt_of_lt_mul (by omega)⟩
                    let i : Fin wT := ⟨(q.val - 2 * m) % wT, Nat.mod_lt _ hw⟩
                    refine hq (bA j) (List.mem_map_of_mem (List.mem_finRange j)) i ?_
                    ext; simp only [bA, qsearchAmpBlock, blockEmb_apply_val, j, i]
                    have hdm := Nat.div_add_mod (q.val - 2 * m) wT
                    rw [mul_comm] at hdm; dsimp only [wT] at hdm ⊢; omega
                  · rw [hpack6_tail uY (by omega),
                      glue_of_not b1 _ _ (fun i h ↦ by
                        have := congrArg Fin.val h; simp [b1] at this; omega),
                      glue_of_not b0 _ _ (fun i h ↦ by
                        have := congrArg Fin.val h; simp [b0] at this; omega)]
                    rfl
            split_ifs with h_if
            · have hprod :
                  (L.map fun e : Fin wT ↪ Fin W ↦
                    (Circuit.matrix trial : Matrix _ _ ℂ) (pack6 uY ∘ e)
                      (glue b1 uY.2.1 (glue b0 uY.1 (zeroBits W)) ∘ e)).prod =
                  ∏ j : Fin 4, (Circuit.run trial (zeroBits wT)).ofLp (uY.2.2 j) := by
                simp only [L, List.map_map]
                rw [← List.ofFn_eq_map, List.prod_ofFn]
                refine prod_congr rfl fun j _ ↦ ?_
                have hcomp0 : glue b1 uY.2.1 (glue b0 uY.1 (zeroBits W)) ∘ bA j = zeroBits wT := by
                  ext i
                  rw [Function.comp_apply,
                    glue_of_not b1 _ _ (fun k h ↦ by
                      have := congrArg Fin.val h; simp [b1, bA, qsearchAmpBlock] at this; omega),
                    glue_of_not b0 _ _ (fun k h ↦ by
                      have := congrArg Fin.val h; simp [b0, bA, qsearchAmpBlock] at this; omega)]
                  rfl
                rw [Function.comp_apply, hpack6_bA uY j, hcomp0, ← Circuit.eval_ket_apply]
                rfl
              rw [hprod]
            · exact absurd hoff h_if
          · intro z1 _ hz1
            have hnot : ¬∀ q, (∀ e ∈ L, ∀ i, e i ≠ q) →
                pack6 uY q = glue b1 z1 (glue b0 uY.1 (zeroBits W)) q := by
              intro h
              apply hz1; ext i
              have hnotL : ∀ e ∈ L, ∀ k, e k ≠ b1 i := by
                intro e he k hk
                simp only [L, List.mem_map] at he
                obtain ⟨j, _, rfl⟩ := he
                have := congrArg Fin.val hk; simp [b1, bA, qsearchAmpBlock] at this; omega
              have hi := h (b1 i) hnotL
              rw [glue_apply_emb b1] at hi
              exact hi.symm.trans (congrFun (hpack6_b1 uY) i)
            split_ifs with h_if
            · exact absurd h_if hnot
            · exact mul_zero _
          · intro h; exact absurd (mem_univ _) h
        · intro z0 _ hz0
          refine sum_eq_zero fun z1 _ ↦ ?_
          have hnot : ¬∀ q, (∀ e ∈ L, ∀ i, e i ≠ q) →
              pack6 uY q = glue b1 z1 (glue b0 z0 (zeroBits W)) q := by
            intro h
            apply hz0; ext i
            have hnotL : ∀ e ∈ L, ∀ k, e k ≠ b0 i := by
              intro e he k hk
              simp only [L, List.mem_map] at he
              obtain ⟨j, _, rfl⟩ := he
              have := congrArg Fin.val hk; simp [b0, bA, qsearchAmpBlock] at this; omega
            have hi := h (b0 i) hnotL
            rw [glue_of_not b1 _ _ (fun k hk ↦ by
              have := congrArg Fin.val hk; simp [b0, b1] at this; omega), glue_apply_emb b0] at hi
            exact hi.symm.trans (congrFun (hpack6_b0 uY) i)
          split_ifs with h_if
          · exact absurd h_if hnot
          · exact mul_zero _
        · intro h; exact absurd (mem_univ _) h
      · intro u _ hu
        have : y ≠ pack6 u := fun h ↦ hu (hpack6_inj (hy_eq.symm.trans h)).symm
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · push Not at htail
      obtain ⟨q₀, hq₀, hyq₀⟩ := htail
      have hne (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
          y ≠ pack6 u := fun h ↦ hyq₀ (by rw [h, hpack6_tail u hq₀])
      conv_rhs => rw [sum_eq_zero fun u _ ↦ by simp [hne u]]
      refine sum_eq_zero fun z0 _ ↦ sum_eq_zero fun z1 _ ↦ ?_
      have hnot : ¬∀ q, (∀ e ∈ L, ∀ i, e i ≠ q) →
          y q = glue b1 z1 (glue b0 z0 (zeroBits W)) q := by
        intro h
        have hnotL : ∀ e ∈ L, ∀ k, e k ≠ q₀ := by
          intro e he k hk
          simp only [L, List.mem_map] at he
          obtain ⟨j, _, rfl⟩ := he
          have := congrArg Fin.val hk
          have hj : j.val + 1 ≤ 4 := j.isLt
          have hklt : k.val < wT := k.isLt
          simp only [bA, qsearchAmpBlock, blockEmb_apply_val] at this
          nlinarith
        have hq := h q₀ hnotL
        rw [glue_of_not b1 _ _ (fun i hi ↦ by
            have := congrArg Fin.val hi; simp [b1] at this; omega),
          glue_of_not b0 _ _ (fun i hi ↦ by
            have := congrArg Fin.val hi; simp [b0] at this; omega)] at hq
        exact hyq₀ hq
      split_ifs with h_if
      · exact absurd h_if hnot
      · exact mul_zero _
  -- Helper: the 6 slot outputs read from `pack6 u`
  let slotOutVal :
      (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) → Fin 6 → (Fin m → Bool) :=
    fun u s ↦ pack6 u ∘ qsearchSlotOut p m ancChi s
  have hslotOutVal (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
      slotOutVal u 0 = u.1 ∧ slotOutVal u 1 = u.2.1 ∧
      ∀ j : Fin 4, slotOutVal u ⟨j.val + 2, by omega⟩ = u.2.2 j ∘ trialRegA p m ancChi := by
    refine ⟨hpack6_b0 u, hpack6_b1 u, fun j ↦ ?_⟩
    ext i
    simp only [slotOutVal, Function.comp_apply, qsearchSlotOut]
    exact congrFun (hpack6_bA u j) (trialRegA p m ancChi i)
  -- Stages 2 and 3 act classically (basis-state bijection `φ : u ↦ y_u`) on `pack6 u`
  let stage23 : Circuit W :=
    ((List.finRange 6).flatMap flagAt) ++ qsearchStage3 p m ancChi
  have hstage23_ket (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
      ∃ y : Fin W → Bool,
        Circuit.eval stage23 (ket (pack6 u)) = ket y ∧
        (y (qsearchOutFlag p m ancChi) = true ↔ ∃ s : Fin 6, χ (slotOutVal u s) = true) ∧
        (∀ s : Fin 6, (∀ r : Fin 6, r < s → χ (slotOutVal u r) = false) →
          χ (slotOutVal u s) = true → y ∘ qsearchOutReg p m ancChi = slotOutVal u s) := by
    -- Stage 2: compute all 6 flags onto `qsearchSlotFlag`
    have hst2 :
        Circuit.eval ((List.finRange 6).flatMap flagAt) (ket (pack6 u)) =
          ket (glue (qsearchSlotFlag p m ancChi) (fun s ↦ χ (slotOutVal u s)) (pack6 u)) := by
      have hpre (k : ℕ) (hk : k ≤ 6) :
          Circuit.eval (((List.finRange 6).take k).flatMap flagAt) (ket (pack6 u)) =
            ket (glue (qsearchSlotFlag p m ancChi)
              (fun s ↦ if s.val < k then χ (slotOutVal u s) else false) (pack6 u)) := by
        induction k with
        | zero =>
          simp only [List.take_zero, List.flatMap_nil, Circuit.eval_nil]
          congr 1; ext q
          by_cases hqf : ∃ s, qsearchSlotFlag p m ancChi s = q
          · obtain ⟨s, rfl⟩ := hqf
            rw [glue_apply_emb]
            simp only [Nat.not_lt_zero, ↓reduceIte]
            exact hpack6_tail u (q := qsearchSlotFlag p m ancChi s)
              (by simp [wT, qsearchSlotFlag])
          · exact (glue_of_not _ _ _ (forall_not_of_not_exists hqf)).symm
        | succ k ih =>
          let s0 : Fin 6 := ⟨k, hk⟩
          have htake : (List.finRange 6).take (k + 1) = (List.finRange 6).take k ++ [s0] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp [s0]
          rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append,
            ih (by omega), hflag s0 _ (by rw [glue_apply_emb]; simp [s0])]
          congr 1; ext q
          have hcomp :
              glue (qsearchSlotFlag p m ancChi)
                (fun s ↦ if s.val < k then χ (slotOutVal u s) else false) (pack6 u) ∘
                qsearchSlotOut p m ancChi s0 = slotOutVal u s0 := by
            ext i
            exact glue_of_not (qsearchSlotFlag p m ancChi) _ _ fun s h ↦ by
              have hlt := qsearchSlotOut_val_lt p m ancChi s0 i
              have := congrArg Fin.val h; simp [qsearchSlotFlag] at this; omega
          rw [hcomp]
          by_cases hqs : q = qsearchSlotFlag p m ancChi s0
          · subst hqs; rw [Function.update_self, glue_apply_emb]; simp [s0]
          · rw [Function.update_of_ne hqs]
            by_cases hqf : ∃ s, qsearchSlotFlag p m ancChi s = q
            · obtain ⟨s, rfl⟩ := hqf
              rw [glue_apply_emb, glue_apply_emb]
              have hne : s.val ≠ k := fun h ↦
                hqs (congrArg (qsearchSlotFlag p m ancChi) (Fin.ext h))
              have hiff : s.val < k ↔ s.val < k + 1 := by omega
              simp [hiff]
            · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqf),
                glue_of_not _ _ _ (forall_not_of_not_exists hqf)]
      have h6 := hpre 6 le_rfl
      rw [List.take_of_length_le (by simp)] at h6
      simpa only [Fin.is_lt, ↓reduceIte] using h6
    let x2 := glue (qsearchSlotFlag p m ancChi) (fun s ↦ χ (slotOutVal u s)) (pack6 u)
    have hx2_out (i : Fin m) : x2 (qsearchOutReg p m ancChi i) = false := by
      dsimp only [x2]
      rw [glue_of_not _ _ _ (fun s h ↦ by
        have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchOutReg] at this; omega)]
      exact hpack6_tail u (by unfold wT; simp [qsearchOutReg]; omega)
    have hx2_of : x2 (qsearchOutFlag p m ancChi) = false := by
      dsimp only [x2]
      rw [glue_of_not _ _ _ (fun s h ↦ by
        have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchOutFlag] at this; omega)]
      exact hpack6_tail u (by unfold wT; simp [qsearchOutFlag]; omega)
    have hx2_win : x2 (qsearchWinBit p m ancChi) = false := by
      dsimp only [x2]
      rw [glue_of_not _ _ _ (fun s h ↦ by
        have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchWinBit] at this; omega)]
      exact hpack6_tail u (by unfold wT; simp [qsearchWinBit]; omega)
    have hx2_anc (b : Fin 7) : x2 (qsearchMcxAnc p m ancChi b) = false := by
      dsimp only [x2]
      rw [glue_of_not _ _ _ (fun s h ↦ by
        have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchMcxAnc] at this; omega)]
      exact hpack6_tail u (by unfold wT; simp [qsearchMcxAnc]; omega)
    obtain ⟨y, hev, hyf, hyout, _, _⟩ :=
      eval_selectFirstCircuit_ket (qsearchSlotOut p m ancChi) (qsearchSlotFlag p m ancChi)
        (qsearchOutReg p m ancChi) (qsearchOutFlag p m ancChi)
        (qsearchWinBit p m ancChi) (qsearchMcxAnc p m ancChi)
        (fun a i j h ↦ by
          have hlt := qsearchSlotOut_val_lt p m ancChi a i
          have := congrArg Fin.val h; simp [qsearchOutReg] at this; omega)
        (fun a i h ↦ by
          have hlt := qsearchSlotOut_val_lt p m ancChi a i
          have := congrArg Fin.val h; simp [qsearchOutFlag] at this; omega)
        (fun a i h ↦ by
          have hlt := qsearchSlotOut_val_lt p m ancChi a i
          have := congrArg Fin.val h; simp [qsearchWinBit] at this; omega)
        (fun a i h ↦ by
          have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchOutReg] at this; omega)
        (fun a h ↦ by
          have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchOutFlag] at this; omega)
        (fun a h ↦ by
          have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchWinBit] at this; omega)
        (fun a b h ↦ by
          have := congrArg Fin.val h; simp [qsearchSlotFlag, qsearchMcxAnc] at this; omega)
        (fun i h ↦ by
          have := congrArg Fin.val h; simp [qsearchOutReg, qsearchOutFlag] at this; omega)
        (fun i h ↦ by
          have := congrArg Fin.val h; simp [qsearchOutReg, qsearchWinBit] at this; omega)
        (fun i b h ↦ by
          have := congrArg Fin.val h; simp [qsearchOutReg, qsearchMcxAnc] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [qsearchOutFlag, qsearchWinBit] at this)
        (fun b h ↦ by
          have := congrArg Fin.val h; simp [qsearchOutFlag, qsearchMcxAnc] at this; omega)
        (fun b h ↦ by
          have := congrArg Fin.val h; simp [qsearchWinBit, qsearchMcxAnc] at this; omega)
        hx2_out hx2_of hx2_win hx2_anc
    have hx2_flag (s : Fin 6) : x2 (qsearchSlotFlag p m ancChi s) = χ (slotOutVal u s) :=
      glue_apply_emb _ _ _ s
    have hx2_slot (s : Fin 6) : x2 ∘ qsearchSlotOut p m ancChi s = slotOutVal u s := by
      ext i
      dsimp only [x2, Function.comp_apply]
      exact glue_of_not _ _ _ fun r h ↦ by
        have hlt := qsearchSlotOut_val_lt p m ancChi s i
        have := congrArg Fin.val h; simp [qsearchSlotFlag] at this; omega
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [Circuit.eval_append, hst2]; exact hev
    · simpa only [hx2_flag] using hyf
    · intro s hmin hs
      have := hyout s (fun r hr ↦ by rw [hx2_flag]; exact hmin r hr) (by rw [hx2_flag]; exact hs)
      rwa [hx2_slot] at this
  -- Use `measureProb_map_sum_orthonormal` on `stage23` applied to `∑ u, amp6 u • ket (pack6 u)`!
  have horth : Orthonormal ℂ (fun u ↦ ket (pack6 u)) := by
    rw [orthonormal_iff_ite]
    intro u₁ u₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [sum_eq_single (pack6 u₁)]
    · simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, mul_one]
      by_cases h : u₁ = u₂
      · subst h; simp
      · have hne : pack6 u₁ ≠ pack6 u₂ := fun hp ↦ h (hpack6_inj hp)
        simp [h, hne]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (mem_univ _) h
  have hψ_eq : ψ = Circuit.eval stage23 (∑ u, amp6 u • ket (pack6 u)) := by
    change Circuit.eval (stage1 ++ _ ++ _) (ket (zeroBits W)) = _
    rw [List.append_assoc, Circuit.eval_append, hstage1]
  -- General probability transfer lemma for any predicate `P : (Fin W → Bool) → Prop`
  have hprob_of_pred (P : (Fin W → Bool) → Prop) [DecidablePred P]
      (Q : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) → Prop) [DecidablePred Q]
      (hPQ : ∀ u y, Circuit.eval stage23 (ket (pack6 u)) = ket y → (P y ↔ Q u)) :
      measureProb ψ (univ.filter P) = ∑ u ∈ univ.filter Q, ‖amp6 u‖ ^ 2 := by
    rw [hψ_eq]
    refine measureProb_map_sum_orthonormal (Circuit.eval stage23).toLinearIsometry horth amp6
      (univ.filter P) Q (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · obtain ⟨y, hy, _, _⟩ := hstage23_ket u
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, hy, measureProb_ket, mem_filter,
        mem_univ, true_and, (hPQ u y hy).mpr hu, ↓reduceIte]
    · obtain ⟨y, hy, _, _⟩ := hstage23_ket u
      have hnotP : ¬P y := fun hP ↦ hu ((hPQ u y hy).mp hP)
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, hy, measureProb_ket, mem_filter,
        mem_univ, true_and, eq_false hnotP, ↓reduceIte]
  -- Factor `∑ u, ‖amp6 u‖ ^ 2` over the 6 independent registers
  have hnorm_amp6 (u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool)) :
      ‖amp6 u‖ ^ 2 =
        ‖(Circuit.run A (zeroBits m)).ofLp u.1‖ ^ 2 *
        ‖(Circuit.run A (zeroBits m)).ofLp u.2.1‖ ^ 2 *
        ∏ j : Fin 4, ‖(Circuit.run trial (zeroBits wT)).ofLp (u.2.2 j)‖ ^ 2 := by
    rcases u with ⟨z0, z1, ts⟩
    simp only [amp6, norm_mul, norm_prod, mul_pow, prod_pow]
  have hsumA : ∑ z : Fin m → Bool, ‖(Circuit.run A (zeroBits m)).ofLp z‖ ^ 2 = 1 := by
    rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
  have hsumT : ∑ t : Fin wT → Bool, ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2 = 1 := by
    rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
  have hsumA_bad :
      ∑ z ∈ univ.filter (fun z : Fin m → Bool ↦ χ z = false),
        ‖(Circuit.run A (zeroBits m)).ofLp z‖ ^ 2 = 1 - a := by
    have hc := measureProb_compl (Circuit.run A (zeroBits m)) (goodSet χ)
    rw [Circuit.norm_run, one_pow] at hc
    change _ = 1 - measureProb (Circuit.run A (zeroBits m)) (goodSet χ)
    rw [← hc, measureProb]
    congr 1; ext z; simp [mem_goodSet]
  have hsumT_bad :
      ∑ t ∈ univ.filter (fun t : Fin wT → Bool ↦ χ (t ∘ trialRegA p m ancChi) = false),
        ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2 = 1 - pt := by
    have hc := measureProb_compl (Circuit.run trial (zeroBits wT))
      (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ goodSet χ)
    rw [Circuit.norm_run, one_pow] at hc
    rw [← hc, measureProb]
    congr 1; ext t; simp [mem_goodSet]
  -- Prove the 3 claims!
  refine ⟨?_, ?_, ?_⟩
  · -- Claim 1: `Pr[outFlag = true] = 1 - (1 - a)^2 * (1 - pt)^4`
    have hcompl := measureProb_compl ψ (univ.filter fun y ↦ y (qsearchOutFlag p m ancChi) = true)
    have hnormψ : ‖ψ‖ = 1 := Circuit.norm_run _ _
    rw [hnormψ, one_pow] at hcompl
    have hfilt_compl :
        (univ.filter fun y : Fin W → Bool ↦ y (qsearchOutFlag p m ancChi) = true)ᶜ =
        univ.filter fun y : Fin W → Bool ↦ y (qsearchOutFlag p m ancChi) = false := by
      ext y; simp
    have hfalse :
        measureProb ψ (univ.filter fun y ↦ y (qsearchOutFlag p m ancChi) = false) =
          (1 - a) ^ 2 * (1 - pt) ^ 4 := by
      rw [hprob_of_pred (fun y ↦ y (qsearchOutFlag p m ancChi) = false)
        (fun u ↦ χ u.1 = false ∧ χ u.2.1 = false ∧
          ∀ j : Fin 4, χ (u.2.2 j ∘ trialRegA p m ancChi) = false)]
      · simp only [hnorm_amp6]
        let S0 := univ.filter fun z : Fin m → Bool ↦ χ z = false
        let ST := univ.filter fun t : Fin wT → Bool ↦ χ (t ∘ trialRegA p m ancChi) = false
        have hdom :
            (univ.filter fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
              χ u.1 = false ∧ χ u.2.1 = false ∧
              ∀ j : Fin 4, χ (u.2.2 j ∘ trialRegA p m ancChi) = false) =
            S0 ×ˢ (S0 ×ˢ Fintype.piFinset fun _ : Fin 4 ↦ ST) := by
          ext ⟨z0, z1, ts⟩
          simp [S0, ST, Fintype.mem_piFinset]
        rw [hdom, sum_product]
        have hprod4 :
            ∑ ts ∈ Fintype.piFinset (fun _ : Fin 4 ↦ ST),
              ∏ j : Fin 4, ‖(Circuit.run trial (zeroBits wT)).ofLp (ts j)‖ ^ 2 =
            (1 - pt) ^ 4 := by
          rw [← Finset.prod_univ_sum (t := fun _ : Fin 4 ↦ ST)
            (f := fun (_ : Fin 4) (t : Fin wT → Bool) ↦
              ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2)]
          dsimp only [ST]
          simp only [hsumT_bad, prod_const, card_univ, Fintype.card_fin]
        simp_rw [sum_product, mul_assoc, ← mul_sum, hprod4, ← sum_mul]
        dsimp only [S0]
        simp only [hsumA_bad]
        ring
      · intro u y hy
        obtain ⟨y', hy', hiff, _⟩ := hstage23_ket u
        have hy_eq : y = y' := by
          have hk : ket y = ket y' := hy.symm.trans hy'
          by_contra hne
          have := congrArg (fun v : Qubits W ↦ v.ofLp y) hk
          simp [hne] at this
        subst hy_eq
        rw [Bool.eq_false_iff, ne_eq, hiff, not_exists]
        obtain ⟨h0, h1, hA⟩ := hslotOutVal u
        constructor
        · intro hall
          refine ⟨by rw [← h0]; exact Bool.eq_false_iff.mpr (hall 0),
            by rw [← h1]; exact Bool.eq_false_iff.mpr (hall 1),
            fun j ↦ by rw [← hA j]; exact Bool.eq_false_iff.mpr (hall ⟨j.val + 2, by omega⟩)⟩
        · rintro ⟨hz0, hz1, hts⟩ s
          fin_cases s
          · simpa [h0] using hz0
          · simpa [h1] using hz1
          · change ¬χ (slotOutVal u ⟨(0 : Fin 4).val + 2, by omega⟩) = true
            rw [hA 0]; simp [hts 0]
          · change ¬χ (slotOutVal u ⟨(1 : Fin 4).val + 2, by omega⟩) = true
            rw [hA 1]; simp [hts 1]
          · change ¬χ (slotOutVal u ⟨(2 : Fin 4).val + 2, by omega⟩) = true
            rw [hA 2]; simp [hts 2]
          · change ¬χ (slotOutVal u ⟨(3 : Fin 4).val + 2, by omega⟩) = true
            rw [hA 3]; simp [hts 3]
    rw [hfilt_compl, hfalse] at hcompl
    linarith
  · -- Claim 2: `Pr[outFlag = true ∧ χ(outReg) = false] = 0`
    rw [hprob_of_pred
      (fun y ↦ y (qsearchOutFlag p m ancChi) = true ∧ χ (y ∘ qsearchOutReg p m ancChi) = false)
      (fun _ ↦ False)]
    · simp
    · intro u y hy
      obtain ⟨y', hy', hiff, hfirst⟩ := hstage23_ket u
      have hy_eq : y = y' := by
        have hk : ket y = ket y' := hy.symm.trans hy'
        by_contra hne
        have := congrArg (fun v : Qubits W ↦ v.ofLp y) hk
        simp [hne] at this
      subst hy_eq
      simp only [iff_false, not_and]
      intro hflag_true hχ_false
      have hex : ∃ s : Fin 6, χ (slotOutVal u s) = true := hiff.mp hflag_true
      -- Pick the least `s : Fin 6` with `χ (slotOutVal u s) = true`
      let Sgood : Finset (Fin 6) := univ.filter fun s ↦ χ (slotOutVal u s) = true
      have hne : Sgood.Nonempty := by
        obtain ⟨s, hs⟩ := hex; exact ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
      let sMin := Sgood.min' hne
      have hsMin_true : χ (slotOutVal u sMin) = true := (mem_filter.mp (min'_mem Sgood hne)).2
      have hsMin_least : ∀ r : Fin 6, r < sMin → χ (slotOutVal u r) = false := by
        intro r hr
        cases hr' : χ (slotOutVal u r)
        · rfl
        · exact absurd (min'_le Sgood r (mem_filter.mpr ⟨mem_univ r, hr'⟩)) (not_le.mpr hr)
      have hout := hfirst sMin hsMin_least hsMin_true
      rw [hout, hsMin_true] at hχ_false
      simp at hχ_false
  · -- Claim 3: sub-event union bound for any `E ⊆ goodSet χ`
    intro E hE
    -- If `outFlag = true ∧ outReg ∈ E`, then `∃ s : Fin 6, slotOutVal u s ∈ E`
    have hprobE :
        measureProb ψ (univ.filter fun y ↦
            y (qsearchOutFlag p m ancChi) = true ∧ y ∘ qsearchOutReg p m ancChi ∈ E) ≤
          ∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
            u.1 ∈ E ∨ u.2.1 ∈ E ∨ ∃ j : Fin 4, u.2.2 j ∘ trialRegA p m ancChi ∈ E),
              ‖amp6 u‖ ^ 2 := by
      let P : (Fin W → Bool) → Prop := fun y ↦
        y (qsearchOutFlag p m ancChi) = true ∧ y ∘ qsearchOutReg p m ancChi ∈ E
      have hle_sum :
          measureProb ψ (univ.filter P) =
            ∑ u ∈ univ.filter (fun u ↦ ∀ y, Circuit.eval stage23 (ket (pack6 u)) = ket y → P y),
              ‖amp6 u‖ ^ 2 := by
        classical
        refine hprob_of_pred P (fun u ↦ ∀ y, Circuit.eval stage23 (ket (pack6 u)) = ket y → P y)
          (fun u y hy ↦ ⟨fun hP y' hy' ↦ ?_, fun h ↦ h y hy⟩)
        have : y' = y := by
          have hk : ket y' = ket y := hy'.symm.trans hy
          by_contra hne
          have := congrArg (fun v : Qubits W ↦ v.ofLp y') hk; simp [hne] at this
        rwa [this]
      rw [hle_sum]
      refine sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun _ _ _ ↦ by positivity)
      obtain ⟨y, hy, hiff, hfirst⟩ := hstage23_ket u
      have hPy : P y := (mem_filter.mp hu).2 y hy
      have hex : ∃ s : Fin 6, χ (slotOutVal u s) = true := hiff.mp hPy.1
      let Sgood : Finset (Fin 6) := univ.filter fun s ↦ χ (slotOutVal u s) = true
      have hne : Sgood.Nonempty := by
        obtain ⟨s, hs⟩ := hex; exact ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
      let sMin := Sgood.min' hne
      have hsMin_true : χ (slotOutVal u sMin) = true := (mem_filter.mp (min'_mem Sgood hne)).2
      have hsMin_least : ∀ r : Fin 6, r < sMin → χ (slotOutVal u r) = false := by
        intro r hr
        cases hr' : χ (slotOutVal u r)
        · rfl
        · exact absurd (min'_le Sgood r (mem_filter.mpr ⟨mem_univ r, hr'⟩)) (not_le.mpr hr)
      have hout := hfirst sMin hsMin_least hsMin_true
      have hmem : slotOutVal u sMin ∈ E := hout ▸ hPy.2
      obtain ⟨h0, h1, hA⟩ := hslotOutVal u
      refine mem_filter.mpr ⟨mem_univ u, ?_⟩
      generalize hs : sMin = s at hmem
      fin_cases s
      · left; rwa [← h0]
      · right; left; rwa [← h1]
      · right; right; exact ⟨0, by rwa [← hA 0]⟩
      · right; right; exact ⟨1, by rwa [← hA 1]⟩
      · right; right; exact ⟨2, by rwa [← hA 2]⟩
      · right; right; exact ⟨3, by rwa [← hA 3]⟩
    -- Union bound over the 6 marginals
    have hmarg0 :
        ∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
          u.1 ∈ E), ‖amp6 u‖ ^ 2 = measureProb (Circuit.run A (zeroBits m)) E := by
      have hdom :
          (univ.filter fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
            u.1 ∈ E) = E ×ˢ (univ ×ˢ univ) := by ext ⟨z0, z1, ts⟩; simp
      rw [hdom]
      simp only [hnorm_amp6, sum_product, mul_assoc, ← mul_sum]
      have h4 : ∑ ts : Fin 4 → Fin wT → Bool,
          ∏ j : Fin 4, ‖(Circuit.run trial (zeroBits wT)).ofLp (ts j)‖ ^ 2 = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 4) (t : Fin wT → Bool) ↦
          ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2)]
        simp [hsumT]
      simp only [h4, mul_one, hsumA, measureProb]
    have hmarg1 :
        ∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
          u.2.1 ∈ E), ‖amp6 u‖ ^ 2 = measureProb (Circuit.run A (zeroBits m)) E := by
      have hdom :
          (univ.filter fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
            u.2.1 ∈ E) = univ ×ˢ (E ×ˢ univ) := by ext ⟨z0, z1, ts⟩; simp
      rw [hdom]
      simp only [hnorm_amp6, sum_product, mul_assoc, ← mul_sum]
      have h4 : ∑ ts : Fin 4 → Fin wT → Bool,
          ∏ j : Fin 4, ‖(Circuit.run trial (zeroBits wT)).ofLp (ts j)‖ ^ 2 = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 4) (t : Fin wT → Bool) ↦
          ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2)]
        simp [hsumT]
      simp only [h4, mul_one, ← sum_mul, hsumA, one_mul, measureProb]
    have hmargT (j₀ : Fin 4) :
        ∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
          u.2.2 j₀ ∘ trialRegA p m ancChi ∈ E), ‖amp6 u‖ ^ 2 =
        measureProb (Circuit.run trial (zeroBits wT))
          (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E) := by
      let SE : Finset (Fin wT → Bool) := univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E
      have hdom :
          (univ.filter fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
            u.2.2 j₀ ∘ trialRegA p m ancChi ∈ E) =
          univ ×ˢ (univ ×ˢ Fintype.piFinset fun j : Fin 4 ↦ if j = j₀ then SE else univ) := by
        ext ⟨z0, z1, ts⟩
        simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset, SE]
        constructor
        · intro h j; by_cases hj : j = j₀
          · subst hj; simpa using h
          · simp [hj]
        · intro h; simpa using h j₀
      rw [hdom]
      simp only [hnorm_amp6, sum_product, mul_assoc, ← mul_sum]
      have h4 :
          ∑ ts ∈ Fintype.piFinset (fun j : Fin 4 ↦ if j = j₀ then SE else univ),
            ∏ j : Fin 4, ‖(Circuit.run trial (zeroBits wT)).ofLp (ts j)‖ ^ 2 =
          measureProb (Circuit.run trial (zeroBits wT)) SE := by
        rw [← Finset.prod_univ_sum (t := fun j : Fin 4 ↦ if j = j₀ then SE else univ)
          (f := fun (_ : Fin 4) (t : Fin wT → Bool) ↦
            ‖(Circuit.run trial (zeroBits wT)).ofLp t‖ ^ 2), prod_eq_single j₀]
        · simp only [↓reduceIte]; rfl
        · intro j _ hj; simp [hj, hsumT]
        · intro h; exact absurd (mem_univ _) h
      simp only [h4, ← sum_mul, hsumA, one_mul]
      rfl
    have hunion :
        ∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
          u.1 ∈ E ∨ u.2.1 ∈ E ∨ ∃ j : Fin 4, u.2.2 j ∘ trialRegA p m ancChi ∈ E), ‖amp6 u‖ ^ 2 ≤
        measureProb (Circuit.run A (zeroBits m)) E +
        measureProb (Circuit.run A (zeroBits m)) E +
        ∑ j : Fin 4, measureProb (Circuit.run trial (zeroBits wT))
          (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E) := by
      have hsum2 :
          measureProb (Circuit.run A (zeroBits m)) E + measureProb (Circuit.run A (zeroBits m)) E =
            (∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
              u.1 ∈ E), ‖amp6 u‖ ^ 2) +
            (∑ u ∈ univ.filter (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
              u.2.1 ∈ E), ‖amp6 u‖ ^ 2) := by rw [hmarg0, hmarg1]
      have hsum4 :
          (∑ _j : Fin 4, measureProb (Circuit.run trial (zeroBits wT))
            (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E)) =
          ∑ j : Fin 4, ∑ u ∈ univ.filter
            (fun u : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) ↦
              u.2.2 j ∘ trialRegA p m ancChi ∈ E), ‖amp6 u‖ ^ 2 :=
        sum_congr rfl fun j _ ↦ (hmargT j).symm
      rw [hsum2, hsum4]
      let f : (Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool) → ℝ := fun u ↦ ‖amp6 u‖ ^ 2
      have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ by positivity
      have hunion_le {s t : Finset ((Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool))} :
          ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
        linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
          Finset.sum_nonneg (s := s ∩ t) fun x _ ↦ hf_nn x]
      have hbiUnion_le (S : Finset (Fin 4))
          (t : Fin 4 → Finset ((Fin m → Bool) × (Fin m → Bool) × (Fin 4 → Fin wT → Bool))) :
          ∑ x ∈ S.biUnion t, f x ≤ ∑ i ∈ S, ∑ x ∈ t i, f x := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact hunion_le.trans (add_le_add le_rfl ih)
      calc ∑ u ∈ univ.filter (fun u ↦ u.1 ∈ E ∨ u.2.1 ∈ E ∨
              ∃ j : Fin 4, u.2.2 j ∘ trialRegA p m ancChi ∈ E), f u
          ≤ ∑ u ∈ (univ.filter fun u ↦ u.1 ∈ E) ∪ (univ.filter fun u ↦ u.2.1 ∈ E) ∪
              univ.biUnion (fun j : Fin 4 ↦
                univ.filter fun u ↦ u.2.2 j ∘ trialRegA p m ancChi ∈ E), f u := by
            refine sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun u _ _ ↦ hf_nn u)
            simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hu ⊢
            rcases hu with h0 | h1 | ⟨j, hj⟩
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr ⟨j, hj⟩
        _ ≤ ∑ u ∈ (univ.filter fun u ↦ u.1 ∈ E) ∪ (univ.filter fun u ↦ u.2.1 ∈ E), f u +
            ∑ u ∈ univ.biUnion (fun j : Fin 4 ↦
              univ.filter fun u ↦ u.2.2 j ∘ trialRegA p m ancChi ∈ E), f u := hunion_le
        _ ≤ (∑ u ∈ univ.filter (fun u ↦ u.1 ∈ E), f u +
              ∑ u ∈ univ.filter (fun u ↦ u.2.1 ∈ E), f u) +
            ∑ j : Fin 4, ∑ u ∈ univ.filter (fun u ↦ u.2.2 j ∘ trialRegA p m ancChi ∈ E), f u :=
            add_le_add hunion_le (hbiUnion_le univ _)
    have htr := measureProb_qsearchTrialCircuit_subset_le A χ ctrlSchiAt hSchi hE
    calc measureProb ψ (univ.filter fun y ↦
            y (qsearchOutFlag p m ancChi) = true ∧ y ∘ qsearchOutReg p m ancChi ∈ E)
        ≤ measureProb (Circuit.run A (zeroBits m)) E +
          measureProb (Circuit.run A (zeroBits m)) E +
          ∑ _j : Fin 4, measureProb (Circuit.run trial (zeroBits wT))
            (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E) := hprobE.trans hunion
      _ ≤ measureProb (Circuit.run A (zeroBits m)) E +
          measureProb (Circuit.run A (zeroBits m)) E +
          ∑ _j : Fin 4, ((2 * (2 ^ p : ℝ)) ^ 2) *
            measureProb (Circuit.eval A (ket (zeroBits m))) E := by
          gcongr
      _ = (2 + 16 * (2 ^ p : ℝ) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E := by
          simp only [Circuit.run, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-! ### Theorem `thm:amplitude_amplification` (`main.tex:406-420`) -/

/-- **Theorem `thm:amplitude_amplification` (Amplitude Amplification, Brassard et al. 2002;
`main.tex:406-420`)**: Given a quantum circuit `A : Circuit m`, a Boolean predicate
`χ : (Fin m → Bool) → Bool` accessed via coherent XOR oracle `xorQuery`, and a parameter
`T > 0` such that either `a = 0` or `T ≥ 1 / a` (where `a` is the success probability of `A`),
`qsearchCircuit` uses `O(√T)` applications of `A`, `A⁻¹`, and `xorQuery χ`, reports no answer
with probability `1` when `a = 0`, and reports a valid answer `χ(o) = true` with probability
`> 8/9 ≥ 2/3` when `a > 0` and `T ≥ 1 / a`. -/
theorem amplitudeAmplification {m : ℕ} (A : Circuit m) (χ : (Fin m → Bool) → Bool)
    {T : ℝ} (hT : 0 < T)
    (hTa : measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) = 0 ∨
      (measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ))⁻¹ ≤ T) :
    let p := nextPow2Exp (Nat.ceil (4 * Real.sqrt T))
    let H : (Fin m → Bool) → Fin 1 → Bool := fun x _ ↦ χ x
    let W := qsearchWidth p m 1
    let ctrlSchiAt : Fin p → Circuit (trialWidth p m 1) := fun r ↦
      ctrlSchiOfXor χ (trialRegK p m 1 r) (trialRegA p m 1) (trialRegAncChi p m 1 0)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (fun i h ↦ by have := congrArg Fin.val h; simp at this; omega)
    let flagAt : Fin 6 → Circuit W := fun s ↦
      [xorQuery H (appendEmb (qsearchSlotOut p m 1 s) (wire1 (qsearchSlotFlag p m 1 s))
        (fun i _ h ↦ by
          have hlt := qsearchSlotOut_val_lt p m 1 s i
          have := congrArg Fin.val h; simp [qsearchSlotFlag] at this; omega))]
    let Q := qsearchCircuit A ctrlSchiAt flagAt
    let ψ := Circuit.run Q (zeroBits W)
    -- (1) If `a = 0`, QSearch reports no answer (`outFlag = true` has probability `0`).
    (measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) = 0 →
      measureProb ψ (univ.filter fun y ↦ y (qsearchOutFlag p m 1) = true) = 0) ∧
    -- (2) If `a > 0`, QSearch outputs `(o, 1)` with `χ(o) = true` with prob `≥ 2/3` (`> 8/9`).
    (0 < measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) →
      2 / 3 ≤ measureProb ψ (univ.filter fun y ↦
        y (qsearchOutFlag p m 1) = true ∧ χ (y ∘ qsearchOutReg p m 1) = true)) ∧
    -- (3) Gate size bound: uses `O(√T)` calls to `A`, `A⁻¹`, and `xorQuery χ`
    ((Q.length : ℝ) ≤
      (64 * Real.sqrt T + 16) * ((A.length : ℝ) + 2 * (m : ℝ) + 4) +
      4 * (p : ℝ) + 6 * (m : ℝ) + 350) ∧
    -- (4) Formal query decomposition over `ElementaryGateSet` with `O(√T)` calls
    (∃ ops : List (QueryOp W QSearchOp),
      QueryOp.toCircuit ops = Q ∧
      QueryOp.AllElemOver ElementaryGateSet ops ∧
      QueryOp.AllCallsSat (fun tag sub ↦ match tag with
        | .callA => ∃ e : Fin m ↪ Fin W, sub = A.mapWires e
        | .callAInv => ∃ e : Fin m ↪ Fin W, sub = (circuitInv A).mapWires e
        | .queryChi => IsXorQueryCall H sub) ops ∧
      (QueryOp.callCount .callA ops : ℝ) ≤ 32 * Real.sqrt T + 10 ∧
      (QueryOp.callCount .callAInv ops : ℝ) ≤ 32 * Real.sqrt T + 4 ∧
      (QueryOp.callCount .queryChi ops : ℝ) ≤ 64 * Real.sqrt T + 14) := by
  intro p H W ctrlSchiAt flagAt Q ψ
  have hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m 1) z
          (glue (trialRegK p m 1) k (zeroBits (trialWidth p m 1))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m 1) z
          (glue (trialRegK p m 1) k (zeroBits (trialWidth p m 1)))) := by
    intro r k z
    have hrc (i : Fin m) : trialRegA p m 1 i ≠ trialRegK p m 1 r := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hanc : glue (trialRegA p m 1) z (glue (trialRegK p m 1) k (zeroBits (trialWidth p m 1)))
        (trialRegAncChi p m 1 0) = false := by
      rw [glue_of_not _ _ _ (fun i h ↦ by
          have := congrArg Fin.val h; simp at this; omega),
        glue_of_not _ _ _ (fun i h ↦ by
          have := congrArg Fin.val h; simp at this; omega)]
      rfl
    have hctrl : glue (trialRegA p m 1) z (glue (trialRegK p m 1) k (zeroBits (trialWidth p m 1)))
        (trialRegK p m 1 r) = k r := by
      rw [glue_of_not _ _ _ (fun i h ↦ hrc i h), glue_apply_emb]
    rw [eval_ctrlSchiOfXor_ket χ _ _ _ _ _ hanc, hctrl, glue_comp]
  have hflag : ∀ (s : Fin 6) (x : Fin W → Bool),
      x (qsearchSlotFlag p m 1 s) = false →
      Circuit.eval (flagAt s) (ket x) =
        ket (Function.update x (qsearchSlotFlag p m 1 s) (χ (x ∘ qsearchSlotOut p m 1 s))) := by
    intro s x hxs
    simp only [flagAt, Circuit.eval_cons, Circuit.eval_nil]
    set eQ : Fin (m + 1) ↪ Fin W :=
      appendEmb (qsearchSlotOut p m 1 s) (wire1 (qsearchSlotFlag p m 1 s)) _
    have hq := xorQuery_eval_ket H eQ (queryRegisters eQ x).1 (queryRegisters eQ x).2.1
      (queryRegisters eQ x).2.2
    rw [Equiv.symm_apply_apply] at hq
    rw [hq]
    congr 1; ext j
    by_cases hjf : j = qsearchSlotFlag p m 1 s
    · subst hjf
      have heq : qsearchSlotFlag p m 1 s = eQ (Fin.natAdd m 0) := by
        rw [show eQ (Fin.natAdd m 0) = wire1 (qsearchSlotFlag p m 1 s) 0 from appendEmb_natAdd ..,
          wire1_apply]
      rw [Function.update_self]
      conv_lhs => rw [heq]
      rw [queryRegisters_symm_response]
      simp only [queryRegisters_apply, H, Pi.add_apply]
      have h1 : eQ (Fin.natAdd m 0) = qsearchSlotFlag p m 1 s := heq.symm
      have h2 : (fun i ↦ x (eQ (Fin.castAdd 1 i))) = x ∘ qsearchSlotOut p m 1 s := by
        ext i; simp only [Function.comp_apply,
          show eQ (Fin.castAdd 1 i) = qsearchSlotOut p m 1 s i from appendEmb_castAdd ..]
      rw [h1, hxs, h2]
      exact Bool.false_xor _
    · rw [Function.update_of_ne hjf]
      by_cases hjs : ∃ i : Fin m, qsearchSlotOut p m 1 s i = j
      · obtain ⟨i, rfl⟩ := hjs
        have heq : qsearchSlotOut p m 1 s i = eQ (Fin.castAdd 1 i) := (appendEmb_castAdd ..).symm
        conv_lhs => rw [heq]
        rw [queryRegisters_symm_query]
        simp only [queryRegisters_apply, ← heq]
      · have hnot : ¬∃ k : Fin (m + 1), eQ k = j := by
          rintro ⟨k, hk⟩
          revert hk
          refine Fin.addCases
            (fun i hk ↦ hjs ⟨i, by rw [show eQ (Fin.castAdd 1 i) = qsearchSlotOut p m 1 s i from
              appendEmb_castAdd ..] at hk; exact hk⟩)
            (fun i hk ↦ hjf (by rw [show eQ (Fin.natAdd m i) = qsearchSlotFlag p m 1 s from by
              rw [appendEmb_natAdd, wire1_apply]] at hk; exact hk.symm)) k
        rw [queryRegisters_symm_workspace _ _ _ _ j hnot]
        simp [queryRegisters_apply]
  obtain ⟨hprob, hsound, _⟩ := measureProb_qsearchCircuit A χ ctrlSchiAt flagAt hSchi hflag
  set a := measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ)
  set pt := measureProb
    (Circuit.run (qsearchTrialCircuit A ctrlSchiAt) (zeroBits (trialWidth p m 1)))
    (univ.filter fun y ↦ y ∘ trialRegA p m 1 ∈ goodSet χ)
  have h2p_ge : 4 * Real.sqrt T ≤ (2 ^ p : ℝ) := by
    have h1 : (Nat.ceil (4 * Real.sqrt T) : ℝ) ≤ (2 ^ p : ℝ) := by
      exact_mod_cast le_nextPow2 (Nat.ceil (4 * Real.sqrt T))
    exact (Nat.le_ceil _).trans h1
  have h2p_le : (2 ^ p : ℝ) ≤ 8 * Real.sqrt T + 2 := by
    have hceil_pos : 1 ≤ Nat.ceil (4 * Real.sqrt T) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have h1 : (2 ^ p : ℝ) ≤ 2 * (Nat.ceil (4 * Real.sqrt T) : ℝ) := by
      exact_mod_cast nextPow2_le_two_mul hceil_pos
    have h2 : (Nat.ceil (4 * Real.sqrt T) : ℝ) < 4 * Real.sqrt T + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case `a = 0`
    intro ha0
    have hpt0 : pt = 0 := by
      dsimp only [pt]
      rw [measureProb_qsearchTrialCircuit A χ ctrlSchiAt hSchi (goodSet χ)]
      have h0 : ∀ k, measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ k)
          (Circuit.eval A (ket (zeroBits m)))) (goodSet χ) = 0 := fun k ↦ by
        rw [iter_amplitudeAmpOp_of_zero _ _ ha0]; exact ha0
      simp [h0]
    rw [hprob, ha0, hpt0]
    norm_num
  · -- Case `a > 0`
    intro ha_pos
    have ha_inv : T⁻¹ ≤ a := by
      rcases hTa with h0 | hle
      · linarith
      · exact (inv_le_comm₀ hT ha_pos).mpr hle
    have hsplit_prob :
        measureProb ψ (univ.filter fun y ↦ y (qsearchOutFlag p m 1) = true) =
        measureProb ψ (univ.filter fun y ↦
          y (qsearchOutFlag p m 1) = true ∧ χ (y ∘ qsearchOutReg p m 1) = true) +
        measureProb ψ (univ.filter fun y ↦
          y (qsearchOutFlag p m 1) = true ∧ χ (y ∘ qsearchOutReg p m 1) = false) := by
      simp only [measureProb]
      rw [← sum_union]
      · congr 1; ext y; simp only [mem_filter, mem_univ, true_and, mem_union]
        cases χ (y ∘ qsearchOutReg p m 1) <;> simp
      · rw [Finset.disjoint_filter]; intro y _ h1 h2; rw [h1.2] at h2; simp at h2
    have hgood_eq :
        measureProb ψ (univ.filter fun y ↦
          y (qsearchOutFlag p m 1) = true ∧ χ (y ∘ qsearchOutReg p m 1) = true) =
        1 - (1 - a) ^ 2 * (1 - pt) ^ 4 := by
      linarith [hprob, hsound, hsplit_prob]
    rw [hgood_eq]
    have hpt_bounds : 0 ≤ pt ∧ pt ≤ 1 := by
      refine ⟨measureProb_nonneg _ _, ?_⟩
      calc pt ≤ measureProb _ univ := measureProb_le_measureProb_univ _ _
        _ = 1 := by rw [measureProb_univ, Circuit.norm_run, one_pow]
    have ha_bounds := successProb_mem_Icc (Circuit.eval A) χ
    by_cases hhigh : 3 / 4 ≤ a
    · have h1 : (1 - a) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (1 - pt) ^ 4 ≤ 1 := by
        calc (1 - pt) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 1 := one_pow 4
      nlinarith [sq_nonneg (1 - a)]
    · have hpt7 : 7 / 16 ≤ pt :=
        seven_sixteenths_le_measureProb_qsearchTrialCircuit hT h2p_ge A χ ctrlSchiAt hSchi
          ha_inv (not_le.mp hhigh)
      have h1 : (1 - a) ^ 2 ≤ 1 := by
        calc (1 - a) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ = 1 := one_pow 2
      have h2 : (1 - pt) ^ 4 ≤ (9 / 16 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      have hprod : (1 - a) ^ 2 * (1 - pt) ^ 4 ≤ 1 * (9 / 16 : ℝ) ^ 4 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      norm_num at hprod ⊢
      linarith
  · -- Gate size bound
    have hlen := length_qsearchCircuit_le A ctrlSchiAt flagAt (sChi := 3) (sFlag := 1)
      (fun r ↦ length_ctrlSchiOfXor χ _ _ _ _ _) (fun _ ↦ le_rfl)
    have hlen_real : (Q.length : ℝ) ≤
        2 * (A.length : ℝ) +
          4 * ((p : ℝ) + (A.length : ℝ) +
            ((2 ^ p : ℝ) - 1) * (3 + 2 * (A.length : ℝ) + 4 * (m : ℝ) + 2)) +
          6 + 6 * ((m : ℝ) + 55) := by
      have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
      have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 ^ p : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hle' : (Q.length : ℝ) ≤
          ((2 * A.length +
            4 * (p + A.length + (2 ^ p - 1) * (3 + 2 * A.length + 4 * m + 2)) +
            6 * 1 + 6 * (m + 55) : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast [hcast] at hle'
      linarith
    have hA_nn : (0 : ℝ) ≤ A.length := Nat.cast_nonneg _
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hfac_nn : (0 : ℝ) ≤ (A.length : ℝ) + 2 * (m : ℝ) + 4 := by positivity
    nlinarith [h2p_le, hlen_real]
  · -- Query decomposition and counts
    let Aops : List (QueryOp m QSearchOp) := [.call .callA A]
    let ctrlOps : Fin p → List (QueryOp (trialWidth p m 1) QSearchOp) := fun r ↦
      ctrlSchiOfXorOps χ (trialRegK p m 1 r) (trialRegA p m 1) (trialRegAncChi p m 1 0)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (fun i h ↦ by have := congrArg Fin.val h; simp at this; omega)
    let flagOps : Fin 6 → List (QueryOp W QSearchOp) := fun s ↦ [.call .queryChi (flagAt s)]
    let ops := qsearchOps Aops QSearchOp.inv ctrlOps flagOps
    refine ⟨ops, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact toCircuit_qsearchOps (by simp [Aops]) QSearchOp.inv
        (fun r ↦ toCircuit_ctrlSchiOfXorOps χ _ _ _ _ _)
        (fun s ↦ by simp [flagOps])
    · exact allElemOver_qsearchOps (by simp [Aops]) QSearchOp.inv
        (fun r ↦ allElemOver_ctrlSchiOfXorOps χ _ _ _ _ _)
        (fun s ↦ by simp [flagOps])
    · let P_A : QSearchOp → Circuit m → Prop := fun tag sub ↦ tag = .callA ∧ sub = A
      refine allCallsSat_qsearchOps (P_A := P_A) QSearchOp.inv
        (fun e t C ⟨ht, hC⟩ ↦ by subst ht; exact ⟨e, congrArg (Circuit.mapWires e) hC⟩)
        (fun e t C ⟨ht, hC⟩ ↦ by
          subst ht; exact ⟨e, congrArg (fun C' ↦ (circuitInv C').mapWires e) hC⟩)
        (by simp [Aops, P_A])
        (fun r j ↦ by
          have hs := allCallsSat_ctrlSchiOfXorOps χ (trialRegK p m 1 r) (trialRegA p m 1)
            (trialRegAncChi p m 1 0)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
            (fun i h ↦ by have := congrArg Fin.val h; simp at this; omega)
          refine QueryOp.allCallsSat_mono (fun t C ⟨ht, hC⟩ ↦ ?_) hs
          subst ht
          exact isXorQueryCall_mapWires _ hC)
        (fun s ↦ by
          simp only [flagOps, QueryOp.allCallsSat_cons_call, QueryOp.allCallsSat_nil, flagAt]
          exact ⟨isXorQueryCall_singleton H _, trivial⟩)
    · have hcnt := callCountPred_qsearchOps (fun t ↦ decide (t = .callA))
        Aops QSearchOp.inv ctrlOps flagOps (sChi := 0) (sFlag := 0)
        (fun r ↦ by simp [ctrlOps, callCountPred_ctrlSchiOfXorOps])
        (fun s ↦ by simp [flagOps])
      have hA1 : QueryOp.callCountPred (fun t ↦ decide (t = .callA)) Aops = 1 := by
        simp [Aops]
      have hAi0 : QueryOp.callCountPred (fun t ↦ decide (QSearchOp.inv t = .callA)) Aops = 0 := by
        simp [Aops]
      change (QueryOp.callCountPred (fun t ↦ decide (t = .callA)) ops : ℝ) ≤ _
      rw [hcnt, hA1, hAi0]
      have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
      have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 ^ p : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hnat : ((2 * 1 + 4 * (1 + (2 ^ p - 1) * (0 + 0 + 1)) + 6 * 0 : ℕ) : ℝ) =
          2 + 4 * (1 + ((2 ^ p : ℝ) - 1)) := by
        push_cast [hcast]; ring
      rw [hnat]
      linarith
    · have hcnt := callCountPred_qsearchOps (fun t ↦ decide (t = .callAInv))
        Aops QSearchOp.inv ctrlOps flagOps (sChi := 0) (sFlag := 0)
        (fun r ↦ by simp [ctrlOps, callCountPred_ctrlSchiOfXorOps])
        (fun s ↦ by simp [flagOps])
      have hA0 : QueryOp.callCountPred (fun t ↦ decide (t = .callAInv)) Aops = 0 := by
        simp [Aops]
      have hAi1 : QueryOp.callCountPred (fun t ↦ decide (QSearchOp.inv t = .callAInv)) Aops =
          1 := by
        simp [Aops]
      change (QueryOp.callCountPred (fun t ↦ decide (t = .callAInv)) ops : ℝ) ≤ _
      rw [hcnt, hA0, hAi1]
      have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
      have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 ^ p : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hnat : ((2 * 0 + 4 * (0 + (2 ^ p - 1) * (0 + 1 + 0)) + 6 * 0 : ℕ) : ℝ) =
          4 * ((2 ^ p : ℝ) - 1) := by
        push_cast [hcast]; ring
      rw [hnat]
      linarith
    · have hcnt := callCountPred_qsearchOps (fun t ↦ decide (t = .queryChi))
        Aops QSearchOp.inv ctrlOps flagOps (sChi := 2) (sFlag := 1)
        (fun r ↦ by simp [ctrlOps, callCountPred_ctrlSchiOfXorOps])
        (fun s ↦ by simp [flagOps])
      have hA0 : QueryOp.callCountPred (fun t ↦ decide (t = .queryChi)) Aops = 0 := by
        simp [Aops]
      have hAi0 : QueryOp.callCountPred (fun t ↦ decide (QSearchOp.inv t = .queryChi)) Aops =
          0 := by
        simp [Aops]
      change (QueryOp.callCountPred (fun t ↦ decide (t = .queryChi)) ops : ℝ) ≤ _
      rw [hcnt, hA0, hAi0]
      have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
      have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 ^ p : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hnat : ((2 * 0 + 4 * (0 + (2 ^ p - 1) * (2 + 0 + 0)) + 6 * 1 : ℕ) : ℝ) =
          8 * ((2 ^ p : ℝ) - 1) + 6 := by
        push_cast [hcast]; ring
      rw [hnat]
      linarith

end Papers.arxiv_2510_02399
