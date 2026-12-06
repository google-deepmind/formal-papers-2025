module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.Complexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Computability.Complexity.RazSafra
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.CookLevin.MicroMachine
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import CslibFrontier.Computability.Machines.Turing.TM2.Recoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic Inapproximability of `μ(I)` on DAG-3 Instances (Observation 4)

Bridges `PaperLib.Computability` (Cook–Levin 3-SAT completeness and the Dinur–Steurer `megatheorem`
`dinurSteurer_threeSAT_to_setCover`) with `Cslib.Complexity` (`Turing.MultiTapeTM`) to establish the
full unconditional logarithmic hardness of Observation 4 (`main.tex:915-946`):

- `gapExcessMMCFS_log_npHard`: there exists `c₀ > 0` such that the `c₀ * Real.log |E|` gap
  promise problem for `μ(I)` on DAG-3 instances supplied with an explicit MED is unconditionally
  `NP`-hard.
- `P_eq_NP_of_excessMMCFS_c_log`: there exists `c₀ > 0` such that no polynomial-time algorithm
  approximates `μ(I)` on DAG-3 instances with MED within `c₀ * Real.log |E|` unless `P = NP`.
- `P_eq_NP_of_excessMMCFS_o_log`: no polynomial-time algorithm approximates `μ(I)` on DAG-3
  instances with MED within `o(Real.log |E|)` unless `P = NP`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Finite-Stack Normalization for `Turing.FinTM2` -/

private abbrev NormAuxSym (tm : Turing.FinTM2) : Type :=
  Σ l : tm.Λ, Fin (_root_.Computability.stmtPushCount (tm.m l)) × tm.σ

private instance instFintypeNormAuxSym (tm : Turing.FinTM2) : Fintype (NormAuxSym tm) := by
  let _ := tm.ΛFin
  let _ := tm.σFin
  infer_instance

private def NormSym (tm : Turing.FinTM2) (k : tm.K) : Type :=
  let _ := tm.kDecidableEq
  if k = tm.k₀ ∨ k = tm.k₁ then tm.Γ k else NormAuxSym tm

private instance instFiniteNormSym (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite (NormSym tm k) := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  let _ := tm.σFin
  let _ := tm.Γk₀Fin
  dsimp only [NormSym]
  split_ifs with h
  · rcases h with rfl | rfl <;> infer_instance
  · infer_instance

private def evalNormSym (tm : Turing.FinTM2) (k : tm.K) (x : NormSym tm k) :
    Option (tm.Γ k) :=
  let _ := tm.kDecidableEq
  if h : k = tm.k₀ ∨ k = tm.k₁ then
    some (cast (by simp [NormSym, h]) x)
  else
    let a : NormAuxSym tm := cast (by simp [NormSym, h]) x
    _root_.Computability.stmtPushLookup k (tm.m a.1) a.2.1 a.2.2

private lemma evalNormSym_pos (tm : Turing.FinTM2) {k : tm.K} (h : k = tm.k₀ ∨ k = tm.k₁)
    (x : tm.Γ k) :
    evalNormSym tm k (cast (by simp [NormSym, h]) x) = some x := by
  let _ := tm.kDecidableEq
  simp only [evalNormSym, h, ↓reduceDIte]
  congr 1
  exact (cast_cast _ _ _).trans (cast_eq _ _)

private lemma evalNormSym_neg (tm : Turing.FinTM2) {k : tm.K}
    (h : ¬ (k = tm.k₀ ∨ k = tm.k₁)) (a : NormAuxSym tm) :
    evalNormSym tm k (cast (by simp [NormSym, h]) a) =
      _root_.Computability.stmtPushLookup k (tm.m a.1) a.2.1 a.2.2 := by
  let _ := tm.kDecidableEq
  simp only [evalNormSym, h, ↓reduceDIte]
  have hcast :
      cast (by simp [NormSym, h]) (cast (by simp [NormSym, h]) a : NormSym tm k) = a :=
    (cast_cast _ _ _).trans (cast_eq _ _)
  rw [hcast]

private def compileStmtNorm (tm : Turing.FinTM2) :
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) →
      (Fin (_root_.Computability.stmtPushCount q) × tm.σ → NormAuxSym tm) →
      Turing.TM2.Stmt (NormSym tm) tm.Λ tm.σ
  | .push k f q, mkA =>
    let _ := tm.kDecidableEq
    if h : k = tm.k₀ ∨ k = tm.k₁ then
      .push k (fun s ↦ cast (by simp [NormSym, h]) (f s))
        (compileStmtNorm tm q (fun p ↦ mkA (p.1.castSucc, p.2)))
    else
      .push k (fun s ↦ cast (by simp [NormSym, h]) (mkA (Fin.last _, s)))
        (compileStmtNorm tm q (fun p ↦ mkA (p.1.castSucc, p.2)))
  | .peek k f q, mkA =>
    .peek k (fun s o ↦ f s (o.bind (evalNormSym tm k))) (compileStmtNorm tm q mkA)
  | .pop k f q, mkA =>
    .pop k (fun s o ↦ f s (o.bind (evalNormSym tm k))) (compileStmtNorm tm q mkA)
  | .load a q, mkA => .load a (compileStmtNorm tm q mkA)
  | .branch c q₁ q₂, mkA =>
    .branch c
      (compileStmtNorm tm q₁ (fun p ↦ mkA (Fin.castAdd _ p.1, p.2)))
      (compileStmtNorm tm q₂ (fun p ↦ mkA (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

private def decodeNormCfg (tm : Turing.FinTM2)
    (u : Turing.TM2.Cfg (NormSym tm) tm.Λ tm.σ) : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ :=
  ⟨u.l, u.var, fun k ↦ (u.stk k).filterMap (evalNormSym tm k)⟩

private lemma head?_filterMap_of_isSome {α β : Type*} {f : α → Option β} (L : List α)
    (hL : ∀ x ∈ L, (f x).isSome) :
    L.head?.bind f = (L.filterMap f).head? := by
  cases L with
  | nil => rfl
  | cons x xs =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hL x List.mem_cons_self)
    simp [hy]

private lemma filterMap_tail_of_isSome {α β : Type*} {f : α → Option β} (L : List α)
    (hL : ∀ x ∈ L, (f x).isSome) :
    L.tail.filterMap f = (L.filterMap f).tail := by
  cases L with
  | nil => rfl
  | cons x xs =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hL x List.mem_cons_self)
    simp [hy]

private lemma stepAux_compileStmtNorm (tm : Turing.FinTM2)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (mkA : Fin (_root_.Computability.stmtPushCount q) × tm.σ → NormAuxSym tm)
    (hmk : ∀ (i : Fin (_root_.Computability.stmtPushCount q)) (s : tm.σ) (k : tm.K),
      let _ := tm.kDecidableEq
      _root_.Computability.stmtPushLookup k (tm.m (mkA (i, s)).1)
        (mkA (i, s)).2.1 (mkA (i, s)).2.2 =
      _root_.Computability.stmtPushLookup k q i s)
    (v : tm.σ) (S : ∀ k, List (NormSym tm k))
    (hS : ∀ k x, x ∈ S k → (evalNormSym tm k x).isSome) :
    (∀ k x, x ∈ (Turing.TM2.stepAux (compileStmtNorm tm q mkA) v S).stk k →
      (evalNormSym tm k x).isSome) ∧
    decodeNormCfg tm (Turing.TM2.stepAux (compileStmtNorm tm q mkA) v S) =
      Turing.TM2.stepAux q v (fun k ↦ (S k).filterMap (evalNormSym tm k)) := by
  let _ := tm.kDecidableEq
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtNorm]
    split_ifs with hk
    · have hev : evalNormSym tm k (cast (by simp [NormSym, hk]) (f v)) = some (f v) :=
        evalNormSym_pos tm hk (f v)
      have hS' : ∀ k' x, x ∈ Function.update S k
          (cast (by simp [NormSym, hk]) (f v) :: S k) k' →
          (evalNormSym tm k' x).isSome := by
        intro k' x hx
        by_cases hkk' : k' = k
        · subst hkk'
          rw [Function.update_self] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp [hev]
          · exact hS k' x hx
        · rw [Function.update_of_ne hkk'] at hx
          exact hS k' x hx
      have hmk' : ∀ (i : Fin (_root_.Computability.stmtPushCount q)) (s : tm.σ) (k' : tm.K),
          _root_.Computability.stmtPushLookup k' (tm.m (mkA (i.castSucc, s)).1)
            (mkA (i.castSucc, s)).2.1 (mkA (i.castSucc, s)).2.2 =
          _root_.Computability.stmtPushLookup k' q i s := fun i s k' ↦ by
        simpa [_root_.Computability.stmtPushLookup] using hmk i.castSucc s k'
      obtain ⟨hinv, hdec⟩ := ih (fun p ↦ mkA (p.1.castSucc, p.2)) hmk' v _ hS'
      refine ⟨hinv, hdec.trans ?_⟩
      dsimp only [Turing.TM2.stepAux]
      congr 1
      funext k'
      by_cases hkk' : k' = k
      · subst hkk'
        simp [Function.update_self, hev]
      · simp [Function.update_of_ne hkk']
    · have hev : evalNormSym tm k
          (cast (by simp [NormSym, hk]) (mkA (Fin.last _, v))) = some (f v) := by
        rw [evalNormSym_neg tm hk (mkA (Fin.last _, v)), hmk (Fin.last _) v k]
        simp [_root_.Computability.stmtPushLookup]
      have hS' : ∀ k' x, x ∈ Function.update S k
          (cast (by simp [NormSym, hk]) (mkA (Fin.last _, v)) :: S k) k' →
          (evalNormSym tm k' x).isSome := by
        intro k' x hx
        by_cases hkk' : k' = k
        · subst hkk'
          rw [Function.update_self] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp [hev]
          · exact hS k' x hx
        · rw [Function.update_of_ne hkk'] at hx
          exact hS k' x hx
      have hmk' : ∀ (i : Fin (_root_.Computability.stmtPushCount q)) (s : tm.σ) (k' : tm.K),
          _root_.Computability.stmtPushLookup k' (tm.m (mkA (i.castSucc, s)).1)
            (mkA (i.castSucc, s)).2.1 (mkA (i.castSucc, s)).2.2 =
          _root_.Computability.stmtPushLookup k' q i s := fun i s k' ↦ by
        simpa [_root_.Computability.stmtPushLookup] using hmk i.castSucc s k'
      obtain ⟨hinv, hdec⟩ := ih (fun p ↦ mkA (p.1.castSucc, p.2)) hmk' v _ hS'
      refine ⟨hinv, hdec.trans ?_⟩
      dsimp only [Turing.TM2.stepAux]
      congr 1
      funext k'
      by_cases hkk' : k' = k
      · subst hkk'
        simp [Function.update_self, hev]
      · simp [Function.update_of_ne hkk']
  | peek k f q ih =>
    dsimp only [compileStmtNorm, Turing.TM2.stepAux]
    have hhead := head?_filterMap_of_isSome (S k) (hS k)
    rw [hhead]
    exact ih mkA hmk (f v ((S k).filterMap (evalNormSym tm k)).head?) S hS
  | pop k f q ih =>
    dsimp only [compileStmtNorm, Turing.TM2.stepAux]
    have hhead := head?_filterMap_of_isSome (S k) (hS k)
    have hS' : ∀ k' x, x ∈ Function.update S k (S k).tail k' → (evalNormSym tm k' x).isSome := by
      intro k' x hx
      by_cases hkk' : k' = k
      · subst hkk'
        rw [Function.update_self] at hx
        exact hS k' x (List.mem_of_mem_tail hx)
      · rw [Function.update_of_ne hkk'] at hx
        exact hS k' x hx
    obtain ⟨hinv, hdec⟩ := ih mkA hmk (f v ((S k).head?.bind (evalNormSym tm k))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [hhead]
    congr 1
    funext k'
    by_cases hkk' : k' = k
    · subst hkk'
      simp [Function.update_self, filterMap_tail_of_isSome (S k') (hS k')]
    · simp [Function.update_of_ne hkk']
  | load a q ih =>
    exact ih mkA hmk (a v) S hS
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtNorm, Turing.TM2.stepAux]
    cases hc : c v
    · dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkA (Fin.natAdd _ p.1, p.2)) (fun i s k' ↦ ?_) v S hS
      simpa [_root_.Computability.stmtPushLookup] using
        hmk (Fin.natAdd (_root_.Computability.stmtPushCount q₁) i) s k'
    · dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkA (Fin.castAdd _ p.1, p.2)) (fun i s k' ↦ ?_) v S hS
      simpa [_root_.Computability.stmtPushLookup] using
        hmk (Fin.castAdd (_root_.Computability.stmtPushCount q₂) i) s k'
  | goto l =>
    exact ⟨hS, rfl⟩
  | halt =>
    exact ⟨hS, rfl⟩

private noncomputable def normalizeTM2ComputableInPolyTime {α β αΓ βΓ : Type}
    [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : Turing.TM2ComputableInPolyTime ea eb f) :
    { h' : Turing.TM2ComputableInPolyTime ea eb f // ∀ k, Finite (h'.tm.Γ k) } := by
  let tm := h.tm
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  let _ := tm.Γk₀Fin
  have : Finite (tm.Γ tm.k₁) := Finite.of_equiv βΓ h.outputAlphabet.symm
  have h0 : tm.k₀ = tm.k₀ ∨ tm.k₀ = tm.k₁ := Or.inl rfl
  have h1 : tm.k₁ = tm.k₀ ∨ tm.k₁ = tm.k₁ := Or.inr rfl
  let e0 : NormSym tm tm.k₀ ≃ tm.Γ tm.k₀ := Equiv.cast (by simp [NormSym])
  let e1 : NormSym tm tm.k₁ ≃ tm.Γ tm.k₁ := Equiv.cast (by simp [NormSym])
  let m' : tm.Λ → Turing.TM2.Stmt (NormSym tm) tm.Λ tm.σ :=
    fun l ↦ compileStmtNorm tm (tm.m l) (fun p ↦ ⟨l, p.1, p.2⟩)
  let tm' : Turing.FinTM2 :=
    { K := tm.K
      kDecidableEq := tm.kDecidableEq
      kFin := tm.kFin
      k₀ := tm.k₀
      k₁ := tm.k₁
      Γ := NormSym tm
      Λ := tm.Λ
      main := tm.main
      ΛFin := tm.ΛFin
      σ := tm.σ
      initialState := tm.initialState
      σFin := tm.σFin
      Γk₀Fin := Fintype.ofEquiv (tm.Γ tm.k₀) e0.symm
      m := m' }
  refine ⟨{
    tm := tm'
    inputAlphabet := e0.trans h.inputAlphabet
    outputAlphabet := e1.trans h.outputAlphabet
    time := h.time
    outputsFun := fun a ↦ ?_ }, fun k ↦ instFiniteNormSym tm k⟩
  have hsim : ∀ (t : ℕ) (u : Turing.TM2.Cfg (NormSym tm) tm.Λ tm.σ)
      (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (∀ k x, x ∈ u.stk k → (evalNormSym tm k x).isSome) →
      decodeNormCfg tm u = c →
      (flip bind (Turing.TM2.step tm.m))^[t] (some c) =
        some (Turing.haltList tm ((eb (f a)).map h.outputAlphabet.invFun)) →
      ∃ u', (flip bind (Turing.TM2.step m'))^[t] (some u) = some u' ∧
        (∀ k x, x ∈ u'.stk k → (evalNormSym tm k x).isSome) ∧
        decodeNormCfg tm u' = Turing.haltList tm ((eb (f a)).map h.outputAlphabet.invFun) := by
    intro t
    induction t with
    | zero =>
      intro u c hu hdec hc
      obtain rfl := Option.some.inj hc
      exact ⟨u, rfl, hu, hdec⟩
    | succ t ih =>
      intro u c hu hdec hc
      subst hdec
      rcases u with ⟨_ | l, v, S⟩
      · have hnone : flip bind (Turing.TM2.step tm.m)
            (some (decodeNormCfg tm ⟨none, v, S⟩)) = none := rfl
        rw [Function.iterate_succ_apply] at hc
        change (flip bind (Turing.TM2.step tm.m))^[t]
          (flip bind (Turing.TM2.step tm.m) (some (decodeNormCfg tm ⟨none, v, S⟩))) = _ at hc
        rw [hnone] at hc
        have hiter_none : ∀ n, (flip bind (Turing.TM2.step tm.m))^[n] none = none := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply]
            exact ihn
        rw [hiter_none] at hc
        cases hc
      · have hmk : ∀ (i : Fin (_root_.Computability.stmtPushCount (tm.m l)))
            (s : tm.σ) (k : tm.K),
            _root_.Computability.stmtPushLookup k (tm.m (⟨l, i, s⟩ : NormAuxSym tm).1)
              (⟨l, i, s⟩ : NormAuxSym tm).2.1 (⟨l, i, s⟩ : NormAuxSym tm).2.2 =
            _root_.Computability.stmtPushLookup k (tm.m l) i s := fun _ _ _ ↦ rfl
        obtain ⟨hinv, hstep_dec⟩ := stepAux_compileStmtNorm tm (tm.m l)
          (fun p ↦ ⟨l, p.1, p.2⟩) hmk v S hu
        have hstep_orig : Turing.TM2.step tm.m (decodeNormCfg tm ⟨some l, v, S⟩) =
            some (Turing.TM2.stepAux (tm.m l) v (fun k ↦ (S k).filterMap (evalNormSym tm k))) :=
          rfl
        have hc' : (flip bind (Turing.TM2.step tm.m))^[t]
            (some (decodeNormCfg tm (Turing.TM2.stepAux (m' l) v S))) =
            some (Turing.haltList tm ((eb (f a)).map h.outputAlphabet.invFun)) := by
          rw [hstep_dec]
          rw [Function.iterate_succ_apply] at hc
          change (flip Option.bind (Turing.TM2.step tm.m))^[t]
            (Turing.TM2.step tm.m (decodeNormCfg tm ⟨some l, v, S⟩)) = _ at hc
          rw [hstep_orig] at hc
          exact hc
        obtain ⟨u', hu'_step, hu'_inv, hu'_dec⟩ := ih _ _ hinv rfl hc'
        have hm' : Turing.TM2.step m' ⟨some l, v, S⟩ = some (Turing.TM2.stepAux (m' l) v S) := rfl
        refine ⟨u', ?_, hu'_inv, hu'_dec⟩
        rw [Function.iterate_succ_apply]
        change (flip Option.bind (Turing.TM2.step m'))^[t] (Turing.TM2.step m' ⟨some l, v, S⟩) = _
        rw [hm']
        exact hu'_step
  let inList := (ea a).map (e0.trans h.inputAlphabet).invFun
  let initU := Turing.initList tm' inList
  have hinit_inv : ∀ k x, x ∈ initU.stk k → (evalNormSym tm k x).isSome := by
    intro k x hx
    dsimp only [initU, Turing.initList, tm'] at hx
    split_ifs at hx with hk
    · subst hk
      rw [evalNormSym]
      simp
    · cases hx
  have hinit_dec : decodeNormCfg tm initU =
      Turing.initList tm ((ea a).map h.inputAlphabet.invFun) := by
    dsimp only [decodeNormCfg, initU, Turing.initList, tm']
    congr 1
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      simp only [↓reduceDIte, eq_mpr_eq_cast, cast_eq, inList]
      rw [List.filterMap_map]
      have hpt : ∀ x, evalNormSym tm tm.k₀ ((e0.trans h.inputAlphabet).invFun x) =
          some (h.inputAlphabet.invFun x) :=
        fun x ↦ evalNormSym_pos tm h0 (h.inputAlphabet.invFun x)
      induction ea a with
      | nil => rfl
      | cons x xs ihx =>
        rw [List.filterMap_cons_some (show (evalNormSym tm tm.k₀ ∘
            (e0.trans h.inputAlphabet).invFun) x = some (h.inputAlphabet.invFun x) from hpt x),
          List.map_cons, ihx]
    · simp [hk]
  have hout := h.outputsFun a
  have hu'_halt : (flip bind (Turing.TM2.step m'))^[hout.steps] (some initU) =
      some (Turing.haltList tm' ((eb (f a)).map (e1.trans h.outputAlphabet).invFun)) := by
    obtain ⟨u', hu'_step, hu'_inv, hu'_dec⟩ :=
      hsim hout.steps initU _ hinit_inv hinit_dec hout.evals_in_steps
    have hu'_eq : u' = Turing.haltList tm' ((eb (f a)).map (e1.trans h.outputAlphabet).invFun) := by
      have hl : u'.l = none := by
        have := congrArg Turing.TM2.Cfg.l hu'_dec
        simpa [decodeNormCfg, Turing.haltList] using this
      have hv : u'.var = tm.initialState := by
        have := congrArg Turing.TM2.Cfg.var hu'_dec
        simpa [decodeNormCfg, Turing.haltList] using this
      rcases u' with ⟨lu, vu, Su⟩
      dsimp only at hl hv
      subst hl hv
      congr 1
      funext k
      have hstk := congrArg (fun c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk k) hu'_dec
      dsimp only [decodeNormCfg, Turing.haltList] at hstk
      dsimp only [Turing.haltList, tm']
      by_cases hk : k = tm.k₁
      · subst hk
        simp only [↓reduceDIte, eq_mpr_eq_cast, cast_eq] at hstk ⊢
        have hfm : (Su tm.k₁).filterMap (evalNormSym tm tm.k₁) =
            (Su tm.k₁).map (fun x ↦ e1 x) := by
          induction Su tm.k₁ with
          | nil => rfl
          | cons x xs ihx =>
            have hx : evalNormSym tm tm.k₁ x = some (e1 x) := by
              have hxx := evalNormSym_pos tm h1 (e1 x)
              simpa [e1] using hxx
            rw [List.filterMap_cons_some hx, List.map_cons, ihx]
        rw [hfm] at hstk
        have hmap : ((Su tm.k₁).map e1).map e1.symm =
            ((eb (f a)).map h.outputAlphabet.invFun).map e1.symm :=
          congrArg (List.map e1.symm) hstk
        have hcancel : ((Su tm.k₁).map e1).map e1.symm = Su tm.k₁ := by
          simp [List.map_map, Function.comp_def]
        rw [hcancel] at hmap
        simpa [List.map_map, Function.comp_def] using hmap
      · simp only [hk, ↓reduceDIte] at hstk ⊢
        cases hSu : Su k with
        | nil => rfl
        | cons x xs =>
          have hmem : x ∈ Su k := hSu ▸ List.mem_cons_self
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hu'_inv k x hmem)
          have hne : (Su k).filterMap (evalNormSym tm k) ≠ [] := by
            rw [hSu, List.filterMap_cons_some hy]
            exact List.cons_ne_nil _ _
          exact absurd hstk hne
    exact hu'_eq ▸ hu'_step
  exact ⟨⟨hout.steps, hu'_halt⟩, hout.steps_le_m⟩

private theorem computableInPolyTime_to_multiTape_bits {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : _root_.Computability.ComputableInPolyTime encIn encOut f) :
    Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut := by
  obtain ⟨h⟩ := _root_.Computability.computableInPolyTime_iff.1 hf
  obtain ⟨h', hfin⟩ := normalizeTM2ComputableInPolyTime h
  have : ∀ k, Finite (h'.tm.Γ k) := hfin
  exact h'.computableInPolyTime

private theorem computableInPolyTime_to_multiTape_encList {α β αΓ βΓ : Type}
    [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (ha : Function.Injective ea) (hb : Function.Injective eb)
    (hf : _root_.Computability.ComputableInPolyTime ea eb f) :
    Turing.MultiTapeTM.ComputableInPolyTime f
      ((⟨ea, ha⟩ : α ↪ List αΓ).trans (encList (encFinite αΓ)))
      ((⟨eb, hb⟩ : β ↪ List βΓ).trans (encList (encFinite βΓ))) := by
  obtain ⟨h⟩ := _root_.Computability.computableInPolyTime_iff.1 hf
  obtain ⟨h', hfin⟩ := normalizeTM2ComputableInPolyTime h
  have : ∀ k, Finite (h'.tm.Γ k) := hfin
  exact h'.computableInPolyTime_encList ha hb

/-! ### Section 2: `PaperLib.SetCoverInstance` → `Cslib.SetSystem` Bridge -/

private abbrev SetCoverSym : Type := (Unit ⊕ Unit) ⊕ Bool

private noncomputable def encSetCoverBin : _root_.Computability.SetCoverInstance ↪ List Bool :=
  (⟨_root_.Computability.encodeSetCover, _root_.Computability.encodeSetCover_injective⟩ :
    _root_.Computability.SetCoverInstance ↪ List SetCoverSym).trans
    (encList (encFinite SetCoverSym))

private noncomputable def enc3SAT : _root_.Computability.ThreeSATInstance ↪ List Bool :=
  ⟨_root_.Computability.encodeThreeSAT, _root_.Computability.encodeThreeSAT_injective⟩

private def setCoverToSetSystem (H : _root_.Computability.SetCoverInstance) : SetSystem where
  ground := List.range H.numElems
  sets := (List.finRange H.numSets).map fun j ↦
    (List.range H.numElems).filter fun v ↦
      if h : v < H.numElems then decide (⟨v, h⟩ ∈ H.sets j) else false

private lemma setCoverToSetSystem_ground_length (H : _root_.Computability.SetCoverInstance) :
    (setCoverToSetSystem H).ground.length = H.numElems := by
  simp [setCoverToSetSystem]

private lemma setCoverToSetSystem_sets_length (H : _root_.Computability.SetCoverInstance) :
    (setCoverToSetSystem H).sets.length = H.numSets := by
  simp [setCoverToSetSystem]

private lemma mem_setCoverToSetSystem_set_iff (H : _root_.Computability.SetCoverInstance)
    (j : Fin H.numSets) (v : ℕ) (hv : v < H.numElems) :
    v ∈ (setCoverToSetSystem H).sets[j.1]'(by simp [setCoverToSetSystem]) ↔
      ⟨v, hv⟩ ∈ H.sets j := by
  simp [setCoverToSetSystem, hv]

private lemma setCoverToSetSystem_coverable_iff (H : _root_.Computability.SetCoverInstance) :
    (setCoverToSetSystem H).Coverable ↔ H.IsCoverable := by
  let e : Fin H.numSets ≃ Fin (setCoverToSetSystem H).sets.length :=
    finCongr (setCoverToSetSystem_sets_length H).symm
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.symm.toEmbedding, fun v ↦ ?_⟩
    obtain ⟨i, hiC, hmem⟩ := hC v.1 (by simp [setCoverToSetSystem])
    refine ⟨e.symm i, Finset.mem_map.2 ⟨i, hiC, rfl⟩, ?_⟩
    have hmem' : v.1 ∈ (setCoverToSetSystem H).sets[(e.symm i).1]'(by
        simp [setCoverToSetSystem]) := by
      simpa [e] using hmem
    exact (mem_setCoverToSetSystem_set_iff H (e.symm i) v.1 v.2).1 hmem'
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.toEmbedding, fun u hu ↦ ?_⟩
    have hu' : u < H.numElems := by simpa [setCoverToSetSystem] using hu
    obtain ⟨j, hjC, hmem⟩ := hC ⟨u, hu'⟩
    refine ⟨e j, Finset.mem_map.2 ⟨j, hjC, rfl⟩, ?_⟩
    have hmem' := (mem_setCoverToSetSystem_set_iff H j u hu').2 hmem
    simpa [e] using hmem'

private lemma setCoverToSetSystem_optCoverSize_eq (H : _root_.Computability.SetCoverInstance) :
    (setCoverToSetSystem H).optCoverSize = H.minCoverSize := by
  by_cases hcov : H.IsCoverable
  · have hcovS : (setCoverToSetSystem H).Coverable :=
      (setCoverToSetSystem_coverable_iff H).2 hcov
    let e : Fin H.numSets ≃ Fin (setCoverToSetSystem H).sets.length :=
      finCongr (setCoverToSetSystem_sets_length H).symm
    apply le_antisymm
    · obtain ⟨C, hC, hcard⟩ := H.exists_isCover_card_eq_minCoverSize hcov
      have hCS : (setCoverToSetSystem H).IsCover (C.map e.toEmbedding) := by
        intro u hu
        have hu' : u < H.numElems := by simpa [setCoverToSetSystem] using hu
        obtain ⟨j, hjC, hmem⟩ := hC ⟨u, hu'⟩
        refine ⟨e j, Finset.mem_map.2 ⟨j, hjC, rfl⟩, ?_⟩
        simpa [e] using (mem_setCoverToSetSystem_set_iff H j u hu').2 hmem
      exact (SetSystem.optCoverSize_le hCS).trans (by simp [hcard])
    · obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcovS
      have hCH : H.IsCover (C.map e.symm.toEmbedding) := by
        intro v
        obtain ⟨i, hiC, hmem⟩ := hC v.1 (by simp [setCoverToSetSystem])
        refine ⟨e.symm i, Finset.mem_map.2 ⟨i, hiC, rfl⟩, ?_⟩
        have hmem' : v.1 ∈ (setCoverToSetSystem H).sets[(e.symm i).1]'(by
            simp [setCoverToSetSystem]) := by
          simpa [e] using hmem
        exact (mem_setCoverToSetSystem_set_iff H (e.symm i) v.1 v.2).1 hmem'
      exact (H.minCoverSize_le_card hCH).trans (by simp [hcard])
  · rw [SetSystem.optCoverSize_eq_zero_of_not_coverable
        (fun h ↦ hcov ((setCoverToSetSystem_coverable_iff H).1 h)),
      H.minCoverSize_eq_zero_of_not_isCoverable hcov]

private def scSymIsBit : SetCoverSym → Bool
  | .inr _ => true
  | _ => false

private def scSymBitVal : SetCoverSym → Bool
  | .inr b => b
  | _ => false

private def decodeSetCover (w : List SetCoverSym) : SetSystem :=
  let n := (w.filter fun s ↦ decide (s = Sum.inl (Sum.inl ()))).length
  let m := (w.filter fun s ↦ decide (s = Sum.inl (Sum.inr ()))).length
  let bits := (w.filter scSymIsBit).map scSymBitVal
  { ground := List.range n
    sets := (List.range m).map fun j ↦
      (List.range n).filter fun v ↦ bits.getD (j * n + v) false }

private lemma decodeSetCover_encodeSetCover (H : _root_.Computability.SetCoverInstance) :
    decodeSetCover (_root_.Computability.encodeSetCover H) = setCoverToSetSystem H := by
  have henc : _root_.Computability.encodeSetCover H =
      (List.replicate H.numElems (Sum.inl (Sum.inl ()) : SetCoverSym)) ++
      (List.replicate H.numSets (Sum.inl (Sum.inr ()) : SetCoverSym)) ++
      (_root_.Computability.setCoverBits H).map Sum.inr := by
    simp [_root_.Computability.encodeSetCover_def, _root_.Computability.encodeProdList_def,
      _root_.Computability.unaryUnit_def, List.map_replicate, List.append_assoc]
  have hfn : ((_root_.Computability.encodeSetCover H).filter
      fun s ↦ decide (s = Sum.inl (Sum.inl ()))).length = H.numElems := by
    rw [henc]
    simp [List.filter_append, List.filter_map]
  have hfm : ((_root_.Computability.encodeSetCover H).filter
      fun s ↦ decide (s = Sum.inl (Sum.inr ()))).length = H.numSets := by
    rw [henc]
    simp [List.filter_append, List.filter_map]
  have hbits : ((_root_.Computability.encodeSetCover H).filter scSymIsBit).map scSymBitVal =
      _root_.Computability.setCoverBits H := by
    rw [henc]
    simp [scSymIsBit, scSymBitVal, List.filter_append, List.filter_map, List.map_map,
      Function.comp_def]
  dsimp only [decodeSetCover]
  simp_rw [hfn, hfm, hbits]
  dsimp only [setCoverToSetSystem]
  congr 1
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  have hj : j < H.numSets := by simpa using hj1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  refine List.filter_congr fun v hv ↦ ?_
  have hv' : v < H.numElems := List.mem_range.1 hv
  simp only [hv', ↓reduceDIte]
  exact _root_.Computability.setCoverBits_getD_entry H ⟨j, hj⟩ ⟨v, hv'⟩

private theorem computableInPolyTime_decodeSetCover :
    ComputableInPolyTime decodeSetCover (encList (encFinite SetCoverSym)) encSetSystem := by
  let pInlInl : SetCoverSym → Bool := fun s ↦ decide (s = Sum.inl (Sum.inl ()))
  let pInlInr : SetCoverSym → Bool := fun s ↦ decide (s = Sum.inl (Sum.inr ()))
  let pInr : SetCoverSym → Bool := scSymIsBit
  let getB : SetCoverSym → Bool := scSymBitVal
  have hn : ComputableInPolyTime (fun w : List SetCoverSym ↦ (w.filter pInlInl).length)
      (encList (encFinite SetCoverSym)) encUnary :=
    (length_list _).comp (filter (of_finite pInlInl))
  have hm : ComputableInPolyTime (fun w : List SetCoverSym ↦ (w.filter pInlInr).length)
      (encList (encFinite SetCoverSym)) encUnary :=
    (length_list _).comp (filter (of_finite pInlInr))
  have hbitsList : ComputableInPolyTime
      (fun w : List SetCoverSym ↦ (w.filter pInr).map getB)
      (encList (encFinite SetCoverSym)) (encList encBool) :=
    mapWith ((of_finite getB).comp (snd encBool (encFinite SetCoverSym)))
      (const true) (filter (of_finite pInr))
  have hbits : ComputableInPolyTime
      (fun w : List SetCoverSym ↦ (w.filter pInr).map getB)
      (encList (encFinite SetCoverSym)) encBits :=
    (bits_encList_polyTime encBool).2.comp hbitsList
  have hground : ComputableInPolyTime
      (fun w : List SetCoverSym ↦ (List.range (w.filter pInlInl).length).map id)
      (encList (encFinite SetCoverSym)) (encList encNat) :=
    mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) (range.comp hn)
  have hground' : ComputableInPolyTime
      (fun w : List SetCoverSym ↦ List.range (w.filter pInlInl).length)
      (encList (encFinite SetCoverSym)) (encList encNat) := by
    simpa [List.map_id] using hground
  have hsets : ComputableInPolyTime
      (fun w : List SetCoverSym ↦
        (List.range (w.filter pInlInr).length).map fun j ↦
          (List.range (w.filter pInlInl).length).filter fun v ↦
            ((w.filter pInr).map getB).getD (j * (w.filter pInlInl).length + v) false)
      (encList (encFinite SetCoverSym)) (encList (encList encNat)) := by
    refine mapWithInput (encA := encUnary) (range.comp hm) ?_
    let encP := encPair (encList (encFinite SetCoverSym)) encUnary
    have hrangeN : ComputableInPolyTime
        (fun p : List SetCoverSym × ℕ ↦ List.range (p.1.filter pInlInl).length)
        encP (encList encUnary) :=
      range.comp (hn.comp (fst _ _))
    have hfilt : ComputableInPolyTime
        (fun p : List SetCoverSym × ℕ ↦
          (List.range (p.1.filter pInlInl).length).filter fun v ↦
            ((p.1.filter pInr).map getB).getD (p.2 * (p.1.filter pInlInl).length + v) false)
        encP (encList encUnary) := by
      refine filterWithInput (encA := encUnary) hrangeN ?_
      let encQ := encPair encP encUnary
      have hw : ComputableInPolyTime (fun q : (List SetCoverSym × ℕ) × ℕ ↦ q.1.1)
          encQ (encList (encFinite SetCoverSym)) :=
        (fst _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun q : (List SetCoverSym × ℕ) × ℕ ↦ q.1.2)
          encQ encUnary :=
        (snd _ _).comp (fst _ _)
      have hv : ComputableInPolyTime (fun q : (List SetCoverSym × ℕ) × ℕ ↦ q.2)
          encQ encUnary :=
        snd _ _
      have hidx : ComputableInPolyTime
          (fun q : (List SetCoverSym × ℕ) × ℕ ↦
            q.1.2 * (q.1.1.filter pInlInl).length + q.2) encQ encUnary :=
        unary_add' (unary_mul' hj (hn.comp hw)) hv
      exact bitsGetDWithInput (hbits.comp hw) hidx false
    have hmap : ComputableInPolyTime
        (fun p : List SetCoverSym × ℕ ↦
          ((List.range (p.1.filter pInlInl).length).filter fun v ↦
            ((p.1.filter pInr).map getB).getD
              (p.2 * (p.1.filter pInlInl).length + v) false).map id)
        encP (encList encNat) :=
      mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) hfilt
    simpa [List.map_id] using hmap
  exact computableInPolyTime_setSystemMk hground' hsets

private theorem computableInPolyTime_setCoverToSetSystem :
    ComputableInPolyTime setCoverToSetSystem encSetCoverBin encSetSystem := by
  have h1 : ComputableInPolyTime _root_.Computability.encodeSetCover
      encSetCoverBin (encList (encFinite SetCoverSym)) :=
    of_eq fun _ ↦ rfl
  have h2 : ComputableInPolyTime
      (fun H ↦ decodeSetCover (_root_.Computability.encodeSetCover H))
      encSetCoverBin encSetSystem :=
    computableInPolyTime_decodeSetCover.comp h1
  have heq : (fun H ↦ decodeSetCover (_root_.Computability.encodeSetCover H)) =
      setCoverToSetSystem := by
    funext H
    exact decodeSetCover_encodeSetCover H
  rwa [heq] at h2

private theorem computableInPolyTime_threeSAT_to_setCoverBin
    {g : _root_.Computability.ThreeSATInstance → _root_.Computability.SetCoverInstance}
    (hg : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.encodeSetCover g) :
    ComputableInPolyTime g enc3SAT encSetCoverBin := by
  have h1 := computableInPolyTime_to_multiTape_encList
    (αΓ := Bool) (βΓ := SetCoverSym)
    _root_.Computability.encodeThreeSAT_injective
    _root_.Computability.encodeSetCover_injective hg
  exact h1.comp (trans_encList_polyTime enc3SAT (encFinite Bool)).1

/-! ### Section 3: Cook–Levin Bridge (`Cslib.Complexity.SAT` → `threeSATLanguage`) -/

private theorem sat_inNP_paperLib :
    _root_.Computability.InNP encCNF SAT := by
  rw [_root_.Computability.inNP_iff]
  have hV : _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList encCNF id) _root_.Computability.encodeBool
      SAT.verifier :=
    PaperLib.Computability.computableInPolyTime_of_cslib SAT.computableInPolyTime_verifier
  refine ⟨Polynomial.X, SAT.verifier, hV, fun φ ↦ ?_⟩
  constructor
  · intro hφ
    obtain ⟨w, hwlen, hwok⟩ := (SAT.isVerifier φ).1 hφ
    exact ⟨w, by simpa using hwlen.le, hwok⟩
  · rintro ⟨w, _, hwok⟩
    dsimp only [SAT.verifier] at hwok
    exact ⟨SAT.assignment φ w, hwok⟩

private theorem exists_polyTime_SAT_to_threeSAT :
    ∃ f : Cslib.Logic.PL.CNF ℕ → _root_.Computability.ThreeSATInstance,
      ComputableInPolyTime f encCNF enc3SAT ∧
      ∀ φ : Cslib.Logic.PL.CNF ℕ,
        φ ∈ SAT ↔ f φ ∈ _root_.Computability.threeSATLanguage := by
  obtain ⟨f, hf, hiff⟩ := (_root_.Computability.polyTimeManyOneReducible_iff).1
    (_root_.Computability.polyTimeManyOneReducible_of_inNP_threeSAT sat_inNP_paperLib)
  exact ⟨f, computableInPolyTime_to_multiTape_bits (encIn := encCNF) (encOut := enc3SAT) hf, hiff⟩

/-! ### Section 4: Observation 4 — Logarithmic Gap NP-Hardness and `P = NP` Transfer -/

private lemma scToMMCFSInstance_edges_length_le_pow {α : ℚ}
    {H : _root_.Computability.SetCoverInstance} {d : ℕ}
    (h2 : 2 ≤ H.numElems) (hd : 1 ≤ d) (hsets : H.numSets = H.numElems ^ d) :
    (scToMMCFSInstance α (setCoverToSetSystem H)).edges.length ≤ H.numElems ^ (d + 4) := by
  set n := H.numElems
  set S := setCoverToSetSystem H
  have hn_pos : 0 < n := by omega
  have h1 := scToMMCFSInstance_edges_length_le α S
  rw [setCoverToSetSystem_ground_length, setCoverToSetSystem_sets_length, hsets] at h1
  have hpow1 : n ≤ n ^ (d + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn_pos (by omega)
  have hpow2 : n ^ d ≤ n ^ (d + 1) :=
    Nat.pow_le_pow_right hn_pos (Nat.le_succ d)
  have hmul : n ^ d * n = n ^ (d + 1) := (pow_succ n d).symm
  have h7 : (2 * n ^ d + 2) * n + 3 * n ^ d ≤ 8 * n ^ (d + 1) := by
    calc (2 * n ^ d + 2) * n + 3 * n ^ d
        = 2 * (n ^ d * n) + 2 * n + 3 * n ^ d := by ring
      _ ≤ 2 * n ^ (d + 1) + 2 * n ^ (d + 1) + 3 * n ^ (d + 1) := by omega
      _ ≤ 8 * n ^ (d + 1) := by omega
  have h8 : 8 * n ^ (d + 1) ≤ n ^ (d + 4) := by
    have h23 : 8 ≤ n ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left h2 3
    calc 8 * n ^ (d + 1) ≤ n ^ 3 * n ^ (d + 1) := Nat.mul_le_mul_right _ h23
      _ = n ^ (d + 4) := by rw [← pow_add]; congr 1; omega
  exact h1.trans (h7.trans h8)

private lemma two_mul_numElems_le_scEdges {α : ℚ}
    (H : _root_.Computability.SetCoverInstance) :
    2 * H.numElems ≤ (scToMMCFSInstance α (setCoverToSetSystem H)).edges.length := by
  rw [scToMMCFSInstance_edges_length, setCoverToSetSystem_ground_length]
  omega

private def fixedYesSetSystem (m : ℕ) : SetSystem :=
  ⟨List.range m, [List.range m]⟩

private lemma fixedYesSetSystem_coverable (m : ℕ) : (fixedYesSetSystem m).Coverable := by
  refine ⟨{⟨0, by simp [fixedYesSetSystem]⟩}, fun u hu ↦ ?_⟩
  have hu' : u < m := by simpa [fixedYesSetSystem] using hu
  exact ⟨⟨0, by simp [fixedYesSetSystem]⟩, Finset.mem_singleton_self _,
    by simp [fixedYesSetSystem, hu']⟩

private lemma fixedYesSetSystem_opt (m : ℕ) (hm : 0 < m) :
    (fixedYesSetSystem m).optCoverSize = 1 := by
  have hcov := fixedYesSetSystem_coverable m
  apply le_antisymm
  · refine SetSystem.optCoverSize_le (C := {⟨0, by simp [fixedYesSetSystem]⟩}) ?_
    intro u hu
    have hu' : u < m := by simpa [fixedYesSetSystem] using hu
    exact ⟨⟨0, by simp [fixedYesSetSystem]⟩, Finset.mem_singleton_self _,
      by simp [fixedYesSetSystem, hu']⟩
  · refine (SetSystem.le_optCoverSize_iff hcov).2 fun C hC ↦ ?_
    obtain ⟨i, hiC, _⟩ := hC 0 (by simp [fixedYesSetSystem, hm])
    exact Finset.card_pos.2 ⟨i, hiC⟩

private def fixedNoSetSystem (m : ℕ) : SetSystem :=
  ⟨List.range m, (List.range m).map fun i ↦ [i]⟩

private lemma fixedNoSetSystem_coverable (m : ℕ) : (fixedNoSetSystem m).Coverable := by
  refine ⟨Finset.univ, fun u hu ↦ ?_⟩
  have hu' : u < m := by simpa [fixedNoSetSystem] using hu
  exact ⟨⟨u, by simp [fixedNoSetSystem, hu']⟩, Finset.mem_univ _, by simp [fixedNoSetSystem]⟩

private lemma fixedNoSetSystem_opt (m : ℕ) :
    (fixedNoSetSystem m).optCoverSize = m := by
  have hcov := fixedNoSetSystem_coverable m
  apply le_antisymm
  · refine (SetSystem.optCoverSize_le (C := Finset.univ) (fun u hu ↦ ?_)).trans ?_
    · have hu' : u < m := by simpa [fixedNoSetSystem] using hu
      exact ⟨⟨u, by simp [fixedNoSetSystem, hu']⟩, Finset.mem_univ _, by simp [fixedNoSetSystem]⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      simp [fixedNoSetSystem]
  · refine (SetSystem.le_optCoverSize_iff hcov).2 fun C hC ↦ ?_
    have hm_len : (fixedNoSetSystem m).sets.length = m := by simp [fixedNoSetSystem]
    let e : Fin (fixedNoSetSystem m).sets.length ≃ Fin m := finCongr hm_len
    have hsub : Finset.univ ⊆ C.map e.toEmbedding := by
      intro j _
      obtain ⟨i, hiC, hmem⟩ := hC j.1 (by simp [fixedNoSetSystem, j.isLt])
      have hi_eq : i.1 = j.1 := by
        have hmem' : j.1 ∈ (fixedNoSetSystem m).sets[i.1]'i.isLt := hmem
        simp only [fixedNoSetSystem, List.getElem_map, List.getElem_range,
          List.mem_singleton] at hmem'
        exact hmem'.symm
      refine Finset.mem_map.2 ⟨i, hiC, Fin.ext hi_eq⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_map] at hcard
    exact hcard

private lemma fixedNoSetSystem_log_edges_le {α : ℚ} {m : ℕ} (hm : 112 ≤ m) :
    Real.log ((scToMMCFSInstance α (fixedNoSetSystem m)).edges.length : ℝ) ≤ (m : ℝ) := by
  set E := (scToMMCFSInstance α (fixedNoSetSystem m)).edges.length
  have h2m : 2 * m ≤ E := by
    dsimp only [E]
    rw [scToMMCFSInstance_edges_length]
    have hg : (fixedNoSetSystem m).ground.length = m := by simp [fixedNoSetSystem]
    omega
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  have h1 := scToMMCFSInstance_edges_length_le α (fixedNoSetSystem m)
  have hg : (fixedNoSetSystem m).ground.length = m := by simp [fixedNoSetSystem]
  have hs : (fixedNoSetSystem m).sets.length = m := by simp [fixedNoSetSystem]
  rw [hg, hs] at h1
  have hsq : E ≤ (7 * m) ^ 2 := by
    have hquad : (2 * m + 2) * m + 3 * m ≤ 2 * m * m + 5 * m := by nlinarith
    have h5m : 2 * m * m + 5 * m ≤ 49 * m * m := by nlinarith
    calc E ≤ (2 * m + 2) * m + 3 * m := h1
      _ ≤ 2 * m * m + 5 * m := hquad
      _ ≤ 49 * m * m := h5m
      _ = (7 * m) ^ 2 := by ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hE_le_real : (E : ℝ) ≤ (7 * (m : ℝ)) ^ 2 := by exact_mod_cast hsq
  have hlog1 : Real.log (E : ℝ) ≤ 2 * Real.log (7 * (m : ℝ)) := by
    calc Real.log (E : ℝ) ≤ Real.log ((7 * (m : ℝ)) ^ 2) := Real.log_le_log hE_pos hE_le_real
      _ = 2 * Real.log (7 * (m : ℝ)) := by rw [Real.log_pow]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (7 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hlog_sqrt : Real.log (7 * (m : ℝ)) = 2 * Real.log (Real.sqrt (7 * (m : ℝ))) := by
    rw [Real.log_sqrt (by positivity)]; ring
  have hlog_lin : Real.log (Real.sqrt (7 * (m : ℝ))) ≤ Real.sqrt (7 * (m : ℝ)) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hsqrt_bound : Real.sqrt (7 * (m : ℝ)) ≤ (m : ℝ) / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hm112 : (112 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  linarith

/-- **Observation 4 (logarithmic gap NP-hardness, `main.tex:915-946`)**: For any fixed
`α ∈ (0, 1)`, there exists a constant `c₀ > 0` such that the `c₀ * Real.log |E|`-gap promise
problem for `μ(I)` on DAG-3 MMCFS instances supplied with an explicit MED is unconditionally
`NP`-hard. -/
theorem gapExcessMMCFS_log_npHard {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      PromiseProblem.NPHard (encPair encMMCFSWithMED encNat)
        (GapExcessMMCFSFn α hα0 hα1.le (fun p ↦ c₀ * Real.log (p.1.edges.length : ℝ))) := by
  obtain ⟨R, -⟩ :=
    PaperLib.Computability.dinurSteurer_threeSAT_to_setCover (ε := 1 / 2)
      (by norm_num) (by norm_num)
  let c₀ : ℝ := R.c / ((R.α : ℝ) + 4)
  have hc₀_pos : 0 < c₀ := div_pos R.c_pos (by positivity)
  have hc₀_lt_one : c₀ < 1 := by
    have hα_ge : (1 : ℝ) ≤ (R.α : ℝ) := by exact_mod_cast R.one_le_alpha
    have hlt : R.c < (R.α : ℝ) + 4 := R.c_lt_one.trans (by linarith)
    exact (div_lt_one (by positivity)).2 hlt
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (Real.exp (1 / c₀))
  let B : ℕ := max 112 B₀
  have hB112 : 112 ≤ B := le_max_left 112 B₀
  have hB_exp : Real.exp (1 / c₀) < (B : ℝ) :=
    hB₀.trans_le (by exact_mod_cast (le_max_right 112 B₀))
  have hc₀_log_B : 1 < c₀ * Real.log (2 * (B : ℝ)) := by
    have h2B : Real.exp (1 / c₀) < 2 * (B : ℝ) := by
      have hexp_pos : 0 < Real.exp (1 / c₀) := Real.exp_pos _
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) h2B
    rw [Real.log_exp] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hc₀_pos
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
  obtain ⟨L_small, hL_sat, hL_complete⟩ := PaperLib.Computability.exists_small_3sat_list B
  obtain ⟨fSAT, hfSAT, hfSAT_iff⟩ := exists_polyTime_SAT_to_threeSAT
  let g3SAT : _root_.Computability.ThreeSATInstance → MMCFSWithMEDInstance × ℕ := fun ψ ↦
    let H := R.red ψ
    if H.numElems < B then
      if ψ ∈ L_small then (scToMMCFSWithMED α (fixedYesSetSystem B), 1)
      else (scToMMCFSWithMED α (fixedNoSetSystem B), 1)
    else
      (scToMMCFSWithMED α (setCoverToSetSystem H), R.K H.numElems)
  have hg3SAT_poly : ComputableInPolyTime g3SAT enc3SAT (encPair encMMCFSWithMED encNat) := by
    have hred_mt : ComputableInPolyTime R.red enc3SAT encSetCoverBin :=
      computableInPolyTime_threeSAT_to_setCoverBin R.poly_red
    have hS : ComputableInPolyTime (fun ψ ↦ setCoverToSetSystem (R.red ψ)) enc3SAT encSetSystem :=
      computableInPolyTime_setCoverToSetSystem.comp hred_mt
    have hN : ComputableInPolyTime (fun ψ ↦ (R.red ψ).numElems) enc3SAT encUnary := by
      have hlen : ComputableInPolyTime
          (fun ψ ↦ (setCoverToSetSystem (R.red ψ)).ground.length) enc3SAT encUnary :=
        (length_list _).comp (computableInPolyTime_setSystemGround.comp hS)
      simpa [setCoverToSetSystem_ground_length] using hlen
    have hK_lib : _root_.Computability.ComputableInPolyTime encUnary encUnary R.K :=
      (PaperLib.Computability.instHasCslibEncodingUnary.of_cslib.comp R.poly_K).comp
        PaperLib.Computability.instHasCslibEncodingUnary.to_cslib
    have hK_unary : ComputableInPolyTime R.K encUnary encUnary :=
      computableInPolyTime_to_multiTape_bits hK_lib
    have hK : ComputableInPolyTime (fun ψ ↦ R.K (R.red ψ).numElems) enc3SAT encNat :=
      unary_to_binary.comp (hK_unary.comp hN)
    have hlt : ComputableInPolyTime (fun ψ ↦ decide ((R.red ψ).numElems < B)) enc3SAT encBool :=
      unary_lt' hN (const B)
    have hmem_L : ComputableInPolyTime (fun ψ ↦ decide (ψ ∈ L_small)) enc3SAT encBool :=
      computableInPolyTime_to_multiTape_bits (encIn := enc3SAT) (encOut := encBool)
        (PaperLib.Computability.computableInPolyTime_mem_finite_3sat L_small)
    have h_then : ComputableInPolyTime
        (fun ψ ↦ if ψ ∈ L_small then (scToMMCFSWithMED α (fixedYesSetSystem B), 1)
          else (scToMMCFSWithMED α (fixedNoSetSystem B), 1))
        enc3SAT (encPair encMMCFSWithMED encNat) := by
      simpa using hmem_L.ite'
        (const (scToMMCFSWithMED α (fixedYesSetSystem B), 1))
        (const (scToMMCFSWithMED α (fixedNoSetSystem B), 1))
    have h_else : ComputableInPolyTime
        (fun ψ ↦ (scToMMCFSWithMED α (setCoverToSetSystem (R.red ψ)), R.K (R.red ψ).numElems))
        enc3SAT (encPair encMMCFSWithMED encNat) :=
      ((computableInPolyTime_scToMMCFSWithMED α).comp hS).prod hK
    simpa [g3SAT] using hlt.ite' h_then h_else
  refine ⟨c₀, hc₀_pos,
    PromiseProblem.npHard_of_polyTimeReducible_SAT ⟨fun φ ↦ g3SAT (fSAT φ), ?_, ?_, ?_⟩⟩
  · exact hg3SAT_poly.comp hfSAT
  · intro φ hφ
    have hsat : fSAT φ ∈ _root_.Computability.threeSATLanguage := (hfSAT_iff φ).1 hφ
    dsimp only [g3SAT]
    by_cases hlt : (R.red (fSAT φ)).numElems < B
    · have hmem : fSAT φ ∈ L_small :=
        hL_complete _ hsat (lt_of_le_of_lt (R.length_le_numElems _) hlt)
      simp only [hlt, ↓reduceIte, hmem]
      have hcov : (fixedYesSetSystem B).Coverable := fixedYesSetSystem_coverable B
      have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hcov).1
      have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hcov
      refine ⟨?_, hvalid⟩
      simp only [PromiseProblem.mem_yes_gapMin, scToMMCFSWithMED_fst]
      rw [hopt, fixedYesSetSystem_opt B (by omega)]
    · simp only [hlt, ↓reduceIte]
      have hcov : (setCoverToSetSystem (R.red (fSAT φ))).Coverable :=
        (setCoverToSetSystem_coverable_iff _).2 (R.isCoverable _)
      have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hcov).1
      have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hcov
      refine ⟨?_, hvalid⟩
      simp only [PromiseProblem.mem_yes_gapMin, scToMMCFSWithMED_fst]
      rw [hopt, setCoverToSetSystem_optCoverSize_eq, R.sat_minCoverSize _ hsat]
  · intro φ hφ
    have hunsat : fSAT φ ∉ _root_.Computability.threeSATLanguage := fun h ↦ hφ ((hfSAT_iff φ).2 h)
    dsimp only [g3SAT]
    by_cases hlt : (R.red (fSAT φ)).numElems < B
    · have hnotmem : fSAT φ ∉ L_small := fun hm ↦ hunsat (hL_sat _ hm)
      simp only [hlt, ↓reduceIte, hnotmem]
      have hcov : (fixedNoSetSystem B).Coverable := fixedNoSetSystem_coverable B
      have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hcov).1
      have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hcov
      have h2B : 2 * B ≤ (scToMMCFSInstance α (fixedNoSetSystem B)).edges.length := by
        rw [scToMMCFSInstance_edges_length]
        have hg : (fixedNoSetSystem B).ground.length = B := by simp [fixedNoSetSystem]
        omega
      have hlog_ge :
          1 < c₀ * Real.log ((scToMMCFSInstance α (fixedNoSetSystem B)).edges.length : ℝ) := by
        have hpos2B : (0 : ℝ) < 2 * (B : ℝ) := by positivity
        have hle :
            2 * (B : ℝ) ≤ ((scToMMCFSInstance α (fixedNoSetSystem B)).edges.length : ℝ) := by
          exact_mod_cast h2B
        exact hc₀_log_B.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log hpos2B hle) hc₀_pos.le)
      have hlog_le :
          Real.log ((scToMMCFSInstance α (fixedNoSetSystem B)).edges.length : ℝ) ≤ (B : ℝ) :=
        fixedNoSetSystem_log_edges_le hB112
      refine ⟨⟨?_, ?_⟩, hvalid⟩
      · simp only [scToMMCFSWithMED_fst]
        rw [hopt, fixedNoSetSystem_opt B, Nat.cast_one, mul_one]
        calc c₀ * Real.log ((scToMMCFSInstance α (fixedNoSetSystem B)).edges.length : ℝ)
            ≤ 1 * (B : ℝ) := mul_le_mul hc₀_lt_one.le hlog_le (Real.log_nonneg (by
              have : (1 : ℕ) ≤ (scToMMCFSInstance α (fixedNoSetSystem B)).edges.length := by omega
              exact_mod_cast this)) zero_le_one
          _ = (B : ℝ) := one_mul _
      · simp only [scToMMCFSWithMED_fst, Nat.cast_one, mul_one]
        exact hlog_ge
    · simp only [hlt, ↓reduceIte]
      set H := R.red (fSAT φ)
      have hgeB : B ≤ H.numElems := Nat.le_of_not_lt hlt
      have hcov : (setCoverToSetSystem H).Coverable :=
        (setCoverToSetSystem_coverable_iff _).2 (R.isCoverable _)
      have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hcov).1
      have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hcov
      have h2B : 2 * B ≤ (scToMMCFSInstance α (setCoverToSetSystem H)).edges.length :=
        (Nat.mul_le_mul_left 2 hgeB).trans (two_mul_numElems_le_scEdges H)
      have hlog_ge :
          1 < c₀ * Real.log
            ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) := by
        have hpos2B : (0 : ℝ) < 2 * (B : ℝ) := by positivity
        have hle :
            2 * (B : ℝ) ≤
              ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) := by
          exact_mod_cast h2B
        exact hc₀_log_B.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log hpos2B hle) hc₀_pos.le)
      have hE_le :
          (scToMMCFSInstance α (setCoverToSetSystem H)).edges.length ≤ H.numElems ^ (R.α + 4) :=
        scToMMCFSInstance_edges_length_le_pow
          (R.two_le_numElems _) R.one_le_alpha (R.numSets_eq_pow _)
      have hlog_ub :
          c₀ * Real.log ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) ≤
            R.c * Real.log (H.numElems : ℝ) := by
        have hE_pos :
            (0 : ℝ) < ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) := by
          have : 0 < (scToMMCFSInstance α (setCoverToSetSystem H)).edges.length := by omega
          exact_mod_cast this
        have hlogE : Real.log ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) ≤
            ((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ) := by
          have hcast : ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ) ≤
              (H.numElems : ℝ) ^ (R.α + 4) := by exact_mod_cast hE_le
          calc Real.log ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ)
              ≤ Real.log ((H.numElems : ℝ) ^ (R.α + 4)) := Real.log_le_log hE_pos hcast
            _ = ((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ) := by
                rw [Real.log_pow]; push_cast; rfl
        calc c₀ * Real.log ((scToMMCFSInstance α (setCoverToSetSystem H)).edges.length : ℝ)
            ≤ c₀ * (((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogE hc₀_pos.le
          _ = R.c * Real.log (H.numElems : ℝ) := by
              dsimp only [c₀]
              have hne : (R.α : ℝ) + 4 ≠ 0 := by positivity
              field_simp [hne]
      have hK_pos : (0 : ℝ) < (R.K H.numElems : ℝ) := by
        exact_mod_cast (R.one_le_K H.numElems)
      refine ⟨⟨?_, ?_⟩, hvalid⟩
      · simp only [scToMMCFSWithMED_fst]
        rw [hopt, setCoverToSetSystem_optCoverSize_eq]
        exact (mul_le_mul_of_nonneg_right hlog_ub hK_pos.le).trans (R.unsat_minCoverSize _ hunsat)
      · simp only [scToMMCFSWithMED_fst]
        simpa [one_mul] using mul_lt_mul_of_pos_right hlog_ge hK_pos

/-- **Observation 4 (explicit `c₀ * log |E|` inapproximability, `main.tex:915-946`)**: For any
fixed `α ∈ (0, 1)`, there exists a constant `c₀ > 0` such that no polynomial-time algorithm
approximates `μ(I)` on DAG-3 instances (given an MED) within `c₀ * Real.log |E|` for sufficiently
large `|E|` unless `P = NP`. -/
theorem P_eq_NP_of_excessMMCFS_c_log {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {A : MMCFSWithMEDInstance → List ℕ} {ρ : MMCFSWithMEDInstance → ℝ},
        ComputableInPolyTime A encMMCFSWithMED (encList encNat) →
        (minExcessMMCFS α hα0 hα1.le).IsApprox ρ A →
        (∃ N₀ : ℕ, ∀ p : MMCFSWithMEDInstance,
          (minExcessMMCFS α hα0 hα1.le).IsValid p → N₀ ≤ p.1.edges.length →
          ρ p ≤ c₀ * Real.log (p.1.edges.length : ℝ)) →
        ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  obtain ⟨R, -⟩ :=
    PaperLib.Computability.dinurSteurer_threeSAT_to_setCover (ε := 1 / 2)
      (by norm_num) (by norm_num)
  let c₀ : ℝ := R.c / (2 * ((R.α : ℝ) + 4))
  have hc₀_pos : 0 < c₀ := div_pos R.c_pos (by positivity)
  refine ⟨c₀, hc₀_pos, fun {A ρ} hA happrox ⟨N₀, hN₀⟩ {γ} enc ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (max 2 (Real.exp (2 / R.c)))
  let B : ℕ := max B₀ N₀
  have hB₀2 : 2 ≤ B₀ := by
    exact_mod_cast (le_max_left (2 : ℝ) (Real.exp (2 / R.c))).trans hB₀.le
  have hB2 : 2 ≤ B := hB₀2.trans (le_max_left B₀ N₀)
  have hBN₀ : N₀ ≤ B := le_max_right B₀ N₀
  let est : _root_.Computability.SetCoverInstance → ℕ := fun H ↦
    (A (scToMMCFSWithMED α (setCoverToSetSystem H))).length -
      (scEdgesMed (setCoverToSetSystem H)).length
  have hS_bin : ComputableInPolyTime setCoverToSetSystem encSetCoverBin encSetSystem :=
    computableInPolyTime_setCoverToSetSystem
  have hA_bin : ComputableInPolyTime
      (fun H ↦ (A (scToMMCFSWithMED α (setCoverToSetSystem H))).length)
      encSetCoverBin encUnary :=
    (length_list _).comp (hA.comp ((computableInPolyTime_scToMMCFSWithMED α).comp hS_bin))
  have hM_bin : ComputableInPolyTime
      (fun H ↦ (scEdgesMed (setCoverToSetSystem H)).length)
      encSetCoverBin encUnary :=
    (length_list _).comp (computableInPolyTime_scEdgesMed.comp hS_bin)
  have hest_poly_mt : ComputableInPolyTime est encSetCoverBin encUnary :=
    unary_sub' hA_bin hM_bin
  have hest_red_mt : ComputableInPolyTime (fun ψ ↦ est (R.red ψ)) enc3SAT encUnary :=
    hest_poly_mt.comp (computableInPolyTime_threeSAT_to_setCoverBin R.poly_red)
  have hest_red_lib : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ ↦ est (R.red ψ)) :=
    (PaperLib.Computability.computableInPolyTime_of_multiTape hest_red_mt).comp
      PaperLib.Computability.instHasCslibEncodingUnary.of_cslib
  have hest_bound : ∀ ψ : _root_.Computability.ThreeSATInstance, B ≤ (R.red ψ).numElems →
      ((R.red ψ).minCoverSize : ℝ) ≤ (est (R.red ψ) : ℝ) ∧
      (est (R.red ψ) : ℝ) ≤
        (R.c / 2) * Real.log ((R.red ψ).numElems : ℝ) * ((R.red ψ).minCoverSize : ℝ) := by
    intro ψ hgeB
    set H := R.red ψ
    set S := setCoverToSetSystem H
    set p := scToMMCFSWithMED α S
    have hcovS : S.Coverable := (setCoverToSetSystem_coverable_iff H).2 (R.isCoverable ψ)
    have hvalid := scToMMCFSWithMED_valid hα0 hα1 hcovS
    have hE_ge : N₀ ≤ p.1.edges.length := by
      have h2 := two_mul_numElems_le_scEdges (α := α) H
      have : 2 * B ≤ p.1.edges.length := (Nat.mul_le_mul_left 2 hgeB).trans h2
      omega
    have hρ_le : ρ p ≤ c₀ * Real.log (p.1.edges.length : ℝ) := hN₀ p hvalid.1 hE_ge
    have hE_le := scToMMCFSInstance_edges_length_le_pow (α := α)
      (R.two_le_numElems ψ) R.one_le_alpha (R.numSets_eq_pow ψ)
    have hE_pos : (0 : ℝ) < (p.1.edges.length : ℝ) := by
      have h2 := two_mul_numElems_le_scEdges (α := α) H
      have hH2 : 2 ≤ H.numElems := R.two_le_numElems ψ
      have h2B : 0 < p.1.edges.length := by
        dsimp only [p, S]
        rw [scToMMCFSWithMED_fst]
        omega
      exact_mod_cast h2B
    have hlog_ub : c₀ * Real.log (p.1.edges.length : ℝ) ≤
        (R.c / 2) * Real.log (H.numElems : ℝ) := by
      have hcast : (p.1.edges.length : ℝ) ≤ (H.numElems : ℝ) ^ (R.α + 4) := by
        exact_mod_cast hE_le
      have hlogE : Real.log (p.1.edges.length : ℝ) ≤
          ((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ) := by
        calc Real.log (p.1.edges.length : ℝ)
            ≤ Real.log ((H.numElems : ℝ) ^ (R.α + 4)) := Real.log_le_log hE_pos hcast
          _ = ((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ) := by
              rw [Real.log_pow]; push_cast; rfl
      calc c₀ * Real.log (p.1.edges.length : ℝ)
          ≤ c₀ * (((R.α : ℝ) + 4) * Real.log (H.numElems : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogE hc₀_pos.le
        _ = (R.c / 2) * Real.log (H.numElems : ℝ) := by
            dsimp only [c₀]
            have hne : (R.α : ℝ) + 4 ≠ 0 := by positivity
            field_simp [hne]
    have hA_p := happrox p hvalid.1
    have hcost_ge := (minExcessMMCFS α hα0 hα1.le).opt_le p (A p) hvalid.1 hA_p.1
    have hcost_le := hA_p.2
    rw [minExcessMMCFS_cost, minExcessMMCFS_opt, scToMMCFSWithMED_fst, hvalid.2,
      scToMMCFSInstance_optExcess_eq hα0 hα1 hcovS,
      setCoverToSetSystem_optCoverSize_eq] at hcost_ge hcost_le
    have hmed_le_A : (scEdgesMed S).length ≤ (A p).length := by
      have hR : ((scEdgesMed S).length : ℝ) ≤ ((A p).length : ℝ) := by
        have : (0 : ℝ) ≤ (H.minCoverSize : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast hR
    have hest_cast : (est H : ℝ) = ((A p).length : ℝ) - ((scEdgesMed S).length : ℝ) := by
      dsimp only [est, S, p]
      exact Nat.cast_sub hmed_le_A
    rw [hest_cast]
    refine ⟨hcost_ge, hcost_le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (hρ_le.trans hlog_ub) (Nat.cast_nonneg _)
  obtain ⟨q, hq_low, hq_high⟩ :=
    exists_rat_btwn (show (3 / 5 : ℝ) * R.c < (4 / 5 : ℝ) * R.c by linarith [R.c_pos])
  have hq_pos : 0 < q := by
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity [R.c_pos]) hq_low
    exact_mod_cast hq_real_pos
  let num : ℕ := q.num.natAbs
  let den : ℕ := q.den
  have hden_pos : 0 < den := q.pos
  have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hnum_eq : q.num = (num : ℤ) := (Int.natAbs_of_nonneg hnum_nonneg).symm
    rw [hnum_eq, Int.cast_natCast]
  obtain ⟨L_small, hL_sat, hL_complete⟩ := PaperLib.Computability.exists_small_3sat_list B
  have hN_P : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ : _root_.Computability.ThreeSATInstance ↦ (R.red ψ).numElems) :=
    R.poly_red.comp _root_.Computability.computableInPolyTime_numElems_setCover
  have hK_P : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ : _root_.Computability.ThreeSATInstance ↦ R.K (R.red ψ).numElems) :=
    hN_P.comp R.poly_K
  have hlog_P : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ : _root_.Computability.ThreeSATInstance ↦
        PaperLib.Computability.approxLogScaled (R.red ψ).numElems) :=
    hN_P.comp PaperLib.Computability.computableInPolyTime_approxLogScaled
  have hlhs_P : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ : _root_.Computability.ThreeSATInstance ↦
        (10000 * den) * (R.red ψ).numElems * est (R.red ψ)) :=
    ((((_root_.Computability.computableInPolyTime_const _root_.Computability.encodeThreeSAT
        _root_.Computability.unaryUnit (10000 * den)).prodMk hN_P).comp
      _root_.Computability.computableInPolyTime_mul_unary).prodMk hest_red_lib).comp
      _root_.Computability.computableInPolyTime_mul_unary
  have hrhs_P : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit
      (fun ψ : _root_.Computability.ThreeSATInstance ↦
        num * PaperLib.Computability.approxLogScaled (R.red ψ).numElems *
          R.K (R.red ψ).numElems) :=
    ((((_root_.Computability.computableInPolyTime_const _root_.Computability.encodeThreeSAT
        _root_.Computability.unaryUnit num).prodMk hlog_P).comp
      _root_.Computability.computableInPolyTime_mul_unary).prodMk hK_P).comp
      _root_.Computability.computableInPolyTime_mul_unary
  have hcmp_P := (hlhs_P.prodMk hrhs_P).comp _root_.Computability.computableInPolyTime_le_unary
  have hsmall_cond_P := (hN_P.prodMk (_root_.Computability.computableInPolyTime_const
      _root_.Computability.encodeThreeSAT _root_.Computability.unaryUnit B)).comp
    _root_.Computability.computableInPolyTime_lt_unary
  have hdec_P := _root_.Computability.ComputableInPolyTime.ite hsmall_cond_P
    (PaperLib.Computability.computableInPolyTime_mem_finite_3sat L_small) hcmp_P
  let d : _root_.Computability.ThreeSATInstance → Bool := fun ψ ↦
    if (R.red ψ).numElems < B then decide (ψ ∈ L_small)
    else decide
      ((10000 * den) * (R.red ψ).numElems * est (R.red ψ) ≤
        num * PaperLib.Computability.approxLogScaled (R.red ψ).numElems * R.K (R.red ψ).numElems)
  have hd_spec : ∀ ψ : _root_.Computability.ThreeSATInstance,
      ψ ∈ _root_.Computability.threeSATLanguage ↔ d ψ = true := fun ψ ↦ by
    dsimp only [d]
    by_cases hlt : (R.red ψ).numElems < B
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun hsat ↦ hL_complete ψ hsat (lt_of_le_of_lt (R.length_le_numElems ψ) hlt),
        fun hmem ↦ hL_sat ψ hmem⟩
    · have hge_B : B ≤ (R.red ψ).numElems := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      set s := (R.red ψ).numElems
      have hs2 : 2 ≤ s := R.two_le_numElems ψ
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hD_pos : (0 : ℝ) < 10000 * (den : ℝ) * (s : ℝ) := by positivity
      obtain ⟨hlog_low, hlog_high⟩ := PaperLib.Computability.approxLogScaled_div_bounds hs2
      have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs2)
      have hK_pos : (0 : ℝ) < (R.K s : ℝ) := by exact_mod_cast (R.one_le_K s)
      obtain ⟨hest_lo, hest_hi⟩ := hest_bound ψ hge_B
      constructor
      · intro hsat
        have hmin := R.sat_minCoverSize ψ hsat
        rw [hmin] at hest_hi
        have htheta_gt : R.c / 2 < (q : ℝ) * (24 / 25 : ℝ) := by nlinarith
        have h1 : (est (R.red ψ) : ℝ) ≤
            (q : ℝ) * ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
              (R.K s : ℝ) := by
          have hstep1 : (R.c / 2) * Real.log (s : ℝ) ≤
              (q : ℝ) * ((24 / 25 : ℝ) * Real.log (s : ℝ)) := by nlinarith
          have hstep2 : (q : ℝ) * ((24 / 25 : ℝ) * Real.log (s : ℝ)) ≤
              (q : ℝ) * ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_low (by linarith)
          have hstep3 := mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hK_pos.le
          exact hest_hi.trans hstep3
        rw [hq_eq] at h1
        have h2 : (10000 * (den : ℝ) * (s : ℝ)) * (est (R.red ψ) : ℝ) ≤
            (10000 * (den : ℝ) * (s : ℝ)) *
              (((num : ℝ) / (den : ℝ)) *
                ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                (R.K s : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hD_pos.le
        have hrhs_simp :
            (10000 * (den : ℝ) * (s : ℝ)) *
              (((num : ℝ) / (den : ℝ)) *
                ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                (R.K s : ℝ)) =
              (num : ℝ) * (PaperLib.Computability.approxLogScaled s : ℝ) * (R.K s : ℝ) := by
          have hden_ne : (den : ℝ) ≠ 0 := by positivity
          field_simp [hden_ne, ne_of_gt hs_pos]
        rw [hrhs_simp] at h2
        have hcast : (((10000 * den) * s * est (R.red ψ) : ℕ) : ℝ) ≤
            ((num * PaperLib.Computability.approxLogScaled s * R.K s : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast
      · intro hle_nat
        by_contra hunsat
        have hmin := R.unsat_minCoverSize ψ hunsat
        have hest_ge : R.c * Real.log (s : ℝ) * (R.K s : ℝ) ≤ (est (R.red ψ) : ℝ) :=
          hmin.trans hest_lo
        have hcast : (((10000 * den) * s * est (R.red ψ) : ℕ) : ℝ) ≤
            ((num * PaperLib.Computability.approxLogScaled s * R.K s : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        have hdiv : (est (R.red ψ) : ℝ) ≤
            (q : ℝ) * ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
              (R.K s : ℝ) := by
          rw [hq_eq]
          have hrhs_simp :
              (10000 * (den : ℝ) * (s : ℝ)) *
                (((num : ℝ) / (den : ℝ)) *
                  ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                  (R.K s : ℝ)) =
                (num : ℝ) * (PaperLib.Computability.approxLogScaled s : ℝ) * (R.K s : ℝ) := by
            have hden_ne : (den : ℝ) ≠ 0 := by positivity
            field_simp [hden_ne, ne_of_gt hs_pos]
          have hmul : (10000 * (den : ℝ) * (s : ℝ)) * (est (R.red ψ) : ℝ) ≤
              (10000 * (den : ℝ) * (s : ℝ)) *
                (((num : ℝ) / (den : ℝ)) *
                  ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                  (R.K s : ℝ)) := by
            rw [hrhs_simp]
            push_cast at hcast
            linarith
          exact le_of_mul_le_mul_left hmul hD_pos
        have htheta_lt : (q : ℝ) * (26 / 25 : ℝ) < R.c := by nlinarith
        have hupper : (q : ℝ) *
            ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) * (R.K s : ℝ) <
            R.c * Real.log (s : ℝ) * (R.K s : ℝ) := by
          have hstep1 : (q : ℝ) *
              ((PaperLib.Computability.approxLogScaled s : ℝ) / (10000 * (s : ℝ))) ≤
              (q : ℝ) * ((26 / 25 : ℝ) * Real.log (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_high (by linarith)
          have hstep2 :
              (q : ℝ) * ((26 / 25 : ℝ) * Real.log (s : ℝ)) < R.c * Real.log (s : ℝ) := by
            nlinarith
          exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hstep1 hstep2) hK_pos
        linarith
  have hd_lib : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeThreeSAT _root_.Computability.encodeBool d := by
    simpa [d] using hdec_P
  have hd_mt : ComputableInPolyTime d enc3SAT encBool :=
    computableInPolyTime_to_multiTape_bits (encIn := enc3SAT) (encOut := encBool) hd_lib
  have h3SAT_inP : _root_.Computability.threeSATLanguage ∈ P enc3SAT :=
    ⟨d, hd_mt, hd_spec⟩
  obtain ⟨fSAT, hfSAT, hfSAT_iff⟩ := exists_polyTime_SAT_to_threeSAT
  have hSAT_inP : SAT ∈ P encCNF :=
    PolyTimeReducible.mem_P ⟨fSAT, hfSAT, hfSAT_iff⟩ h3SAT_inP
  exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT_inP enc

/-- **Observation 4 (`o(log |E|)` inapproximability, `main.tex:941-946`)**: For any fixed
`α ∈ (0, 1)`, no polynomial-time algorithm approximates `μ(I)` on DAG-3 instances (given an MED)
within any ratio `ρ(p) ∈ o(Real.log |E|)` unless `P = NP`. -/
theorem P_eq_NP_of_excessMMCFS_o_log {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : MMCFSWithMEDInstance → List ℕ} {ρ : MMCFSWithMEDInstance → ℝ}
    (hA : ComputableInPolyTime A encMMCFSWithMED (encList encNat))
    (happrox : (minExcessMMCFS α hα0 hα1.le).IsApprox ρ A)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : MMCFSWithMEDInstance,
      (minExcessMMCFS α hα0 hα1.le).IsValid p → N ≤ p.1.edges.length →
      ρ p ≤ ε * Real.log (p.1.edges.length : ℝ))
    {γ : Type} (enc : γ ↪ List Bool) : P enc = NP enc := by
  obtain ⟨c₀, hc₀, hmain⟩ := P_eq_NP_of_excessMMCFS_c_log hα0 hα1
  exact hmain hA happrox (ho c₀ hc₀) enc

end Papers.arxiv_2504_16744
