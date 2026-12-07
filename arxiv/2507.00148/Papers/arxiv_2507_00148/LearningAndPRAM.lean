module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming-Ball Learning of Low-Sensitivity Extensions and CREW-PRAM Lower Bounds

This module formalizes Section 7 (`app:learning-sensitivity`) and Appendix A (`app:cooknisanun`)
of *Sensitivity and Query Complexity under Uncertainty* (`arXiv:2507.00148`):

- Lemma 7.1 (`lem_neighbors`): if `s_u(f) ≤ s` and `S ⊆ N(x)` has `|S| ≥ 4s + 1`, then `f̃(x)`
  is the strict plurality of `f̃` over `S`.
- Theorem 1.11 (`thm_senball`): any hazard-free extension with `s_u(f) ≤ s` is uniquely determined
  by its values on any Hamming ball `B(x₀, 4s)` in `{0, u, 1}^n`.
- Appendix A (`CREWPRAM`, `lem_pram_Y_bound`, `lem_pram_KL_bound`, `thm_crew_pram_lower_bound`):
  Cook–Dwork–Reischuk lower bound generalized to uncertainty: any CREW-PRAM computing `f̃` runs in
  time `T ≥ log_b(s_u(f))` where `b = (5 + √21) / 2`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 7: Learning Hazard-Free Extensions with Low Sensitivity -/

/-- Hamming distance `D(x, y)` on `K3String n`. -/
def hammingDist3 {n : ℕ} (x y : K3String n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Hamming sphere `S(x, r)` of radius `r` centered at `x` in `K3String n`. -/
def hammingSphere3 {n : ℕ} (x : K3String n) (r : ℕ) : Finset (K3String n) :=
  Finset.univ.filter fun y => hammingDist3 x y = r

/-- Hamming ball `B(x, r)` of radius `r` centered at `x` in `K3String n`. -/
def hammingBall3 {n : ℕ} (x : K3String n) (r : ℕ) : Finset (K3String n) :=
  Finset.univ.filter fun y => hammingDist3 x y ≤ r

/-- Neighborhood `N(x)` of `x` in `K3String n` (strings at Hamming distance `1` from `x`). -/
def neighborhood3 {n : ℕ} (x : K3String n) : Finset (K3String n) :=
  hammingSphere3 x 1

/-- `i`-neighborhood `N_i(x)`: strings differing from `x` at coordinate `i` only. -/
def iNeighborhood3 {n : ℕ} (x : K3String n) (i : Fin n) : Finset (K3String n) :=
  Finset.univ.filter fun y => y i ≠ x i ∧ ∀ j : Fin n, j ≠ i → y j = x j

/-- Plurality (most frequently occurring value in `K3`) of `g` over a finite set `S`. -/
def plurality {α : Type*} (S : Finset α) (g : α → K3) : K3 :=
  let c0 := (S.filter fun y => g y = .false).card
  let cu := (S.filter fun y => g y = .unknown).card
  let c1 := (S.filter fun y => g y = .true).card
  if c1 ≥ c0 ∧ c1 ≥ cu then .true
  else if c0 ≥ cu then .false
  else .unknown

theorem card_iNeighborhood3 {n : ℕ} (x : K3String n) (i : Fin n) :
    (iNeighborhood3 x i).card = 2 := by
  have hbij : (iNeighborhood3 x i).card =
      ((Finset.univ : Finset K3).erase (x i)).card := by
    refine Finset.card_bij (fun y _ => y i) ?_ ?_ ?_
    · intro y hy
      have h := (Finset.mem_filter.mp hy).2
      exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext j
      by_cases hji : j = i
      · subst hji; exact heq
      · exact (h1.2 j hji).trans (h2.2 j hji).symm
    · intro v hv
      have hne : v ≠ x i := (Finset.mem_erase.mp hv).1
      refine ⟨Function.update x i v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simpa using hne
      · intro j hji; simp [hji]
      · simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  decide

theorem card_neighborhood3 {n : ℕ} (x : K3String n) :
    (neighborhood3 x).card = 2 * n := by
  have hEq : neighborhood3 x = (Finset.univ : Finset (Fin n)).biUnion (iNeighborhood3 x) := by
    ext y
    rw [neighborhood3, hammingSphere3, Finset.mem_filter, Finset.mem_biUnion]
    simp only [hammingDist3, Finset.mem_univ, true_and, iNeighborhood3, Finset.mem_filter]
    constructor
    · intro hcard
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i, ?_, ?_⟩
      · have : i ∈ Finset.univ.filter fun j : Fin n => x j ≠ y j := by
          rw [hi]; exact Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2.symm
      · intro j hji
        by_contra hne
        have : j ∈ Finset.univ.filter fun k : Fin n => x k ≠ y k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne h.symm⟩
        rw [hi] at this
        exact hji (Finset.mem_singleton.mp this)
    · rintro ⟨i, hne, hrest⟩
      have hset : (Finset.univ.filter fun j : Fin n => x j ≠ y j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hne.symm]
        · simp [hji, hrest j hji]
      rw [hset, Finset.card_singleton]
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (iNeighborhood3 x) := by
    intro i _ j _ hij
    change Disjoint (iNeighborhood3 x i) (iNeighborhood3 x j)
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have hi := (Finset.mem_filter.mp hyi).2
    have hj := (Finset.mem_filter.mp hyj).2
    exact hi.1 (hj.2 i hij)
  rw [hEq, Finset.card_biUnion hdisj]
  simp [card_iNeighborhood3, mul_comm]

theorem plurality_eq_of_strict_majority {α : Type*} (S : Finset α) (g : α → K3) (v : K3)
    (hv : ∀ w : K3, w ≠ v → (S.filter fun y => g y = w).card < (S.filter fun y => g y = v).card) :
    plurality S g = v := by
  unfold plurality
  cases v with
  | true =>
    have h0 := hv .false (by decide)
    have hu := hv .unknown (by decide)
    have hcond : (S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .false).card ∧
        (S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .unknown).card :=
      ⟨by omega, by omega⟩
    simp [hcond]
  | false =>
    have h1 := hv .true (by decide)
    have hu := hv .unknown (by decide)
    have hnot : ¬ ((S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .false).card ∧
        (S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .unknown).card) := by omega
    have hcond : (S.filter fun y => g y = .false).card ≥ (S.filter fun y => g y = .unknown).card :=
      by omega
    simp [hnot, hcond]
  | unknown =>
    have h1 := hv .true (by decide)
    have h0 := hv .false (by decide)
    have hnot1 : ¬ ((S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .false).card ∧
        (S.filter fun y => g y = .true).card ≥ (S.filter fun y => g y = .unknown).card) := by omega
    have hnot0 : ¬ ((S.filter fun y => g y = .false).card ≥ (S.filter fun y => g y =
      .unknown).card) :=
      by omega
    simp [hnot1, hnot0]

/-- **Lemma 7.1 (`lem:neighbors`) of `arXiv:2507.00148`**:
If `s_u(f) ≤ s` and `S ⊆ N(x)` satisfies `|S| ≥ 4s + 1`, then `f̃(x) = PLU_{y ∈ S} f̃(y)`. -/
theorem lem_neighbors {n : ℕ} (f : Cslib.BooleanFunction n) (s : ℕ) (hs : uSensitivity f ≤ s)
    (x : K3String n) (S : Finset (K3String n)) (hS : S ⊆ neighborhood3 x)
    (hcard : 4 * s + 1 ≤ S.card) :
    hazardFreeExt f x = plurality S (hazardFreeExt f) := by
  symm
  -- Count elements `y ∈ S` with `f̃(y) ≠ f̃(x)`: each lies in `iNeighborhood3 x i` for a
  -- `u`-sensitive coordinate `i ∈ uSensitiveCoords f x`, so there are at most `2 * s` of them!
  have hbad : (S.filter fun y => hazardFreeExt f y ≠ hazardFreeExt f x).card ≤ 2 * s := by
    have hsub : S.filter (fun y => hazardFreeExt f y ≠ hazardFreeExt f x) ⊆
        (uSensitiveCoords f x).biUnion (iNeighborhood3 x) := by
      intro y hy
      have ⟨hyS, hne⟩ := Finset.mem_filter.mp hy
      have hyN := hS hyS
      rw [neighborhood3, hammingSphere3, Finset.mem_filter] at hyN
      have hyN' : (Finset.univ.filter fun j : Fin n => x j ≠ y j).card = 1 := hyN.2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hyN'
      have hxi_ne : y i ≠ x i := by
        have : i ∈ Finset.univ.filter fun j : Fin n => x j ≠ y j := by
          rw [hi]; exact Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2.symm
      have hrest : ∀ j, j ≠ i → y j = x j := fun j hji => by
        by_contra hne'
        have : j ∈ Finset.univ.filter fun k : Fin n => x k ≠ y k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne' h.symm⟩
        rw [hi] at this; exact hji (Finset.mem_singleton.mp this)
      have hy_upd : y = Function.update x i (y i) := by
        funext j; by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hrest j hji]
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y i, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi_ne, hrest⟩⟩
      rwa [← hy_upd]
    have hle1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∑ i ∈ uSensitiveCoords f x, (iNeighborhood3 x i).card =
        2 * uSensitivityAt f x := by
      simp [card_iNeighborhood3, uSensitivityAt_eq_card, mul_comm]
    have hle3 : uSensitivityAt f x ≤ s :=
      (Finset.le_sup (Finset.mem_univ x)).trans hs
    omega
  have hsplit : (S.filter fun y => hazardFreeExt f y = hazardFreeExt f x).card +
      (S.filter fun y => hazardFreeExt f y ≠ hazardFreeExt f x).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) _
  apply plurality_eq_of_strict_majority
  intro w hw
  have hw_le : (S.filter fun y => hazardFreeExt f y = w).card ≤
      (S.filter fun y => hazardFreeExt f y ≠ hazardFreeExt f x).card :=
    Finset.card_le_card fun y hy => by
      have ⟨hyS, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyS, hyw.symm ▸ hw⟩
  omega

/-- **Theorem 1.11 (`thm:senball`) of `arXiv:2507.00148`**:
A hazard-free extension `f̃` with `s_u(f) ≤ s` is uniquely determined by its values on any
Hamming ball `B(x₀, 4s)` in `{0, u, 1}^n`. -/
theorem thm_senball {n : ℕ} (f g : Cslib.BooleanFunction n) (s : ℕ)
    (hf : uSensitivity f ≤ s) (hg : uSensitivity g ≤ s) (x₀ : K3String n)
    (hball : ∀ y ∈ hammingBall3 x₀ (4 * s), hazardFreeExt f y = hazardFreeExt g y) :
    hazardFreeExt f = hazardFreeExt g ∧ f = g := by
  have hall : ∀ r : ℕ, ∀ y : K3String n, hammingDist3 x₀ y ≤ 4 * s + r →
      hazardFreeExt f y = hazardFreeExt g y := by
    intro r
    induction r with
    | zero =>
      intro y hy
      exact hball y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩)
    | succ r ih =>
      intro y hy
      by_cases hle : hammingDist3 x₀ y ≤ 4 * s + r
      · exact ih y hle
      · have hdist : hammingDist3 x₀ y = 4 * s + r + 1 := by omega
        -- For every `i ∈ Diff(x₀, y)`, changing `y i` to `x₀ i` gives a neighbor in `S(x₀, 4s +
        -- r)`.
        let Diff := Finset.univ.filter fun i : Fin n => x₀ i ≠ y i
        let S : Finset (K3String n) := Diff.image fun i => Function.update y i (x₀ i)
        have hS_sub_N : S ⊆ neighborhood3 y := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          have hne : x₀ i ≠ y i := (Finset.mem_filter.mp hi).2
          rw [neighborhood3, hammingSphere3, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hset : (Finset.univ.filter fun j : Fin n => y j ≠ Function.update y i (x₀ i) j) =
              {i} := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hne.symm]
            · simp [hji]
          change (Finset.univ.filter fun j : Fin n => y j ≠ Function.update y i (x₀ i) j).card = 1
          rw [hset, Finset.card_singleton]
        have hS_card : S.card = 4 * s + r + 1 := by
          have hinj : Set.InjOn (fun i : Fin n => Function.update y i (x₀ i)) (Diff : Set (Fin n))
            := by
            intro i hi j hj heq
            by_contra hij
            have h1 := congrFun heq i
            simp only [Function.update_self, Function.update_of_ne hij] at h1
            exact (Finset.mem_filter.mp hi).2 h1
          rw [Finset.card_image_of_injOn hinj]
          exact hdist
        have hS_eq : ∀ z ∈ S, hazardFreeExt f z = hazardFreeExt g z := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          apply ih
          have hset : (Finset.univ.filter fun j : Fin n => x₀ j ≠ Function.update y i (x₀ i) j) =
              Diff.erase i := by
            ext j
            simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          change (Finset.univ.filter fun j : Fin n => x₀ j ≠ Function.update y i (x₀ i) j).card ≤
            4 * s + r
          rw [hset, Finset.card_erase_of_mem hi]
          rw [show Diff.card = 4 * s + r + 1 from hdist]
          omega
        have hplu : plurality S (hazardFreeExt f) = plurality S (hazardFreeExt g) := by
          have hc : ∀ v : K3,
              (S.filter fun z => hazardFreeExt f z = v) =
                S.filter fun z => hazardFreeExt g z = v := fun v => by
            ext z
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hz, h⟩ => ⟨hz, hS_eq z hz ▸ h⟩, fun ⟨hz, h⟩ => ⟨hz, (hS_eq z hz).symm ▸ h⟩⟩
          simp [plurality, hc]
        rw [lem_neighbors f s hf y S hS_sub_N (by omega),
          lem_neighbors g s hg y S hS_sub_N (by omega), hplu]
  have hfun : hazardFreeExt f = hazardFreeExt g := funext fun y =>
    hall n y (((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans (by omega))
  refine ⟨hfun, funext fun y => ?_⟩
  have h := congrFun hfun (ofBitString y)
  rw [hazardFreeExt_ofBitString, hazardFreeExt_ofBitString] at h
  exact Cslib.Logic.Kleene.Value.ofBool_injective h

/-! ## Appendix A: CREW-PRAM Lower Bound under Uncertainty (`app:cooknisanun`) -/

/-- Execution trace `(procState, cellVal)` of a raw CREW-PRAM transition system at step `t`. -/
@[expose] noncomputable def crewRawRun {n : ℕ} {Proc Sigma : Type} (blank : Sigma)
    (embed : K3 ↪ Sigma) (State : Proc → Type) (q0 : ∀ p, State p)
    (readIdx : ∀ p, State p → ℕ+) (writeIdx : ∀ p, State p → ℕ)
    (writeSym : ∀ p, State p → Sigma) (trans : ∀ p, State p → Sigma → State p)
    (I : K3String n) : ℕ → (∀ p, State p) × (ℕ → Sigma)
  | 0 => (q0, fun k => if h : 1 ≤ k ∧ k ≤ n then embed (I ⟨k - 1, by omega⟩) else blank)
  | t + 1 =>
    let prev := crewRawRun blank embed State q0 readIdx writeIdx writeSym trans I t
    let nextQ : ∀ p, State p := fun p => trans p (prev.1 p) (prev.2 (readIdx p (prev.1 p)).val)
    let nextM : ℕ → Sigma := fun k => by
      classical
      exact if h : 1 ≤ k ∧ ∃ p, writeIdx p (nextQ p) = k then
        writeSym (Classical.choose h.2) (nextQ (Classical.choose h.2))
      else prev.2 k
    (nextQ, nextM)

/-- A Concurrent-Read Exclusive-Write Parallel Random Access Machine (CREW-PRAM) over `K3` inputs
(Definition A.1 of `arXiv:2507.00148`). Memory cells are indexed by `ℕ` with cell `0` denoting
"no write"; input `I : K3String n` is stored in cells `1, ..., n`, and output is read from cell `1`
at time `time`. -/
structure CREWPRAM (n : ℕ) where
  /-- Index set of processors. -/
  Proc : Type
  /-- Shared memory alphabet. -/
  Sigma : Type
  /-- Distinguished blank symbol. -/
  blank : Sigma
  /-- Embedding of `{0, u, 1}` into the memory alphabet. -/
  embed : K3 ↪ Sigma
  /-- State space of processor `p`. -/
  State : Proc → Type
  /-- Initial state of processor `p`. -/
  q0 : ∀ p, State p
  /-- Memory cell read by processor `p` in state `q` (`≥ 1`). -/
  readIdx : ∀ p, State p → ℕ+
  /-- Memory cell written by processor `p` in state `q` (`0` means no write). -/
  writeIdx : ∀ p, State p → ℕ
  /-- Symbol written by processor `p` in state `q`. -/
  writeSym : ∀ p, State p → Sigma
  /-- State transition function of processor `p`. -/
  trans : ∀ p, State p → Sigma → State p
  /-- Execution time `T`. -/
  time : ℕ
  /-- Exclusive-write condition holds on every input `I : K3String n` and every step `t < time`. -/
  crew : ∀ (I : K3String n) (t : ℕ), t < time →
    let cur := crewRawRun blank embed State q0 readIdx writeIdx writeSym trans I t
    let nextQ : ∀ p, State p := fun p => trans p (cur.1 p) (cur.2 (readIdx p (cur.1 p)).val)
    ∀ p q : Proc, p ≠ q → writeIdx p (nextQ p) = 0 ∨ writeIdx p (nextQ p) ≠ writeIdx q (nextQ q)

namespace CREWPRAM

/-- Execution trace `(procState, cellVal)` of a `CREWPRAM` at step `t` on input `I`. -/
@[expose] noncomputable def run {n : ℕ} (M : CREWPRAM n) (I : K3String n) (t : ℕ) :
    (∀ p, M.State p) × (ℕ → M.Sigma) :=
  crewRawRun M.blank M.embed M.State M.q0 M.readIdx M.writeIdx M.writeSym M.trans I t

/-- State of processor `p` at time `t` on input `I`. -/
@[expose] noncomputable def procState {n : ℕ} (M : CREWPRAM n) (I : K3String n) (p : M.Proc)
    (t : ℕ) : M.State p :=
  (M.run I t).1 p

/-- Contents of memory cell `k` at time `t` on input `I`. -/
@[expose] noncomputable def cellVal {n : ℕ} (M : CREWPRAM n) (I : K3String n) (k : ℕ)
    (t : ℕ) : M.Sigma :=
  (M.run I t).2 k

/-- `M` computes `f̃` if cell `1` at time `M.time` equals `M.embed (f̃ I)` for all `I`. -/
def Computes {n : ℕ} (M : CREWPRAM n) (f : Cslib.BooleanFunction n) : Prop :=
  ∀ I : K3String n, M.cellVal I 1 M.time = M.embed (hazardFreeExt f I)

/-- Step-`t+1` processor state equation. -/
theorem procState_succ {n : ℕ} (M : CREWPRAM n) (I : K3String n) (p : M.Proc) (t : ℕ) :
    M.procState I p (t + 1) =
      M.trans p (M.procState I p t) (M.cellVal I (M.readIdx p (M.procState I p t)).val t) :=
  rfl

/-- If processor `p` writes to cell `k ≥ 1` at step `t + 1` (`t < M.time`), then cell `k` receives
`M.writeSym p (M.procState I p (t + 1))`. -/
theorem cellVal_succ_of_write {n : ℕ} (M : CREWPRAM n) (I : K3String n) {t : ℕ} (ht : t < M.time)
    {k : ℕ} (hk : 1 ≤ k) {p : M.Proc} (hp : M.writeIdx p (M.procState I p (t + 1)) = k) :
    M.cellVal I k (t + 1) = M.writeSym p (M.procState I p (t + 1)) := by
  classical
  have hex : 1 ≤ k ∧ ∃ q, M.writeIdx q (M.procState I q (t + 1)) = k := ⟨hk, p, hp⟩
  have hdef : M.cellVal I k (t + 1) =
      if h : 1 ≤ k ∧ ∃ q, M.writeIdx q (M.procState I q (t + 1)) = k then
        M.writeSym (Classical.choose h.2) (M.procState I (Classical.choose h.2) (t + 1))
      else M.cellVal I k t := rfl
  rw [hdef, dite_eq_left_of_eq_true (eq_true hex)]
  have hq : M.writeIdx (Classical.choose hex.2) (M.procState I (Classical.choose hex.2) (t + 1)) =
    k := Classical.choose_spec hex.2
  have heq : Classical.choose hex.2 = p := by
    by_contra hne
    have hcrew : M.writeIdx (Classical.choose hex.2)
          (M.procState I (Classical.choose hex.2) (t + 1)) = 0 ∨
        M.writeIdx (Classical.choose hex.2) (M.procState I (Classical.choose hex.2) (t + 1)) ≠
          M.writeIdx p (M.procState I p (t + 1)) :=
      M.crew I t ht (Classical.choose hex.2) p hne
    rcases hcrew with h0 | hdiff
    · rw [hq] at h0; omega
    · exact hdiff (hq.trans hp.symm)
  rw [heq]

/-- If no processor writes to cell `k` at step `t + 1`, then cell `k` retains its value. -/
theorem cellVal_succ_of_no_write {n : ℕ} (M : CREWPRAM n) (I : K3String n) (t : ℕ) (k : ℕ)
    (hno : ∀ p : M.Proc, M.writeIdx p (M.procState I p (t + 1)) ≠ k) :
    M.cellVal I k (t + 1) = M.cellVal I k t := by
  classical
  have hdef : M.cellVal I k (t + 1) =
      if h : 1 ≤ k ∧ ∃ q, M.writeIdx q (M.procState I q (t + 1)) = k then
        M.writeSym (Classical.choose h.2) (M.procState I (Classical.choose h.2) (t + 1))
      else M.cellVal I k t := rfl
  rw [hdef]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h.2; exact absurd hp (hno p)
  · rfl

/-- Set of input indices `i` affecting processor `p` at time `t` on input `I` (Definition A.2). -/
noncomputable def affectsProc {n : ℕ} (M : CREWPRAM n) (p : M.Proc) (I : K3String n) (t : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ v : K3, M.procState (Function.update I i v) p t ≠ M.procState I p t

/-- Set of input indices `i` affecting memory cell `k` at time `t` on input `I` (Definition A.2). -/
noncomputable def affectsCell {n : ℕ} (M : CREWPRAM n) (k : ℕ) (I : K3String n) (t : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ v : K3, M.cellVal (Function.update I i v) k t ≠ M.cellVal I k t

end CREWPRAM

/-- Recurrence sequence `K_t` of Cook–Dwork–Reischuk (L1088–1091). -/
@[expose] def pramK : ℕ → ℕ
  | 0 => 0
  | t + 1 => pramK t + pramL t
where
  /-- Recurrence sequence `L_t` of Cook–Dwork–Reischuk (`L_0 = 1`, `L_{t+1} = L_t + 3 K_{t+1}`). -/
  pramL : ℕ → ℕ
    | 0 => 1
    | t + 1 => pramL t + 3 * (pramK t + pramL t)

/-- Alias for `pramK.pramL` (`L_t`). -/
abbrev pramL : ℕ → ℕ := pramK.pramL

/-- The Cook–Dwork–Reischuk base `b = (5 + √21) / 2`. -/
@[expose] noncomputable def pramBase : ℝ := (5 + Real.sqrt 21) / 2

/-- Conjugate root `b̄ = (5 - √21) / 2`. -/
@[expose] noncomputable def pramBaseConj : ℝ := (5 - Real.sqrt 21) / 2

theorem pramBase_gt_one : 1 < pramBase := by
  have h4 : (4 : ℝ) < Real.sqrt 21 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp only [pramBase]; linarith

/-- Closed-form solution of `(K_t, L_t)` and the bound `L_t ≤ b^t` (L1094–1095). -/
theorem pramK_pramL_closed_form (t : ℕ) :
    (pramK t : ℝ) = (pramBase ^ t - pramBaseConj ^ t) / Real.sqrt 21 ∧
      (pramL t : ℝ) =
        ((3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBase ^ t +
          ((-3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBaseConj ^ t := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 21 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 21)).ne'
  induction t with
  | zero =>
    constructor
    · simp [pramK]
    · simp only [pramL, pramK.pramL, pow_zero, mul_one, Nat.cast_one]
      field_simp [hsne]; ring
  | succ t ih =>
    obtain ⟨ihK, ihL⟩ := ih
    constructor
    · change ((pramK t + pramL t : ℕ) : ℝ) = _
      rw [Nat.cast_add, ihK, ihL]
      have h1 : (pramBase ^ t - pramBaseConj ^ t) / Real.sqrt 21 +
          ((3 + Real.sqrt 21) / (2 * Real.sqrt 21) * pramBase ^ t +
            (-3 + Real.sqrt 21) / (2 * Real.sqrt 21) * pramBaseConj ^ t) =
          ((5 + Real.sqrt 21) / 2 * pramBase ^ t - (5 - Real.sqrt 21) / 2 * pramBaseConj ^ t) /
            Real.sqrt 21 := by
        field_simp [hsne]; ring
      rw [h1, pow_succ', pow_succ']
      rfl
    · change ((pramL t + 3 * (pramK t + pramL t) : ℕ) : ℝ) = _
      push_cast
      rw [ihK, ihL, pow_succ', pow_succ']
      have hA : (3 + Real.sqrt 21) / (2 * Real.sqrt 21) +
          3 * (1 / Real.sqrt 21 + (3 + Real.sqrt 21) / (2 * Real.sqrt 21)) =
          (3 + Real.sqrt 21) / (2 * Real.sqrt 21) * pramBase := by
        dsimp only [pramBase]; field_simp [hsne]; nlinarith [hsq]
      have hB : (-3 + Real.sqrt 21) / (2 * Real.sqrt 21) +
          3 * (-1 / Real.sqrt 21 + (-3 + Real.sqrt 21) / (2 * Real.sqrt 21)) =
          (-3 + Real.sqrt 21) / (2 * Real.sqrt 21) * pramBaseConj := by
        dsimp only [pramBaseConj]; field_simp [hsne]; nlinarith [hsq]
      linear_combination hA * pramBase ^ t + hB * pramBaseConj ^ t

/-- `L_t ≤ b^t` for all `t : ℕ`. -/
theorem pramL_le_base_pow (t : ℕ) : (pramL t : ℝ) ≤ pramBase ^ t := by
  rw [(pramK_pramL_closed_form t).2]
  have hspos : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have h4 : (4 : ℝ) < Real.sqrt 21 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5 : Real.sqrt 21 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbc_nonneg : 0 ≤ pramBaseConj := by dsimp only [pramBaseConj]; linarith
  have hbc_le : pramBaseConj ≤ pramBase := by dsimp only [pramBase, pramBaseConj]; linarith
  have hpow_le : pramBaseConj ^ t ≤ pramBase ^ t := pow_le_pow_left₀ hbc_nonneg hbc_le t
  have hc2 : 0 ≤ (-3 + Real.sqrt 21) / (2 * Real.sqrt 21) :=
    div_nonneg (by linarith) (by positivity)
  calc
    ((3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBase ^ t +
        ((-3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBaseConj ^ t
        ≤ ((3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBase ^ t +
            ((-3 + Real.sqrt 21) / (2 * Real.sqrt 21)) * pramBase ^ t := by gcongr
    _ = pramBase ^ t := by field_simp [hspos.ne']; ring

/-- **Lemmas A.4 and A.5 (with Observation A.6) of `arXiv:2507.00148`**:
`|K(P, I, t)| ≤ K_t` and `|L(M, I, t)| ≤ L_t` for all `P, M, I, t`. -/
theorem lem_pram_KL_bound {n : ℕ} (M : CREWPRAM n) :
    ∀ t ≤ M.time,
      (∀ (p : M.Proc) (I : K3String n), (M.affectsProc p I t).card ≤ pramK t) ∧
      (∀ (k : ℕ) (I : K3String n), (M.affectsCell k I t).card ≤ pramL t) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    constructor
    · intro p I
      have hem : M.affectsProc p I 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        exact hv rfl
      simp [hem, pramK]
    · intro k I
      by_cases hk : 1 ≤ k ∧ k ≤ n
      · have hsub : M.affectsCell k I 0 ⊆ {⟨k - 1, by omega⟩} := by
          intro i hi
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_singleton]
          by_contra hne
          apply hv
          change (if h : 1 ≤ k ∧
            k ≤ n then M.embed (Function.update I i v ⟨k - 1, by omega⟩) else M.blank) =
            (if h : 1 ≤ k ∧ k ≤ n then M.embed (I ⟨k - 1, by omega⟩) else M.blank)
          simp [hk, Function.update_of_ne (Ne.symm hne)]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      · have hem : M.affectsCell k I 0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
          apply hv
          change (if h : 1 ≤ k ∧ k ≤ n then M.embed _ else M.blank) =
            (if h : 1 ≤ k ∧ k ≤ n then M.embed _ else M.blank)
          simp [hk]
        simp [hem, pramL, pramK.pramL]
  | succ t ih =>
    intro htsucc
    have ⟨ihK, ihL⟩ := ih (Nat.le_of_succ_le htsucc)
    have ht : t < M.time := htsucc
    -- Step 1: `|K(p, I, t+1)| ≤ |K(p, I, t)| + |L(readIdx p (q_p^t), I, t)| ≤ K_t + L_t = K_{t+1}`.
    have hK_succ : ∀ (p : M.Proc) (I : K3String n),
        (M.affectsProc p I (t + 1)).card ≤ pramK (t + 1) := by
      intro p I
      let rCell := (M.readIdx p (M.procState I p t)).val
      have hsub : M.affectsProc p I (t + 1) ⊆ M.affectsProc p I t ∪ M.affectsCell rCell I t := by
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ M.affectsProc p I t
        · exact Finset.mem_union_left _ h1
        · refine Finset.mem_union_right _ ?_
          rw [CREWPRAM.affectsCell, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, v, fun hcell => hv ?_⟩
          have hqp : M.procState (Function.update I i v) p t = M.procState I p t := by
            by_contra hne
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hne⟩)
          rw [CREWPRAM.procState_succ, CREWPRAM.procState_succ, hqp]
          exact congrArg (M.trans p (M.procState I p t)) hcell
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add (ihK p I) (ihL rCell I))
    refine ⟨hK_succ, ?_⟩
    -- Step 2: `|L(k, I, t+1)| ≤ L_{t+1}`.
    intro k I
    by_cases hk1 : 1 ≤ k
    · by_cases hwrite : ∃ p : M.Proc, M.writeIdx p (M.procState I p (t + 1)) = k
      · -- Case 1: some processor `p` writes to cell `k` on input `I` at step `t + 1`.
        obtain ⟨p, hp⟩ := hwrite
        have hsub : M.affectsCell k I (t + 1) ⊆ M.affectsProc p I (t + 1) := by
          intro i hi
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, fun hqp => hv ?_⟩
          rw [M.cellVal_succ_of_write I ht hk1 hp,
            M.cellVal_succ_of_write (Function.update I i v) ht hk1 (hqp.symm ▸ hp), hqp]
        have hle1 := (Finset.card_le_card hsub).trans (hK_succ p I)
        have hle2 : pramK (t + 1) ≤ pramL (t + 1) := by
          change pramK t + pramL t ≤ pramL t + 3 * (pramK t + pramL t); omega
        exact hle1.trans hle2
      · -- Case 2: no processor writes to cell `k` on input `I` at step `t + 1`.
        push Not at hwrite
        let Y : Finset (Fin n) :=
          Finset.univ.filter fun i =>
            ∃ (v : K3) (q : M.Proc), M.writeIdx q (M.procState (Function.update I i v) q (t + 1)) =
              k
        have hsub : M.affectsCell k I (t + 1) ⊆ M.affectsCell k I t ∪ Y := by
          intro i hi
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
          by_cases hY : i ∈ Y
          · exact Finset.mem_union_right _ hY
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
            fun hc => hv ?_⟩)
            have hno_v : ∀ q : M.Proc,
                M.writeIdx q (M.procState (Function.update I i v) q (t + 1)) ≠ k := fun q hq =>
              hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, q, hq⟩)
            rw [M.cellVal_succ_of_no_write I t k hwrite,
              M.cellVal_succ_of_no_write (Function.update I i v) t k hno_v, hc]
        -- **Lemma A.4**: `Y.card ≤ 3 * pramK (t + 1)`.
        have hY_le : Y.card ≤ 3 * pramK (t + 1) := by
          -- For each `i ∈ Y`, pick a witness `(v_i, Q_i)` making `Q_i` write to `k` on `I[i ↦
          -- v_i]`.
          have hchoose : ∀ i : Fin n, i ∈ Y →
              ∃ p : K3 × M.Proc, M.writeIdx p.2 (M.procState (Function.update I i p.1) p.2 (t +
                1)) = k :=
            fun i hi => let ⟨v, q, h⟩ := (Finset.mem_filter.mp hi).2; ⟨(v, q), h⟩
          -- Note: `Y` might be empty, in which case `0 ≤ 3 * K_{t+1}` is immediate.
          rcases Y.eq_empty_or_nonempty with hYemp | hYne
          · simp [hYemp]
          have hneProc : Nonempty M.Proc := let ⟨i, hi⟩ := hYne; ⟨(hchoose i hi).choose.2⟩
          let bOf (i : Fin n) : K3 := if h : i ∈ Y then (hchoose i h).choose.1 else .unknown
          let QOf (i : Fin n) : M.Proc :=
            if h : i ∈ Y then (hchoose i h).choose.2
            else Classical.choice hneProc
          have hQspec : ∀ i ∈ Y,
              M.writeIdx (QOf i) (M.procState (Function.update I i (bOf i)) (QOf i) (t + 1)) =
                k := by
            intro i hi
            have hb : bOf i = (hchoose i hi).choose.1 := by simp [bOf, hi]
            have hQ : QOf i = (hchoose i hi).choose.2 := by simp [QOf, hi]
            rw [hb, hQ]
            exact (hchoose i hi).choose_spec
          -- **Observation A.5**: if `i, j ∈ Y` and `QOf i ≠ QOf j`, then either `i` affects `QOf j`
          -- on `I[j ↦ bOf j]` or `j` affects `QOf i` on `I[i ↦ bOf i]`.
          have hobs : ∀ i ∈ Y, ∀ j ∈ Y, QOf i ≠ QOf j →
              i ∈ M.affectsProc (QOf j) (Function.update I j (bOf j)) (t + 1) ∨
                j ∈ M.affectsProc (QOf i) (Function.update I i (bOf i)) (t + 1) := by
            intro i hi j hj hQne
            have hij : i ≠ j := fun h => hQne (congrArg QOf h)
            by_contra hneither
            push Not at hneither
            have h1 : M.procState (Function.update (Function.update I j (bOf j)) i (bOf i))
                (QOf j) (t + 1) = M.procState (Function.update I j (bOf j)) (QOf j) (t + 1) := by
              by_contra hne
              exact hneither.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOf i, hne⟩)
            have h2 : M.procState (Function.update (Function.update I i (bOf i)) j (bOf j))
                (QOf i) (t + 1) = M.procState (Function.update I i (bOf i)) (QOf i) (t + 1) := by
              by_contra hne
              exact hneither.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOf j, hne⟩)
            have hcomm : Function.update (Function.update I j (bOf j)) i (bOf i) =
                Function.update (Function.update I i (bOf i)) j (bOf j) :=
              Function.update_comm hij.symm (bOf j) (bOf i) I
            let I' := Function.update (Function.update I i (bOf i)) j (bOf j)
            have hw1 : M.writeIdx (QOf i) (M.procState I' (QOf i) (t + 1)) = k := by
              rw [h2]; exact hQspec i hi
            have hw2 : M.writeIdx (QOf j) (M.procState I' (QOf j) (t + 1)) = k := by
              change M.writeIdx (QOf j) (M.procState
                (Function.update (Function.update I i (bOf i)) j (bOf j)) (QOf j) (t + 1)) = k
              rw [← hcomm, h1]; exact hQspec j hj
            have hcrew : M.writeIdx (QOf i) (M.procState I' (QOf i) (t + 1)) = 0 ∨
                M.writeIdx (QOf i) (M.procState I' (QOf i) (t + 1)) ≠
                  M.writeIdx (QOf j) (M.procState I' (QOf j) (t + 1)) :=
              M.crew I' t ht (QOf i) (QOf j) hQne
            rcases hcrew with h0 | hdiff
            · rw [hw1] at h0; omega
            · exact hdiff (hw1.trans hw2.symm)
          -- Double count edges `E = {(i, j) ∈ Y × Y | i ∈ affectsProc (QOf j) (I[j ↦ bOf j])
          -- (t+1)}`.
          let E : Finset (Fin n × Fin n) :=
            (Y ×ˢ Y).filter fun p =>
              p.1 ∈ M.affectsProc (QOf p.2) (Function.update I p.2 (bOf p.2)) (t + 1)
          have hE_upper : E.card ≤ Y.card * pramK (t + 1) := by
            have hfib : E.card = ∑ j ∈ Y,
                (Y.filter fun i => i ∈ M.affectsProc (QOf j) (Function.update I j (bOf j)) (t +
                  1)).card := by
              have h1 : E.card = ∑ p ∈ Y ×ˢ Y,
                  if p.1 ∈ M.affectsProc (QOf p.2) (Function.update I p.2 (bOf p.2)) (t + 1)
                  then 1 else 0 := by rw [Finset.card_filter]
              rw [h1, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
            rw [hfib]
            refine (Finset.sum_le_sum (g := fun _ => pramK (t + 1)) fun j _ => ?_).trans ?_
            · have hle_j : (Y.filter fun i =>
                  i ∈ M.affectsProc (QOf j) (Function.update I j (bOf j)) (t + 1)).card ≤
                  (M.affectsProc (QOf j) (Function.update I j (bOf j)) (t + 1)).card :=
                Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
              exact hle_j.trans (hK_succ (QOf j) (Function.update I j (bOf j)))
            · rw [Finset.sum_const, smul_eq_mul]
          -- Lower bound `E`: count pairs `(i, j) ∈ Y × Y` with `QOf i ≠ QOf j`.
          let D : Finset (Fin n × Fin n) := (Y ×ˢ Y).filter fun p => QOf p.1 ≠ QOf p.2
          have hD_lower : Y.card * (Y.card - pramK (t + 1)) ≤ D.card := by
            have hfib : D.card = ∑ i ∈ Y, (Y.filter fun j => QOf i ≠ QOf j).card := by
              have h1 : D.card = ∑ p ∈ Y ×ˢ Y, if QOf p.1 ≠ QOf p.2 then 1 else 0 := by
                simp [D, Finset.card_filter]
              rw [h1, Finset.sum_product]
              refine Finset.sum_congr rfl fun i _ => by simp [Finset.card_filter]
            rw [hfib]
            -- Do `∑_{i ∈ Y} (Y.card - pramK (t+1)) ≤ ∑_{i ∈ Y} |{j ∈ Y | QOf i ≠ QOf j}|`!
            have hper : ∀ i ∈ Y, Y.card - pramK (t + 1) ≤
              (Y.filter fun j => QOf i ≠ QOf j).card := by
              intro i hi
              have hsame_le : (Y.filter fun j => QOf i = QOf j).card ≤ pramK (t + 1) := by
                have hsub_K : (Y.filter fun j => QOf i =
                  QOf j) ⊆ M.affectsProc (QOf i) I (t + 1) := by
                  intro j hj
                  have ⟨hjY, hQeq⟩ := Finset.mem_filter.mp hj
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOf j, fun hst => ?_⟩
                  have hwj : M.writeIdx (QOf i) (M.procState I (QOf i) (t + 1)) = k := by
                    rw [← hst, hQeq]; exact hQspec j hjY
                  exact hwrite (QOf i) hwj
                exact (Finset.card_le_card hsub_K).trans (hK_succ (QOf i) I)
              have hsp := Finset.card_filter_add_card_filter_not (s := Y) (fun j => QOf i = QOf j)
              have hnot : (Y.filter fun j => ¬ QOf i = QOf j) = Y.filter fun j => QOf i ≠ QOf j :=
                rfl
              rw [hnot] at hsp
              omega
            calc
              Y.card * (Y.card - pramK (t + 1)) = ∑ _i ∈ Y, (Y.card - pramK (t + 1)) := by
                simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ i ∈ Y, (Y.filter fun j => QOf i ≠ QOf j).card := Finset.sum_le_sum hper
          -- Every `(i, j) ∈ D` satisfies `(i, j) ∈ E` or `(j, i) ∈ E`, so `D.card ≤ 2 * E.card`.
          have hD_le_2E : D.card ≤ 2 * E.card := by
            let Eswap := E.image Prod.swap
            have hD_sub : D ⊆ E ∪ Eswap := by
              intro p hp
              have ⟨hpYY, hQne⟩ := Finset.mem_filter.mp hp
              have ⟨hp1, hp2⟩ := Finset.mem_product.mp hpYY
              rcases hobs p.1 hp1 p.2 hp2 hQne with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpYY, h1⟩)
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, p.1), ?_, rfl⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, h2⟩
            have hswap_card : Eswap.card ≤ E.card := Finset.card_image_le
            calc
              D.card ≤ (E ∪ Eswap).card := Finset.card_le_card hD_sub
              _ ≤ E.card + Eswap.card := Finset.card_union_le _ _
              _ ≤ 2 * E.card := by omega
          have hmul_le : Y.card * (Y.card - pramK (t + 1)) ≤ Y.card * (2 * pramK (t + 1)) := by
            calc
              Y.card * (Y.card - pramK (t + 1)) ≤ D.card := hD_lower
              _ ≤ 2 * E.card := hD_le_2E
              _ ≤ 2 * (Y.card * pramK (t + 1)) := Nat.mul_le_mul_left 2 hE_upper
              _ = Y.card * (2 * pramK (t + 1)) := by ring
          have hYpos : 0 < Y.card := Finset.card_pos.mpr hYne
          have hsub_le : Y.card - pramK (t + 1) ≤ 2 * pramK (t + 1) :=
            Nat.le_of_mul_le_mul_left hmul_le hYpos
          omega
        exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (ihL k I) hY_le)
    · -- `k = 0`: cell `0` is never written into (since `1 ≤ k` is required in `run`).
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 : ∀ s : ℕ, M.cellVal I 0 s = M.blank := by
        intro s; induction s with
        | zero => simp [CREWPRAM.cellVal, CREWPRAM.run, crewRawRun]
        | succ s ihs =>
          have hdef : M.cellVal I 0 (s + 1) =
              if h : 1 ≤ 0 ∧ ∃ q, M.writeIdx q (M.procState I q (s + 1)) = 0 then
                M.writeSym (Classical.choose h.2) (M.procState I (Classical.choose h.2) (s + 1))
              else M.cellVal I 0 s := rfl
          rw [hdef]; split_ifs with h
          · omega
          · exact ihs
      have hem : M.affectsCell 0 I (t + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        have : M.cellVal (Function.update I i v) 0 (t + 1) = M.blank := by
          clear h0 hv
          induction (t + 1) with
          | zero => simp [CREWPRAM.cellVal, CREWPRAM.run, crewRawRun]
          | succ s ihs =>
            have hdef : M.cellVal (Function.update I i v) 0 (s + 1) =
                if h : 1 ≤ 0 ∧
                  ∃ q, M.writeIdx q (M.procState (Function.update I i v) q (s + 1)) = 0 then
                  M.writeSym (Classical.choose h.2)
                    (M.procState (Function.update I i v) (Classical.choose h.2) (s + 1))
                else M.cellVal (Function.update I i v) 0 s := rfl
            rw [hdef]; split_ifs with h
            · omega
            · exact ihs
        exact hv (this.trans (h0 (t + 1)).symm)
      simp [hem]

/-- **Theorem A.3 (`app:cooknisanun`) of `arXiv:2507.00148`**:
Any CREW-PRAM computing `f̃` runs in time `T` satisfying `s_u(f) ≤ b^T` where `b = (5 + √21)/2`
(equivalently `T ≥ log_b(s_u(f))` when `s_u(f) > 0`). -/
theorem thm_crew_pram_lower_bound {n : ℕ} (f : Cslib.BooleanFunction n) (M : CREWPRAM n)
    (hM : M.Computes f) :
    (uSensitivity f : ℝ) ≤ pramBase ^ M.time ∧
      (0 < uSensitivity f → Real.log (uSensitivity f) / Real.log pramBase ≤ M.time) := by
  classical
  have h1 : (uSensitivity f : ℝ) ≤ pramBase ^ M.time := by
    obtain ⟨I, -, hI⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (K3String n))
      Finset.univ_nonempty (uSensitivityAt f)
    have hsub : uSensitiveCoords f I ⊆ M.affectsCell 1 I M.time := by
      intro i hi
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, fun heq => hv ?_⟩
      rw [hM (Function.update I i v), hM I] at heq
      exact M.embed.injective heq
    have hcard : uSensitivity f ≤ pramL M.time := by
      rw [uSensitivity, hI]
      exact (Finset.card_le_card hsub).trans ((lem_pram_KL_bound M M.time le_rfl).2 1 I)
    exact (Nat.cast_le.mpr hcard).trans (pramL_le_base_pow M.time)
  refine ⟨h1, fun hpos => ?_⟩
  have hb1 : 1 < pramBase := pramBase_gt_one
  have hlog_pos : 0 < Real.log pramBase := Real.log_pos hb1
  rw [div_le_iff₀ hlog_pos]
  have hsu_pos : (0 : ℝ) < uSensitivity f := Nat.cast_pos.mpr hpos
  calc
    Real.log (uSensitivity f) ≤ Real.log (pramBase ^ M.time) :=
      Real.log_le_log hsu_pos h1
    _ = (M.time : ℝ) * Real.log pramBase := Real.log_pow pramBase M.time

/-- Non-vacuity witness for `CREWPRAM`: a concrete 2-processor, 2-step CREW-PRAM computing
`andFun 2` (reading both input bits in parallel at step 1 and combining them into cell 1 at
step 2). -/
theorem crewPRAM_nonvacuity :
    ∃ M : CREWPRAM 2, M.time = 2 ∧ M.Computes (andFun 2) := by
  let k3And (a b : K3) : K3 :=
    match a, b with
    | .false, _ => .false
    | _, .false => .false
    | .true, .true => .true
    | _, _ => .unknown
  let M : CREWPRAM 2 := {
    Proc := Fin 2
    Sigma := K3
    blank := .unknown
    embed := Equiv.refl K3 |>.toEmbedding
    State := fun _ => Bool × K3
    q0 := fun _ => (false, .unknown)
    readIdx := fun p q =>
      if q.1 then (if p = 0 then ⟨4, by decide⟩ else ⟨3, by decide⟩)
      else (if p = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
    writeIdx := fun p q =>
      if q.1 then (if p = 0 then 3 else 4)
      else (if p = 0 then 1 else 0)
    writeSym := fun _ q => q.2
    trans := fun _ q v => if q.1 then (false, k3And q.2 v) else (true, v)
    time := 2
    crew := fun I t ht => by
      dsimp only
      intro p q hpq
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with rfl | rfl
      · fin_cases p <;> fin_cases q
        · exact absurd rfl hpq
        · right; change (3 : ℕ) ≠ 4; decide
        · right; change (4 : ℕ) ≠ 3; decide
        · exact absurd rfl hpq
      · fin_cases p <;> fin_cases q
        · exact absurd rfl hpq
        · right; change (1 : ℕ) ≠ 0; decide
        · left; change (0 : ℕ) = 0; rfl
        · exact absurd rfl hpq
  }
  refine ⟨M, rfl, fun I => ?_⟩
  have hc0 : M.cellVal I 1 0 = I 0 := by
    simp [M, CREWPRAM.cellVal, CREWPRAM.run, crewRawRun]
  have hc1 : M.cellVal I 2 0 = I 1 := by
    simp [M, CREWPRAM.cellVal, CREWPRAM.run, crewRawRun]
  have hp0_1 : M.procState I 0 1 = (true, I 0) := by
    change M.trans 0 (M.q0 0) (M.cellVal I (M.readIdx 0 (M.q0 0)).val 0) = (true, I 0)
    simpa [M] using hc0
  have hp1_1 : M.procState I 1 1 = (true, I 1) := by
    change M.trans 1 (M.q0 1) (M.cellVal I (M.readIdx 1 (M.q0 1)).val 0) = (true, I 1)
    simpa [M] using hc1
  have hcell4_1 : M.cellVal I 4 1 = I 1 := by
    have hw : M.writeIdx 1 (M.procState I 1 1) = 4 := by rw [hp1_1]; rfl
    rw [M.cellVal_succ_of_write I (t := 0) (by decide) (k := 4) (by decide) hw, hp1_1]
  have hp0_2 : M.procState I 0 2 = (false, k3And (I 0) (I 1)) := by
    rw [M.procState_succ I 0 1, hp0_1]
    have hr : (M.readIdx 0 (true, I 0)).val = 4 := rfl
    rw [hr, hcell4_1]
    rfl
  have hcell1_2 : M.cellVal I 1 2 = k3And (I 0) (I 1) := by
    have hw : M.writeIdx 0 (M.procState I 0 2) = 1 := by rw [hp0_2]; rfl
    rw [M.cellVal_succ_of_write I (t := 1) (by decide) (k := 1) le_rfl hw, hp0_2]
  rw [hcell1_2]
  change k3And (I 0) (I 1) = hazardFreeExt (andFun 2) I
  symm
  have hmem0 : ∀ (y : Cslib.BitString 2) (b : Bool),
      I 0 = .ofBool b → y ∈ resolutions I → y 0 = b :=
    fun y b h0 hy => mem_resolutions_iff.mp hy 0 b h0
  have hmem1 : ∀ (y : Cslib.BitString 2) (b : Bool),
      I 1 = .ofBool b → y ∈ resolutions I → y 1 = b :=
    fun y b h1 hy => mem_resolutions_iff.mp hy 1 b h1
  rcases h0 : I 0 with _ | _ | _ <;> rcases h1 : I 1 with _ | _ | _
  · rw [hazardFreeExt_eq_true_iff]; intro y hy
    simp only [andFun_apply, decide_eq_true_eq]
    intro i; fin_cases i
    · exact hmem0 y true h0 hy
    · exact hmem1 y true h1 hy
  · rw [hazardFreeExt_eq_false_iff]; intro y hy
    simp [andFun_apply, hmem1 y false h1 hy]
  · rw [hazardFreeExt_eq_unknown_iff]
    refine ⟨⟨![true, false], mem_resolutions_iff.mpr fun i b hi => by
      fin_cases i
      · cases b <;> cases h0.symm.trans hi; rfl
      · exact absurd (h1.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b),
      by decide⟩,
      ⟨![true, true], mem_resolutions_iff.mpr fun i b hi => by
        fin_cases i
        · cases b <;> cases h0.symm.trans hi; rfl
        · exact absurd (h1.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b),
      by decide⟩⟩
  · rw [hazardFreeExt_eq_false_iff]; intro y hy
    simp [andFun_apply, hmem0 y false h0 hy]
  · rw [hazardFreeExt_eq_false_iff]; intro y hy
    simp [andFun_apply, hmem0 y false h0 hy]
  · rw [hazardFreeExt_eq_false_iff]; intro y hy
    simp [andFun_apply, hmem0 y false h0 hy]
  · rw [hazardFreeExt_eq_unknown_iff]
    refine ⟨⟨![false, true], mem_resolutions_iff.mpr fun i b hi => by
      fin_cases i
      · exact absurd (h0.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
      · cases b <;> cases h1.symm.trans hi; rfl,
      by decide⟩,
      ⟨![true, true], mem_resolutions_iff.mpr fun i b hi => by
        fin_cases i
        · exact absurd (h0.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
        · cases b <;> cases h1.symm.trans hi; rfl,
      by decide⟩⟩
  · rw [hazardFreeExt_eq_false_iff]; intro y hy
    simp [andFun_apply, hmem1 y false h1 hy]
  · rw [hazardFreeExt_eq_unknown_iff]
    refine ⟨⟨![false, false], mem_resolutions_iff.mpr fun i b hi => by
      fin_cases i
      · exact absurd (h0.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
      · exact absurd (h1.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b),
      by decide⟩,
      ⟨![true, true], mem_resolutions_iff.mpr fun i b hi => by
        fin_cases i
        · exact absurd (h0.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
        · exact absurd (h1.symm.trans hi) (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b),
      by decide⟩⟩

end Papers.arxiv_2507_00148
