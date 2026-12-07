module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjam Garg, Sam Gunn, Mingyuan Wang,
   "Black-Box Crypto is Useless for Pseudorandom Codes", arXiv:2506.01854,
   https://arxiv.org/abs/2506.01854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
public import Papers.arxiv_2506_01854.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Oracle Removal Compiler: Construction, Coupling, and Heavy Queries

Core infrastructure for Figure 1 (`fig-compiler.tex`) and Lemma 3 (`04-prc-ro.tex:14-83`) of
Garg, Gunn, and Wang (`arXiv:2506.01854`):

- Fixed-slot cache packing (`packKey`, `unpackKey`, `unpackKey_packKey`) and compiled key length
  `compiledKeyLen ℓ qLen lam Q τ = ℓ + ⌈λ / τ⌉ * Q * (qLen + 2)`.
- Query-logging eager and lazy oracle handlers (`eagerWithQueries`, `lazyWithQueries`,
  `runTranscript`) together with joint lazy/eager completion (`runWith_lazyWithQueries_complete`).
- The Figure 1 compiler `compiledPRC` and exact preservation of multi-sample pseudorandomness
  (`compiledPRC_multiEncDist_eq`) and soundness (`compiledPRC_soundnessProb_eq`).
- `IdenticalUntilBad` coupling for `Dec` (`dec_lazy_diff_le`) and the `Bad₁` heavy-query miss
  bound (`bad1_prob_le`).
-/

public section

namespace Papers.arxiv_2506_01854

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Key encoding and size bounds -/

/-- Number of decoder simulation rounds `⌈λ / τ⌉` performed by `KeyGen'` in Figure 1. -/
@[expose] noncomputable def sampleRounds (lam : ℕ) (τ : ℝ) : ℕ :=
  Nat.ceil ((lam : ℝ) / τ)

/-- Compiled secret-key bit length `ℓ' = ℓ + ⌈λ / τ⌉ * Q * (qLen + 2)`. -/
noncomputable abbrev compiledKeyLen (ℓ qLen lam Q : ℕ) (τ : ℝ) : ℕ :=
  ℓ + sampleRounds lam τ * Q * (qLen + 2)

/-- Elementary upper bound on `compiledKeyLen`: `ℓ' ≤ ℓ + (λ / τ + 1) * Q * (qLen + 2)`. -/
theorem compiledKeyLen_le (ℓ qLen lam Q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (compiledKeyLen ℓ qLen lam Q τ : ℝ) ≤
      (ℓ : ℝ) + ((lam : ℝ) / τ + 1) * (Q : ℝ) * ((qLen : ℝ) + 2) := by
  unfold compiledKeyLen sampleRounds
  push_cast
  have hceil : (Nat.ceil ((lam : ℝ) / τ) : ℝ) ≤ (lam : ℝ) / τ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg lam) hτ.le)).le
  gcongr

/-- Pack a list of at most `cap` query-answer pairs into `cap * (qLen + 2)` bits using fixed
slots `[present | q₀ ... q_{qLen-1} | ans]`. -/
@[expose] def packCache (cap qLen : ℕ) (cache : List (BitString qLen × Bool)) :
    BitString (cap * (qLen + 2)) :=
  fun i =>
    let slot := i.val / (qLen + 2)
    let off := i.val % (qLen + 2)
    if hslot : slot < cache.length then
      if off = 0 then true
      else if hoff : off - 1 < qLen then (cache[slot]'hslot).1 ⟨off - 1, hoff⟩
      else (cache[slot]'hslot).2
    else false

/-- Unpack a fixed-slot bitstring back into an association list of query-answer pairs. -/
@[expose] def unpackCache (cap qLen : ℕ) (bits : BitString (cap * (qLen + 2))) :
    List (BitString qLen × Bool) :=
  (List.finRange cap).filterMap fun k =>
    if bits ⟨k.val * (qLen + 2), by
        have hk := k.isLt
        calc k.val * (qLen + 2) < (k.val + 1) * (qLen + 2) := by nlinarith
          _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩ then
      some
        (fun j : Fin qLen => bits ⟨k.val * (qLen + 2) + (j.val + 1), by
            have hk := k.isLt; have hj := j.isLt
            calc k.val * (qLen + 2) + (j.val + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
              _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩,
         bits ⟨k.val * (qLen + 2) + (qLen + 1), by
            have hk := k.isLt
            calc k.val * (qLen + 2) + (qLen + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
              _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩)
    else none

/-- `unpackCache` is a left inverse to `packCache` on lists of length at most `cap`. -/
theorem unpackCache_packCache (cap qLen : ℕ) (cache : List (BitString qLen × Bool))
    (hlen : cache.length ≤ cap) :
    unpackCache cap qLen (packCache cap qLen cache) = cache := by
  have hslot_div (k off : ℕ) (hoff : off < qLen + 2) :
      (k * (qLen + 2) + off) / (qLen + 2) = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
      Nat.div_eq_of_lt hoff, zero_add]
  have hslot_mod (k off : ℕ) (hoff : off < qLen + 2) :
      (k * (qLen + 2) + off) % (qLen + 2) = off := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  have hstep : ∀ k : Fin cap,
      (if packCache cap qLen cache ⟨k.val * (qLen + 2), by
          have hk := k.isLt
          calc k.val * (qLen + 2) < (k.val + 1) * (qLen + 2) := by nlinarith
            _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩ = true then
        some
          (fun j : Fin qLen => packCache cap qLen cache ⟨k.val * (qLen + 2) + (j.val + 1), by
              have hk := k.isLt; have hj := j.isLt
              calc k.val * (qLen + 2) + (j.val + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
                _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩,
           packCache cap qLen cache ⟨k.val * (qLen + 2) + (qLen + 1), by
              have hk := k.isLt
              calc k.val * (qLen + 2) + (qLen + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
                _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩)
      else none) = cache[k.val]? := fun k => by
    have hd0 : (k.val * (qLen + 2)) / (qLen + 2) = k.val := by
      have := hslot_div k.val 0 (Nat.succ_pos _); omega
    have hm0 : (k.val * (qLen + 2)) % (qLen + 2) = 0 := by
      have := hslot_mod k.val 0 (Nat.succ_pos _); omega
    have hlt0 : k.val * (qLen + 2) < cap * (qLen + 2) := by
      have hk := k.isLt
      calc k.val * (qLen + 2) < (k.val + 1) * (qLen + 2) := by nlinarith
        _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk
    by_cases hk : k.val < cache.length
    · rw [List.getElem?_eq_getElem hk]
      have hflag : packCache cap qLen cache ⟨k.val * (qLen + 2), hlt0⟩ = true := by
        simp [packCache, hd0, hm0, hk]
      rw [ite_eq_left hflag]
      congr 1
      refine Prod.ext (funext fun j => ?_) ?_
      · have hdj := hslot_div k.val (j.val + 1) (by omega)
        have hmj := hslot_mod k.val (j.val + 1) (by omega)
        simp [packCache, hdj, hmj, hk, j.isLt]
      · have hda := hslot_div k.val (qLen + 1) (by omega)
        have hma := hslot_mod k.val (qLen + 1) (by omega)
        simp [packCache, hda, hma, hk]
    · rw [List.getElem?_eq_none (not_lt.mp hk)]
      have hflag : packCache cap qLen cache ⟨k.val * (qLen + 2), hlt0⟩ = false := by
        simp [packCache, hd0, hk]
      simp [hflag]
  unfold unpackCache
  have hfun : (fun k : Fin cap =>
      if packCache cap qLen cache ⟨k.val * (qLen + 2), by
          have hk := k.isLt
          calc k.val * (qLen + 2) < (k.val + 1) * (qLen + 2) := by nlinarith
            _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩ = true then
        some
          (fun j : Fin qLen => packCache cap qLen cache ⟨k.val * (qLen + 2) + (j.val + 1), by
              have hk := k.isLt; have hj := j.isLt
              calc k.val * (qLen + 2) + (j.val + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
                _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩,
           packCache cap qLen cache ⟨k.val * (qLen + 2) + (qLen + 1), by
              have hk := k.isLt
              calc k.val * (qLen + 2) + (qLen + 1) < (k.val + 1) * (qLen + 2) := by nlinarith
                _ ≤ cap * (qLen + 2) := Nat.mul_le_mul_right _ hk⟩)
      else none) = fun k : Fin cap => cache[k.val]? := funext hstep
  rw [hfun]
  have hval (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have hrange : (List.finRange cap).filterMap (fun k => cache[k.val]?) =
      (List.range cap).filterMap (fun i => cache[i]?) := by
    rw [← hval cap, List.filterMap_map]
    rfl
  rw [hrange]
  have hsplit : List.range cap = List.range cache.length ++
      (List.range (cap - cache.length)).map (cache.length + ·) := by
    have h1 := List.range_add (n := cache.length) (m := cap - cache.length)
    rwa [Nat.add_sub_of_le hlen] at h1
  rw [hsplit, List.filterMap_append, List.filterMap_map]
  have hnone : (List.range (cap - cache.length)).filterMap
      (fun x => cache[cache.length + x]?) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x _
    exact List.getElem?_eq_none (Nat.le_add_right _ _)
  simp only [Function.comp_def]
  rw [hnone, List.append_nil]
  have hmap : (List.range cache.length).filterMap (fun j => cache[j]?) =
      (List.finRange cache.length).map (fun j => cache[j.val]) := by
    rw [← hval cache.length, List.filterMap_map]
    have heq : (fun j : Fin cache.length => cache[j.val]?) =
        fun j : Fin cache.length => some cache[j.val] :=
      funext fun j => List.getElem?_eq_getElem j.isLt
    change (List.finRange cache.length).filterMap (fun j => cache[j.val]?) = _
    rw [heq]
    induction (List.finRange cache.length) with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hmap]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp

/-- Pack `(sk, cache)` into a single `BitString (ℓ + cap * (qLen + 2))`. -/
@[expose] def packKey (ℓ cap qLen : ℕ) (sk : BitString ℓ)
    (cache : List (BitString qLen × Bool)) : BitString (ℓ + cap * (qLen + 2)) :=
  fun i =>
    if h : i.val < ℓ then sk ⟨i.val, h⟩
    else packCache cap qLen cache ⟨i.val - ℓ, by omega⟩

/-- Unpack a `BitString (ℓ + cap * (qLen + 2))` into `(sk, cache)`. -/
@[expose] def unpackKey (ℓ cap qLen : ℕ) (sk' : BitString (ℓ + cap * (qLen + 2))) :
    BitString ℓ × List (BitString qLen × Bool) :=
  (fun i : Fin ℓ => sk' ⟨i.val, by omega⟩,
   unpackCache cap qLen fun j : Fin (cap * (qLen + 2)) => sk' ⟨ℓ + j.val, by omega⟩)

/-- `unpackKey` is a left inverse to `packKey` whenever `cache.length ≤ cap`. -/
theorem unpackKey_packKey (ℓ cap qLen : ℕ) (sk : BitString ℓ)
    (cache : List (BitString qLen × Bool)) (hlen : cache.length ≤ cap) :
    unpackKey ℓ cap qLen (packKey ℓ cap qLen sk cache) = (sk, cache) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp [unpackKey, packKey]
  · have htail : (fun j : Fin (cap * (qLen + 2)) =>
        packKey ℓ cap qLen sk cache ⟨ℓ + j.val, by omega⟩) = packCache cap qLen cache := by
      funext j
      simp [packKey]
    simpa only [unpackKey, htail] using unpackCache_packCache cap qLen cache hlen

/-! ### Uniform RO helpers, transcripts, and lazy/eager simulation -/

/-- Uniform single-bit distribution for a random oracle `R : {0,1}^{qLen} → {0,1}`. -/
@[expose] noncomputable def unifRODist (qLen : ℕ) : BitString qLen → PMF Bool :=
  fun _ => PMF.uniformOfFintype Bool

/-- Evaluation of `unifRODist qLen` at any query yields a fair coin flip. -/
theorem unifRODist_apply (qLen : ℕ) (q : BitString qLen) :
    unifRODist qLen q = PMF.uniformOfFintype Bool := rfl

/-- Completing the empty cache under `unifRODist qLen` yields a uniform random function. -/
theorem complete_empty_unifRODist (qLen : ℕ) :
    RandomOracle.complete (unifRODist qLen) (fun _ => none) =
      PMF.uniformOfFintype (BitString qLen → Bool) := by
  unfold unifRODist
  rw [RandomOracle.complete_empty, PMF.pi_uniformOfFintype]

/-- Eager read-only handler for a fixed Boolean function `F` that logs every query made. -/
@[expose] noncomputable def eagerWithQueries (qLen : ℕ) (q : BitString qLen) :
    StateT ((BitString qLen → Bool) × List (BitString qLen)) PMF Bool :=
  fun st => PMF.pure (st.1 q, (st.1, q :: st.2))

/-- Partial table cache for a random oracle `R : {0,1}^{qLen} → {0,1}`. -/
abbrev ROCache (qLen : ℕ) : Type := RandomOracle.Cache (fun _ : BitString qLen => Bool)

/-- Lazy random-oracle handler that logs every query made in addition to updating its cache. -/
@[expose] noncomputable def lazyWithQueries (qLen : ℕ) (q : BitString qLen) :
    StateT (ROCache qLen × List (BitString qLen)) PMF Bool :=
  fun st => (RandomOracle.answer (unifRODist qLen) q st.1).map fun res =>
    (res.1, (res.2, q :: st.2))

/-- Run an `ROComp` program against a fixed function `F`, returning its output and query list. -/
@[expose] noncomputable def runTranscript {qLen : ℕ} {α : Type}
    (F : BitString qLen → Bool) (program : ROComp qLen α) :
    PMF (α × List (BitString qLen)) :=
  (ProbOracleComp.runWith (eagerWithQueries qLen) program (F, [])).map
    fun res => (res.1, res.2.2)

/-- `eagerWithQueries` never alters the oracle table `F`. -/
theorem eagerWithQueries_table_eq {qLen : ℕ} {α : Type}
    (F : BitString qLen → Bool) (program : ROComp qLen α) (qs₀ : List (BitString qLen))
    {res : α} {F' : BitString qLen → Bool} {qs' : List (BitString qLen)}
    (h : (res, F', qs') ∈
      (ProbOracleComp.runWith (eagerWithQueries qLen) program (F, qs₀)).support) :
    F' = F := by
  exact ProbOracleComp.runWith_invariant (eagerWithQueries qLen) (fun st => st.1 = F)
    (fun q st hst a st' hmem => by
      simp only [eagerWithQueries, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hst)
    program (F, qs₀) rfl res (F', qs') h

/-- Starting `eagerWithQueries` with a pre-existing query list `qs₀` simply appends `qs₀`. -/
theorem runWith_eagerWithQueries_append {qLen : ℕ} {α : Type}
    (F : BitString qLen → Bool) (program : ROComp qLen α) (qs₀ : List (BitString qLen)) :
    ProbOracleComp.runWith (eagerWithQueries qLen) program (F, qs₀) =
      (ProbOracleComp.runWith (eagerWithQueries qLen) program (F, [])).map
        fun res => (res.1, (res.2.1, res.2.2 ++ qs₀)) := by
  symm
  refine ProbOracleComp.runWith_map_state (eagerWithQueries qLen) (eagerWithQueries qLen)
    (fun st => (st.1, st.2 ++ qs₀)) (fun q st => by
      simp [eagerWithQueries, PMF.pure_map]) program (F, [])

/-- Dropping the logged query list from `runTranscript F program` recovers `evalRO F program`. -/
theorem runTranscript_map_fst {qLen : ℕ} {α : Type}
    (F : BitString qLen → Bool) (program : ROComp qLen α) :
    (runTranscript F program).map Prod.fst = evalRO F program := by
  have h1 : (ProbOracleComp.runWith (eagerWithQueries qLen) program (F, [])).map
      (fun res => (res.1, res.2.1)) =
      ProbOracleComp.runWith (fun q (G : BitString qLen → Bool) => PMF.pure (G q, G))
        program F := by
    refine ProbOracleComp.runWith_map_state (eagerWithQueries qLen) _ Prod.fst
      (fun q st => by simp [eagerWithQueries, PMF.pure_map]) program (F, [])
  have h2 : ProbOracleComp.runWith (fun q (G : BitString qLen → Bool) => PMF.pure (G q, G))
      program F = (evalRO F program).map (·, F) := by
    have hro := ProbOracleComp.runWith_readOnly
      (fun q (G : BitString qLen → Bool) => PMF.pure (G q)) program F
    simpa only [evalRO_eq_interpret, PMF.pure_map, OracleComp.evalWith_eq_interpret] using hro
  have hfst := congrArg (PMF.map Prod.fst) (h1.trans h2)
  simp only [PMF.map_comp, Function.comp_def] at hfst
  unfold runTranscript
  rw [PMF.map_comp]
  exact hfst.trans (PMF.map_id _)

/-- Every supported query list in `runTranscript F program` has length at most `Q` when
`program.IsQueryBounded Q`. -/
theorem runTranscript_length_le {qLen : ℕ} {α : Type}
    (F : BitString qLen → Bool) {program : ROComp qLen α} {Q : ℕ}
    (hQ : program.IsQueryBounded Q) {res : α} {qs : List (BitString qLen)}
    (hmem : (res, qs) ∈ (runTranscript F program).support) :
    qs.length ≤ Q := by
  let roUnit : (q : BitString qLen) → StateT Unit PMF Bool := fun q _ => PMF.pure (F q, ())
  have hrep : (ProbOracleComp.runWith (OracleComp.withTranscript roUnit) program ((), [])).map
      (fun r => (r.1, (F, r.2.2.map Sigma.fst))) =
      ProbOracleComp.runWith (eagerWithQueries qLen) program (F, []) := by
    refine ProbOracleComp.runWith_map_state (OracleComp.withTranscript roUnit)
      (eagerWithQueries qLen) (fun st => (F, st.2.map Sigma.fst)) (fun q st => by
        simp [OracleComp.withTranscript, roUnit, eagerWithQueries, PMF.pure_map])
      program ((), [])
  rw [runTranscript, ← hrep, PMF.map_comp, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨r, ⟨u, tr⟩⟩, htr, heq⟩ := hmem
  simp only [Function.comp_def, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hle := ProbOracleComp.transcript_cost_le hQ roUnit htr
  simpa [List.length_map] using hle

/-- Dropping the query log from `lazyWithQueries` recovers `RandomOracle.answer`. -/
theorem runWith_lazyWithQueries_map_cache {qLen : ℕ} {α : Type}
    (program : ROComp qLen α) (cache : ROCache qLen)
    (qs₀ : List (BitString qLen)) :
    (ProbOracleComp.runWith (lazyWithQueries qLen) program (cache, qs₀)).map
      (fun r => (r.1, r.2.1)) =
      ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program cache := by
  refine ProbOracleComp.runWith_map_state (lazyWithQueries qLen)
    (RandomOracle.answer (unifRODist qLen)) Prod.fst (fun q st => by
      simp only [lazyWithQueries, PMF.map_comp, Function.comp_def, Prod.mk.eta]
      exact PMF.map_id _)
    program (cache, qs₀)

/-- Completing the cache after `lazyWithQueries` has the same joint law over `(output, table,
queries)` as completing first and running `eagerWithQueries`. -/
theorem runWith_lazyWithQueries_complete {qLen : ℕ} {α : Type}
    (program : ROComp qLen α) (cache : ROCache qLen)
    (qs₀ : List (BitString qLen)) :
    (ProbOracleComp.runWith (lazyWithQueries qLen) program (cache, qs₀)).bind
      (fun r => (RandomOracle.complete (unifRODist qLen) r.2.1).map fun F =>
        (r.1, (F, r.2.2))) =
      (RandomOracle.complete (unifRODist qLen) cache).bind fun F =>
        ProbOracleComp.runWith (eagerWithQueries qLen) program (F, qs₀) := by
  have hsim := ProbOracleComp.runWith_simulation (lazyWithQueries qLen) (eagerWithQueries qLen)
    (fun st => (RandomOracle.complete (unifRODist qLen) st.1).map (·, st.2))
    (fun q st => by
      have ha := congrArg (PMF.map fun p : Bool × (BitString qLen → Bool) =>
          (p.1, (p.2, q :: st.2))) (RandomOracle.answer_complete (unifRODist qLen) st.1 q)
      simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def] at ha
      simp only [lazyWithQueries, eagerWithQueries, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact ha.trans rfl)
    program (cache, qs₀)
  simpa only [PMF.bind_map, PMF.map_comp, Function.comp_def] using hsim

/-- Any cache entry modified by `lazyWithQueries` was previously `none` and appears in the logged
query list; moreover every logged query becomes `some`. -/
theorem lazyWithQueries_invariant {qLen : ℕ} {α : Type}
    (program : ROComp qLen α) (cache₀ : ROCache qLen)
    {res : α} {cache' : ROCache qLen} {qs : List (BitString qLen)}
    (h : (res, (cache', qs)) ∈
      (ProbOracleComp.runWith (lazyWithQueries qLen) program (cache₀, [])).support) :
    (∀ q, cache' q ≠ cache₀ q → q ∈ qs ∧ cache₀ q = none) ∧
      (∀ q, q ∈ qs → (cache' q).isSome = true) := by
  refine ProbOracleComp.runWith_invariant (lazyWithQueries qLen)
    (fun st => (∀ q, st.1 q ≠ cache₀ q → q ∈ st.2 ∧ cache₀ q = none) ∧
      (∀ q, q ∈ st.2 → (st.1 q).isSome = true))
    (fun q st ⟨hdiff, hsome⟩ a st' hmem => by
      simp only [lazyWithQueries, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨v, c'⟩, hv, heq⟩ := hmem
      cases heq
      cases hq : st.1 q with
      | some w =>
        rw [RandomOracle.answer_of_some _ _ _ _ hq, PMF.mem_support_pure_iff] at hv
        cases hv
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have ⟨hm, hn⟩ := hdiff x hx
          exact ⟨List.mem_cons_of_mem _ hm, hn⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hq]
          · exact hsome x hx'
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hq, PMF.mem_support_map_iff] at hv
        obtain ⟨b, _, hbeq⟩ := hv
        cases hbeq
        have hq0 : cache₀ q = none := by
          by_contra hne
          have ⟨hm, _⟩ := hdiff q (by rw [hq]; exact Ne.symm hne)
          have hs := hsome q hm
          simp [hq] at hs
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · dsimp only at hx ⊢
          by_cases hxq : x = q
          · subst hxq
            exact ⟨List.mem_cons_self, hq0⟩
          · rw [Function.update_of_ne hxq] at hx
            have ⟨hm, hn⟩ := hdiff x hx
            exact ⟨List.mem_cons_of_mem _ hm, hn⟩
        · dsimp only at hx ⊢
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [Function.update_self]
          · by_cases hxq : x = q
            · subst hxq; simp [Function.update_self]
            · rw [Function.update_of_ne hxq]; exact hsome x hx')
    program (cache₀, []) (by simp) res (cache', qs) h

/-! ### The Figure 1 random-oracle removal compiler -/

/-- One round of the compiler's `KeyGen'` loop: draw uniform `x ← {0,1}^n` and run `Dec^R(sk, x)`,
ignoring its output while caching all queries made to `R`. -/
@[expose] noncomputable def sampleStep {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) : ROComp qLen Unit := do
  let x ← ProbOracleComp.sample (ProbComp.uniform (BitString n))
  let _ ← C.dec sk x
  pure ()

/-- `N` rounds of the compiler's `KeyGen'` loop (Figure 1, Step 2). -/
@[expose] noncomputable def sampleLoop {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) : ℕ → ROComp qLen Unit
  | 0 => pure ()
  | N + 1 => do
      let _ ← sampleLoop C sk N
      sampleStep C sk

/-- `sampleStep` makes at most `Q` oracle queries whenever `C.dec sk x` does. -/
theorem sampleStep_isQueryBounded {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (hdec : ∀ x, (C.dec sk x).IsQueryBounded Q) :
    (sampleStep C sk).IsQueryBounded Q := by
  unfold sampleStep
  have h1 : (ProbOracleComp.sample (spec := fun _ : BitString qLen => Bool)
      (ProbComp.uniform (BitString n))).IsQueryBounded 0 :=
    ProbOracleComp.IsQueryBounded.sample _
  have h2 : ∀ x : BitString n, (C.dec sk x >>= fun _ => pure ()).IsQueryBounded Q := fun x => by
    simpa using (hdec x).bind fun _ => OracleComp.IsCostBounded.pure () 0
  simpa using h1.bind h2

/-- `sampleLoop C sk N` makes at most `N * Q` oracle queries. -/
theorem sampleLoop_isQueryBounded {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (hdec : ∀ x, (C.dec sk x).IsQueryBounded Q) :
    ∀ N, (sampleLoop C sk N).IsQueryBounded (N * Q)
  | 0 => by
      simpa [sampleLoop] using
        OracleComp.IsCostBounded.pure (spec := probOracleSpec (fun _ : BitString qLen => Bool))
          (cost := Sum.elim (fun _ => 0) (fun _ => 1)) () 0
  | N + 1 => by
      have ih := sampleLoop_isQueryBounded C sk hdec N
      have hstep := sampleStep_isQueryBounded C sk hdec
      simpa [sampleLoop, Nat.succ_mul] using ih.bind fun _ => hstep

/-- Distribution of the list cache `S` collected during `N` rounds of `sampleLoop`. -/
@[expose] noncomputable def sampleCacheDist {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (N : ℕ) : PMF (List (BitString qLen × Bool)) :=
  (ProbOracleComp.runWith (memoize (unifRODist qLen)) (sampleLoop C sk N) []).map Prod.snd

/-- Characterization of `sampleCacheDist` as the cache projection of memoized `sampleLoop`. -/
theorem sampleCacheDist_eq_map_runWith {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (N : ℕ) :
    sampleCacheDist C sk N =
      (ProbOracleComp.runWith (memoize (unifRODist qLen)) (sampleLoop C sk N) []).map Prod.snd :=
  rfl

/-- Every list cache sampled by `sampleCacheDist C sk N` has length at most `N * Q`. -/
theorem sampleCacheDist_length_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (hdec : ∀ x, (C.dec sk x).IsQueryBounded Q) (N : ℕ)
    {L : List (BitString qLen × Bool)} (hL : L ∈ (sampleCacheDist C sk N).support) :
    L.length ≤ N * Q := by
  rw [sampleCacheDist, PMF.mem_support_map_iff] at hL
  obtain ⟨⟨u, L'⟩, hmem, rfl⟩ := hL
  have hb := RandomOracle.memoize_cache_bounds_prob (unifRODist qLen) (sampleLoop C sk N)
    (fun _ => 0) (N * Q) 0 (sampleLoop_isQueryBounded C sk hdec N)
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) [] L' u hmem
  simpa using hb.1

/-- **Figure 1 compiler (`fig-compiler.tex`, `04-prc-ro.tex:14-25`)**: Removes the random oracle
from a `QueryFreeKeyGenROPRC`, producing a `LocalStateZeroBitPRC` with shared key length
`compiledKeyLen ℓ qLen lam Q τ`. The encoder samples one completed oracle `F₁` consistent with `S`
into its local state (so multi-sample pseudorandomness `ε' = ε` holds identically), while the
decoder independently completes `S` to `F₂`. -/
@[expose, simps] noncomputable def compiledPRC {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam Q : ℕ) (τ : ℝ) : LocalStateZeroBitPRC (compiledKeyLen ℓ qLen lam Q τ) n where
  EncState := BitString qLen → Bool
  keyGen := C.keyGen.bind fun sk =>
    (sampleCacheDist C sk (sampleRounds lam τ)).map fun L =>
      packKey ℓ (sampleRounds lam τ * Q) qLen sk L
  initEnc sk' :=
    let (_, L) := unpackKey ℓ (sampleRounds lam τ * Q) qLen sk'
    RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)
  encStep sk' F₁ :=
    let (sk, _) := unpackKey ℓ (sampleRounds lam τ * Q) qLen sk'
    evalRO F₁ (C.enc sk)
  dec sk' x :=
    let (sk, L) := unpackKey ℓ (sampleRounds lam τ * Q) qLen sk'
    (RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)).bind fun F₂ =>
      evalRO F₂ (C.dec sk x)

/-- Single-codeword marginal encoder of `compiledPRC`: completes the cached table `L` to `F₁`
and runs `C.enc sk` against `F₁`. -/
theorem compiledPRC_singleEnc {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam Q : ℕ) (τ : ℝ) (sk' : BitString (compiledKeyLen ℓ qLen lam Q τ)) :
    (compiledPRC C lam Q τ).singleEnc sk' =
      (RandomOracle.complete (unifRODist qLen)
        (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').2)).bind fun F₁ =>
        evalRO F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1) := rfl

/-! ### Exact preservation of pseudorandomness (`ε' = ε`) and soundness (`μ' = μ`) -/

/-- Completing the cache sampled by `sampleCacheDist` yields a uniformly random oracle. -/
theorem sampleCacheDist_bind_complete {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (N : ℕ) :
    (sampleCacheDist C sk N).bind
      (fun L => RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)) =
      PMF.uniformOfFintype (BitString qLen → Bool) := by
  have hm := congrArg (fun p => p.bind fun r : Unit × ROCache qLen =>
      RandomOracle.complete (unifRODist qLen) r.2)
    (RandomOracle.run_interpret_memoize_prob (unifRODist qLen) (sampleLoop C sk N) [])
  simp only [PMF.bind_map, Function.comp_def, RandomOracle.ofList_nil] at hm
  have hc := congrArg (PMF.map Prod.snd)
    (RandomOracle.run_interpret_answer_complete_prob (unifRODist qLen) (sampleLoop C sk N)
      (fun _ => none))
  simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
    complete_empty_unifRODist] at hc
  have hlhs : (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
      (sampleLoop C sk N) (fun _ => none)).bind
      (fun r => (RandomOracle.complete (unifRODist qLen) r.2).map (fun x => x)) =
      (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
        (sampleLoop C sk N) (fun _ => none)).bind
      (fun r => RandomOracle.complete (unifRODist qLen) r.2) := by
    congr 1; funext r; exact PMF.map_id _
  have hrhs : (PMF.uniformOfFintype (BitString qLen → Bool)).bind
      (fun F => (evalRO F (sampleLoop C sk N)).map (Function.const Unit F)) =
      PMF.uniformOfFintype (BitString qLen → Bool) := by
    simp only [PMF.map_const, PMF.bind_pure]
  rw [hlhs] at hc
  change _ = (PMF.uniformOfFintype (BitString qLen → Bool)).bind
      (fun F => (evalRO F (sampleLoop C sk N)).map (Function.const Unit F)) at hc
  rw [hrhs] at hc
  rw [sampleCacheDist, PMF.bind_map]
  exact hm.trans hc

/-- Mapping `sampleCacheDist` by `ofList` equals lazy `answer` from the empty cache. -/
theorem sampleCacheDist_map_ofList {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (N : ℕ) :
    (sampleCacheDist C sk N).map RandomOracle.ofList =
      (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
        (sampleLoop C sk N) (fun _ => none)).map Prod.snd := by
  have hm := congrArg (PMF.map Prod.snd)
    (RandomOracle.run_interpret_memoize_prob (unifRODist qLen) (sampleLoop C sk N) [])
  simpa only [sampleCacheDist, PMF.map_comp, Function.comp_def, RandomOracle.ofList_nil] using hm

/-- **Lemma 3 (pseudorandomness preservation)**: The compiled scheme has the exact same `m`-sample
encoding distribution as the original random-oracle scheme, for every `m : ℕ`. -/
theorem compiledPRC_multiEncDist_eq {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) (τ : ℝ) (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q) (m : ℕ) :
    (compiledPRC C lam Q τ).multiEncDist m = C.multiEncDist m := by
  rw [LocalStateZeroBitPRC.multiEncDist_eq_bind, QueryFreeKeyGenROPRC.multiEncDist_eq_bind]
  unfold compiledPRC
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hinner (sk : BitString ℓ) :
      (sampleCacheDist C sk (sampleRounds lam τ)).bind (fun L =>
        (RandomOracle.complete (unifRODist qLen)
          (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
            (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₁ =>
          PMF.iid (evalRO F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen
            (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1)) m) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F₁ =>
        PMF.iid (evalRO F₁ (C.enc sk)) m := by
    have hcongr : (sampleCacheDist C sk (sampleRounds lam τ)).bind (fun L =>
        (RandomOracle.complete (unifRODist qLen)
          (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
            (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₁ =>
          PMF.iid (evalRO F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen
            (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1)) m) =
        (sampleCacheDist C sk (sampleRounds lam τ)).bind fun L =>
          (RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)).bind fun F₁ =>
            PMF.iid (evalRO F₁ (C.enc sk)) m := by
      refine PMF.bind_congr_on_support _ _ _ fun L hL => ?_
      rw [unpackKey_packKey _ _ _ _ _ (sampleCacheDist_length_le C sk (hdec sk) _ hL)]
    rw [hcongr, ← PMF.bind_bind, sampleCacheDist_bind_complete]
  simp_rw [hinner]
  exact PMF.bind_comm _ _ _

/-- **Lemma 3 (soundness preservation)**: The compiled scheme has the exact same soundness
probability as the original random-oracle scheme at every fixed string `c*`. -/
theorem compiledPRC_soundnessProb_eq {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) (τ : ℝ) (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q) (cStar : BitString n) :
    (compiledPRC C lam Q τ).soundnessProb cStar = C.soundnessProb cStar := by
  rw [LocalStateZeroBitPRC.soundnessProb_eq_toStandard,
    StandardZeroBitPRC.soundnessProb_eq_bind_apply,
    QueryFreeKeyGenROPRC.soundnessProb_eq_bind_apply]
  simp only [LocalStateZeroBitPRC.toStandard_keyGen, LocalStateZeroBitPRC.toStandard_dec,
    compiledPRC_keyGen, compiledPRC_dec]
  congr 1
  have hdist :
      (C.keyGen.bind fun sk =>
        ((sampleCacheDist C sk (sampleRounds lam τ)).map fun L =>
          packKey ℓ (sampleRounds lam τ * Q) qLen sk L).bind fun sk' =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').2)).bind
            fun F₂ => evalRO F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 cStar)) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F₂ =>
        C.keyGen.bind fun sk => evalRO F₂ (C.dec sk cStar) := by
    simp only [PMF.bind_map, Function.comp_def]
    have hinner (sk : BitString ℓ) :
        (sampleCacheDist C sk (sampleRounds lam τ)).bind (fun L =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₂ =>
            evalRO F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1 cStar)) =
        (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F₂ =>
          evalRO F₂ (C.dec sk cStar) := by
      have hcongr : (sampleCacheDist C sk (sampleRounds lam τ)).bind (fun L =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₂ =>
            evalRO F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1 cStar)) =
          (sampleCacheDist C sk (sampleRounds lam τ)).bind fun L =>
          (RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)).bind fun F₂ =>
            evalRO F₂ (C.dec sk cStar) := by
        refine PMF.bind_congr_on_support _ _ _ fun L hL => ?_
        rw [unpackKey_packKey _ _ _ _ _ (sampleCacheDist_length_le C sk (hdec sk) _ hL)]
      rw [hcongr, ← PMF.bind_bind, sampleCacheDist_bind_complete]
    simp_rw [hinner]
    exact PMF.bind_comm _ _ _
  simpa only [PMF.bind_bind] using congrArg (fun p : PMF Bool => p false) hdist

/-! ### Coupling `Dec` via `IdenticalUntilBad` -/

/-- First coupled lazy handler for `Dec`: runs `answer` on `T₁` while tracking whether a query hits
a position where `T₁ q ≠ T₂ q`. -/
private noncomputable def coupledDec1 (qLen : ℕ) (q : BitString qLen) :
    StateT (ROCache qLen × ROCache qLen × Bool) PMF Bool :=
  fun st =>
    if !st.2.2 && (st.1 q == st.2.1 q) then
      match st.1 q with
      | some v => PMF.pure (v, (st.1, st.2.1, false))
      | none => (unifRODist qLen q).map fun v =>
          (v, (Function.update st.1 q (some v), Function.update st.2.1 q (some v), false))
    else
      (RandomOracle.answer (unifRODist qLen) q st.1).map fun r => (r.1, (r.2, st.2.1, true))

/-- Second coupled lazy handler for `Dec`: identical to `coupledDec1` until `T₁ q ≠ T₂ q`, then
runs `answer` on `T₂`. -/
private noncomputable def coupledDec2 (qLen : ℕ) (q : BitString qLen) :
    StateT (ROCache qLen × ROCache qLen × Bool) PMF Bool :=
  fun st =>
    if !st.2.2 && (st.1 q == st.2.1 q) then
      match st.1 q with
      | some v => PMF.pure (v, (st.1, st.2.1, false))
      | none => (unifRODist qLen q).map fun v =>
          (v, (Function.update st.1 q (some v), Function.update st.2.1 q (some v), false))
    else
      (RandomOracle.answer (unifRODist qLen) q st.2.1).map fun r => (r.1, (st.1, r.2, true))

/-- Query-logging variant of `coupledDec2` used to bound the bad-event probability via `Dec`'s
transcript. -/
private noncomputable def coupledDec2Q (qLen : ℕ) (q : BitString qLen) :
    StateT ((ROCache qLen × ROCache qLen × Bool) × List (BitString qLen)) PMF Bool :=
  fun st => (coupledDec2 qLen q st.1).map fun r => (r.1, (r.2, q :: st.2))

/-- The two coupled `Dec` handlers are identical until the bad flag becomes `true`. -/
private theorem coupledDec_identicalUntilBad (qLen : ℕ) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (coupledDec1 qLen))
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (coupledDec2 qLen))
      (fun st => st.2.2 = true) where
  agree q s hs a s' hs' := by
    cases q with
    | inl n => rfl
    | inr q =>
      have hs'F : s'.2.2 = false := Bool.eq_false_iff.mpr hs'
      change coupledDec1 qLen q s (a, s') = coupledDec2 qLen q s (a, s')
      unfold coupledDec1 coupledDec2
      by_cases hcond : (!s.2.2 && (s.1 q == s.2.1 q)) = true
      · simp [hcond]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have h1 : ((RandomOracle.answer (unifRODist qLen) q s.1).map
            fun r => (r.1, (r.2, s.2.1, true))) (a, s') = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨_, _, heq⟩
          have hflag := congrArg (fun x => x.2.2.2) heq
          dsimp only at hflag
          exact Bool.false_ne_true (hs'F.symm.trans hflag.symm)
        have h2 : ((RandomOracle.answer (unifRODist qLen) q s.2.1).map
            fun r => (r.1, (s.1, r.2, true))) (a, s') = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨_, _, heq⟩
          have hflag := congrArg (fun x => x.2.2.2) heq
          dsimp only at hflag
          exact Bool.false_ne_true (hs'F.symm.trans hflag.symm)
        rw [h1, h2]
  absorb_first q s hs x hx := by
    cases q with
    | inl n =>
      change x ∈ ((ProbComp.unifOracle n).map (·, s)).support at hx
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact (Prod.mk.inj heq).2 ▸ hs
    | inr q =>
      change x ∈ (coupledDec1 qLen q s).support at hx
      simp only [coupledDec1, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_map_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
  absorb_second q s hs x hx := by
    cases q with
    | inl n =>
      change x ∈ ((ProbComp.unifOracle n).map (·, s)).support at hx
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact (Prod.mk.inj heq).2 ▸ hs
    | inr q =>
      change x ∈ (coupledDec2 qLen q s).support at hx
      simp only [coupledDec2, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_map_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl

/-- Projecting `coupledDec1` onto its first cache reproduces `RandomOracle.answer`. -/
private theorem runWith_coupledDec1_proj {qLen : ℕ} {α : Type}
    (program : ROComp qLen α) (S₁ S : ROCache qLen) :
    (ProbOracleComp.runWith (coupledDec1 qLen) program (S₁, S, false)).map
      (fun r => (r.1, r.2.1)) =
      ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S₁ := by
  refine ProbOracleComp.runWith_map_state (coupledDec1 qLen)
    (RandomOracle.answer (unifRODist qLen)) Prod.fst (fun q st => ?_) program (S₁, S, false)
  unfold coupledDec1
  by_cases hcond : (!st.2.2 && (st.1 q == st.2.1 q)) = true
  · simp only [hcond, ↓reduceIte]
    cases h1 : st.1 q with
    | some v =>
      rw [RandomOracle.answer_of_some _ _ _ _ h1, PMF.pure_map]
    | none =>
      rw [RandomOracle.answer_of_none _ _ _ h1, PMF.map_comp]
      rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.mk.eta]
    exact PMF.map_id _

/-- Projecting `coupledDec2` onto its second cache reproduces `RandomOracle.answer`. -/
private theorem runWith_coupledDec2_proj {qLen : ℕ} {α : Type}
    (program : ROComp qLen α) (S₁ S : ROCache qLen) :
    (ProbOracleComp.runWith (coupledDec2 qLen) program (S₁, S, false)).map
      (fun r => (r.1, r.2.2.1)) =
      ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S := by
  refine ProbOracleComp.runWith_map_state (coupledDec2 qLen)
    (RandomOracle.answer (unifRODist qLen)) (fun st => st.2.1) (fun q st => ?_) program
    (S₁, S, false)
  unfold coupledDec2
  by_cases hcond : (!st.2.2 && (st.1 q == st.2.1 q)) = true
  · have hEq : st.1 q = st.2.1 q := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).2
    simp only [hcond, ↓reduceIte]
    cases h1 : st.1 q with
    | some v =>
      have h2 : st.2.1 q = some v := hEq.symm.trans h1
      rw [RandomOracle.answer_of_some _ _ _ _ h2, PMF.pure_map]
    | none =>
      have h2 : st.2.1 q = none := hEq.symm.trans h1
      rw [RandomOracle.answer_of_none _ _ _ h2, PMF.map_comp]
      rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.mk.eta]
    exact PMF.map_id _

/-- Comparing `Dec` run lazily from `S₁` vs. from `S`: the difference in acceptance probability is
at most the probability that `Dec` (run lazily from `S`) queries some `q` where `S₁ q ≠ S q`. -/
theorem dec_lazy_diff_le {qLen : ℕ} (program : ROComp qLen Bool)
    (S₁ S : ROCache qLen) :
    |(((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S₁).map
        Prod.fst) true).toReal -
      (((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S).map
        Prod.fst) true).toReal| ≤
      ((ProbOracleComp.runWith (lazyWithQueries qLen) program (S, [])).toOuterMeasure
        {r | ∃ q ∈ r.2.2, S₁ q ≠ S q}).toReal := by
  have h1 : (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S₁).map
      Prod.fst =
      (ProbOracleComp.runWith (coupledDec1 qLen) program (S₁, S, false)).bind
        (fun x => PMF.pure x.1) := by
    rw [← runWith_coupledDec1_proj program S₁ S, PMF.map_comp]; rfl
  have h2 : (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) program S).map
      Prod.fst =
      (ProbOracleComp.runWith (coupledDec2 qLen) program (S₁, S, false)).bind
        (fun x => PMF.pure x.1) := by
    rw [← runWith_coupledDec2_proj program S₁ S, PMF.map_comp]; rfl
  have hiub := (coupledDec_identicalUntilBad qLen).abs_sub_le program (S₁, S, false)
    (fun x => PMF.pure x.1) true
  have hbad_eq := (coupledDec_identicalUntilBad qLen).bad_eq program (S₁, S, false)
  rw [hbad_eq] at hiub
  rw [h1, h2, ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  refine hiub.trans ?_
  rw [← ProbOracleComp.runWith_eq_run_interpret]
  have hdropQ : (ProbOracleComp.runWith (coupledDec2Q qLen) program ((S₁, S, false), [])).map
      (fun r => (r.1, r.2.1)) =
      ProbOracleComp.runWith (coupledDec2 qLen) program (S₁, S, false) := by
    refine ProbOracleComp.runWith_map_state (coupledDec2Q qLen) (coupledDec2 qLen) Prod.fst
      (fun q st => by
        simp only [coupledDec2Q, PMF.map_comp, Function.comp_def, Prod.mk.eta]
        exact PMF.map_id _)
      program ((S₁, S, false), [])
  have hprojQ : (ProbOracleComp.runWith (coupledDec2Q qLen) program ((S₁, S, false), [])).map
      (fun r => (r.1, (r.2.1.2.1, r.2.2))) =
      ProbOracleComp.runWith (lazyWithQueries qLen) program (S, []) := by
    refine ProbOracleComp.runWith_map_state (coupledDec2Q qLen) (lazyWithQueries qLen)
      (fun st => (st.1.2.1, st.2)) (fun q st => ?_) program ((S₁, S, false), [])
    unfold coupledDec2Q coupledDec2 lazyWithQueries
    by_cases hcond : (!st.1.2.2 && (st.1.1 q == st.1.2.1 q)) = true
    · have hEq : st.1.1 q = st.1.2.1 q := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).2
      simp only [hcond, ↓reduceIte]
      cases h1q : st.1.1 q with
      | some v =>
        have h2q : st.1.2.1 q = some v := hEq.symm.trans h1q
        rw [RandomOracle.answer_of_some _ _ _ _ h2q, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      | none =>
        have h2q : st.1.2.1 q = none := hEq.symm.trans h1q
        rw [RandomOracle.answer_of_none _ _ _ h2q, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def]
  have hinv : ∀ r ∈ (ProbOracleComp.runWith (coupledDec2Q qLen) program
      ((S₁, S, false), [])).support,
      r.2.1.2.2 = true → ∃ q ∈ r.2.2, S₁ q ≠ S q := by
    intro r hr
    have hfull := ProbOracleComp.runWith_invariant (coupledDec2Q qLen)
      (fun st => (st.1.2.2 = false → ∀ q, st.1.1 q = st.1.2.1 q ↔ S₁ q = S q) ∧
        (st.1.2.2 = true → ∃ q ∈ st.2, S₁ q ≠ S q))
      (fun q st ⟨hF, hT⟩ a st' hmem => by
        simp only [coupledDec2Q, PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨v, inner⟩, hv, heq⟩ := hmem
        cases heq
        unfold coupledDec2 at hv
        by_cases hcond : (!st.1.2.2 && (st.1.1 q == st.1.2.1 q)) = true
        · have ⟨hnot, hEq⟩ := (Bool.and_eq_true _ _).mp hcond
          have hstF : st.1.2.2 = false := by simpa using hnot
          have hEq' : st.1.1 q = st.1.2.1 q := beq_iff_eq.mp hEq
          simp only [hcond, ↓reduceIte] at hv
          cases h1q : st.1.1 q with
          | some w =>
            rw [h1q, PMF.mem_support_pure_iff] at hv
            cases hv
            refine ⟨fun _ x => hF hstF x, fun h => by simp at h⟩
          | none =>
            rw [h1q, PMF.mem_support_map_iff] at hv
            obtain ⟨b, _, hb⟩ := hv
            cases hb
            refine ⟨fun _ x => ?_, fun h => by simp at h⟩
            by_cases hxq : x = q
            · subst hxq
              simp only [Function.update_self, true_iff]
              exact (hF hstF x).mp hEq'
            · simp only [Function.update_of_ne hxq]
              exact hF hstF x
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hv
          obtain ⟨⟨w, T₂'⟩, _, hweq⟩ := hv
          cases hweq
          refine ⟨fun h => by simp at h, fun _ => ?_⟩
          cases hflag : st.1.2.2 with
          | true =>
            obtain ⟨q₀, hq₀, hne⟩ := hT hflag
            exact ⟨q₀, List.mem_cons_of_mem _ hq₀, hne⟩
          | false =>
            have hne_cur : st.1.1 q ≠ st.1.2.1 q := by
              intro heq_cur
              apply hcond
              simp [hflag, heq_cur]
            exact ⟨q, List.mem_cons_self, fun hS => hne_cur ((hF hflag q).mpr hS)⟩)
      program ((S₁, S, false), []) ⟨fun _ _ => Iff.rfl, fun h => by simp at h⟩ r.1 r.2 hr
    exact hfull.2
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
  rw [← hdropQ, ← hprojQ, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun r => ?_
  by_cases hsupp : r ∈ (ProbOracleComp.runWith (coupledDec2Q qLen) program
      ((S₁, S, false), [])).support
  · by_cases hmem : r.2.1.2.2 = true
    · have hmem' : ∃ q ∈ r.2.2, S₁ q ≠ S q := hinv r hsupp hmem
      rw [Set.indicator_of_mem
          (show r ∈ (fun r => (r.1, r.2.1)) ⁻¹' {x | x.2.2.2 = true} from hmem),
        Set.indicator_of_mem
          (show r ∈ (fun r => (r.1, (r.2.1.2.1, r.2.2))) ⁻¹'
            {r | ∃ q ∈ r.2.2, S₁ q ≠ S q} from hmem')]
    · rw [Set.indicator_of_notMem
          (show r ∉ (fun r => (r.1, r.2.1)) ⁻¹' {x | x.2.2.2 = true} from hmem)]
      exact zero_le
  · have hz : ProbOracleComp.runWith (coupledDec2Q qLen) program ((S₁, S, false), []) r = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hsupp
    simp only [Set.indicator, hz, ite_self, le_rfl]

/-! ### Heavy queries and `Bad₁` bound (`04-prc-ro.tex:59-83`) -/

/-- Probability that `Dec^{F₂}(sk, x)` queries `q` when `x` is uniform in `{0,1}^n`. -/
@[expose] noncomputable def decQueryProb {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F₂ : BitString qLen → Bool) (q : BitString qLen) : ℝ :=
  (((PMF.uniformOfFintype (BitString n)).bind fun x =>
      runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal

/-- Sum of query probabilities over all queries `q` is at most the query bound `Q`. -/
theorem sum_decQueryProb_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F₂ : BitString qLen → Bool)
    (hdec : ∀ x, (C.dec sk x).IsQueryBounded Q) :
    ∑ q : BitString qLen, decQueryProb C sk F₂ q ≤ Q := by
  classical
  have hsingle (x : BitString n) :
      ∑ q : BitString qLen,
          ((runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal ≤ (Q : ℝ) := by
    have hpt (r : Bool × List (BitString qLen)) (hr : r ∈ (runTranscript F₂ (C.dec sk x)).support) :
        ∑ q : BitString qLen, (if q ∈ r.2 then (1 : ℝ) else 0) ≤ (Q : ℝ) := by
      have hlen : r.2.length ≤ Q := runTranscript_length_le F₂ (hdec x) hr
      have hcard : (Finset.univ.filter fun q : BitString qLen => q ∈ r.2).card ≤ r.2.length := by
        calc (Finset.univ.filter fun q : BitString qLen => q ∈ r.2).card
            ≤ r.2.toFinset.card := Finset.card_le_card fun q hq => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hq ⊢
              exact hq
          _ ≤ r.2.length := List.toFinset_card_le r.2
      have hsum : ∑ q : BitString qLen, (if q ∈ r.2 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun q : BitString qLen => q ∈ r.2).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hsum]
      exact_mod_cast hcard.trans hlen
    have hq_eq (q : BitString qLen) :
        ((runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal =
          ∑' r, (runTranscript F₂ (C.dec sk x) r).toReal * if q ∈ r.2 then (1 : ℝ) else 0 := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun r =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_apply_le fun _ => le_rfl)]
      refine tsum_congr fun r => ?_
      by_cases hmem : q ∈ r.2 <;> simp [hmem]
    simp_rw [hq_eq]
    have hsumm_base : Summable fun r => (runTranscript F₂ (C.dec sk x) r).toReal :=
      ENNReal.summable_toReal (by
        rw [(runTranscript F₂ (C.dec sk x)).tsum_coe]; exact ENNReal.one_ne_top)
    have hsumm (q : BitString qLen) :
        Summable fun r =>
          (runTranscript F₂ (C.dec sk x) r).toReal * if q ∈ r.2 then (1 : ℝ) else 0 :=
      Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
        (fun r => by by_cases h : q ∈ r.2 <;> simp [h, ENNReal.toReal_nonneg])
        hsumm_base
    rw [← Summable.tsum_finsetSum (fun q _ => hsumm q)]
    have htsum_le :
        ∑' r, ∑ q : BitString qLen,
            (runTranscript F₂ (C.dec sk x) r).toReal * (if q ∈ r.2 then (1 : ℝ) else 0) ≤
          ∑' r, (runTranscript F₂ (C.dec sk x) r).toReal * (Q : ℝ) := by
      refine Summable.tsum_le_tsum (fun r => ?_)
        (summable_sum fun q _ => hsumm q) (hsumm_base.mul_right _)
      rw [← Finset.mul_sum]
      by_cases hr : r ∈ (runTranscript F₂ (C.dec sk x)).support
      · exact mul_le_mul_of_nonneg_left (hpt r hr) ENNReal.toReal_nonneg
      · have hz : runTranscript F₂ (C.dec sk x) r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
        simp [hz]
    refine htsum_le.trans_eq ?_
    rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun r => PMF.apply_ne_top _ _),
      PMF.tsum_coe, ENNReal.toReal_one, one_mul]
  have havg (q : BitString qLen) :
      decQueryProb C sk F₂ q =
        ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal *
          ((runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal :=
    toOuterMeasure_bind_toReal _ _ _
  simp_rw [havg]
  rw [Finset.sum_comm]
  calc ∑ x : BitString n, ∑ q : BitString qLen,
          (PMF.uniformOfFintype (BitString n) x).toReal *
            ((runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal
      = ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal *
          ∑ q : BitString qLen,
            ((runTranscript F₂ (C.dec sk x)).toOuterMeasure {r | q ∈ r.2}).toReal := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal * (Q : ℝ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsingle x) ENNReal.toReal_nonneg
    _ = Q := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- The set of `τ`-heavy queries for `(sk, F₂)`: queries with probability strictly greater than
`τ` under `Dec^{F₂}(sk, U_n)`. -/
@[expose] noncomputable def heavyQueries {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F₂ : BitString qLen → Bool) (τ : ℝ) : Finset (BitString qLen) :=
  let := Classical.decPred fun q => τ < decQueryProb C sk F₂ q
  Finset.univ.filter fun q => τ < decQueryProb C sk F₂ q

/-- Membership characterization of `heavyQueries`: a query is heavy iff its uniform-input decoder
query probability strictly exceeds `τ`. -/
theorem mem_heavyQueries_iff {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F₂ : BitString qLen → Bool) (τ : ℝ) (q : BitString qLen) :
    q ∈ heavyQueries C sk F₂ τ ↔ τ < decQueryProb C sk F₂ q := by
  change q ∈ @Finset.filter (BitString qLen) (fun q => τ < decQueryProb C sk F₂ q)
      (Classical.decPred _) Finset.univ ↔ τ < decQueryProb C sk F₂ q
  rw [@Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ q)

/-- There are at most `Q / τ` heavy queries for any `(sk, F₂)`. -/
theorem card_heavyQueries_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F₂ : BitString qLen → Bool) {τ : ℝ} (hτ : 0 < τ)
    (hdec : ∀ x, (C.dec sk x).IsQueryBounded Q) :
    ((heavyQueries C sk F₂ τ).card : ℝ) ≤ (Q : ℝ) / τ := by
  rw [le_div_iff₀ hτ]
  calc ((heavyQueries C sk F₂ τ).card : ℝ) * τ
      = ∑ _q ∈ heavyQueries C sk F₂ τ, τ := by simp
    _ ≤ ∑ q ∈ heavyQueries C sk F₂ τ, decQueryProb C sk F₂ q := by
        refine Finset.sum_le_sum fun q hq => ?_
        classical
        simp only [heavyQueries, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact hq.le
    _ ≤ ∑ q : BitString qLen, decQueryProb C sk F₂ q :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ ≤ Q := sum_decQueryProb_le C sk F₂ hdec

/-- In `N` eager rounds of `sampleLoop` against fixed `F`, the probability that query `q` is never
queried equals `(1 - decQueryProb C sk F q) ^ N`. -/
private theorem sampleLoop_eager_miss_prob {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (sk : BitString ℓ) (F : BitString qLen → Bool) (q : BitString qLen) :
    ∀ N,
      ((ProbOracleComp.runWith (eagerWithQueries qLen)
        (sampleLoop C sk N) (F, [])).toOuterMeasure {r | q ∉ r.2.2}).toReal =
        (1 - decQueryProb C sk F q) ^ N
  | 0 => by simp [sampleLoop]
  | N + 1 => by
      have hstep_miss :
          ((ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleStep C sk) (F, [])).toOuterMeasure {r | q ∉ r.2.2}).toReal =
            1 - decQueryProb C sk F q := by
        have hstep_eq :
            (ProbOracleComp.runWith (eagerWithQueries qLen) (sampleStep C sk) (F, [])).map
              (fun r => r.2.2) =
            ((PMF.uniformOfFintype (BitString n)).bind fun x =>
              runTranscript F (C.dec sk x)).map Prod.snd := by
          unfold sampleStep
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbComp.eval_uniform, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
            PMF.pure_map, runTranscript, PMF.map_comp, Function.comp_def]
          rfl
        have hhit :
            ((ProbOracleComp.runWith (eagerWithQueries qLen)
              (sampleStep C sk) (F, [])).toOuterMeasure {r | q ∈ r.2.2}).toReal =
              decQueryProb C sk F q := by
          have h := congrArg (fun p : PMF (List (BitString qLen)) =>
              (p.toOuterMeasure {qs | q ∈ qs}).toReal) hstep_eq
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at h
          exact h
        have hcomp := toOuterMeasure_toReal_add_compl
          (ProbOracleComp.runWith (eagerWithQueries qLen) (sampleStep C sk) (F, []))
          {r | q ∈ r.2.2}
        change ((ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleStep C sk) (F, [])).toOuterMeasure {r | q ∈ r.2.2}).toReal +
          ((ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleStep C sk) (F, [])).toOuterMeasure {r | q ∉ r.2.2}).toReal = 1 at hcomp
        linarith
      have hbind_eq :
          (ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleLoop C sk (N + 1)) (F, [])).toOuterMeasure {r | q ∉ r.2.2} =
          (ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleLoop C sk N) (F, [])).toOuterMeasure {r | q ∉ r.2.2} *
          (ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleStep C sk) (F, [])).toOuterMeasure {r | q ∉ r.2.2} := by
        simp only [sampleLoop, ProbOracleComp.runWith_bind, PMF.toOuterMeasure_bind_apply]
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun r => ?_
        by_cases hsupp : r ∈ (ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleLoop C sk N) (F, [])).support
        · have hF : r.2.1 = F := eagerWithQueries_table_eq F (sampleLoop C sk N) [] hsupp
          have happ := runWith_eagerWithQueries_append F (sampleStep C sk) r.2.2
          rw [show r.2 = (F, r.2.2) from Prod.ext hF rfl, happ, PMF.toOuterMeasure_map_apply]
          by_cases hq : q ∉ r.2.2
          · simp only [Set.indicator_of_mem (show r ∈ {r | q ∉ r.2.2} from hq)]
            congr 1
            have hset : (fun res : Unit × (BitString qLen → Bool) × List (BitString qLen) =>
                (res.1, (res.2.1, res.2.2 ++ r.2.2))) ⁻¹' {x | q ∉ x.2.2} = {x | q ∉ x.2.2} := by
              ext x; simp [hq]
            rw [hset]
          · have hmem : q ∈ r.2.2 := not_not.mp hq
            simp only [Set.indicator_of_notMem (show r ∉ {r | q ∉ r.2.2} from hq), zero_mul]
            have hempty : (fun res : Unit × (BitString qLen → Bool) × List (BitString qLen) =>
                (res.1, (res.2.1, res.2.2 ++ r.2.2))) ⁻¹' {x | q ∉ x.2.2} = ∅ := by
              ext x; simp [hmem]
            simp [hempty]
        · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [hz]
      rw [hbind_eq, ENNReal.toReal_mul, sampleLoop_eager_miss_prob C sk F q N, hstep_miss,
        pow_succ]

/-- Elementary exponential bound: `(1 - τ) ^ ⌈λ / τ⌉ ≤ 2 ^ (-λ)` for `0 < τ ≤ 1`. -/
private theorem one_sub_pow_ceil_le_two_rpow_neg (lam : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (1 - τ) ^ sampleRounds lam τ ≤ (2 : ℝ) ^ (-(lam : ℝ)) := by
  have h1 : 0 ≤ 1 - τ := by linarith
  have hexp : 1 - τ ≤ Real.exp (-τ) := by
    have := Real.add_one_le_exp (-τ); linarith
  have hpow : (1 - τ) ^ sampleRounds lam τ ≤ Real.exp (-(sampleRounds lam τ : ℝ) * τ) := by
    calc (1 - τ) ^ sampleRounds lam τ
        ≤ (Real.exp (-τ)) ^ sampleRounds lam τ := pow_le_pow_left₀ h1 hexp _
      _ = Real.exp ((sampleRounds lam τ : ℝ) * (-τ)) := (Real.exp_nat_mul (-τ) _).symm
      _ = Real.exp (-(sampleRounds lam τ : ℝ) * τ) := by ring_nf
  have hceil : (lam : ℝ) ≤ (sampleRounds lam τ : ℝ) * τ :=
    (div_le_iff₀ hτ0).mp (Nat.le_ceil ((lam : ℝ) / τ))
  have h2 : Real.exp (-(lam : ℝ)) ≤ (2 : ℝ) ^ (-(lam : ℝ)) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hinv : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by simpa using hexp1)
    calc Real.exp (-(lam : ℝ))
        = (Real.exp (-1)) ^ lam := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ lam := pow_le_pow_left₀ (Real.exp_pos _).le hinv lam
      _ = (2 : ℝ) ^ (-(lam : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  exact hpow.trans ((Real.exp_le_exp.mpr (by linarith)).trans h2)

/-- **`Bad₁` bound (`04-prc-ro.tex:59-83`)**: The probability that some heavy query of `(sk, F₂)` is
missed by the `KeyGen'` cache `S` is at most `2^{-λ} * Q / τ`. -/
theorem bad1_prob_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) {τ : ℝ} (hτ : 0 < τ) (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q) :
    (((C.keyGen.bind fun sk =>
      (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
        (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
      (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂)).toOuterMeasure
        {p | ∃ q ∈ heavyQueries C p.1 p.2.2 τ, p.2.1 q = none}).toReal) ≤
      (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
  let N := sampleRounds lam τ
  have hper_sk (sk : BitString ℓ) :
      ((((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (r.2, F₂)).toOuterMeasure
          {p | ∃ q ∈ heavyQueries C sk p.2 τ, p.1 q = none}).toReal) ≤
        (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
    have hlazy_le :
        ((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (r.2, F₂)).toOuterMeasure
            {p | ∃ q ∈ heavyQueries C sk p.2 τ, p.1 q = none} ≤
        ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F₂ =>
          ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleLoop C sk N) (F₂, [])).toOuterMeasure
            {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2} := by
      have hproj := runWith_lazyWithQueries_map_cache (sampleLoop C sk N) (fun _ => none) []
      have hcomp := runWith_lazyWithQueries_complete (sampleLoop C sk N) (fun _ => none) []
      rw [complete_empty_unifRODist] at hcomp
      rw [← hproj, PMF.bind_map, ← hcomp]
      simp only [PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun r => ?_
      by_cases hr : r ∈ (ProbOracleComp.runWith (lazyWithQueries qLen)
          (sampleLoop C sk N) (fun _ => none, [])).support
      · have hinv := (lazyWithQueries_invariant (sampleLoop C sk N) (fun _ => none) hr).2
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp only [Function.comp_def, PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun F₂ hF₂ => ?_
        obtain ⟨q, hqH, hqNone⟩ := hF₂
        refine ⟨q, hqH, fun hqMem => ?_⟩
        have hs := hinv q hqMem
        dsimp only at hqNone
        rw [hqNone] at hs
        simp at hs
      · have hz : ProbOracleComp.runWith (lazyWithQueries qLen)
            (sampleLoop C sk N) (fun _ => none, []) r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
        rw [hz, zero_mul, zero_mul]
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hlazy_le).trans ?_
    rw [toOuterMeasure_bind_toReal]
    have hper_F (F₂ : BitString qLen → Bool) :
        ((ProbOracleComp.runWith (eagerWithQueries qLen)
            (sampleLoop C sk N) (F₂, [])).toOuterMeasure
          {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2}).toReal ≤
          (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
      by_cases hτ1 : τ ≤ 1
      · have hunion :
            (ProbOracleComp.runWith (eagerWithQueries qLen)
                (sampleLoop C sk N) (F₂, [])).toOuterMeasure
              {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2} ≤
            ∑ q ∈ heavyQueries C sk F₂ τ,
              (ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
                (F₂, [])).toOuterMeasure {r | q ∉ r.2.2} := by
          have hsub :
              (ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
                (F₂, [])).toOuterMeasure {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2} ≤
              (ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
                (F₂, [])).toOuterMeasure
                  (⋃ q ∈ heavyQueries C sk F₂ τ, {r | q ∉ r.2.2}) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r ∈ (ProbOracleComp.runWith (eagerWithQueries qLen)
                (sampleLoop C sk N) (F₂, [])).support
            · have hFeq := eagerWithQueries_table_eq F₂ (sampleLoop C sk N) [] hr
              by_cases hmem : ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2
              · have hmem' : r ∈ ⋃ q ∈ heavyQueries C sk F₂ τ, {r | q ∉ r.2.2} := by
                  obtain ⟨q, hq1, hq2⟩ := hmem
                  rw [hFeq] at hq1
                  exact Set.mem_biUnion hq1 hq2
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
              · rw [Set.indicator_of_notMem hmem]; exact zero_le
            · have hz := (PMF.apply_eq_zero_iff _ _).mpr hr
              simp only [Set.indicator, hz, ite_self, le_rfl]
          exact hsub.trans (MeasureTheory.measure_biUnion_finset_le _ _)
        refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _)
          hunion).trans ?_
        rw [ENNReal.toReal_sum fun _ _ => toOuterMeasure_ne_top _ _]
        have hterm (q : BitString qLen) (hq : q ∈ heavyQueries C sk F₂ τ) :
            ((ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
              (F₂, [])).toOuterMeasure {r | q ∉ r.2.2}).toReal ≤ (2 : ℝ) ^ (-(lam : ℝ)) := by
          rw [sampleLoop_eager_miss_prob]
          have hprob : τ < decQueryProb C sk F₂ q := by
            classical
            simp only [heavyQueries, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact hq
          have hprob_le1 : decQueryProb C sk F₂ q ≤ 1 := toOuterMeasure_toReal_le_one _ _
          calc (1 - decQueryProb C sk F₂ q) ^ N
              ≤ (1 - τ) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
            _ ≤ (2 : ℝ) ^ (-(lam : ℝ)) := one_sub_pow_ceil_le_two_rpow_neg lam hτ hτ1
        calc ∑ q ∈ heavyQueries C sk F₂ τ,
                ((ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
                  (F₂, [])).toOuterMeasure {r | q ∉ r.2.2}).toReal
            ≤ ∑ _q ∈ heavyQueries C sk F₂ τ, (2 : ℝ) ^ (-(lam : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = ((heavyQueries C sk F₂ τ).card : ℝ) * (2 : ℝ) ^ (-(lam : ℝ)) := by simp
          _ ≤ ((Q : ℝ) / τ) * (2 : ℝ) ^ (-(lam : ℝ)) :=
              mul_le_mul_of_nonneg_right (card_heavyQueries_le C sk F₂ hτ (hdec sk))
                (by positivity)
          _ = (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := mul_comm _ _
      · have hempty : ∀ F : BitString qLen → Bool, heavyQueries C sk F τ = ∅ := fun F => by
          classical
          ext q
          simp only [heavyQueries, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_lt]
          exact (toOuterMeasure_toReal_le_one _ _).trans (le_of_not_ge hτ1)
        have hzero :
            ((ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
              (F₂, [])).toOuterMeasure
                {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2}).toReal = 0 := by
          simp [hempty]
        rw [hzero]
        positivity
    calc ∑ F₂ : BitString qLen → Bool,
            (PMF.uniformOfFintype (BitString qLen → Bool) F₂).toReal *
              ((ProbOracleComp.runWith (eagerWithQueries qLen) (sampleLoop C sk N)
                (F₂, [])).toOuterMeasure
                {r | ∃ q ∈ heavyQueries C sk r.2.1 τ, q ∉ r.2.2}).toReal
        ≤ ∑ F₂ : BitString qLen → Bool,
            (PMF.uniformOfFintype (BitString qLen → Bool) F₂).toReal *
              ((2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ)) :=
          Finset.sum_le_sum fun F₂ _ => mul_le_mul_of_nonneg_left (hper_F F₂) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
  rw [toOuterMeasure_bind_toReal]
  have hrew (sk : BitString ℓ) :
      (((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂)).toOuterMeasure
          {p | ∃ q ∈ heavyQueries C p.1 p.2.2 τ, p.2.1 q = none}).toReal =
      (((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (r.2, F₂)).toOuterMeasure
          {p | ∃ q ∈ heavyQueries C sk p.2 τ, p.1 q = none}).toReal := by
    have hmap :
        ((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂)) =
        ((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (r.2, F₂)).map
          (fun p => (sk, p)) := by
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂)).toOuterMeasure
          {p | ∃ q ∈ heavyQueries C p.1 p.2.2 τ, p.2.1 q = none}).toReal = _
    rw [hmap, PMF.toOuterMeasure_map_apply]
    rfl
  calc ∑ sk : BitString ℓ, (C.keyGen sk).toReal *
          (((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
            (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂)).toOuterMeasure
            {p | ∃ q ∈ heavyQueries C p.1 p.2.2 τ, p.2.1 q = none}).toReal
      ≤ ∑ sk : BitString ℓ, (C.keyGen sk).toReal * ((2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ)) :=
        Finset.sum_le_sum fun sk _ =>
          mul_le_mul_of_nonneg_left (by rw [hrew sk]; exact hper_sk sk) ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]

end Papers.arxiv_2506_01854
