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

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.BitString
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Papers.arxiv_2506_01854.Compiler
public import Papers.arxiv_2506_01854.CompilerBase
public import Papers.arxiv_2506_01854.Defs
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_01854.Hypercontractivity
import Papers.arxiv_2506_01854.InformationTheory

/-!
# Impossibility of Pseudorandom Codes from Random and Black-Box Crypto Oracles

Formalizes the main theorems of Garg, Gunn, and Wang (`arXiv:2506.01854`):

- **KeyGen query removal (`04-prc-ro.tex:162-177`)**: `removeKeyGenQueries` converts any
  `ROZeroBitPRC` with query-bounded `KeyGen` into a `QueryFreeKeyGenROPRC` preserving completeness,
  soundness, `m`-sample pseudorandomness, and `Enc`/`Dec` query bounds identically.
- **Standard-model gap**: `standard_prc_completeness_soundness_gap` shows `1 - dist single
  unifSingle ≤ δ + μ` for every `StandardZeroBitPRC`.
- **Theorem 3 (`04-prc-ro.tex:162-170`)**: `theorem_ro_main_finite`
  (explicit finite-`m` bound) and `theorem_ro_main` (unbounded-query bound
  `δ + μ ≥ 1 - Q² · λ^{-C(1-ρ)} - (Q² + 1) · √(2 ε n)`).
- **Informal Theorem 1 (`01-intro.tex:37-40`)**: `impossibility_random_oracle` proves that no
  polynomially bounded `ROZeroBitPRCFamily` is statistically secure under any constant-rate noise
  channel `N_ρ`.
- **Corollary 4 (`04-prc-ro.tex:187-189`) and Informal Corollaries 2–3 (`01-intro.tex:54-66`)**:
  `corollary_crypto_oracle_impossibility` rules out statistically secure PRCs relative to any
  crypto oracle `B` and arbitrary deterministic auxiliary oracle `A`, instantiated at `A = ∅`
  (`corollary_crypto_oracle_only`) and at the `PSPACE`-complete oracle `TQBF`
  (`corollary_crypto_pspace_impossibility`).
- **Joint non-vacuity witnesses**: concrete non-degenerate inhabitants of `PrivateKeyPRC`,
  `ROZeroBitPRC`, `CryptoOracle` (genuinely querying `R`), and `CryptoAuxOraclePRCFamily`.
-/

public section

namespace Papers.arxiv_2506_01854

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Filter
open scoped ENNReal NNReal

/-! ### Removing oracle queries from `KeyGen` (`04-prc-ro.tex:162-177`) -/

/-- Override a Boolean function `F` at every entry recorded in an association list `L`. -/
@[expose] def overrideTable {qLen : ℕ} (L : List (BitString qLen × Bool))
    (F : BitString qLen → Bool) (q : BitString qLen) : Bool :=
  (L.lookup q).getD (F q)

/-- Patch an `ROComp` program so that any query present in `L` is answered directly from `L`
without querying the external random oracle. -/
@[expose] def patchOracle {qLen : ℕ} {α : Type} (L : List (BitString qLen × Bool))
    (program : ROComp qLen α) : ROComp qLen α :=
  OracleComp.substitute
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (fun q => match L.lookup q with
        | some v => pure v
        | none => ProbOracleComp.query q))
    program

/-- Patching oracle queries with a cache `L` never increases the query budget. -/
theorem patchOracle_isQueryBounded {qLen Q : ℕ} {α : Type}
    (L : List (BitString qLen × Bool)) {program : ROComp qLen α}
    (hQ : program.IsQueryBounded Q) : (patchOracle L program).IsQueryBounded Q := by
  unfold patchOracle
  rw [OracleComp.substitute_eq_interpret]
  refine hQ.interpret fun q => ?_
  cases q with
  | inl n =>
    simpa only [OracleComp.sumHandler_inl, Sum.elim_inl] using
      ProbOracleComp.IsQueryBounded.sample (spec := fun _ : BitString qLen => Bool)
        (ProbComp.unifFin n)
  | inr q =>
    simp only [OracleComp.sumHandler, Sum.elim_inr]
    cases L.lookup q with
    | none => exact ProbOracleComp.IsQueryBounded.query q
    | some v => exact OracleComp.IsCostBounded.pure v 1

/-- Evaluating `patchOracle L program` against `F` equals evaluating `program` against
`overrideTable L F`. -/
theorem evalRO_patchOracle {qLen : ℕ} {α : Type} (L : List (BitString qLen × Bool))
    (F : BitString qLen → Bool) (program : ROComp qLen α) :
    evalRO F (patchOracle L program) = evalRO (overrideTable L F) program := by
  unfold patchOracle
  rw [evalRO_eq_interpret, evalRO_eq_interpret, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_interpret]
  congr 1
  funext q
  cases q with
  | inl n =>
    simp [OracleComp.sumHandler, ProbOracleComp.interpret_sample, ProbComp.unifFin]
  | inr q =>
    simp only [OracleComp.sumHandler, overrideTable]
    cases h : L.lookup q with
    | none => simp [ProbOracleComp.interpret_query]
    | some v => simp

/-- Overriding a uniformly random function `F` by a list cache `L` yields the same distribution as
`RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L)`. -/
theorem uniform_map_overrideTable {qLen : ℕ} (L : List (BitString qLen × Bool)) :
    (PMF.uniformOfFintype (BitString qLen → Bool)).map (overrideTable L) =
      RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L) := by
  classical
  ext G
  unfold RandomOracle.complete RandomOracle.ofList
  simp only [unifRODist_apply]
  rw [PMF.pi_apply, uniformOfFintype_map_apply]
  by_cases hagree : ∀ q : BitString qLen, ∀ v : Bool, L.lookup q = some v → G q = v
  · -- When `G` agrees with `L`, both sides equal `(2 ^ |{q | L.lookup q = none}|)⁻¹`.
    have hprod : ∏ q : BitString qLen,
        ((L.lookup q).elim (PMF.uniformOfFintype Bool) PMF.pure) (G q) =
        ((2 : ℝ≥0∞) ^ (Finset.univ.filter fun q : BitString qLen => L.lookup q = none).card)⁻¹ := by
      have hterm (q : BitString qLen) :
          ((L.lookup q).elim (PMF.uniformOfFintype Bool) PMF.pure) (G q) =
            if L.lookup q = none then (2 : ℝ≥0∞)⁻¹ else 1 := by
        cases hq : L.lookup q with
        | none =>
          simp [PMF.uniformOfFintype_apply]
        | some v =>
          have hGv : G q = v := hagree q v hq
          simp [hGv]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        ENNReal.inv_pow]
    rw [hprod]
    let eFiber : {F : BitString qLen → Bool // overrideTable L F = G} ≃
        ({q : BitString qLen // L.lookup q ≠ none} → Bool) :=
      { toFun := fun F q => F.1 q.1
        invFun := fun f =>
          ⟨fun q => if h : L.lookup q = none then G q else f ⟨q, h⟩, by
            funext q
            unfold overrideTable
            cases hq : L.lookup q with
            | none => simp [hq]
            | some v => simp [hq, hagree q v hq]⟩
        left_inv := fun ⟨F, hF⟩ => by
          apply Subtype.ext
          funext q
          by_cases hq : L.lookup q = none
          · have hGq := congrFun hF q
            simp only [overrideTable, hq, Option.getD_none] at hGq
            simp [hq, hGq]
          · simp [hq]
        right_inv := fun f => by
          funext ⟨q, hq⟩
          simp [hq] }
    have hcard_fiber : Fintype.card {F : BitString qLen → Bool // overrideTable L F = G} =
        2 ^ (Finset.univ.filter fun q : BitString qLen => L.lookup q ≠ none).card := by
      rw [Fintype.card_congr eFiber, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
    have hsplit : (Finset.univ.filter fun q : BitString qLen => L.lookup q ≠ none).card +
        (Finset.univ.filter fun q : BitString qLen => L.lookup q = none).card =
        Fintype.card (BitString qLen) := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      change (Finset.filter (fun q : BitString qLen => L.lookup q ≠ none) Finset.univ ∪
        Finset.filter (fun q : BitString qLen => L.lookup q = none) Finset.univ).card =
        (Finset.univ : Finset (BitString qLen)).card
      congr 1
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq _ _
    have hcard_all : (Fintype.card (BitString qLen → Bool) : ℝ≥0∞) =
        (2 : ℝ≥0∞) ^ (Finset.univ.filter fun q : BitString qLen => L.lookup q ≠ none).card *
        (2 : ℝ≥0∞) ^ (Finset.univ.filter fun q : BitString qLen => L.lookup q = none).card := by
      rw [← pow_add, hsplit, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.card_eq_fintype_card, hcard_fiber, Nat.cast_pow, Nat.cast_ofNat, hcard_all,
      div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top (by simp))),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]
  · -- When `G` disagrees with `L` at some `q`, both sides are `0`.
    push Not at hagree
    obtain ⟨q₀, v₀, hq₀, hne⟩ := hagree
    have hEmpty : IsEmpty {F : BitString qLen → Bool // overrideTable L F = G} :=
      ⟨fun ⟨F, hF⟩ => by
        have h := congrFun hF q₀
        simp [overrideTable, hq₀] at h
        exact hne h.symm⟩
    have hzero_lhs : Fintype.card {F : BitString qLen → Bool // overrideTable L F = G} = 0 :=
      @Fintype.card_eq_zero _ _ hEmpty
    have hzero_rhs : ∏ q : BitString qLen,
        ((L.lookup q).elim (PMF.uniformOfFintype Bool) PMF.pure) (G q) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      simp [hq₀, PMF.pure_apply, hne]
    rw [Nat.card_eq_fintype_card, hzero_lhs, hzero_rhs]
    simp

/-- Convert a general `ROZeroBitPRC` with `KeyGen` query bound `Q` into a `QueryFreeKeyGenROPRC`
of key length `ℓ + Q * (qLen + 2)` by lazy-sampling `KeyGen`'s oracle queries into the key and
patching `Enc`/`Dec` accordingly (`04-prc-ro.tex:162-177`). -/
@[expose] noncomputable def removeKeyGenQueries {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (Q : ℕ) : QueryFreeKeyGenROPRC qLen (ℓ + Q * (qLen + 2)) n where
  keyGen :=
    (ProbOracleComp.runWith (memoize (unifRODist qLen)) C.keyGen []).map fun r =>
      packKey ℓ Q qLen r.1 r.2
  enc sk' :=
    let (sk, L) := unpackKey ℓ Q qLen sk'
    patchOracle L (C.enc sk)
  dec sk' x :=
    let (sk, L) := unpackKey ℓ Q qLen sk'
    patchOracle L (C.dec sk x)

/-- Joint equivalence of `(sk, effective oracle)` before and after `removeKeyGenQueries`. -/
private theorem removeKeyGenQueries_joint {qLen ℓ n Q : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (hkg : C.keyGen.IsQueryBounded Q) :
    ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
      (removeKeyGenQueries C Q).keyGen.map fun sk' =>
        let p := unpackKey ℓ Q qLen sk'
        (p.1, overrideTable p.2 F)) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (evalRO F C.keyGen).map (·, F) := by
  have hlen : ∀ r ∈ (ProbOracleComp.runWith (memoize (unifRODist qLen)) C.keyGen []).support,
      r.2.length ≤ Q := fun r hr => by
    have hb := RandomOracle.memoize_cache_bounds_prob (unifRODist qLen) C.keyGen (fun _ => 0) Q 0
      hkg (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) [] r.2 r.1 hr
    simpa using hb.1
  calc ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.map fun sk' =>
          let p := unpackKey ℓ Q qLen sk'
          (p.1, overrideTable p.2 F))
      = (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
          (PMF.uniformOfFintype (BitString qLen → Bool)).map fun F =>
            let p := unpackKey ℓ Q qLen sk'
            (p.1, overrideTable p.2 F) := by
        simp only [PMF.map]
        exact PMF.bind_comm _ _ _
    _ = (ProbOracleComp.runWith (memoize (unifRODist qLen)) C.keyGen []).bind fun r =>
          (PMF.uniformOfFintype (BitString qLen → Bool)).map fun F =>
            (r.1, overrideTable r.2 F) := by
        unfold removeKeyGenQueries
        rw [PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        dsimp only [Function.comp_def]
        rw [unpackKey_packKey _ _ _ _ _ (hlen r hr)]
    _ = (ProbOracleComp.runWith (memoize (unifRODist qLen)) C.keyGen []).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList r.2)).map (r.1, ·) := by
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        rw [← uniform_map_overrideTable r.2, PMF.map_comp]
        rfl
    _ = ((ProbOracleComp.runWith (memoize (unifRODist qLen)) C.keyGen []).map
          fun r => (r.1, RandomOracle.ofList r.2)).bind fun r =>
            (RandomOracle.complete (unifRODist qLen) r.2).map (r.1, ·) := by
        rw [PMF.bind_map]; rfl
    _ = (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) C.keyGen
          (fun _ => none)).bind fun r =>
            (RandomOracle.complete (unifRODist qLen) r.2).map (r.1, ·) := by
        rw [RandomOracle.run_interpret_memoize_prob, RandomOracle.ofList_nil]
    _ = (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
          (evalRO F C.keyGen).map (·, F) := by
        have hc := RandomOracle.run_interpret_answer_complete_prob (unifRODist qLen) C.keyGen
          (fun _ => none)
        simp only [PMF.monad_bind_eq_bind, complete_empty_unifRODist] at hc
        exact hc

/-- `removeKeyGenQueries` preserves completeness probability identically. -/
theorem removeKeyGenQueries_completenessProb {qLen ℓ n Q : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (hkg : C.keyGen.IsQueryBounded Q) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (removeKeyGenQueries C Q).completenessProb ρ hρ0 hρ1 = C.completenessProb ρ hρ0 hρ1 := by
  rw [QueryFreeKeyGenROPRC.completenessProb_eq_bind_apply,
    ROZeroBitPRC.completenessProb_eq_bind_apply]
  congr 1
  have h := congrArg (fun p : PMF (BitString ℓ × (BitString qLen → Bool)) =>
      p.bind fun sF =>
        (evalRO sF.2 (C.enc sF.1)).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO sF.2 (C.dec sF.1 ctilde)) (removeKeyGenQueries_joint C hkg)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
  have hlhs :
      ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        (evalRO F ((removeKeyGenQueries C Q).enc sk')).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO F ((removeKeyGenQueries C Q).dec sk' ctilde)) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        (evalRO (overrideTable (unpackKey ℓ Q qLen sk').2 F)
          (C.enc (unpackKey ℓ Q qLen sk').1)).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO (overrideTable (unpackKey ℓ Q qLen sk').2 F)
          (C.dec (unpackKey ℓ Q qLen sk').1 ctilde) := by
    refine congrArg (PMF.bind _) (funext fun F => congrArg (PMF.bind _) (funext fun sk' => ?_))
    change (evalRO F (patchOracle (unpackKey ℓ Q qLen sk').2
        (C.enc (unpackKey ℓ Q qLen sk').1))).bind (fun c =>
      (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO F (patchOracle (unpackKey ℓ Q qLen sk').2
          (C.dec (unpackKey ℓ Q qLen sk').1 ctilde))) = _
    simp_rw [evalRO_patchOracle]
  exact congrArg (fun p : PMF Bool => p true) (hlhs.trans h)

/-- `removeKeyGenQueries` preserves soundness probability identically. -/
theorem removeKeyGenQueries_soundnessProb {qLen ℓ n Q : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (hkg : C.keyGen.IsQueryBounded Q) (cStar : BitString n) :
    (removeKeyGenQueries C Q).soundnessProb cStar = C.soundnessProb cStar := by
  rw [QueryFreeKeyGenROPRC.soundnessProb_eq_bind_apply,
    ROZeroBitPRC.soundnessProb_eq_bind_apply]
  congr 1
  have h := congrArg (fun p : PMF (BitString ℓ × (BitString qLen → Bool)) =>
      p.bind fun sF => evalRO sF.2 (C.dec sF.1 cStar)) (removeKeyGenQueries_joint C hkg)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
  have hlhs :
      ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        evalRO F ((removeKeyGenQueries C Q).dec sk' cStar)) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        evalRO (overrideTable (unpackKey ℓ Q qLen sk').2 F)
          (C.dec (unpackKey ℓ Q qLen sk').1 cStar) := by
    refine congrArg (PMF.bind _) (funext fun F => congrArg (PMF.bind _) (funext fun sk' => ?_))
    exact evalRO_patchOracle _ F _
  exact congrArg (fun p : PMF Bool => p false) (hlhs.trans h)

/-- `removeKeyGenQueries` preserves the `m`-sample encoding distribution identically. -/
theorem removeKeyGenQueries_multiEncDist {qLen ℓ n Q : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (hkg : C.keyGen.IsQueryBounded Q) (m : ℕ) :
    (removeKeyGenQueries C Q).multiEncDist m = C.multiEncDist m := by
  rw [QueryFreeKeyGenROPRC.multiEncDist_eq_bind, ROZeroBitPRC.multiEncDist_eq_bind]
  have h := congrArg (fun p : PMF (BitString ℓ × (BitString qLen → Bool)) =>
      p.bind fun sF => PMF.iid (evalRO sF.2 (C.enc sF.1)) m) (removeKeyGenQueries_joint C hkg)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
  have hlhs :
      ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        PMF.iid (evalRO F ((removeKeyGenQueries C Q).enc sk')) m) =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (removeKeyGenQueries C Q).keyGen.bind fun sk' =>
        PMF.iid (evalRO (overrideTable (unpackKey ℓ Q qLen sk').2 F)
          (C.enc (unpackKey ℓ Q qLen sk').1)) m := by
    refine congrArg (PMF.bind _) (funext fun F => congrArg (PMF.bind _) (funext fun sk' => ?_))
    exact congrArg (fun p => PMF.iid p m) (evalRO_patchOracle _ F _)
  exact hlhs.trans h

/-! ### Standard-model completeness–soundness tradeoff -/

/-- For any standard-model zero-bit PRC `C`, completeness error `δ` and soundness error `μ`
satisfy `1 - dist (sk, Enc(sk)) (sk, U_n) ≤ δ + μ` (`04-prc-ro.tex:177-182`). -/
theorem standard_prc_completeness_soundness_gap {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n)
    {ρ δ μ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hδ : 1 - δ ≤ C.completenessProb ρ hρ0 hρ1)
    (hμ : ∀ cStar : BitString n, 1 - μ ≤ C.soundnessProb cStar) :
    1 - dist (C.keyGen.bind fun sk => (C.enc sk).map (sk, ·))
      (C.keyGen.bind fun sk => (PMF.uniformOfFintype (BitString n)).map (sk, ·)) ≤ δ + μ := by
  let single := C.keyGen.bind fun sk => (C.enc sk).map (sk, ·)
  let unifSingle := C.keyGen.bind fun sk => (PMF.uniformOfFintype (BitString n)).map (sk, ·)
  let evalDec : BitString ℓ × BitString n → PMF Bool := fun p =>
    (bscChannel ρ hρ0 hρ1 p.2).bind fun ctilde => C.dec p.1 ctilde
  have h1 : ((single.bind evalDec) true).toReal = C.completenessProb ρ hρ0 hρ1 := by
    rw [StandardZeroBitPRC.completenessProb_eq_bind_apply]
    congr 1
    simp only [single, evalDec, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have h2 : ((unifSingle.bind evalDec) true).toReal ≤ μ := by
    have hunif_eq : unifSingle.bind evalDec =
        (PMF.uniformOfFintype (BitString n)).bind fun cStar =>
          C.keyGen.bind fun sk => C.dec sk cStar := by
      simp only [unifSingle, evalDec, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      calc (C.keyGen.bind fun sk =>
              (PMF.uniformOfFintype (BitString n)).bind fun c =>
              (bscChannel ρ hρ0 hρ1 c).bind fun ctilde => C.dec sk ctilde)
          = C.keyGen.bind fun sk =>
              ((PMF.uniformOfFintype (BitString n)).bind (bscChannel ρ hρ0 hρ1)).bind fun ctilde =>
                C.dec sk ctilde := by
              refine congrArg (PMF.bind _) (funext fun sk => (PMF.bind_bind _ _ _).symm)
        _ = C.keyGen.bind fun sk =>
              (PMF.uniformOfFintype (BitString n)).bind fun ctilde => C.dec sk ctilde := by
              simp_rw [uniform_bind_bscChannel ρ hρ0 hρ1]
        _ = _ := PMF.bind_comm _ _ _
    rw [hunif_eq, bind_apply_toReal]
    have hpt (cStar : BitString n) :
        ((C.keyGen.bind fun sk => C.dec sk cStar) true).toReal ≤ μ := by
      have hsum : ((C.keyGen.bind fun sk => C.dec sk cStar) true).toReal +
          ((C.keyGen.bind fun sk => C.dec sk cStar) false).toReal = 1 := by
        have h := (C.keyGen.bind fun sk => C.dec sk cStar).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h'
      have hs := hμ cStar
      rw [StandardZeroBitPRC.soundnessProb_eq_bind_apply] at hs
      linarith
    calc ∑ cStar : BitString n, (PMF.uniformOfFintype (BitString n) cStar).toReal *
            ((C.keyGen.bind fun sk => C.dec sk cStar) true).toReal
        ≤ ∑ cStar : BitString n, (PMF.uniformOfFintype (BitString n) cStar).toReal * μ :=
          Finset.sum_le_sum fun cStar _ =>
            mul_le_mul_of_nonneg_left (hpt cStar) ENNReal.toReal_nonneg
      _ = μ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hd : |((single.bind evalDec) true).toReal - ((unifSingle.bind evalDec) true).toReal| ≤
      dist single unifSingle := by
    have hstep := dist_bind_le single unifSingle evalDec
    have hbool : |((single.bind evalDec) true).toReal - ((unifSingle.bind evalDec) true).toReal| ≤
        dist (single.bind evalDec) (unifSingle.bind evalDec) := by
      have hsum : ∀ p : PMF Bool, (p true).toReal + (p false).toReal = 1 := fun p => by
        have h := p.tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
      rw [dist_eq, Fintype.sum_bool]
      have hfalse : |((single.bind evalDec) false).toReal -
          ((unifSingle.bind evalDec) false).toReal| =
          |((single.bind evalDec) true).toReal - ((unifSingle.bind evalDec) true).toReal| := by
        have ha := hsum (single.bind evalDec)
        have hb := hsum (unifSingle.bind evalDec)
        rw [show ((single.bind evalDec) false).toReal - ((unifSingle.bind evalDec) false).toReal =
            -(((single.bind evalDec) true).toReal - ((unifSingle.bind evalDec) true).toReal)
          by linarith, abs_neg]
      linarith
    exact hbool.trans hstep
  have hlo := (abs_sub_le_iff.mp hd).1
  linarith

/-! ### Theorem 3 (`04-prc-ro.tex:162-170`) -/

/-- **Theorem 3 (finite-`m` quantitative form, `04-prc-ro.tex:162-170`)**:
For any zero-bit ROM PRC `C` making at most `Q` queries in `KeyGen`, `Enc`, and `Dec`, any noise
rate `ρ ∈ [0, 1]`, any sample count `m > 0`, any `lam : ℕ`, and any threshold `τ > 0`:
`1 - (2^{-lam} Q / τ + Q² τ^{(1/2)(1-ρ²)/(1+ρ²)} + 2 √(2 ε n + 2 √ε / m + ℓ'' / m)) ≤ δ + μ`,
where `ℓ'' = compiledKeyLen (ℓ + Q * (qLen + 2)) qLen lam Q τ`. -/
theorem theorem_ro_main_finite {qLen ℓ n Q m : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (lam : ℕ) {τ ρ δ μ ε : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 < m)
    (hkg : C.keyGen.IsQueryBounded Q)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q)
    (hδ : 1 - δ ≤ C.completenessProb ρ (by linarith) hρ1)
    (hμ : ∀ cStar : BitString n, 1 - μ ≤ C.soundnessProb cStar)
    (hε : dist (C.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    1 - ((2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) +
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
      2 * Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m +
        (compiledKeyLen (ℓ + Q * (qLen + 2)) qLen lam Q τ : ℝ) / m)) ≤ δ + μ := by
  have hρ_ge : -1 ≤ ρ := by linarith
  let C₁ := removeKeyGenQueries C Q
  have henc₁ : ∀ sk', (C₁.enc sk').IsQueryBounded Q := fun sk' =>
    patchOracle_isQueryBounded _ (henc _)
  have hdec₁ : ∀ sk' x, (C₁.dec sk' x).IsQueryBounded Q := fun sk' x =>
    patchOracle_isQueryBounded _ (hdec _ x)
  have hδ₁ : 1 - δ ≤ C₁.completenessProb ρ hρ_ge hρ1 := by
    rwa [removeKeyGenQueries_completenessProb C hkg]
  have hμ₁ : ∀ cStar, 1 - μ ≤ C₁.soundnessProb cStar := fun cStar => by
    rw [removeKeyGenQueries_soundnessProb C hkg]; exact hμ cStar
  have hε₁ : dist (C₁.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε := by
    rwa [removeKeyGenQueries_multiEncDist C hkg]
  let C' := compiledPRC C₁ lam Q τ
  have hdiff := compiledPRC_completeness_diff_le C₁ lam hτ hρ0 hρ1 henc₁ hdec₁
  have hsd := compiledPRC_single_dist_le_finite C₁ lam τ hm hdec₁ hε₁
  have hgap := standard_prc_completeness_soundness_gap C'.toStandard hρ_ge hρ1
    (δ := δ + (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) +
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
      (if Q = 0 then 0 else dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
        (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·))))
    (by
      have hlo := (abs_sub_le_iff.mp hdiff).1
      change 1 - _ ≤ C'.completenessProb ρ hρ_ge hρ1
      linarith)
    (fun cStar => by
      change 1 - μ ≤ C'.soundnessProb cStar
      rw [compiledPRC_soundnessProb_eq C₁ lam τ hdec₁]
      exact hμ₁ cStar)
  have hif_le :
      (if Q = 0 then (0 : ℝ) else
        dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
          (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·))) ≤
      dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
        (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)) := by
    split_ifs <;> [exact dist_nonneg; exact le_rfl]
  change 1 - dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
      (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)) ≤ _ at hgap
  linarith

/-- **Theorem 3 (`ℓ''/m`-free unbounded-query form, `04-prc-ro.tex:162-170`)**: For any zero-bit
ROM PRC `C` making at most `Q` queries in `KeyGen`, `Enc`, and `Dec`, any noise rate `ρ ∈ [0, 1]`,
any constant `c > 0`, and any `lam ≥ 1`: under the stronger unbounded-sample pseudorandomness
hypothesis (`∀ m > 0`) for the fixed finite scheme `C` (which eliminates `2 √ε / m + ℓ'' / m`
and, via `lam' → ∞`, `2^{-lam'} Q / τ`),
`δ + μ ≥ 1 - Q² · lam^{-c (1 - ρ)} - (Q² + 1) · √(2 ε n)`
(and in particular `≥ 1 - Q² · lam^{-c (1 - ρ)} - 2 Q² √(2 ε n)` whenever `1 ≤ Q`).
All asymptotic impossibility results (`impossibility_random_oracle`,
`corollary_crypto_oracle_impossibility`) use the finite-`m` polynomial-query form
`theorem_ro_main_finite` rather than this wrapper. -/
theorem theorem_ro_main {qLen ℓ n Q : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (lam : ℕ) (hlam : 1 ≤ lam) {c ρ δ μ ε : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hkg : C.keyGen.IsQueryBounded Q)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q)
    (hδ : 1 - δ ≤ C.completenessProb ρ (by linarith) hρ1)
    (hμ : ∀ cStar : BitString n, 1 - μ ≤ C.soundnessProb cStar)
    (hε : ∀ m : ℕ, 0 < m →
      dist (C.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    1 - ((Q : ℝ) ^ 2 * (lam : ℝ) ^ (-c * (1 - ρ)) +
      ((Q : ℝ) ^ 2 + 1) * Real.sqrt (2 * ε * n)) ≤ δ + μ := by
  have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set τ : ℝ := (lam : ℝ) ^ (-(2 * c))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hlam_pos _
  have hτ_le1 : τ ≤ 1 := by
    have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
    exact Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by linarith)
  -- Compare `τ^{(1/2)(1-ρ²)/(1+ρ²)} ≤ lam^{-c(1-ρ)}`.
  have hexp_ge : (1 - ρ) / 2 ≤ (1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
    have hden : 0 < 1 + ρ ^ 2 := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmul : (1 - ρ) ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
      rw [le_div_iff₀ hden]
      have hdiff : (1 - ρ ^ 2) - (1 - ρ) * (1 + ρ ^ 2) = ρ * (1 - ρ) ^ 2 := by ring
      have hnn : 0 ≤ ρ * (1 - ρ) ^ 2 := by positivity
      linarith
    linarith
  have hτ_pow : τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) ≤
      (lam : ℝ) ^ (-c * (1 - ρ)) := by
    calc τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2)))
        ≤ τ ^ ((1 - ρ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hexp_ge
      _ = (lam : ℝ) ^ (-(2 * c) * ((1 - ρ) / 2)) :=
          (Real.rpow_mul hlam_pos.le _ _).symm
      _ = (lam : ℝ) ^ (-c * (1 - ρ)) := by ring_nf
  -- For any `η > 0`, choose a huge `lam'` and huge `m` in `theorem_ro_main_finite`.
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hε 1 Nat.one_pos)
  suffices htight :
      1 - ((Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
        2 * Real.sqrt (2 * ε * n)) ≤ δ + μ by
    have hQ2 : (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) ≤
        (Q : ℝ) ^ 2 * (lam : ℝ) ^ (-c * (1 - ρ)) :=
      mul_le_mul_of_nonneg_left hτ_pow (sq_nonneg _)
    have h2le : (2 : ℝ) * Real.sqrt (2 * ε * n) ≤
        ((Q : ℝ) ^ 2 + 1) * Real.sqrt (2 * ε * n) ∨ Q = 0 := by
      by_cases hQ0 : Q = 0
      · exact Or.inr hQ0
      · left
        have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0
        have h1 : (2 : ℝ) ≤ (Q : ℝ) ^ 2 + 1 := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    rcases h2le with hle | rfl
    · linarith
    · -- When `Q = 0`, `theorem_ro_main_finite` with `C₁` gives `1 - √(2εn) ≤ δ + μ`.
      have hQ0_tight : 1 - Real.sqrt (2 * ε * n) ≤ δ + μ := by
        let C₁ := removeKeyGenQueries C 0
        have henc₁ : ∀ sk', (C₁.enc sk').IsQueryBounded 0 := fun sk' =>
          patchOracle_isQueryBounded (unpackKey ℓ 0 qLen sk').2 (henc (unpackKey ℓ 0 qLen sk').1)
        have hdec₁ : ∀ sk' x, (C₁.dec sk' x).IsQueryBounded 0 := fun sk' x =>
          patchOracle_isQueryBounded (unpackKey ℓ 0 qLen sk').2 (hdec (unpackKey ℓ 0 qLen sk').1 x)
        let C' := compiledPRC C₁ 0 0 τ
        have hdiff := compiledPRC_completeness_diff_le C₁ 0 hτ_pos hρ0 hρ1 henc₁ hdec₁
        have hcomp_eq : C₁.completenessProb ρ (by linarith) hρ1 =
            C'.completenessProb ρ (by linarith) hρ1 := by
          have h0 : |C₁.completenessProb ρ (by linarith) hρ1 -
              C'.completenessProb ρ (by linarith) hρ1| ≤ 0 := by simpa using hdiff
          linarith [(abs_nonpos_iff.mp h0)]
        have hsd_all : dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
            (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)) ≤
            Real.sqrt (2 * ε * n) := by
          let single := C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·)
          have hfst : single.map Prod.fst = C'.keyGen := by
            simp only [single, PMF.map_bind, PMF.map_comp, Function.comp_def]
            change C'.keyGen.bind (fun sk' => (C'.singleEnc sk').map (Function.const _ sk')) =
              C'.keyGen
            simp only [PMF.map_const, PMF.bind_pure]
          have h := dist_key_sample_uniform_le_of_forall single (ε := ε) fun m hm => by
            refine ⟨C'.keyGen.bind fun sk' =>
                ((C'.initEnc sk').bind fun F₁ => PMF.iid (C'.encStep sk' F₁) m).map (sk', ·),
              fun i => ?_, ?_⟩
            · simp only [single, LocalStateZeroBitPRC.singleEnc_eq_bind, PMF.map_bind,
                PMF.map_comp, Function.comp_def]
              refine congrArg (PMF.bind C'.keyGen) (funext fun sk' =>
                congrArg (PMF.bind (C'.initEnc sk')) (funext fun F₁ => ?_))
              have hmap : (PMF.iid (C'.encStep sk' F₁) m).map (fun v => (sk', v i)) =
                  ((PMF.iid (C'.encStep sk' F₁) m).map (fun v => v i)).map (sk', ·) := by
                rw [PMF.map_comp]; rfl
              rw [hmap, ← PMF.piFin_const, PMF.piFin_map_eval]
            · have hsnd : (C'.keyGen.bind fun sk' =>
                  ((C'.initEnc sk').bind fun F₁ => PMF.iid (C'.encStep sk' F₁) m).map
                    (sk', ·)).map Prod.snd = C.multiEncDist m := by
                rw [← removeKeyGenQueries_multiEncDist C hkg m,
                  ← compiledPRC_multiEncDist_eq C₁ 0 τ hdec₁ m]
                simp only [C', LocalStateZeroBitPRC.multiEncDist_eq_bind, PMF.map_bind,
                  PMF.map_comp, Function.comp_def]
                exact congrArg (PMF.bind _) (funext fun _ =>
                  congrArg (PMF.bind _) (funext fun _ => PMF.map_id _))
              rw [hsnd]; exact hε m hm
          rwa [hfst] at h
        have hgap := standard_prc_completeness_soundness_gap C'.toStandard (by linarith) hρ1
          (δ := δ) (by
            change 1 - δ ≤ C'.completenessProb ρ (by linarith) hρ1
            rw [← hcomp_eq, removeKeyGenQueries_completenessProb C hkg]; exact hδ)
          (fun cStar => by
            change 1 - μ ≤ C'.soundnessProb cStar
            rw [compiledPRC_soundnessProb_eq C₁ 0 τ hdec₁,
              removeKeyGenQueries_soundnessProb C hkg]
            exact hμ cStar)
        change 1 - dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
            (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)) ≤
          δ + μ at hgap
        linarith
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        zero_add, one_mul]
      exact hQ0_tight
  -- Prove `htight` by contradiction using arbitrarily small `η > 0`.
  by_contra hlt
  push Not at hlt
  set η : ℝ := (1 - ((Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
      2 * Real.sqrt (2 * ε * n))) - (δ + μ)
  have hη : 0 < η := sub_pos.mpr hlt
  -- Choose `lam'` so that `2^{-lam'} * (Q / τ) < η / 2`.
  have h2pow : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ)) * ((Q : ℝ) / τ)) atTop (nhds 0) := by
    have hgeo : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ)) * ((Q : ℝ) / τ)) =
        fun k : ℕ => (1 / 2 : ℝ) ^ k * ((Q : ℝ) / τ) := by
      funext k
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [heq]
    simpa using hgeo.mul_const ((Q : ℝ) / τ)
  obtain ⟨lam', hlam'⟩ := (h2pow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2))).exists
  -- Choose `m > 0` so that `2 * √(2εn + (2√ε + ℓ'') / m) - 2 * √(2εn) < η / 2`.
  set L'' : ℝ := 2 * Real.sqrt ε + (compiledKeyLen (ℓ + Q * (qLen + 2)) qLen lam' Q τ : ℝ)
  have hL'' : 0 ≤ L'' := by positivity
  -- Since `√(A + B) ≤ √A + √B`, it suffices that `2 * √(L'' / m) < η / 2`, i.e. `L'' / m < (η/4)²`.
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (L'' / (η / 4) ^ 2)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : (0 : ℝ) ≤ L'' / (η / 4) ^ 2 := by positivity
    linarith
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hdiv_lt : L'' / m < (η / 4) ^ 2 := by
    rw [div_lt_iff₀ hm_real]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 4) ^ 2)).mp hm_gt
    linarith
  have hsqrt_add :
      Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m +
        (compiledKeyLen (ℓ + Q * (qLen + 2)) qLen lam' Q τ : ℝ) / m) ≤
      Real.sqrt (2 * ε * n) + η / 4 := by
    have hsplit : 2 * ε * n + 2 * Real.sqrt ε / m +
        (compiledKeyLen (ℓ + Q * (qLen + 2)) qLen lam' Q τ : ℝ) / m =
        2 * ε * n + L'' / m := by simp only [L'', add_div, add_assoc]
    rw [hsplit]
    have hsubadd : Real.sqrt (2 * ε * n + L'' / m) ≤
        Real.sqrt (2 * ε * n) + Real.sqrt (L'' / m) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : 0 ≤ 2 * ε * n := by positivity
      have h2 : 0 ≤ L'' / m := by positivity
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_nonneg (2 * ε * n),
        Real.sqrt_nonneg (L'' / m)]
    have hle : Real.sqrt (L'' / m) ≤ η / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, hdiv_lt.le⟩
    linarith
  have hfin := theorem_ro_main_finite C lam' hτ_pos hρ0 hρ1 hm_pos hkg henc hdec hδ hμ (hε m hm_pos)
  linarith

/-! ### Informal Theorem 1: Impossibility in the Random Oracle Model (`01-intro.tex:37-40`) -/

/-- **Informal Theorem 1 (`01-intro.tex:37-40`, consequence of Theorem 3)**: No polynomially bounded
zero-bit binary PRC family in the (secret) random oracle model can be statistically secure under
any constant-rate binary symmetric channel `N_ρ`. -/
theorem impossibility_random_oracle (F : ROZeroBitPRCFamily) (ρ : ℕ → ℝ) :
    ¬ IsStatisticallySecureROPRC F ρ := by
  intro hsec
  obtain ⟨γ, hγ_pos, hρ_bound⟩ := hsec.constant_rate
  obtain ⟨dq, hdq⟩ := hsec.qLen_poly
  obtain ⟨dℓ, hdℓ⟩ := hsec.keyLen_poly
  obtain ⟨dn, hdn⟩ := hsec.codeLen_poly
  obtain ⟨dQ, hdQ⟩ := hsec.queryBound_poly
  obtain ⟨δ, hδ_neg, hδ_spec⟩ := hsec.completeness
  obtain ⟨μ, hμ_neg, hμ_spec⟩ := hsec.soundness
  -- Choose `k` large enough that `2 * dQ + 1 < k * (γ / 2)`.
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((2 * (dQ : ℝ) + 1) / (γ / 2))
  have hk_ineq : 2 * (dQ : ℝ) + 1 < (k : ℝ) * (γ / 2) := (div_lt_iff₀ (by linarith)).mp hk_gt
  -- Choose a polynomially bounded sample count `m(λ)` that dominates `compiledKeyLen`.
  let degM : ℕ := k + dℓ + 2 * dQ + dq + 5
  let m : ℕ → ℕ := fun lam => (lam + 1) ^ degM
  have hm_poly : PolynomiallyBounded m := by
    have : PolynomiallyBounded (fun lam => (lam + 1) ^ degM) := by fun_prop
    exact this
  obtain ⟨ε, hε_neg, hε_spec⟩ := hsec.pseudorandom m hm_poly
  -- Show each error term in `theorem_ro_main_finite` is eventually `< 1 / 8`.
  have hδ_ev : ∀ᶠ lam in atTop, (δ lam : ℝ) < 1 / 8 :=
    ((negligible_iff_coe.mp hδ_neg 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun lam h => by simpa using h
  have hμ_ev : ∀ᶠ lam in atTop, (μ lam : ℝ) < 1 / 8 :=
    ((negligible_iff_coe.mp hμ_neg 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun lam h => by simpa using h
  -- Term 1: `2^{-lam} * Q(lam) / τ(lam) = 2^{-lam} * Q(lam) * lam^k → 0`.
  have hterm1_ev : ∀ᶠ lam : ℕ in atTop,
      (2 : ℝ) ^ (-(lam : ℝ)) * ((F.queryBound lam : ℝ) / ((lam : ℝ) ^ (-(k : ℝ)))) < 1 / 8 := by
    have hgeo : Tendsto (fun lam : ℕ => (lam : ℝ) ^ (dQ + k) * (1 / 2 : ℝ) ^ lam) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one (dQ + k) (by norm_num)
    filter_upwards [hdQ, eventually_ge_atTop 1,
      hgeo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with lam hQ hlam1 hlt
    have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr (by omega)
    have hdiv : (F.queryBound lam : ℝ) / ((lam : ℝ) ^ (-(k : ℝ))) =
        (F.queryBound lam : ℝ) * (lam : ℝ) ^ k := by
      rw [Real.rpow_neg hlam_pos.le, Real.rpow_natCast, div_inv_eq_mul]
    have h2 : (2 : ℝ) ^ (-(lam : ℝ)) = (1 / 2 : ℝ) ^ lam := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hQ' : (F.queryBound lam : ℝ) ≤ (lam : ℝ) ^ dQ := by exact_mod_cast hQ
    rw [hdiv, h2]
    calc (1 / 2 : ℝ) ^ lam * ((F.queryBound lam : ℝ) * (lam : ℝ) ^ k)
        ≤ (1 / 2 : ℝ) ^ lam * ((lam : ℝ) ^ dQ * (lam : ℝ) ^ k) := by gcongr
      _ = (lam : ℝ) ^ (dQ + k) * (1 / 2 : ℝ) ^ lam := by rw [pow_add]; ring
      _ < 1 / 8 := hlt
  -- Term 2: `Q(lam)^2 * τ(lam)^{(1/2)(1-ρ²)/(1+ρ²)} ≤ lam^{2 dQ - k γ / 2} ≤ lam^{-1} → 0`.
  have hterm2_ev : ∀ᶠ lam in atTop,
      (F.queryBound lam : ℝ) ^ 2 *
        ((lam : ℝ) ^ (-(k : ℝ))) ^ ((1 / 2 : ℝ) * ((1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2))) <
        1 / 8 := by
    filter_upwards [hdQ, eventually_ge_atTop 9] with lam hQ hlam9
    have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr (by omega)
    have hlam_ge1 : (1 : ℝ) ≤ lam := by exact_mod_cast (show 1 ≤ lam by omega)
    have hρ0 : 0 ≤ ρ lam := (hρ_bound lam).1
    have hρ1 : ρ lam ≤ 1 - γ := (hρ_bound lam).2
    have hρ_le1 : ρ lam ≤ 1 := by linarith
    have hexp_ge : γ / 2 ≤ (1 / 2 : ℝ) * ((1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2)) := by
      have hden : 0 < 1 + (ρ lam) ^ 2 := by positivity
      have h1 : 1 - ρ lam ≤ (1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2) := by
        rw [le_div_iff₀ hden]
        have hdiff : (1 - (ρ lam) ^ 2) - (1 - ρ lam) * (1 + (ρ lam) ^ 2) =
            ρ lam * (1 - ρ lam) ^ 2 := by ring
        have hnn : 0 ≤ ρ lam * (1 - ρ lam) ^ 2 := by positivity
        linarith
      linarith
    have hτ_le1 : (lam : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlam_ge1 (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hτ_pos : 0 < (lam : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
    have hpow_le : ((lam : ℝ) ^ (-(k : ℝ))) ^
        ((1 / 2 : ℝ) * ((1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2))) ≤
        (lam : ℝ) ^ (-(k : ℝ) * (γ / 2)) := by
      calc ((lam : ℝ) ^ (-(k : ℝ))) ^
            ((1 / 2 : ℝ) * ((1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2)))
          ≤ ((lam : ℝ) ^ (-(k : ℝ))) ^ (γ / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hexp_ge
        _ = (lam : ℝ) ^ (-(k : ℝ) * (γ / 2)) := (Real.rpow_mul hlam_pos.le _ _).symm
    have hQ' : (F.queryBound lam : ℝ) ^ 2 ≤ (lam : ℝ) ^ ((2 * dQ : ℕ) : ℝ) := by
      have h1 : (F.queryBound lam : ℝ) ≤ (lam : ℝ) ^ dQ := by exact_mod_cast hQ
      calc (F.queryBound lam : ℝ) ^ 2 ≤ ((lam : ℝ) ^ dQ) ^ 2 := by gcongr
        _ = (lam : ℝ) ^ (2 * dQ) := by rw [← pow_mul, mul_comm]
        _ = (lam : ℝ) ^ ((2 * dQ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    calc (F.queryBound lam : ℝ) ^ 2 *
          ((lam : ℝ) ^ (-(k : ℝ))) ^ ((1 / 2 : ℝ) * ((1 - (ρ lam) ^ 2) / (1 + (ρ lam) ^ 2)))
        ≤ (lam : ℝ) ^ ((2 * dQ : ℕ) : ℝ) * (lam : ℝ) ^ (-(k : ℝ) * (γ / 2)) :=
          mul_le_mul hQ' hpow_le (Real.rpow_nonneg hτ_pos.le _) (by positivity)
      _ = (lam : ℝ) ^ (((2 * dQ : ℕ) : ℝ) + -(k : ℝ) * (γ / 2)) :=
          (Real.rpow_add hlam_pos _ _).symm
      _ ≤ (lam : ℝ) ^ (-1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hlam_ge1 ?_
          push_cast
          linarith
      _ = (lam : ℝ)⁻¹ := Real.rpow_neg_one _
      _ < 1 / 8 := by
          rw [inv_eq_one_div]
          exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (show 8 < lam by omega))
  -- Term 3: inside the square root, `2 ε n + 2 √ε / m + ℓ'' / m < (1 / 8)^2 = 1 / 64`.
  have hterm3_ev : ∀ᶠ lam in atTop,
      2 * Real.sqrt (2 * (ε lam : ℝ) * (F.codeLen lam : ℝ) +
        2 * Real.sqrt (ε lam : ℝ) / (m lam : ℝ) +
        (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
          (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) / (m lam : ℝ)) <
      1 / 4 := by
    have hεn : ∀ᶠ lam in atTop, 2 * (ε lam : ℝ) * (F.codeLen lam : ℝ) < 1 / 256 := by
      have h := negligible_iff_coe.mp (hε_neg.polynomiallyBounded_mul hsec.codeLen_poly) 0
      simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_natCast] at h
      filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))] with lam hlt
      linarith
    have hεsqrt : ∀ᶠ lam in atTop, 2 * Real.sqrt (ε lam : ℝ) / (m lam : ℝ) < 1 / 256 := by
      have h := negligible_iff_coe.mp hε_neg 0
      simp only [pow_zero, one_mul] at h
      filter_upwards [h.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 512) ^ 2))] with lam hlt
      have hsq : Real.sqrt (ε lam : ℝ) < 1 / 512 := (Real.sqrt_lt' (by norm_num)).mpr hlt
      have hm1 : (1 : ℝ) ≤ (m lam : ℝ) := by
        exact_mod_cast Nat.one_le_pow degM (lam + 1) (Nat.succ_pos lam)
      calc 2 * Real.sqrt (ε lam : ℝ) / (m lam : ℝ)
          ≤ 2 * Real.sqrt (ε lam : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hm1
        _ = 2 * Real.sqrt (ε lam : ℝ) := div_one _
        _ < 1 / 256 := by linarith
    have hkey_ev : ∀ᶠ lam in atTop,
        (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
          (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) / (m lam : ℝ) <
        1 / 256 := by
      filter_upwards [hdℓ, hdQ, hdq, eventually_ge_atTop 4096] with lam hℓ hQ hq hlamBig
      have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr (by omega)
      have hlam1_pos : (0 : ℝ) < lam + 1 := by linarith
      have hlam1_ge1 : (1 : ℝ) ≤ lam + 1 := by linarith
      have hτ_pos : 0 < (lam : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
      have hcle := compiledKeyLen_le (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
        (F.qLen lam) lam (F.queryBound lam) hτ_pos
      have hℓ' : (F.keyLen lam : ℝ) ≤ (lam + 1 : ℝ) ^ dℓ := by
        calc (F.keyLen lam : ℝ) ≤ (lam : ℝ) ^ dℓ := by exact_mod_cast hℓ
          _ ≤ (lam + 1 : ℝ) ^ dℓ := by gcongr; linarith
      have hQ' : (F.queryBound lam : ℝ) ≤ (lam + 1 : ℝ) ^ dQ := by
        calc (F.queryBound lam : ℝ) ≤ (lam : ℝ) ^ dQ := by exact_mod_cast hQ
          _ ≤ (lam + 1 : ℝ) ^ dQ := by gcongr; linarith
      have hq' : (F.qLen lam : ℝ) + 2 ≤ 3 * (lam + 1 : ℝ) ^ dq := by
        have h1 : (F.qLen lam : ℝ) ≤ (lam + 1 : ℝ) ^ dq := by
          calc (F.qLen lam : ℝ) ≤ (lam : ℝ) ^ dq := by exact_mod_cast hq
            _ ≤ (lam + 1 : ℝ) ^ dq := by gcongr; linarith
        have h2 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ dq := one_le_pow₀ hlam1_ge1
        linarith
      have hdiv_tau : (lam : ℝ) / ((lam : ℝ) ^ (-(k : ℝ))) + 1 ≤ 2 * (lam + 1 : ℝ) ^ (k + 1) := by
        rw [Real.rpow_neg hlam_pos.le, Real.rpow_natCast, div_inv_eq_mul]
        have h1 : (lam : ℝ) * (lam : ℝ) ^ k ≤ (lam + 1 : ℝ) ^ (k + 1) := by
          rw [← pow_succ']
          gcongr
          linarith
        have h2 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (k + 1) := one_le_pow₀ hlam1_ge1
        linarith
      have hpow_mono {a b : ℕ} (hab : a ≤ b) : (lam + 1 : ℝ) ^ a ≤ (lam + 1 : ℝ) ^ b :=
        pow_le_pow_right₀ hlam1_ge1 hab
      have hnum : (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
          (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) ≤
          10 * (lam + 1 : ℝ) ^ (degM - 1) := by
        have ht1 : (F.keyLen lam : ℝ) ≤ (lam + 1 : ℝ) ^ (degM - 1) :=
          hℓ'.trans (hpow_mono (by omega))
        have ht2 : (F.queryBound lam : ℝ) * ((F.qLen lam : ℝ) + 2) ≤
            3 * (lam + 1 : ℝ) ^ (degM - 1) := by
          calc (F.queryBound lam : ℝ) * ((F.qLen lam : ℝ) + 2)
              ≤ (lam + 1 : ℝ) ^ dQ * (3 * (lam + 1 : ℝ) ^ dq) :=
                mul_le_mul hQ' hq' (by positivity) (by positivity)
            _ = 3 * (lam + 1 : ℝ) ^ (dQ + dq) := by rw [pow_add]; ring
            _ ≤ 3 * (lam + 1 : ℝ) ^ (degM - 1) := by gcongr; omega
        have ht3 : ((lam : ℝ) / ((lam : ℝ) ^ (-(k : ℝ))) + 1) * (F.queryBound lam : ℝ) *
            ((F.qLen lam : ℝ) + 2) ≤ 6 * (lam + 1 : ℝ) ^ (degM - 1) := by
          calc ((lam : ℝ) / ((lam : ℝ) ^ (-(k : ℝ))) + 1) * (F.queryBound lam : ℝ) *
                ((F.qLen lam : ℝ) + 2)
              ≤ (2 * (lam + 1 : ℝ) ^ (k + 1)) * (lam + 1 : ℝ) ^ dQ *
                  (3 * (lam + 1 : ℝ) ^ dq) := by
                have h12 := mul_le_mul hdiv_tau hQ' (Nat.cast_nonneg _) (by positivity)
                exact mul_le_mul h12 hq' (by positivity) (by positivity)
            _ = 6 * (lam + 1 : ℝ) ^ (k + 1 + dQ + dq) := by rw [pow_add, pow_add]; ring
            _ ≤ 6 * (lam + 1 : ℝ) ^ (degM - 1) := by gcongr; omega
        push_cast at hcle ⊢
        linarith
      have hm_eq : (m lam : ℝ) = (lam + 1 : ℝ) ^ (degM - 1) * (lam + 1 : ℝ) := by
        simp only [m, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hm_eq]
      calc (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
              (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) /
            ((lam + 1 : ℝ) ^ (degM - 1) * (lam + 1 : ℝ))
          ≤ (10 * (lam + 1 : ℝ) ^ (degM - 1)) /
            ((lam + 1 : ℝ) ^ (degM - 1) * (lam + 1 : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 10 / (lam + 1 : ℝ) := by
            have hne : (lam + 1 : ℝ) ^ (degM - 1) ≠ 0 := by positivity
            field_simp [hne]
        _ < 1 / 256 := by
            rw [div_lt_div_iff₀ hlam1_pos (by norm_num)]
            have : (4096 : ℝ) ≤ lam := by exact_mod_cast hlamBig
            linarith
    filter_upwards [hεn, hεsqrt, hkey_ev] with lam h1 h2 h3
    have hsum : 2 * (ε lam : ℝ) * (F.codeLen lam : ℝ) +
        2 * Real.sqrt (ε lam : ℝ) / (m lam : ℝ) +
        (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
          (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) / (m lam : ℝ) <
        (1 / 8 : ℝ) ^ 2 := by linarith
    have hsq : Real.sqrt (2 * (ε lam : ℝ) * (F.codeLen lam : ℝ) +
        2 * Real.sqrt (ε lam : ℝ) / (m lam : ℝ) +
        (compiledKeyLen (F.keyLen lam + F.queryBound lam * (F.qLen lam + 2))
          (F.qLen lam) lam (F.queryBound lam) ((lam : ℝ) ^ (-(k : ℝ))) : ℝ) / (m lam : ℝ)) <
        1 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hsum
    linarith
  -- Combine all eventually-true bounds at a single large `lam`.
  obtain ⟨lam, hlam1, hδlt, hμlt, ht1, ht2, ht3⟩ :=
    ((eventually_ge_atTop 1).and (hδ_ev.and (hμ_ev.and (hterm1_ev.and
      (hterm2_ev.and hterm3_ev))))).exists
  have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < (lam : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
  have hρ0 : 0 ≤ ρ lam := (hρ_bound lam).1
  have hρ1 : ρ lam ≤ 1 := by linarith [(hρ_bound lam).2]
  have hm_pos : 0 < m lam := Nat.pos_of_ne_zero (by positivity)
  have hmain := theorem_ro_main_finite (F.scheme lam) lam hτ_pos hρ0 hρ1 hm_pos
    (F.keyGen_bounded lam) (F.enc_bounded lam) (F.dec_bounded lam)
    (hδ_spec lam (by linarith) hρ1) (hμ_spec lam) (hε_spec lam)
  linarith

/-! ### Corollary 4: Impossibility from Crypto and Auxiliary Oracles (`04-prc-ro.tex:187-201`) -/

/-- Translate a deterministic `WordQueryComp Unit` program (i.e. `B.program w`) into an
`ROComp (M + 1)` program by padding each query to `BitString (M + 1)`. -/
@[expose] def simulateCryptoCall (M : ℕ) {α : Type}
    (program : Complexity.WordQueryComp Unit α) : ROComp (M + 1) α :=
  OracleComp.substitute
    (fun req => (fun b : Bool => [b]) <$>
      ProbOracleComp.query (spec := fun _ : BitString (M + 1) => Bool) (padWord M req.2))
    program

/-- Evaluating `simulateCryptoCall M prog` against `F` returns the deterministic value
`OracleComp.interpret (m := Id) (fun q => [F (padWord M q.2)]) prog`. -/
private theorem evalRO_simulateCryptoCall (M : ℕ) (F : BitString (M + 1) → Bool) {α : Type}
    (program : Complexity.WordQueryComp Unit α) :
    evalRO F (simulateCryptoCall M program) =
      PMF.pure (OracleComp.interpret (m := Id) (fun q => [F (padWord M q.2)]) program) := by
  induction program using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    unfold simulateCryptoCall
    rw [evalRO_eq_interpret, OracleComp.substitute_bind, OracleComp.substitute_query]
    change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (F q))
        (((fun b : Bool => [b]) <$>
          ProbOracleComp.query (spec := fun _ : BitString (M + 1) => Bool) (padWord M q.2)) >>=
          fun a => OracleComp.substitute
            (fun req => (fun b : Bool => [b]) <$>
              ProbOracleComp.query (spec := fun _ : BitString (M + 1) => Bool)
                (padWord M req.2)) (cont a)) =
      PMF.pure (OracleComp.interpret (m := Id) (fun q => [F (padWord M q.2)])
        (OracleComp.query q >>= cont))
    rw [OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, OracleComp.interpret_bind, OracleComp.interpret_query]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.pure_map, PMF.pure_bind]
    exact ih [F (padWord M q.2)]

/-- `simulateCryptoCall M prog` preserves the query budget of `prog`. -/
private theorem simulateCryptoCall_isQueryBounded (M : ℕ) {α : Type}
    {program : Complexity.WordQueryComp Unit α} {Q : ℕ} (hQ : program.IsQueryBounded Q) :
    (simulateCryptoCall M program).IsQueryBounded Q := by
  unfold simulateCryptoCall
  rw [OracleComp.substitute_eq_interpret]
  refine hQ.interpret fun q => ?_
  rw [OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query (padWord M q.2)

/-- Translate a `WordOracleComp Bool` program relative to `(B^R, A)` into an `ROComp (M + 1)`
program relative to `F : BitString (M + 1) → Bool`. -/
@[expose] noncomputable def simulateCryptoAux (B : CryptoOracle) (A : Set (List Bool)) (M : ℕ)
    {α : Type} (program : WordOracleComp Bool α) : ROComp (M + 1) α :=
  let := Classical.decPred (· ∈ A)
  OracleComp.substitute
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (fun req =>
        if req.1 then pure [decide (req.2 ∈ A)]
        else simulateCryptoCall M (B.program req.2)))
    program

/-- `simulateCryptoAux` has the exact same output distribution as `evalWithCryptoAux`. -/
theorem evalRO_simulateCryptoAux (B : CryptoOracle) (A : Set (List Bool)) (M : ℕ)
    (F : BitString (M + 1) → Bool) {α : Type} (program : WordOracleComp Bool α) :
    evalRO F (simulateCryptoAux B A M program) = evalWithCryptoAux B A F program := by
  classical
  unfold simulateCryptoAux
  rw [evalRO_eq_interpret, evalWithCryptoAux_eq_interpret, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_interpret]
  congr 1
  funext q
  cases q with
  | inl n =>
    simp [OracleComp.sumHandler, ProbOracleComp.interpret_sample, ProbComp.unifFin]
  | inr req =>
    simp only [OracleComp.sumHandler]
    split_ifs with hch
    · simp [OracleComp.interpret_pure]
    · exact evalRO_simulateCryptoCall M F (B.program req.2)

/-- Query budget of `simulateCryptoAux`: if `program` makes at most `Q` queries, each
channel-`false` query has length at most `L`, and `B.program w` makes at most `K` queries on inputs
of length `≤ L`, then `simulateCryptoAux B A M program` makes at most `Q * K` RO queries. -/
theorem simulateCryptoAux_isQueryBounded (B : CryptoOracle) (A : Set (List Bool)) (M Q L K : ℕ)
    {α : Type} {program : WordOracleComp Bool α}
    (hQ : program.IsQueryBounded Q)
    (hL : program.QueriesSatisfy fun req => req.1 = false → req.2.length ≤ L)
    (hB : ∀ w : List Bool, w.length ≤ L → (B.program w).IsQueryBounded K) :
    (simulateCryptoAux B A M program).IsQueryBounded (Q * K) := by
  induction hQ with
  | pure a n => exact OracleComp.IsCostBounded.pure a (n * K)
  | liftBind q cont n _ ih =>
    have ⟨hqL, hcontL⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hL
    unfold simulateCryptoAux
    dsimp only
    rw [OracleComp.substitute_eq_interpret, OracleComp.interpret_bind, OracleComp.interpret_query]
    cases q with
    | inl m =>
      simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.add_zero]
      simpa only [Nat.zero_add] using
        (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : BitString (M + 1) => Bool)
          (ProbComp.unifFin m)).bind fun a => by
            rw [← OracleComp.substitute_eq_interpret]
            exact ih a (by simpa using hcontL a)
    | inr req =>
      simp only [OracleComp.sumHandler, Sum.elim_inr] at hqL ⊢
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * K) K]
      refine OracleComp.IsCostBounded.bind ?_ fun a => by
        rw [← OracleComp.substitute_eq_interpret]
        exact ih a (by simpa using hcontL a)
      split_ifs with hch
      · exact OracleComp.IsCostBounded.pure _ K
      · have hchF : req.1 = false := Bool.eq_false_iff.mpr hch
        exact simulateCryptoCall_isQueryBounded M (hB req.2 (hqL hchF))

/-- **Corollary 4 (`04-prc-ro.tex:187-201`) & Informal Corollaries 2–3 (`01-intro.tex:54-66`)**:
No polynomially bounded zero-bit binary PRC family relative to any crypto oracle `B` (Definition 2)
and any deterministic auxiliary oracle `A` (e.g. `A = ∅` or `A = PSPACE`) can be statistically
secure under any constant-rate noise channel `N_ρ`. -/
theorem corollary_crypto_oracle_impossibility (C : CryptoAuxOraclePRCFamily)
    (B : CryptoOracle) (A : Set (List Bool)) (ρ : ℕ → ℝ) :
    ¬ IsStatisticallySecureCryptoAuxPRC C B A ρ := by
  intro hsec
  obtain ⟨cB, dB, hB⟩ := B.query_bounds
  let M : ℕ → ℕ := fun lam => cB * (C.queryLenBound lam + 1) ^ dB
  have hM_bound : ∀ lam (w : List Bool), w.length ≤ C.queryLenBound lam →
      (B.program w).IsQueryBounded (M lam) ∧
      (B.program w).QueriesSatisfy fun req => req.2.length ≤ M lam := fun lam w hw => by
    obtain ⟨hqb, hqs⟩ := hB w
    have hle : cB * (w.length + 1) ^ dB ≤ M lam := by
      dsimp only [M]
      gcongr
    exact ⟨hqb.mono hle, hqs.mono fun _ h => h.trans hle⟩
  let F : ROZeroBitPRCFamily :=
    { qLen := fun lam => M lam + 1
      keyLen := C.keyLen
      codeLen := C.codeLen
      queryBound := fun lam => C.queryBound lam * M lam
      scheme := fun lam =>
        { keyGen := simulateCryptoAux B A (M lam) (C.keyGen lam)
          enc := fun sk => simulateCryptoAux B A (M lam) (C.enc lam sk)
          dec := fun sk x => simulateCryptoAux B A (M lam) (C.dec lam sk x) }
      keyGen_bounded := fun lam =>
        simulateCryptoAux_isQueryBounded B A (M lam) (C.queryBound lam) (C.queryLenBound lam)
          (M lam) (C.keyGen_bounded lam) (C.keyGen_len lam) fun w hw => (hM_bound lam w hw).1
      enc_bounded := fun lam sk =>
        simulateCryptoAux_isQueryBounded B A (M lam) (C.queryBound lam) (C.queryLenBound lam)
          (M lam) (C.enc_bounded lam sk) (C.enc_len lam sk) fun w hw => (hM_bound lam w hw).1
      dec_bounded := fun lam sk x =>
        simulateCryptoAux_isQueryBounded B A (M lam) (C.queryBound lam) (C.queryLenBound lam)
          (M lam) (C.dec_bounded lam sk x) (C.dec_len lam sk x) fun w hw => (hM_bound lam w hw).1 }
  have hM_poly : PolynomiallyBounded M := by
    have hL := hsec.queryLenBound_poly
    change PolynomiallyBounded (fun lam => cB * (C.queryLenBound lam + 1) ^ dB)
    fun_prop
  have hF_sec : IsStatisticallySecureROPRC F ρ :=
    { constant_rate := hsec.constant_rate
      qLen_poly := by
        change PolynomiallyBounded (fun lam => M lam + 1)
        fun_prop
      keyLen_poly := hsec.keyLen_poly
      codeLen_poly := hsec.codeLen_poly
      queryBound_poly := by
        have hQ := hsec.queryBound_poly
        change PolynomiallyBounded (fun lam => C.queryBound lam * M lam)
        fun_prop
      completeness := by
        obtain ⟨δ, hδ_neg, hδ_spec⟩ := hsec.completeness
        refine ⟨δ, hδ_neg, fun lam hρ0 hρ1 => ?_⟩
        have h := hδ_spec lam (M lam) (fun w hw => (hM_bound lam w hw).2) hρ0 hρ1
        simpa only [ROZeroBitPRC.completenessProb_eq_bind_apply, F,
          evalRO_simulateCryptoAux] using h
      soundness := by
        obtain ⟨μ, hμ_neg, hμ_spec⟩ := hsec.soundness
        refine ⟨μ, hμ_neg, fun lam cStar => ?_⟩
        have h := hμ_spec lam (M lam) (fun w hw => (hM_bound lam w hw).2) cStar
        simpa only [ROZeroBitPRC.soundnessProb_eq_bind_apply, F,
          evalRO_simulateCryptoAux] using h
      pseudorandom := fun m hm => by
        obtain ⟨ε, hε_neg, hε_spec⟩ := hsec.pseudorandom m hm
        refine ⟨ε, hε_neg, fun lam => ?_⟩
        have h := hε_spec lam (M lam) (fun w hw => (hM_bound lam w hw).2)
        simpa only [ROZeroBitPRC.multiEncDist_eq_bind, F, evalRO_simulateCryptoAux] using h }
  exact impossibility_random_oracle F ρ hF_sec

/-- **Informal Corollary 2 (`01-intro.tex:54-59`)**: Impossibility of statistically secure PRCs
relative to any pure crypto oracle `B` (with no auxiliary oracle, `A = ∅`). -/
theorem corollary_crypto_oracle_only (C : CryptoAuxOraclePRCFamily)
    (B : CryptoOracle) (ρ : ℕ → ℝ) :
    ¬ IsStatisticallySecureCryptoAuxPRC C B ∅ ρ :=
  corollary_crypto_oracle_impossibility C B ∅ ρ

/-- The canonical encoded `PSPACE`-complete language `encQBF '' TQBF : Set (List Bool)`
(`Cslib.Complexity.TQBF_pspaceComplete`). -/
@[expose] def pspaceOracleLanguage : Set (List Bool) :=
  Complexity.encQBF '' Complexity.TQBF

/-- **Informal Corollary 3 (`01-intro.tex:60-66`)**: Impossibility of statistically secure PRCs
relative to any crypto oracle `B` together with a `PSPACE`-complete oracle (`TQBF`). -/
theorem corollary_crypto_pspace_impossibility (C : CryptoAuxOraclePRCFamily)
    (B : CryptoOracle) (ρ : ℕ → ℝ) :
    Complexity.PSPACEComplete Complexity.encQBF Complexity.TQBF ∧
      ¬ IsStatisticallySecureCryptoAuxPRC C B pspaceOracleLanguage ρ :=
  ⟨Complexity.TQBF_pspaceComplete,
    corollary_crypto_oracle_impossibility C B pspaceOracleLanguage ρ⟩

/-! ### Joint non-vacuity witnesses -/

/-- Non-degenerate inhabitant of `PrivateKeyPRC Bool` (1-bit message, 2-bit key, 3-bit codeword
combining majority-decodable repetition with one-time-pad masking). -/
noncomputable def witnessPrivateKeyPRC : PrivateKeyPRC Bool where
  keyLen _ := 2
  msgLen _ := 1
  codeLen _ := 3
  keyGen _ := PMF.uniformOfFintype (BitString 2)
  enc _ sk m := PMF.pure ![xor (m 0) (sk 0), xor (m 0) (sk 1), xor (m 0) (sk 0)]
  dec _ sk c :=
    PMF.pure <| some fun _ =>
      let b0 := xor (c 0) (sk 0)
      let b1 := xor (c 1) (sk 1)
      let b2 := xor (c 2) (sk 0)
      (b0 && b1) || (b0 && b2) || (b1 && b2)

/-- Non-degenerate inhabitant of `ROZeroBitPRC 2 2 2` whose `KeyGen`, `Enc`, and `Dec` each make
a genuine random-oracle query (witnessing non-vacuity of Theorem 3). -/
noncomputable def witnessROZeroBitPRC : ROZeroBitPRC 2 2 2 where
  keyGen := do
    let b ← ProbOracleComp.query (spec := fun _ : BitString 2 => Bool) ![false, true]
    pure ![b, !b]
  enc sk := do
    let b ← ProbOracleComp.query (spec := fun _ : BitString 2 => Bool) sk
    pure ![b, sk 0]
  dec sk x := do
    let b ← ProbOracleComp.query (spec := fun _ : BitString 2 => Bool) sk
    pure (x 0 == b && x 1 == sk 0)

/-- Non-vacuity certificate for `witnessROZeroBitPRC`: `KeyGen`, `Enc`, and `Dec` are genuinely
1-query-bounded. -/
theorem witnessROZeroBitPRC_valid :
    witnessROZeroBitPRC.keyGen.IsQueryBounded 1 ∧
      (∀ sk, (witnessROZeroBitPRC.enc sk).IsQueryBounded 1) ∧
      (∀ sk x, (witnessROZeroBitPRC.dec sk x).IsQueryBounded 1) := by
  refine ⟨?_, fun sk => ?_, fun sk x => ?_⟩
  · unfold witnessROZeroBitPRC
    exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString 2 => Bool)
      ![false, true]).bind fun b => OracleComp.IsCostBounded.pure ![b, !b] 0
  · unfold witnessROZeroBitPRC
    exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString 2 => Bool) sk).bind
      fun b => OracleComp.IsCostBounded.pure ![b, sk 0] 0
  · unfold witnessROZeroBitPRC
    exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString 2 => Bool) sk).bind
      fun b => OracleComp.IsCostBounded.pure (x 0 == b && x 1 == sk 0) 0

/-- Non-degenerate inhabitant of `CryptoOracle`: a genuine 1-query crypto oracle `B^R(w) = [R(w)]`
certified via `IsOraclePPTOn.query_take`. -/
@[expose] def witnessCryptoOracle : CryptoOracle where
  program w := List.take 1 <$> OracleComp.query ((), w)
  polyTime := by
    have h := IsOraclePPTOn.query_take (Operation := Unit) (input := Turing.MultiTapeTM.encBits)
      () (request := id) (limit := fun _ => 1) (by fun_prop) (by fun_prop)
    simpa only [OracleComp.interpret_map, OracleComp.interpret_query, id_eq] using h

/-- `witnessCryptoOracle` faithfully evaluates the secret random function `R` on every input `w`. -/
theorem witnessCryptoOracle_eval (R : List Bool → Bool) (w : List Bool) :
    witnessCryptoOracle.eval R w = [R w] := rfl

/-- Non-degenerate inhabitant of `CryptoAuxOraclePRCFamily` making genuine queries to both the
crypto oracle `B` (channel `false`) and auxiliary oracle `A` (channel `true`), witnessing
non-vacuity of `corollary_crypto_oracle_impossibility`. -/
noncomputable def witnessCryptoAuxPRCFamily : CryptoAuxOraclePRCFamily where
  keyLen _ := 2
  codeLen _ := 2
  queryBound _ := 2
  queryLenBound _ := 2
  keyGen _ := do
    let r₁ ← ProbOracleComp.query (false, [false, true])
    let r₂ ← ProbOracleComp.query (true, [true])
    pure ![r₁.headD false, r₂.headD false]
  enc _ sk := do
    let r ← ProbOracleComp.query (false, [sk 0, sk 1])
    pure ![r.headD false, sk 0]
  dec _ sk x := do
    let r ← ProbOracleComp.query (false, [sk 0, sk 1])
    pure (x 0 == r.headD false && x 1 == sk 0)
  keyGen_bounded _ := by
    have h1 := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [false, true])
    have h2 := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    simpa using h1.bind fun r₁ => h2.bind fun r₂ =>
      OracleComp.IsCostBounded.pure ![r₁.headD false, r₂.headD false] 0
  enc_bounded _ sk := by
    have h1 := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [sk 0, sk 1])
    simpa using (h1.bind fun r =>
      OracleComp.IsCostBounded.pure ![r.headD false, sk 0] 0).mono (by omega)
  dec_bounded _ sk x := by
    have h1 := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [sk 0, sk 1])
    simpa using (h1.bind fun r =>
      OracleComp.IsCostBounded.pure (x 0 == r.headD false && x 1 == sk 0) 0).mono (by omega)
  keyGen_len _ := by
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (by simp)) fun _ =>
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (by simp)) fun _ =>
        OracleComp.QueriesSatisfy.pure _
  enc_len _ sk := by
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (by simp)) fun _ =>
      OracleComp.QueriesSatisfy.pure _
  dec_len _ sk x := by
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (by simp)) fun _ =>
      OracleComp.QueriesSatisfy.pure _

end Papers.arxiv_2506_01854
