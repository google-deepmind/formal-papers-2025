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
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Papers.arxiv_2506_01854.CompilerBase
public import Papers.arxiv_2506_01854.Defs
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_01854.Hypercontractivity
import Papers.arxiv_2506_01854.InformationTheory

/-!
# Random-Oracle Removal Compiler: Lemma 3 and Stateless Counterexample

Completes **Lemma 3 (`04-prc-ro.tex:14-159`)** of Garg, Gunn, and Wang (`arXiv:2506.01854`):

- `bad2_prob_le`: bounds the light-query intersection probability via conditional transcript
  coupling, statistical-distance replacement (`dist single unifSingle`), union bound over
  `Fin Q × Fin Q`, and **Lemma 2** (`lemma_main`).
- `compiledPRC_completeness_diff_le`: combines `dec_lazy_diff_le`, `bad1_prob_le`, and
  `bad2_prob_le`.
- `lemma_ro_1_finite` and `lemma_ro_1`: finite-`m` and unbounded-query statements of Lemma 3.
- `stateless_compiler_sd_can_increase`: concrete 2-bit counterexample showing that resampling a
  fresh `F₁` per encoding call can strictly increase 2-sample statistical distance (`9/16 < 5/8`).
-/

public section

namespace Papers.arxiv_2506_01854

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Light-query intersection and `Bad₂` bound via Lemma 2 (`04-prc-ro.tex:84-145`) -/

/-- Helper: extract the `i`-th encoder query (or sentinel `Sum.inr false`). -/
private def encQuerySlot {qLen : ℕ} (qs : List (BitString qLen)) (i : ℕ) :
    BitString qLen ⊕ Bool :=
  match qs[i]? with
  | some q => Sum.inl q
  | none => Sum.inr false

/-- Helper: extract the `j`-th light decoder query (or sentinel `Sum.inr true`). -/
private def decLightQuerySlot {qLen : ℕ} (heavy : Finset (BitString qLen))
    (qs : List (BitString qLen)) (j : ℕ) : BitString qLen ⊕ Bool :=
  match qs[j]? with
  | some q => if q ∈ heavy then Sum.inr true else Sum.inl q
  | none => Sum.inr true

/-- **`Bad₂` bound via Lemma 2 (`04-prc-ro.tex:84-145`)**: Bounding the probability that `Enc` and
`Dec` share a light query (`∉ heavyQueries C sk F₂ τ`). -/
private theorem bad2_prob_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q) :
    (((C.keyGen.bind fun sk =>
      (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
        (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
      (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
      (runTranscript F₁ (C.enc sk)).bind fun encRes =>
      (bscChannel ρ (by linarith) hρ1 encRes.1).bind fun ctilde =>
      (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
      (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
        (sk, F₂, encRes.2, decRes.2)).toOuterMeasure
        {p | ∃ q ∈ p.2.2.1, q ∈ p.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.1 τ}).toReal) ≤
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
        (if Q = 0 then 0 else
          dist ((compiledPRC C lam Q τ).keyGen.bind fun sk' =>
              ((compiledPRC C lam Q τ).singleEnc sk').map (sk', ·))
            ((compiledPRC C lam Q τ).keyGen.bind fun sk' =>
              (PMF.uniformOfFintype (BitString n)).map (sk', ·))) := by
  let C' := compiledPRC C lam Q τ
  let single : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
    C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·)
  let unifSingle : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
    C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)
  change _ ≤ _ + (if Q = 0 then 0 else dist single unifSingle)
  have hρ_ge : -1 ≤ ρ := by linarith
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hzero :
        ((C.keyGen.bind fun sk =>
          (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
            (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
          (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
          (runTranscript F₁ (C.enc sk)).bind fun encRes =>
          (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
          (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
          (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
            (sk, F₂, encRes.2, decRes.2)).toOuterMeasure
            {p | ∃ q ∈ p.2.2.1, q ∈ p.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.1 τ}) = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro p hp hmem
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
      obtain ⟨sk, _, r, _, F₁, _, encRes, hencRes, ctilde, _, F₂, _, decRes, _, rfl⟩ := hp
      have hlen : encRes.2.length ≤ 0 := runTranscript_length_le F₁ (henc sk) hencRes
      have hnil : encRes.2 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      obtain ⟨q, hq, _⟩ := hmem
      simp [hnil] at hq
    simp [hzero]
  simp only [hQ0, ↓reduceIte]
  let initDist : BitString (compiledKeyLen ℓ qLen lam Q τ) → PMF (BitString qLen → Bool) :=
    fun sk' => RandomOracle.complete (unifRODist qLen)
      (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').2)
  let jointEnc :
      PMF ((BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) × List (BitString qLen)) :=
    C'.keyGen.bind fun sk' =>
      (initDist sk').bind fun F₁ =>
      (runTranscript F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1)).map
        fun encRes => ((sk', encRes.1), encRes.2)
  have hjoint_fst : jointEnc.map Prod.fst = single := by
    simp only [jointEnc, single, C', compiledPRC_singleEnc, PMF.map_bind, initDist]
    refine congrArg (PMF.bind _) (funext fun sk' => ?_)
    refine congrArg (PMF.bind _) (funext fun F₁ => ?_)
    have hmap : ((runTranscript F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1)).map
        fun encRes => ((sk', encRes.1), encRes.2)).map Prod.fst =
        ((runTranscript F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1)).map
          Prod.fst).map (sk', ·) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, runTranscript_map_fst]
  let encQCond : BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n →
      PMF (List (BitString qLen)) :=
    conditionalSnd jointEnc
  let slotMatchKernel : BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n → PMF Bool :=
    fun p =>
      (encQCond p).bind fun qsE =>
      (bscChannel ρ hρ_ge hρ1 p.2).bind fun ctilde =>
      (initDist p.1).bind fun F₂ =>
      (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen p.1).1 ctilde)).map
        fun decRes =>
          let sk := (unpackKey ℓ (sampleRounds lam τ * Q) qLen p.1).1
          let H := heavyQueries C sk F₂ τ
          decide (∃ (i j : Fin Q),
            encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val)
  -- Step 1: LHS light-intersection probability is at most `(single.bind slotMatchKernel true)`.
  have hlhs_le_slot :
      (((C.keyGen.bind fun sk =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
        (runTranscript F₁ (C.enc sk)).bind fun encRes =>
        (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
        (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
          (sk, F₂, encRes.2, decRes.2)).toOuterMeasure
          {p | ∃ q ∈ p.2.2.1, q ∈ p.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.1 τ}).toReal) ≤
        ((single.bind slotMatchKernel) true).toReal := by
    have hreconst : jointEnc = single.bind fun p => (encQCond p).map (p, ·) := by
      have hb := (bind_conditionalSnd jointEnc).symm
      rwa [hjoint_fst] at hb
    have hslot_eq : single.bind slotMatchKernel =
        jointEnc.bind fun pq =>
          (bscChannel ρ hρ_ge hρ1 pq.1.2).bind fun ctilde =>
          (initDist pq.1.1).bind fun F₂ =>
          (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen pq.1.1).1 ctilde)).map
            fun decRes =>
              let sk := (unpackKey ℓ (sampleRounds lam τ * Q) qLen pq.1.1).1
              let H := heavyQueries C sk F₂ τ
              decide (∃ (i j : Fin Q),
                encQuerySlot pq.2 i.val = decLightQuerySlot H decRes.2 j.val) := by
      conv_rhs => rw [hreconst]
      simp only [slotMatchKernel, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hslot_unfold : single.bind slotMatchKernel =
        C.keyGen.bind fun sk =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
        (runTranscript F₁ (C.enc sk)).bind fun encRes =>
        (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
        (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
          decide (∃ (i j : Fin Q),
            encQuerySlot encRes.2 i.val =
              decLightQuerySlot (heavyQueries C sk F₂ τ) decRes.2 j.val) := by
      rw [hslot_eq]
      simp only [jointEnc, C', compiledPRC_keyGen, initDist, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
      refine congrArg (PMF.bind C.keyGen) (funext fun sk => ?_)
      have hcongr : (sampleCacheDist C sk (sampleRounds lam τ)).bind (fun L =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₁ =>
          (runTranscript F₁ (C.enc (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1)).bind fun encRes =>
          (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).2)).bind fun F₂ =>
          (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen
              (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1 ctilde)).map fun decRes =>
            decide (∃ (i j : Fin Q),
              encQuerySlot encRes.2 i.val =
                decLightQuerySlot (heavyQueries C (unpackKey ℓ (sampleRounds lam τ * Q) qLen
                  (packKey ℓ (sampleRounds lam τ * Q) qLen sk L)).1 F₂ τ) decRes.2 j.val)) =
          ((sampleCacheDist C sk (sampleRounds lam τ)).map RandomOracle.ofList).bind fun S =>
            (RandomOracle.complete (unifRODist qLen) S).bind fun F₁ =>
            (runTranscript F₁ (C.enc sk)).bind fun encRes =>
            (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
            (RandomOracle.complete (unifRODist qLen) S).bind fun F₂ =>
            (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
              decide (∃ (i j : Fin Q),
                encQuerySlot encRes.2 i.val =
                  decLightQuerySlot (heavyQueries C sk F₂ τ) decRes.2 j.val) := by
        rw [PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun L hL => ?_
        rw [unpackKey_packKey _ _ _ _ _ (sampleCacheDist_length_le C sk (hdec sk) _ hL)]
        rfl
      rw [hcongr, sampleCacheDist_map_ofList, PMF.bind_map]
      rfl
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [hslot_unfold]
    let base := C.keyGen.bind fun sk =>
      (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
        (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
      (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
      (runTranscript F₁ (C.enc sk)).bind fun encRes =>
      (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
      (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
      (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
        (sk, F₂, encRes.2, decRes.2)
    have hrhs_map : (C.keyGen.bind fun sk =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk (sampleRounds lam τ)) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
        (runTranscript F₁ (C.enc sk)).bind fun encRes =>
        (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
        (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
          decide (∃ (i j : Fin Q),
            encQuerySlot encRes.2 i.val =
              decLightQuerySlot (heavyQueries C sk F₂ τ) decRes.2 j.val)) =
        base.map fun p =>
          decide (∃ (i j : Fin Q),
            encQuerySlot p.2.2.1 i.val =
              decLightQuerySlot (heavyQueries C p.1 p.2.1 τ) p.2.2.2 j.val) := by
      simp only [base, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change base.toOuterMeasure _ ≤ _
    rw [hrhs_map, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ base.support
    · simp only [base, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
      obtain ⟨sk, _, r, _, F₁, _, encRes, hencRes, ctilde, _, F₂, _, decRes, hdecRes, rfl⟩ := hp
      have hlenE : encRes.2.length ≤ Q := runTranscript_length_le F₁ (henc sk) hencRes
      have hlenD : decRes.2.length ≤ Q := runTranscript_length_le F₂ (hdec sk ctilde) hdecRes
      by_cases hmem : ∃ q ∈ encRes.2, q ∈ decRes.2 ∧ q ∉ heavyQueries C sk F₂ τ
      · obtain ⟨q, hqE, hqD, hqL⟩ := hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqE
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hqD
        have hex : ∃ (i' j' : Fin Q),
            encQuerySlot encRes.2 i'.val =
              decLightQuerySlot (heavyQueries C sk F₂ τ) decRes.2 j'.val := by
          refine ⟨⟨i, lt_of_lt_of_le hi hlenE⟩, ⟨j, lt_of_lt_of_le hj hlenD⟩, ?_⟩
          simp [encQuerySlot, decLightQuerySlot, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hj, hjEq, hqL]
        rw [ite_eq_left (by simp [hex])]
        exact Set.indicator_apply_le fun _ => le_rfl
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
    · have hz : base p = 0 := (PMF.apply_eq_zero_iff _ _).mpr hp
      simp only [Set.indicator, hz, ite_self, zero_le]
  -- Step 2: Replace `single` by `unifSingle` at cost `dist single unifSingle`.
  have hsd_step :
      ((single.bind slotMatchKernel) true).toReal ≤
        ((unifSingle.bind slotMatchKernel) true).toReal + dist single unifSingle := by
    have hd := dist_bind_le single unifSingle slotMatchKernel
    have hbool : |((single.bind slotMatchKernel) true).toReal -
        ((unifSingle.bind slotMatchKernel) true).toReal| ≤
        dist (single.bind slotMatchKernel) (unifSingle.bind slotMatchKernel) := by
      have hsum : ∀ p : PMF Bool, (p true).toReal + (p false).toReal = 1 := fun p => by
        have h := p.tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
      rw [dist_eq, Fintype.sum_bool]
      have hfalse : |((single.bind slotMatchKernel) false).toReal -
          ((unifSingle.bind slotMatchKernel) false).toReal| =
          |((single.bind slotMatchKernel) true).toReal -
            ((unifSingle.bind slotMatchKernel) true).toReal| := by
        have h1 := hsum (single.bind slotMatchKernel)
        have h2 := hsum (unifSingle.bind slotMatchKernel)
        rw [show ((single.bind slotMatchKernel) false).toReal -
            ((unifSingle.bind slotMatchKernel) false).toReal =
            -(((single.bind slotMatchKernel) true).toReal -
              ((unifSingle.bind slotMatchKernel) true).toReal) by linarith, abs_neg]
      linarith
    linarith [(abs_sub_le_iff.mp (hbool.trans hd)).1]
  -- Step 3: Under `unifSingle`, move `F₂` outside `x ← U_n` and apply union bound + Lemma 2.
  have hunif_bound :
      ((unifSingle.bind slotMatchKernel) true).toReal ≤
        (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
    have hrew : unifSingle.bind slotMatchKernel =
        C'.keyGen.bind fun sk' =>
        (initDist sk').bind fun F₂ =>
        (PMF.uniformOfFintype (BitString n)).bind fun x =>
        (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
        (encQCond (sk', x)).bind fun qsE =>
        (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 ctilde)).map
          fun decRes =>
            let sk := (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1
            let H := heavyQueries C sk F₂ τ
            decide (∃ (i j : Fin Q),
              encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val) := by
      simp only [unifSingle, slotMatchKernel, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind C'.keyGen) (funext fun sk' => ?_)
      have hswap1 (x : BitString n) :
          ((encQCond (sk', x)).bind fun qsE =>
            (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
            (initDist sk').bind fun F₂ =>
            (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 ctilde)).map
              fun decRes =>
                decide (∃ (i j : Fin Q),
                  encQuerySlot qsE i.val =
                    decLightQuerySlot (heavyQueries C
                      (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 F₂ τ) decRes.2 j.val)) =
          (initDist sk').bind fun F₂ =>
            (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
            (encQCond (sk', x)).bind fun qsE =>
            (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 ctilde)).map
              fun decRes =>
                decide (∃ (i j : Fin Q),
                  encQuerySlot qsE i.val =
                    decLightQuerySlot (heavyQueries C
                      (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 F₂ τ) decRes.2 j.val) := by
        rw [PMF.bind_comm (encQCond (sk', x)) (bscChannel ρ hρ_ge hρ1 x)]
        have hinner (ctilde : BitString n) :=
          PMF.bind_comm (encQCond (sk', x)) (initDist sk') (fun qsE F₂ =>
            (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 ctilde)).map
              fun decRes =>
                decide (∃ (i j : Fin Q),
                  encQuerySlot qsE i.val =
                    decLightQuerySlot (heavyQueries C
                      (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 F₂ τ) decRes.2 j.val))
        simp_rw [hinner]
        exact PMF.bind_comm (bscChannel ρ hρ_ge hρ1 x) (initDist sk') _
      simp_rw [hswap1]
      exact PMF.bind_comm (PMF.uniformOfFintype (BitString n)) (initDist sk') _
    rw [hrew, bind_apply_toReal]
    have hper_sk' (sk' : BitString (compiledKeyLen ℓ qLen lam Q τ)) :
        (((initDist sk').bind fun F₂ =>
          (PMF.uniformOfFintype (BitString n)).bind fun x =>
          (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
          (encQCond (sk', x)).bind fun qsE =>
          (runTranscript F₂ (C.dec (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1 ctilde)).map
            fun decRes =>
              let sk := (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1
              let H := heavyQueries C sk F₂ τ
              decide (∃ (i j : Fin Q),
                encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val)) true).toReal ≤
          (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
      rw [bind_apply_toReal]
      let sk := (unpackKey ℓ (sampleRounds lam τ * Q) qLen sk').1
      have hper_F₂ (F₂ : BitString qLen → Bool) :
          ((((PMF.uniformOfFintype (BitString n)).bind fun x =>
            (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
            (encQCond (sk', x)).bind fun qsE =>
            (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
              decide (∃ (i j : Fin Q),
                encQuerySlot qsE i.val =
                  decLightQuerySlot (heavyQueries C sk F₂ τ) decRes.2 j.val)) true).toReal) ≤
            (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
        let H := heavyQueries C sk F₂ τ
        let f : Fin Q → BitString n → PMF (BitString qLen ⊕ Bool) := fun j xtilde =>
          (runTranscript F₂ (C.dec sk xtilde)).map fun decRes => decLightQuerySlot H decRes.2 j.val
        let g : Fin Q → BitString n → PMF (BitString qLen ⊕ Bool) := fun i x =>
          (encQCond (sk', x)).map fun qsE => encQuerySlot qsE i.val
        have hunion_enn :
            ((PMF.uniformOfFintype (BitString n)).bind fun x =>
              (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
              (encQCond (sk', x)).bind fun qsE =>
              (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
                decide (∃ (i j : Fin Q),
                  encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val)) true ≤
            ∑ p : Fin Q × Fin Q,
              ((PMF.uniformOfFintype (BitString n)).bind fun x =>
                (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
                (f p.2 ctilde).bind fun yf =>
                (g p.1 x).map fun yg => decide (yf = yg)) true := by
          have hpair (i j : Fin Q) :
              ((PMF.uniformOfFintype (BitString n)).bind fun x =>
                (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
                (f j ctilde).bind fun yf =>
                (g i x).map fun yg => decide (yf = yg)) =
              ((PMF.uniformOfFintype (BitString n)).bind fun x =>
                (bscChannel ρ hρ_ge hρ1 x).bind fun ctilde =>
                (encQCond (sk', x)).bind fun qsE =>
                (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
                  decide (encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val)) := by
            refine congrArg (PMF.bind _) (funext fun x =>
              congrArg (PMF.bind _) (funext fun ctilde => ?_))
            simp only [f, g, PMF.bind_map, PMF.map_comp, Function.comp_def]
            ext b
            simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            refine tsum_congr fun qsE => tsum_congr fun decRes => ?_
            by_cases heq : encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val
            · simp [heq, mul_comm]
            · have hne : decLightQuerySlot H decRes.2 j.val ≠ encQuerySlot qsE i.val := Ne.symm heq
              simp [heq, hne, mul_comm]
          simp_rw [hpair]
          simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun ctilde _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine tsum_le_tsum fun qsE => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine tsum_le_tsum fun decRes => ?_
          by_cases hex : ∃ (i j : Fin Q),
              encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val
          · obtain ⟨i₀, j₀, hEq⟩ := hex
            have hmem : (i₀, j₀) ∈ (Finset.univ : Finset (Fin Q × Fin Q)) := Finset.mem_univ _
            have hle := Finset.single_le_sum (f := fun p : Fin Q × Fin Q =>
              if true = decide (encQuerySlot qsE p.1.val = decLightQuerySlot H decRes.2 p.2.val)
              then runTranscript F₂ (C.dec sk ctilde) decRes else 0)
              (fun _ _ => zero_le) hmem
            have hcond : true = decide (∃ (i j : Fin Q),
                encQuerySlot qsE i.val = decLightQuerySlot H decRes.2 j.val) := by
              rw [eq_comm, decide_eq_true_eq]
              exact ⟨i₀, j₀, hEq⟩
            rw [ite_eq_left hcond]
            simpa [hEq] using hle
          · simp [hex]
        have hpair_bound (i j : Fin Q) :
            correlatedMatchProb ρ hρ_ge hρ1 (f j) (g i) ≤
              τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
          refine lemma_main hτ hρ0 hρ1 (f j) (g i) fun xStar => ?_
          have hfx_le (y : BitString qLen ⊕ Bool) :
              (((PMF.uniformOfFintype (BitString n)).bind fun x => f j x) y).toReal *
                (g i xStar y).toReal ≤ τ * (g i xStar y).toReal := by
            cases y with
            | inr b =>
              cases b with
              | false =>
                have hz : ((PMF.uniformOfFintype (BitString n)).bind fun x => f j x)
                    (Sum.inr false) = 0 := by
                  rw [PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
                  rintro ⟨x, _, hx⟩
                  simp only [f, PMF.mem_support_map_iff] at hx
                  obtain ⟨decRes, _, heq⟩ := hx
                  unfold decLightQuerySlot at heq
                  cases hget : decRes.2[j.val]? with
                  | none => simp [hget] at heq
                  | some q =>
                    rw [hget] at heq; dsimp only at heq
                    split_ifs at heq; simp at heq
                simp only [hz, ENNReal.toReal_zero, zero_mul]
                exact mul_nonneg hτ.le ENNReal.toReal_nonneg
              | true =>
                have hz : g i xStar (Sum.inr true) = 0 := by
                  rw [PMF.apply_eq_zero_iff]
                  simp only [g, PMF.mem_support_map_iff]
                  rintro ⟨qsE, _, heq⟩
                  unfold encQuerySlot at heq
                  cases hget : qsE[i.val]? with
                  | none => simp [hget] at heq
                  | some q => simp [hget] at heq
                simp [hz]
            | inl q =>
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              by_cases hqH : q ∈ H
              · have hz : ((PMF.uniformOfFintype (BitString n)).bind fun x => f j x)
                    (Sum.inl q) = 0 := by
                  rw [PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
                  rintro ⟨x, _, hx⟩
                  simp only [f, PMF.mem_support_map_iff] at hx
                  obtain ⟨decRes, _, heq⟩ := hx
                  unfold decLightQuerySlot at heq
                  cases hget : decRes.2[j.val]? with
                  | none => simp [hget] at heq
                  | some q' =>
                    rw [hget] at heq; dsimp only at heq
                    by_cases hq'H : q' ∈ H
                    · simp [hq'H] at heq
                    · simp only [hq'H, ↓reduceIte, Sum.inl.injEq] at heq
                      exact hq'H (heq ▸ hqH)
                simp [hz, hτ.le]
              · have hnot_heavy : decQueryProb C sk F₂ q ≤ τ := by
                  rw [show H = heavyQueries C sk F₂ τ from rfl, mem_heavyQueries_iff, not_lt] at hqH
                  exact hqH
                have hle_prob :
                    (((PMF.uniformOfFintype (BitString n)).bind fun x => f j x)
                      (Sum.inl q)).toReal ≤ decQueryProb C sk F₂ q := by
                  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
                  simp only [f, PMF.bind_apply, PMF.map_apply, PMF.toOuterMeasure_bind_apply]
                  refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
                  rw [PMF.toOuterMeasure_apply]
                  refine tsum_le_tsum fun decRes => ?_
                  by_cases heq : Sum.inl q = decLightQuerySlot H decRes.2 j.val
                  · have hmem : q ∈ decRes.2 := by
                      unfold decLightQuerySlot at heq
                      cases hget : decRes.2[j.val]? with
                      | none => simp [hget] at heq
                      | some q' =>
                        rw [hget] at heq; dsimp only at heq
                        by_cases hq' : q' ∈ H
                        · simp [hq'] at heq
                        · simp only [hq', ↓reduceIte, Sum.inl.injEq] at heq
                          subst heq
                          exact List.mem_of_getElem? hget
                    simp [heq, hmem]
                  · simp [heq]
                exact hle_prob.trans hnot_heavy
          rw [uniformMatchProb_eq_sum_bind]
          calc ∑ y : BitString qLen ⊕ Bool,
                  (((PMF.uniformOfFintype (BitString n)).bind fun x => f j x) y).toReal *
                    (g i xStar y).toReal
              ≤ ∑ y : BitString qLen ⊕ Bool, τ * (g i xStar y).toReal :=
                Finset.sum_le_sum fun y _ => hfx_le y
            _ = τ := by rw [← Finset.mul_sum, sum_toReal, mul_one]
        refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
          hunion_enn).trans ?_
        rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
        calc ∑ p : Fin Q × Fin Q, correlatedMatchProb ρ hρ_ge hρ1 (f p.2) (g p.1)
            ≤ ∑ _p : Fin Q × Fin Q, τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) :=
              Finset.sum_le_sum fun p _ => hpair_bound p.1 p.2
          _ = (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
              simp [Fintype.card_prod, sq]
      calc ∑ F₂ : BitString qLen → Bool, (initDist sk' F₂).toReal * _
          ≤ ∑ F₂ : BitString qLen → Bool, (initDist sk' F₂).toReal *
              ((Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2)))) :=
            Finset.sum_le_sum fun F₂ _ => mul_le_mul_of_nonneg_left (hper_F₂ F₂)
              ENNReal.toReal_nonneg
        _ = (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
    calc ∑ sk' : BitString (compiledKeyLen ℓ qLen lam Q τ), (C'.keyGen sk').toReal * _
        ≤ ∑ sk' : BitString (compiledKeyLen ℓ qLen lam Q τ), (C'.keyGen sk').toReal *
            ((Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2)))) :=
          Finset.sum_le_sum fun sk' _ => mul_le_mul_of_nonneg_left (hper_sk' sk')
            ENNReal.toReal_nonneg
      _ = (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
  linarith

/-! ### Putting the completeness coupling together: Lemma 3 -/

/-- Triangle-inequality averaging lemma for `PMF.bind`: if for every supported `a`, the difference
in `true` probabilities of `f₁ a` and `f₂ a` is bounded by the `E`-event probability of `g a`,
then the same holds after binding over `p`. -/
private theorem abs_bind_apply_sub_le {α β : Type*} (p : PMF α) (f₁ f₂ : α → PMF Bool)
    (g : α → PMF β) (E : Set β)
    (h : ∀ a ∈ p.support,
      |(f₁ a true).toReal - (f₂ a true).toReal| ≤ ((g a).toOuterMeasure E).toReal) :
    |((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal| ≤
      ((p.bind g).toOuterMeasure E).toReal := by
  have htsum_f (f : α → PMF Bool) :
      ((p.bind f) true).toReal = ∑' a, (p a).toReal * (f a true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact tsum_congr fun a => ENNReal.toReal_mul
  have hsumm_base : Summable fun a => (p a).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm_f (f : α → PMF Bool) : Summable fun a => (p a).toReal * (f a true).toReal :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one _ _)) hsumm_base
  have hsumm_norm : Summable fun a => ‖(p a).toReal * (f₁ a true).toReal -
      (p a).toReal * (f₂ a true).toReal‖ :=
    ((hsumm_f f₁).sub (hsumm_f f₂)).norm
  have hsumm_rhs : Summable fun a => (p a).toReal * ((g a).toOuterMeasure E).toReal :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (toOuterMeasure_toReal_le_one _ _))
      hsumm_base
  rw [htsum_f f₁, htsum_f f₂, ← Summable.tsum_sub (hsumm_f f₁) (hsumm_f f₂)]
  have hrhs : ((p.bind g).toOuterMeasure E).toReal =
      ∑' a, (p a).toReal * ((g a).toOuterMeasure E).toReal := by
    rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)]
    exact tsum_congr fun a => ENNReal.toReal_mul
  rw [hrhs]
  refine (show |∑' a, ((p a).toReal * (f₁ a true).toReal - (p a).toReal * (f₂ a true).toReal)| ≤
      ∑' a, ‖(p a).toReal * (f₁ a true).toReal - (p a).toReal * (f₂ a true).toReal‖ by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm).trans ?_
  refine hsumm_norm.tsum_le_tsum (fun a => ?_) hsumm_rhs
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · have hz : p a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
    simp [hz]

/-- Core completeness-difference bound for the Figure 1 compiler, expressed directly in terms of
the compiled single-codeword key-closeness `dist single unifSingle`. -/
theorem compiledPRC_completeness_diff_le {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q) :
    let C' := compiledPRC C lam Q τ
    let single : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
      C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·)
    let unifSingle : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
      C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)
    |C.completenessProb ρ (by linarith) hρ1 - C'.completenessProb ρ (by linarith) hρ1| ≤
      (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) +
        (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
        (if Q = 0 then 0 else dist single unifSingle) := by
  intro C' single unifSingle
  have hρ_ge : -1 ≤ ρ := by linarith
  let N := sampleRounds lam τ
  let outer := C.keyGen.bind fun sk =>
    (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
      (sampleLoop C sk N) (fun _ => none)).bind fun r =>
    (ProbOracleComp.runWith (lazyWithQueries qLen) (C.enc sk) (r.2, [])).bind fun e =>
    (bscChannel ρ hρ_ge hρ1 e.1).map fun ctilde => (sk, r.2, e.2.1, e.2.2, ctilde)
  have hlazy_eval {α : Type} (prog : ROComp qLen α) (S : ROCache qLen) :
      (RandomOracle.complete (unifRODist qLen) S).bind (fun F => evalRO F prog) =
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) prog S).map Prod.fst := by
    have hc := congrArg (PMF.map Prod.fst)
      (RandomOracle.run_interpret_answer_complete_prob (unifRODist qLen) prog S)
    simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def] at hc
    have hl : (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) prog S).bind
        (fun x => (RandomOracle.complete (unifRODist qLen) x.2).map (Function.const _ x.1)) =
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) prog S).map Prod.fst := by
      simp only [PMF.map_const]; rfl
    have hr : (RandomOracle.complete (unifRODist qLen) S).bind
        (fun F => (evalRO F prog).map id) =
        (RandomOracle.complete (unifRODist qLen) S).bind fun F => evalRO F prog := by
      congr 1; funext F; exact PMF.map_id _
    change (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) prog S).bind
        (fun x => (RandomOracle.complete (unifRODist qLen) x.2).map (Function.const _ x.1)) =
        (RandomOracle.complete (unifRODist qLen) S).bind (fun F => (evalRO F prog).map id) at hc
    rw [hl, hr] at hc
    exact hc.symm
  have horig_eq : C.completenessProb ρ hρ_ge hρ1 =
      ((outer.bind fun t =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (C.dec t.1 t.2.2.2.2) t.2.2.1).map Prod.fst) true).toReal := by
    rw [QueryFreeKeyGenROPRC.completenessProb_eq_bind_apply]
    congr 1
    have hdist :
        ((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
          C.keyGen.bind fun sk =>
          (evalRO F (C.enc sk)).bind fun c =>
          (bscChannel ρ hρ_ge hρ1 c).bind fun ctilde => evalRO F (C.dec sk ctilde)) =
        outer.bind fun t =>
          (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
            (C.dec t.1 t.2.2.2.2) t.2.2.1).map Prod.fst := by
      rw [PMF.bind_comm]
      simp only [outer, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind C.keyGen) (funext fun sk => ?_)
      have hU' : PMF.uniformOfFintype (BitString qLen → Bool) =
          (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
            (sampleLoop C sk N) (fun _ => none)).bind fun r =>
              RandomOracle.complete (unifRODist qLen) r.2 := by
        calc PMF.uniformOfFintype (BitString qLen → Bool)
            = (sampleCacheDist C sk N).bind fun L =>
                RandomOracle.complete (unifRODist qLen) (RandomOracle.ofList L) :=
              (sampleCacheDist_bind_complete C sk N).symm
          _ = ((sampleCacheDist C sk N).map RandomOracle.ofList).bind
                (RandomOracle.complete (unifRODist qLen)) := by rw [PMF.bind_map]; rfl
          _ = ((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
                (sampleLoop C sk N) (fun _ => none)).map Prod.snd).bind
                (RandomOracle.complete (unifRODist qLen)) := by rw [sampleCacheDist_map_ofList]
          _ = _ := by rw [PMF.bind_map]; rfl
      rw [hU', PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have henc_c :=
        RandomOracle.run_interpret_answer_complete_prob (unifRODist qLen) (C.enc sk) r.2
      simp only [PMF.monad_bind_eq_bind] at henc_c
      have hlhs_f :
          (RandomOracle.complete (unifRODist qLen) r.2).bind (fun F =>
            (evalRO F (C.enc sk)).bind fun c =>
            (bscChannel ρ hρ_ge hρ1 c).bind fun ctilde => evalRO F (C.dec sk ctilde)) =
          ((RandomOracle.complete (unifRODist qLen) r.2).bind fun F =>
            (evalRO F (C.enc sk)).map (·, F)).bind fun cF =>
              (bscChannel ρ hρ_ge hρ1 cF.1).bind fun ctilde => evalRO cF.2 (C.dec sk ctilde) := by
        simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      change ((ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen)) (C.enc sk) r.2).bind
          fun x => (RandomOracle.complete (unifRODist qLen) x.2).map (x.1, ·)) =
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun table =>
          (evalRO table (C.enc sk)).map (·, table) at henc_c
      rw [hlhs_f, ← henc_c, PMF.bind_bind]
      have hproj := runWith_lazyWithQueries_map_cache (C.enc sk) r.2 []
      rw [← hproj, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun e => ?_)
      dsimp only [Function.comp_def]
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [PMF.bind_comm (RandomOracle.complete (unifRODist qLen) e.2.1)
        (bscChannel ρ hρ_ge hρ1 e.1)]
      refine congrArg (PMF.bind _) (funext fun ctilde => hlazy_eval (C.dec sk ctilde) e.2.1)
    exact congrArg (fun p : PMF Bool => p true) hdist
  have hcomp_eq : C'.completenessProb ρ hρ_ge hρ1 =
      ((outer.bind fun t =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (C.dec t.1 t.2.2.2.2) t.2.1).map Prod.fst) true).toReal := by
    rw [LocalStateZeroBitPRC.completenessProb_eq_toStandard,
      StandardZeroBitPRC.completenessProb_eq_bind_apply]
    simp only [LocalStateZeroBitPRC.toStandard_keyGen, LocalStateZeroBitPRC.toStandard_enc,
      LocalStateZeroBitPRC.toStandard_dec]
    congr 1
    have hdist :
        (C'.keyGen.bind fun sk' =>
          (C'.singleEnc sk').bind fun c =>
          (bscChannel ρ hρ_ge hρ1 c).bind fun ctilde => C'.dec sk' ctilde) =
        outer.bind fun t =>
          (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
            (C.dec t.1 t.2.2.2.2) t.2.1).map Prod.fst := by
      simp only [C', compiledPRC_keyGen, compiledPRC_singleEnc, compiledPRC_dec,
        outer, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind C.keyGen) (funext fun sk => ?_)
      have hcongr : (sampleCacheDist C sk N).bind (fun L =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (N * Q) qLen
              (packKey ℓ (N * Q) qLen sk L)).2)).bind fun F₁ =>
          (evalRO F₁ (C.enc (unpackKey ℓ (N * Q) qLen
              (packKey ℓ (N * Q) qLen sk L)).1)).bind fun c =>
          (bscChannel ρ hρ_ge hρ1 c).bind fun ctilde =>
          (RandomOracle.complete (unifRODist qLen)
            (RandomOracle.ofList (unpackKey ℓ (N * Q) qLen
              (packKey ℓ (N * Q) qLen sk L)).2)).bind fun F₂ =>
            evalRO F₂ (C.dec (unpackKey ℓ (N * Q) qLen
              (packKey ℓ (N * Q) qLen sk L)).1 ctilde)) =
          ((sampleCacheDist C sk N).map RandomOracle.ofList).bind fun S =>
            (RandomOracle.complete (unifRODist qLen) S).bind fun F₁ =>
            (evalRO F₁ (C.enc sk)).bind fun c =>
            (bscChannel ρ hρ_ge hρ1 c).bind fun ctilde =>
            (RandomOracle.complete (unifRODist qLen) S).bind fun F₂ =>
              evalRO F₂ (C.dec sk ctilde) := by
        rw [PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun L hL => ?_
        rw [unpackKey_packKey _ _ _ _ _ (sampleCacheDist_length_le C sk (hdec sk) _ hL)]
        rfl
      rw [hcongr, sampleCacheDist_map_ofList, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      dsimp only [Function.comp_def]
      rw [← PMF.bind_bind, hlazy_eval (C.enc sk) r.2,
        ← runWith_lazyWithQueries_map_cache (C.enc sk) r.2 [], PMF.map_comp, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun e =>
        congrArg (PMF.bind _) (funext fun ctilde => hlazy_eval (C.dec sk ctilde) r.2))
    exact congrArg (fun p : PMF Bool => p true) hdist
  -- Step 2: Apply `dec_lazy_diff_le` pointwise on `outer` via `abs_bind_apply_sub_le`.
  have hdiff_le :
      |C.completenessProb ρ hρ_ge hρ1 - C'.completenessProb ρ hρ_ge hρ1| ≤
        ((outer.bind fun t =>
          (ProbOracleComp.runWith (lazyWithQueries qLen) (C.dec t.1 t.2.2.2.2) (t.2.1, [])).map
            fun d => (t.1, t.2.1, t.2.2.2.1, d.2.2)).toOuterMeasure
          {p | ∃ q ∈ p.2.2.1, q ∈ p.2.2.2 ∧ p.2.1 q = none}).toReal := by
    rw [horig_eq, hcomp_eq]
    refine abs_bind_apply_sub_le outer _ _ _ _ fun t ht => ?_
    refine (dec_lazy_diff_le _ _ _).trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
    rw [PMF.toOuterMeasure_map_apply]
    simp only [outer, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨sk, _, r, _, e, he, ctilde, _, rfl⟩ := ht
    have hinv := (lazyWithQueries_invariant (C.enc sk) r.2 he).1
    refine MeasureTheory.measure_mono fun d hd => ?_
    obtain ⟨q, hqD, hne⟩ := hd
    obtain ⟨hqE, hqNone⟩ := hinv q hne
    exact ⟨q, hqE, hqD, hqNone⟩
  -- Step 3: Rewrite the intersection event in eager `(F₁, F₂)` form and split into `Bad₁ ∪ Bad₂`.
  let fullEager := C.keyGen.bind fun sk =>
    (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
      (sampleLoop C sk N) (fun _ => none)).bind fun r =>
    (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
    (runTranscript F₁ (C.enc sk)).bind fun encRes =>
    (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
    (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
    (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
      (sk, r.2, F₂, encRes.2, decRes.2)
  have hinter_eq :
      (outer.bind fun t =>
        (ProbOracleComp.runWith (lazyWithQueries qLen) (C.dec t.1 t.2.2.2.2) (t.2.1, [])).map
          fun d => (t.1, t.2.1, t.2.2.2.1, d.2.2)) =
      fullEager.map fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2) := by
    have hlazy_to_eager {α : Type} (prog : ROComp qLen α) (S : ROCache qLen) :
        (ProbOracleComp.runWith (lazyWithQueries qLen) prog (S, [])).map
          (fun r => (r.1, r.2.2)) =
        (RandomOracle.complete (unifRODist qLen) S).bind fun F => runTranscript F prog := by
      have hc := congrArg (PMF.map fun x : α × (BitString qLen → Bool) × List (BitString qLen) =>
          (x.1, x.2.2)) (runWith_lazyWithQueries_complete prog S [])
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hc
      have hl : (ProbOracleComp.runWith (lazyWithQueries qLen) prog (S, [])).bind
          (fun r => (RandomOracle.complete (unifRODist qLen) r.2.1).map
            (Function.const _ (r.1, r.2.2))) =
          (ProbOracleComp.runWith (lazyWithQueries qLen) prog (S, [])).map
            (fun r => (r.1, r.2.2)) := by
        simp only [PMF.map_const]; rfl
      rw [← hl]
      exact hc
    simp only [outer, fullEager, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.bind C.keyGen) (funext fun sk =>
      congrArg (PMF.bind _) (funext fun r => ?_))
    have hdec_step (encRes : BitString n × List (BitString qLen)) (ctilde : BitString n) :
        (ProbOracleComp.runWith (lazyWithQueries qLen) (C.dec sk ctilde) (r.2, [])).map
          (fun d => (sk, r.2, encRes.2, d.2.2)) =
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
          (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
            (sk, r.2, encRes.2, decRes.2) := by
      have hd := congrArg (PMF.map fun x : Bool × List (BitString qLen) =>
          (sk, r.2, encRes.2, x.2)) (hlazy_to_eager (C.dec sk ctilde) r.2)
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hd
    have henc_step :
        (ProbOracleComp.runWith (lazyWithQueries qLen) (C.enc sk) (r.2, [])).bind
          (fun e => (bscChannel ρ hρ_ge hρ1 e.1).bind fun ctilde =>
            (ProbOracleComp.runWith (lazyWithQueries qLen) (C.dec sk ctilde) (r.2, [])).map
              fun d => (sk, r.2, e.2.2, d.2.2)) =
        ((ProbOracleComp.runWith (lazyWithQueries qLen) (C.enc sk) (r.2, [])).map
          fun e => (e.1, e.2.2)).bind fun encRes =>
            (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
              (ProbOracleComp.runWith (lazyWithQueries qLen) (C.dec sk ctilde) (r.2, [])).map
                fun d => (sk, r.2, encRes.2, d.2.2) := by
      rw [PMF.bind_map]; rfl
    rw [henc_step, hlazy_to_eager (C.enc sk) r.2, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun F₁ =>
      congrArg (PMF.bind _) (funext fun encRes =>
        congrArg (PMF.bind _) (funext fun ctilde => hdec_step encRes ctilde)))
  have hsplit_union :
      (fullEager.toOuterMeasure
        {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ p.2.1 q = none}).toReal ≤
      (fullEager.toOuterMeasure
        {p | ∃ q ∈ heavyQueries C p.1 p.2.2.1 τ, p.2.1 q = none}).toReal +
      (fullEager.toOuterMeasure
        {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.2.1 τ}).toReal := by
    have hsub :
        fullEager.toOuterMeasure {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ p.2.1 q = none} ≤
        fullEager.toOuterMeasure {p | ∃ q ∈ heavyQueries C p.1 p.2.2.1 τ, p.2.1 q = none} +
        fullEager.toOuterMeasure
          {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.2.1 τ} := by
      refine (MeasureTheory.measure_mono fun p hp => ?_).trans
        (MeasureTheory.measure_union_le _ _)
      obtain ⟨q, hqE, hqD, hqNone⟩ := hp
      by_cases hqH : q ∈ heavyQueries C p.1 p.2.2.1 τ
      · exact Or.inl ⟨q, hqH, hqNone⟩
      · exact Or.inr ⟨q, hqE, hqD, hqH⟩
    exact ENNReal.toReal_le_add hsub (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hmarg1 :
      fullEager.map (fun p => (p.1, p.2.1, p.2.2.1)) =
      C.keyGen.bind fun sk =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂) := by
    simp only [fullEager, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind C.keyGen) (funext fun sk =>
      congrArg (PMF.bind _) (funext fun r => ?_))
    have hconst (F₁ : BitString qLen → Bool) :
        ((runTranscript F₁ (C.enc sk)).bind fun encRes =>
          (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
          (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
          (runTranscript F₂ (C.dec sk ctilde)).map fun _ => (sk, r.2, F₂)) =
        (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂) := by
      have h1 (ctilde : BitString n) :
          ((RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
            (runTranscript F₂ (C.dec sk ctilde)).map fun _ => (sk, r.2, F₂)) =
          (RandomOracle.complete (unifRODist qLen) r.2).map fun F₂ => (sk, r.2, F₂) := by
        have hmap : ∀ F₂ : BitString qLen → Bool,
            ((runTranscript F₂ (C.dec sk ctilde)).map fun _ => (sk, r.2, F₂)) =
              PMF.pure (sk, r.2, F₂) := fun F₂ => PMF.map_const _ _
        simp_rw [hmap]
        rfl
      simp_rw [h1, PMF.bind_const]
    simp_rw [hconst, PMF.bind_const]
  have hmarg2 :
      fullEager.map (fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) =
      C.keyGen.bind fun sk =>
        (ProbOracleComp.runWith (RandomOracle.answer (unifRODist qLen))
          (sampleLoop C sk N) (fun _ => none)).bind fun r =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₁ =>
        (runTranscript F₁ (C.enc sk)).bind fun encRes =>
        (bscChannel ρ hρ_ge hρ1 encRes.1).bind fun ctilde =>
        (RandomOracle.complete (unifRODist qLen) r.2).bind fun F₂ =>
        (runTranscript F₂ (C.dec sk ctilde)).map fun decRes =>
          (sk, F₂, encRes.2, decRes.2) := by
    simp only [fullEager, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hb1 : (fullEager.toOuterMeasure
        {p | ∃ q ∈ heavyQueries C p.1 p.2.2.1 τ, p.2.1 q = none}).toReal ≤
      (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) := by
    have h := congrArg (fun p : PMF _ =>
      (p.toOuterMeasure {x | ∃ q ∈ heavyQueries C x.1 x.2.2 τ, x.2.1 q = none}).toReal) hmarg1
    rw [PMF.toOuterMeasure_map_apply] at h
    exact h.le.trans (bad1_prob_le C lam hτ hdec)
  have hb2 : (fullEager.toOuterMeasure
        {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ q ∉ heavyQueries C p.1 p.2.2.1 τ}).toReal ≤
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
        (if Q = 0 then 0 else dist single unifSingle) := by
    have h := congrArg (fun p : PMF _ =>
      (p.toOuterMeasure
        {x | ∃ q ∈ x.2.2.1, q ∈ x.2.2.2 ∧ q ∉ heavyQueries C x.1 x.2.1 τ}).toReal) hmarg2
    rw [PMF.toOuterMeasure_map_apply] at h
    exact h.le.trans (bad2_prob_le C lam hτ hρ0 hρ1 henc hdec)
  rw [hinter_eq, PMF.toOuterMeasure_map_apply] at hdiff_le
  have hdiff_le' : |C.completenessProb ρ hρ_ge hρ1 - C'.completenessProb ρ hρ_ge hρ1| ≤
      (fullEager.toOuterMeasure
        {p | ∃ q ∈ p.2.2.2.1, q ∈ p.2.2.2.2 ∧ p.2.1 q = none}).toReal := hdiff_le
  linarith

/-! ### Linking `dist single unifSingle` to `m`-sample pseudorandomness (Lemma 3 statements) -/

/-- For the compiled scheme, the `(sk', c)` single-sample closeness to `(sk', U_n)` is bounded by
`√(2 ε n + 2 √ε / m + ℓ' / m)` from `m`-sample pseudorandomness of `C` (Lemma 1). -/
theorem compiledPRC_single_dist_le_finite {qLen ℓ n Q m : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) (τ : ℝ) (hm : 0 < m)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q)
    {ε : ℝ}
    (hε : dist (C.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    let C' := compiledPRC C lam Q τ
    let single : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
      C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·)
    let unifSingle : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × BitString n) :=
      C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)
    dist single unifSingle ≤
      Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m + (compiledKeyLen ℓ qLen lam Q τ : ℝ) / m) := by
  intro C' single unifSingle
  let joint : PMF (BitString (compiledKeyLen ℓ qLen lam Q τ) × (Fin m → BitString n)) :=
    C'.keyGen.bind fun sk' =>
      ((C'.initEnc sk').bind fun F₁ => PMF.iid (C'.encStep sk' F₁) m).map (sk', ·)
  have hmarg : ∀ i : Fin m, joint.map (fun p => (p.1, p.2 i)) = single := fun i => by
    simp only [joint, single, LocalStateZeroBitPRC.singleEnc_eq_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.bind C'.keyGen) (funext fun sk' => ?_)
    refine congrArg (PMF.bind (C'.initEnc sk')) (funext fun F₁ => ?_)
    have hmap : (PMF.iid (C'.encStep sk' F₁) m).map (fun v => (sk', v i)) =
        ((PMF.iid (C'.encStep sk' F₁) m).map (fun v => v i)).map (sk', ·) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, ← PMF.piFin_const, PMF.piFin_map_eval]
  have hsnd : joint.map Prod.snd = C.multiEncDist m := by
    rw [← compiledPRC_multiEncDist_eq C lam τ hdec m]
    simp only [joint, C', LocalStateZeroBitPRC.multiEncDist_eq_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun sk' =>
      congrArg (PMF.bind _) (funext fun F₁ => PMF.map_id _))
  have hfst : single.map Prod.fst = C'.keyGen := by
    simp only [single, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change C'.keyGen.bind (fun sk' => (C'.singleEnc sk').map (Function.const _ sk')) = C'.keyGen
    simp only [PMF.map_const, PMF.bind_pure]
  have h1 := dist_key_sample_uniform_le hm joint single hmarg (ε := ε) (by rw [hsnd]; exact hε)
  rw [hfst] at h1
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have hlog : Real.logb 2 (Fintype.card (BitString (compiledKeyLen ℓ qLen lam Q τ))) =
      (compiledKeyLen ℓ qLen lam Q τ : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hent : entropy C'.keyGen ≤ (compiledKeyLen ℓ qLen lam Q τ : ℝ) := by
    simpa only [hlog] using entropy_le_log_card C'.keyGen
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : entropy C'.keyGen / m ≤ (compiledKeyLen ℓ qLen lam Q τ : ℝ) / m :=
    div_le_div_of_nonneg_right hent hm_pos.le
  linarith

/-- **Lemma 3 (finite-`m` quantitative form, `04-prc-ro.tex:14-25`)**:
Compiling a query-free-`KeyGen` ROM zero-bit PRC `C` with query bound `Q` yields a standard-model
(encoder-local-state) zero-bit PRC `C' = compiledPRC C lam Q τ` with:
1. Key length `ℓ' = ℓ + ⌈λ / τ⌉ * Q * (qLen + 2)`;
2. Identical `m`-sample pseudorandomness (`ε' = ε`) and identical soundness (`μ' = μ`);
3. Completeness error `δ' ≤ δ + 2^{-λ} * Q / τ + Q² * τ^{(1/2)(1-ρ²)/(1+ρ²)} +
   √(2 ε n + 2 √ε / m + ℓ' / m)` (dropped when `Q = 0`). -/
theorem lemma_ro_1_finite {qLen ℓ n Q m : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) {τ ρ δ ε : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 < m)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q)
    (hδ : 1 - δ ≤ C.completenessProb ρ (by linarith) hρ1)
    (hε : dist (C.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    let C' := compiledPRC C lam Q τ
    C'.multiEncDist m = C.multiEncDist m ∧
    (∀ cStar, C'.soundnessProb cStar = C.soundnessProb cStar) ∧
    1 - (δ + (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) +
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
      (if Q = 0 then 0 else
        Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m +
          (compiledKeyLen ℓ qLen lam Q τ : ℝ) / m))) ≤
      C'.completenessProb ρ (by linarith) hρ1 := by
  intro C'
  refine ⟨compiledPRC_multiEncDist_eq C lam τ hdec m,
    compiledPRC_soundnessProb_eq C lam τ hdec, ?_⟩
  have hdiff := compiledPRC_completeness_diff_le C lam hτ hρ0 hρ1 henc hdec
  have hsd := compiledPRC_single_dist_le_finite C lam τ hm hdec hε
  have hterm :
      (if Q = 0 then (0 : ℝ) else
        dist (C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·))
          (C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·))) ≤
      (if Q = 0 then 0 else
        Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m +
          (compiledKeyLen ℓ qLen lam Q τ : ℝ) / m)) := by
    split_ifs <;> [exact le_rfl; exact hsd]
  have hlo := (abs_sub_le_iff.mp hdiff).1
  linarith

/-- **Lemma 3 (`ℓ'/m`-free unbounded-query form, `04-prc-ro.tex:14-25`)**: Assumes the stronger
unbounded-sample pseudorandomness hypothesis (`∀ m > 0`) for the fixed finite scheme `C` in order
to eliminate the `2 √ε / m + ℓ' / m` term from `lemma_ro_1_finite` and recover the exact paper
bound `δ' ≤ δ + 2^{-λ} * Q / τ + Q² * τ^{(1/2)(1-ρ²)/(1+ρ²)} + Q² * √(2 ε n)`.
For polynomial-query / single-`m` applications, use `lemma_ro_1_finite`. -/
theorem lemma_ro_1 {qLen ℓ n Q : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (lam : ℕ) {τ ρ δ ε : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (henc : ∀ sk, (C.enc sk).IsQueryBounded Q)
    (hdec : ∀ sk x, (C.dec sk x).IsQueryBounded Q)
    (hδ : 1 - δ ≤ C.completenessProb ρ (by linarith) hρ1)
    (hε : ∀ m : ℕ, 0 < m →
      dist (C.multiEncDist m) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    let C' := compiledPRC C lam Q τ
    (∀ m, C'.multiEncDist m = C.multiEncDist m) ∧
    (∀ cStar, C'.soundnessProb cStar = C.soundnessProb cStar) ∧
    1 - (δ + (2 : ℝ) ^ (-(lam : ℝ)) * ((Q : ℝ) / τ) +
      (Q : ℝ) ^ 2 * τ ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) +
      (Q : ℝ) ^ 2 * Real.sqrt (2 * ε * n)) ≤
      C'.completenessProb ρ (by linarith) hρ1 := by
  intro C'
  refine ⟨compiledPRC_multiEncDist_eq C lam τ hdec,
    compiledPRC_soundnessProb_eq C lam τ hdec, ?_⟩
  have hdiff := compiledPRC_completeness_diff_le C lam hτ hρ0 hρ1 henc hdec
  let single := C'.keyGen.bind fun sk' => (C'.singleEnc sk').map (sk', ·)
  let unifSingle := C'.keyGen.bind fun sk' => (PMF.uniformOfFintype (BitString n)).map (sk', ·)
  have hsd_all : dist single unifSingle ≤ Real.sqrt (2 * ε * n) := by
    have hfst : single.map Prod.fst = C'.keyGen := by
      simp only [single, PMF.map_bind, PMF.map_comp, Function.comp_def]
      change C'.keyGen.bind (fun sk' => (C'.singleEnc sk').map (Function.const _ sk')) = C'.keyGen
      simp only [PMF.map_const, PMF.bind_pure]
    have h := dist_key_sample_uniform_le_of_forall single (ε := ε) fun m hm => by
      refine ⟨C'.keyGen.bind fun sk' =>
          ((C'.initEnc sk').bind fun F₁ => PMF.iid (C'.encStep sk' F₁) m).map (sk', ·),
        fun i => ?_, ?_⟩
      · simp only [single, LocalStateZeroBitPRC.singleEnc_eq_bind, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        refine congrArg (PMF.bind C'.keyGen) (funext fun sk' => ?_)
        refine congrArg (PMF.bind (C'.initEnc sk')) (funext fun F₁ => ?_)
        have hmap : (PMF.iid (C'.encStep sk' F₁) m).map (fun v => (sk', v i)) =
            ((PMF.iid (C'.encStep sk' F₁) m).map (fun v => v i)).map (sk', ·) := by
          rw [PMF.map_comp]; rfl
        rw [hmap, ← PMF.piFin_const, PMF.piFin_map_eval]
      · have hsnd : (C'.keyGen.bind fun sk' =>
            ((C'.initEnc sk').bind fun F₁ => PMF.iid (C'.encStep sk' F₁) m).map (sk', ·)).map
            Prod.snd = C.multiEncDist m := by
          rw [← compiledPRC_multiEncDist_eq C lam τ hdec m]
          simp only [C', LocalStateZeroBitPRC.multiEncDist_eq_bind, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          exact congrArg (PMF.bind _) (funext fun _ =>
            congrArg (PMF.bind _) (funext fun _ => PMF.map_id _))
        rw [hsnd]
        exact hε m hm
    rwa [hfst] at h
  have hterm :
      (if Q = 0 then (0 : ℝ) else dist single unifSingle) ≤
        (Q : ℝ) ^ 2 * Real.sqrt (2 * ε * n) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · simp only [hQ0, ↓reduceIte]
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0
        nlinarith
      calc dist single unifSingle ≤ 1 * Real.sqrt (2 * ε * n) := by simpa using hsd_all
        _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (2 * ε * n) :=
            mul_le_mul_of_nonneg_right hQ1 (Real.sqrt_nonneg _)
  have hlo := (abs_sub_le_iff.mp hdiff).1
  linarith

/-! ### Witness: stateless per-call resampling of `F₁` can strictly increase 2-sample SD -/

/-- A 2-bit ROM scheme with 1-bit oracle (`qLen = 0`) and query-free decoder used to demonstrate
that resampling a fresh independent `F₁` on each encoding call can strictly increase 2-sample
statistical distance (unlike `compiledPRC`, which retains `F₁` as encoder-local state). -/
@[expose] noncomputable def statelessCounterexamplePRC : QueryFreeKeyGenROPRC 0 0 2 where
  keyGen := PMF.pure (Fin.elim0)
  enc _ := do
    let b ← ProbOracleComp.query (spec := fun _ : BitString 0 => Bool) Fin.elim0
    if !b then
      pure ![true, true]
    else
      let i ← ProbOracleComp.sample (ProbComp.unifFin 3)
      match i.val with
      | 0 => pure ![false, true]
      | 1 => pure ![true, false]
      | _ => pure ![true, true]
  dec _ _ := pure false

/-- **Formalization note witness (`fig-compiler.tex:16`, `04-prc-ro.tex:38`)**: On
`statelessCounterexamplePRC`, the original 2-sample statistical distance (and that of our
local-state `compiledPRC`) is `9 / 16`, whereas a strictly stateless compiler that resamples an
independent `F₁` on each call (`(compiledPRC ...).toStandard`) strictly increases 2-sample
statistical distance to `5 / 8 = 10 / 16`. -/
theorem stateless_compiler_sd_can_increase (lam Q : ℕ) (τ : ℝ) :
    dist (statelessCounterexamplePRC.multiEncDist 2)
        (PMF.uniformOfFintype (Fin 2 → BitString 2)) = 9 / 16 ∧
      dist ((compiledPRC statelessCounterexamplePRC lam Q τ).toStandard.multiEncDist 2)
        (PMF.uniformOfFintype (Fin 2 → BitString 2)) = 5 / 8 := by
  let b00 : BitString 2 := ![false, false]
  let b01 : BitString 2 := ![false, true]
  let b10 : BitString 2 := ![true, false]
  let b11 : BitString 2 := ![true, true]
  have heval (F : BitString 0 → Bool) :
      evalRO F (statelessCounterexamplePRC.enc Fin.elim0) =
        if !F Fin.elim0 then PMF.pure b11
        else (PMF.uniformOfFintype (Fin 4)).map fun i =>
          match i.val with
          | 0 => b01
          | 1 => b10
          | _ => b11 := by
    rw [evalRO_eq_interpret]
    unfold statelessCounterexamplePRC
    simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query, PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    split_ifs with h
    · rfl
    · simp only [ProbComp.unifFin, PMF.map]
      refine congrArg (PMF.bind _) (funext fun i => ?_)
      fin_cases i <;> rfl
  let pF : PMF (BitString 2) := PMF.pure b11
  let pT : PMF (BitString 2) := (PMF.uniformOfFintype (Fin 4)).map fun i =>
    match i.val with
    | 0 => b01
    | 1 => b10
    | _ => b11
  have hpF_eval (x : BitString 2) : (pF x).toReal = if x = b11 then 1 else 0 := by
    by_cases h : x = b11 <;> simp [pF, h]
  have hpT_eval (x : BitString 2) :
      (pT x).toReal =
        if x = b00 then 0 else if x = b01 then 1 / 4 else if x = b10 then 1 / 4 else 1 / 2 := by
    rw [map_apply_toReal]
    have h4 : ∀ i : Fin 4, (PMF.uniformOfFintype (Fin 4) i).toReal = 1 / 4 := fun _ => by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [h4]
    rw [Fin.sum_univ_four]
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> norm_num [b00, b01, b10, b11]
  have horig_val (v : Fin 2 → BitString 2) :
      (statelessCounterexamplePRC.multiEncDist 2 v).toReal =
        ((pF (v 0)).toReal * (pF (v 1)).toReal + (pT (v 0)).toReal * (pT (v 1)).toReal) / 2 := by
    have hkey0 : statelessCounterexamplePRC.keyGen = PMF.pure Fin.elim0 := rfl
    rw [QueryFreeKeyGenROPRC.multiEncDist_eq_bind, hkey0]
    simp only [PMF.pure_bind]
    have hcard : Fintype.card (BitString 0 → Bool) = 2 := by simp
    rw [bind_apply_toReal]
    have hu : ∀ F : BitString 0 → Bool,
        (PMF.uniformOfFintype (BitString 0 → Bool) F).toReal = 1 / 2 := fun _ => by
      simp [PMF.uniformOfFintype_apply, hcard]
    simp_rw [hu]
    let eBool : Bool ≃ (BitString 0 → Bool) :=
      { toFun := fun b _ => b
        invFun := fun F => F Fin.elim0
        left_inv := fun _ => rfl
        right_inv := fun F => funext fun x => congrArg F (Subsingleton.elim Fin.elim0 x) }
    rw [← Equiv.sum_comp eBool, Fintype.sum_bool]
    have h0 : evalRO (eBool false) (statelessCounterexamplePRC.enc Fin.elim0) = pF := by
      simpa [eBool, pF] using heval (eBool false)
    have h1 : evalRO (eBool true) (statelessCounterexamplePRC.enc Fin.elim0) = pT := by
      simpa [eBool, pT] using heval (eBool true)
    change (1 / 2 : ℝ) * (PMF.iid (evalRO (eBool true)
        (statelessCounterexamplePRC.enc Fin.elim0)) 2 v).toReal +
        (1 / 2 : ℝ) * (PMF.iid (evalRO (eBool false)
        (statelessCounterexamplePRC.enc Fin.elim0)) 2 v).toReal = _
    rw [h0, h1]
    simp only [PMF.iid_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
    ring
  have hcomp_single :
      (compiledPRC statelessCounterexamplePRC lam Q τ).toStandard.multiEncDist 2 =
        PMF.iid ((PMF.uniformOfFintype (BitString 0 → Bool)).bind fun F =>
          evalRO F (statelessCounterexamplePRC.enc Fin.elim0)) 2 := by
    rw [StandardZeroBitPRC.multiEncDist_eq_bind]
    simp only [LocalStateZeroBitPRC.toStandard_keyGen, LocalStateZeroBitPRC.toStandard_enc,
      compiledPRC_keyGen, compiledPRC_singleEnc, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hkey : statelessCounterexamplePRC.keyGen = PMF.pure Fin.elim0 := rfl
    rw [hkey, PMF.pure_bind]
    have hcache_nil : sampleCacheDist statelessCounterexamplePRC Fin.elim0
        (sampleRounds lam τ) = PMF.pure [] := by
      have h0 : ∀ N, sampleCacheDist statelessCounterexamplePRC Fin.elim0 N = PMF.pure [] := by
        intro N
        rw [sampleCacheDist_eq_map_runWith]
        have hinv : ∀ r ∈ (ProbOracleComp.runWith (memoize (unifRODist 0))
            (sampleLoop statelessCounterexamplePRC Fin.elim0 N) []).support, r.2 = [] := by
          intro r hr
          have hdec0 : ∀ x, (statelessCounterexamplePRC.dec Fin.elim0 x).IsQueryBounded 0 :=
            fun _ => OracleComp.IsCostBounded.pure false 0
          have hloop0 : (sampleLoop statelessCounterexamplePRC Fin.elim0 N).IsQueryBounded 0 := by
            simpa using sampleLoop_isQueryBounded statelessCounterexamplePRC Fin.elim0 hdec0 N
          have hb := RandomOracle.memoize_cache_bounds_prob (unifRODist 0)
            (sampleLoop statelessCounterexamplePRC Fin.elim0 N) (fun _ => 0) 0 0 hloop0
            (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) [] r.2 r.1 hr
          exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hb.1)
        ext L
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hL : L = []
        · subst hL
          simp only [↓reduceIte]
          rw [← PMF.tsum_coe (ProbOracleComp.runWith (memoize (unifRODist 0))
            (sampleLoop statelessCounterexamplePRC Fin.elim0 N) [])]
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ (ProbOracleComp.runWith (memoize (unifRODist 0))
              (sampleLoop statelessCounterexamplePRC Fin.elim0 N) []).support
          · simp [(hinv a ha).symm]
          · have hz := (PMF.apply_eq_zero_iff _ _).mpr ha
            simp [hz]
        · rw [ite_eq_right hL]
          refine tsum_eq_zero_iff.mpr fun a => ?_
          by_cases ha : a ∈ (ProbOracleComp.runWith (memoize (unifRODist 0))
              (sampleLoop statelessCounterexamplePRC Fin.elim0 N) []).support
          · rw [hinv a ha, ite_eq_right hL]
          · have hz := (PMF.apply_eq_zero_iff _ _).mpr ha
            simp [hz]
      exact h0 _
    rw [hcache_nil, PMF.pure_bind]
    rw [unpackKey_packKey _ _ _ _ _ (Nat.zero_le _)]
    simp only [RandomOracle.ofList_nil, complete_empty_unifRODist]
  have hcomp_val (v : Fin 2 → BitString 2) :
      ((compiledPRC statelessCounterexamplePRC lam Q τ).toStandard.multiEncDist 2 v).toReal =
        (((pF (v 0)).toReal + (pT (v 0)).toReal) / 2) *
          (((pF (v 1)).toReal + (pT (v 1)).toReal) / 2) := by
    rw [hcomp_single, PMF.iid_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
    have havg (x : BitString 2) :
        (((PMF.uniformOfFintype (BitString 0 → Bool)).bind fun F =>
          evalRO F (statelessCounterexamplePRC.enc Fin.elim0)) x).toReal =
        ((pF x).toReal + (pT x).toReal) / 2 := by
      have hcard : Fintype.card (BitString 0 → Bool) = 2 := by simp
      rw [bind_apply_toReal]
      have hu : ∀ F : BitString 0 → Bool,
          (PMF.uniformOfFintype (BitString 0 → Bool) F).toReal = 1 / 2 := fun _ => by
        simp [PMF.uniformOfFintype_apply, hcard]
      simp_rw [hu]
      let eBool : Bool ≃ (BitString 0 → Bool) :=
        { toFun := fun b _ => b
          invFun := fun F => F Fin.elim0
          left_inv := fun _ => rfl
          right_inv := fun F => funext fun x => congrArg F (Subsingleton.elim Fin.elim0 x) }
      rw [← Equiv.sum_comp eBool, Fintype.sum_bool]
      have h0 : evalRO (eBool false) (statelessCounterexamplePRC.enc Fin.elim0) = pF := by
        simpa [eBool, pF] using heval (eBool false)
      have h1 : evalRO (eBool true) (statelessCounterexamplePRC.enc Fin.elim0) = pT := by
        simpa [eBool, pT] using heval (eBool true)
      rw [h0, h1]
      ring
    rw [havg (v 0), havg (v 1)]
  let eBit2 : (Bool × Bool) ≃ BitString 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  let ePair : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 2 → BitString 2) :=
    { toFun := fun p => ![eBit2 p.1, eBit2 p.2]
      invFun := fun v => (eBit2.symm (v 0), eBit2.symm (v 1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun v => by
        funext i
        fin_cases i
        · exact eBit2.apply_symm_apply (v 0)
        · exact eBit2.apply_symm_apply (v 1) }
  have hcard16 : Fintype.card (Fin 2 → BitString 2) = 16 := by simp
  have hu16 : ∀ v : Fin 2 → BitString 2,
      (PMF.uniformOfFintype (Fin 2 → BitString 2) v).toReal = 1 / 16 := fun _ => by
    simp [PMF.uniformOfFintype_apply, hcard16]
  constructor
  · rw [dist_eq]
    simp_rw [horig_val, hu16, hpF_eval, hpT_eval]
    rw [← Equiv.sum_comp ePair]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ePair, eBit2, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, b00, b01, b10, b11]
    norm_num
  · rw [dist_eq]
    simp_rw [hcomp_val, hu16, hpF_eval, hpT_eval]
    rw [← Equiv.sum_comp ePair]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ePair, eBit2, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, b00, b01, b10, b11]
    norm_num

end Papers.arxiv_2506_01854
