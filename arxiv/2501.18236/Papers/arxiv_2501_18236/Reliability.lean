module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18236.AuxiliaryResults
public import Papers.arxiv_2501_18236.SystemModel

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Reliability Analysis, Joint Typicality Decoding, and Printed Upper-Tail Counterexample

This module formalizes the random-coding reliability analysis for discrete-time memoryless
wiretap channels and RIS-assisted MIMO wiretap channels from `arXiv:2501.18236v1` under standard
Lean axioms, together with a genuine `RISWiretapChannel` counterexample to the printed upper-tail
reliability set.

## Source correspondence

In `arXiv:2501.18236v1`:
- `sections/4-Main_Results.tex:231, 263-268` (Eq. (44) and Lemma 6): `printedUpperTypicalSet`,
  `printedErrorTwoProb`, and `exists_counterexample_printed_upper_typical_error_two`, refuting the
  printed upper-tail sign `i[x^n; y^n] / n ≤ I[X; Y] + ε` on a noiseless two-stream binary
  `RISWiretapChannel`.
- `sections/4-Main_Results.tex:204-216, 229-255, 274-279` (Eqs. (41)–(42), (48)–(49), and (52)):
  `reliabilityTypicalSet`, `reliabilityAtypicalSet`, `reliabilityTypicalSlice`,
  `reliabilityAtypicalSlice`, `jointTypicalPairDecoder`, `measurable_jointTypicalPairDecoder`,
  `jointTypicalWiretapCode`, `avgDecodingError_jointTypical_le_pairDecodingError`, `errorOneProb`,
  `errorTwoProb`, `pairDecodingError_le_avg_errorOne_add_errorTwo`, and random-codebook
  measurability and integrability lemmas.
- `sections/4-Main_Results.tex:256-261` and `sections/8-Appendix.tex:134-154` (Lemma 5):
  `errorOne_expect_le_exp` and `exists_errorOne_exp_bound`.
- `sections/4-Main_Results.tex:263-268` and `sections/8-Appendix.tex:156-174` (Lemma 6):
  `errorTwo_expect_le_mul_exp`, `errorTwo_expect_le_exp`, and `exists_errorTwo_exp_bound`.
- `sections/4-Main_Results.tex:219-225, 271-300` (Lemma 4 and Eq. (61)):
  `expect_pairDecodingError_eventually_le_exp`, `pairDecodingError_markov_step`,
  `avgDecodingError_markov_tail`, `ris_expect_pairDecodingError_eventually_le_exp`, and
  `ris_avgDecodingError_markov_tail`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_18236

private lemma countablyGenerated_fin_pi_rel {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    ∀ n : ℕ, MeasurableSpace.CountablyGenerated (Fin n → Ω)
  | 0 => inferInstance
  | n + 1 =>
    have := countablyGenerated_fin_pi_rel (Ω := Ω) n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    e.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e

/-- Finite block spaces `Fin n → Ω` over a countably generated fiber are countably generated. -/
scoped instance instCountablyGeneratedFinPiRel {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :
    MeasurableSpace.CountablyGenerated (Fin n → Ω) :=
  countablyGenerated_fin_pi_rel n

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    have ha := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha (integrable_sum_finset t ht), ih ht]

/-! ### Printed upper-tail typical set and genuine `RISWiretapChannel` counterexample

Source correspondence: `sections/4-Main_Results.tex:231, 263-268`. -/

section PrintedCounterexample

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- Printed upper-tail block set
$\{(x^n, y^n) : i(x^n; y^n) \le n(I(X; Y) + \varepsilon)\}$, which reverses the lower-tail
inequality needed for Feinstein joint-typicality decoding. -/
noncomputable def printedUpperTypicalSet (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → Y)) :=
  {p | infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
    (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal)}
/-- Unapplied definitional unfolding of `printedUpperTypicalSet`. -/
theorem printedUpperTypicalSet_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) :
    printedUpperTypicalSet κ Q_X n = fun ε ↦
      {p | infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
        (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal)} := by rfl
/-- Membership characterization for `printedUpperTypicalSet`. -/
@[simp, grind =]
theorem mem_printedUpperTypicalSet_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (p : (Fin n → X) × (Fin n → Y)) :
    p ∈ printedUpperTypicalSet κ Q_X n ε ↔
      infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
        (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal) := by rfl

/-- Type-II collision error probability associated with `printedUpperTypicalSet`. -/
noncomputable def printedErrorTwoProb (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) : ℝ :=
  (memorylessKernel n κ (enc m w)).real
    {y | ∃ p : Fin L × Fin L₁, p ≠ (m, w) ∧
      (enc p.1 p.2, y) ∈ printedUpperTypicalSet κ Q_X n ε}
/-- Unapplied definitional unfolding of `printedErrorTwoProb`. -/
theorem printedErrorTwoProb_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} (enc : Fin L → Fin L₁ → Fin n → X) :
    printedErrorTwoProb κ Q_X n ε enc = fun m w ↦
      (memorylessKernel n κ (enc m w)).real
        {y | ∃ p : Fin L × Fin L₁, p ≠ (m, w) ∧
          (enc p.1 p.2, y) ∈ printedUpperTypicalSet κ Q_X n ε} := by rfl
/-- Pointwise evaluation of `printedErrorTwoProb`. -/
@[simp, grind =]
theorem printedErrorTwoProb_apply (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) :
    printedErrorTwoProb κ Q_X n ε enc m w =
      (memorylessKernel n κ (enc m w)).real
        {y | ∃ p : Fin L × Fin L₁, p ≠ (m, w) ∧
          (enc p.1 p.2, y) ∈ printedUpperTypicalSet κ Q_X n ε} := by rfl

private noncomputable abbrev ceBoolPairMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private noncomputable def ceRISChannel :
    RISWiretapChannel Unit Bool Bool 1 (fun _ ↦ Bool) where
  directBobKernel := Kernel.id
  risBobKernel _ := Kernel.id
  eveKernel _ _ := Kernel.const (Bool × Bool) uniformBoolMeasure

private lemma ceRISChannel_bobKernel :
    ceRISChannel.bobKernel () = (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) := by
  ext x s hs
  rw [RISWiretapChannel.bobKernel_apply]
  change ((Kernel.id x.1).prod (Kernel.id x.2)) s = Kernel.id x s
  rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod_dirac]

private lemma ceBoolPairMeasure_singleton (x : Bool × Bool) :
    ceBoolPairMeasure {x} = (4 : ℝ≥0∞)⁻¹ := by
  have hsing : ({x} : Set (Bool × Bool)) = {x.1} ×ˢ {x.2} := by
    ext p; cases p; cases x; simp
  rw [ceBoolPairMeasure, hsing, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma bind_id_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (Kernel.id : Kernel Ω Ω) ∘ₘ μ = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
  exact lintegral_indicator_one hs

private lemma rnDeriv_le_four_of_singleton_quarter {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace.CountablyGenerated γ] [MeasurableSingletonClass γ]
    (η : Kernel Ω γ) [IsMarkovKernel η] (ν : Measure γ) [IsProbabilityMeasure ν]
    (hν : ∀ y : γ, ν {y} = (4 : ℝ≥0∞)⁻¹) (x : Ω) (y : γ) :
    Kernel.rnDeriv η (Kernel.const Ω ν) x y ≤ 4 := by
  have hle := Kernel.setLIntegral_rnDeriv_le (κ := η) (η := Kernel.const Ω ν) (a := x)
    (measurableSet_singleton y)
  have hcongr : ∫⁻ c in ({y} : Set γ), Kernel.rnDeriv η (Kernel.const Ω ν) x c ∂ν =
      ∫⁻ _c in ({y} : Set γ), Kernel.rnDeriv η (Kernel.const Ω ν) x y ∂ν :=
    setLIntegral_congr_fun (measurableSet_singleton y)
      fun c hc ↦ by rw [mem_singleton_iff.mp hc]
  rw [Kernel.const_apply, hcongr, setLIntegral_const, hν y] at hle
  have hmul : Kernel.rnDeriv η (Kernel.const Ω ν) x y * (4 : ℝ≥0∞)⁻¹ ≤ 1 := hle.trans prob_le_one
  have h4 : Kernel.rnDeriv η (Kernel.const Ω ν) x y * ((4 : ℝ≥0∞)⁻¹ * 4) ≤ 1 * 4 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (by positivity)
  rwa [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_mul] at h4

private def boolFourSwap :
    ((Bool × Bool) × (Bool × Bool)) ≃ᵐ ((Bool × Bool) × (Bool × Bool)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma map_boolFourSwap_compProd_id :
    ((ceBoolPairMeasure ⊗ₘ (Kernel.id : Kernel (Bool × Bool) (Bool × Bool))).map boolFourSwap) =
      diagonalBoolMeasure.prod diagonalBoolMeasure := by
  let diag : Bool → Bool × Bool := fun b ↦ (b, b)
  let dup : Bool × Bool → (Bool × Bool) × (Bool × Bool) := fun x ↦ (x, x)
  have hdup : Measurable dup := measurable_id.prodMk measurable_id
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  have hcomp : ceBoolPairMeasure ⊗ₘ (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) =
      ceBoolPairMeasure.map dup := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hdup hs]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    exact lintegral_indicator_one (hdup hs)
  rw [hcomp, Measure.map_map boolFourSwap.measurable hdup]
  have hfun : (boolFourSwap ∘ dup) = Prod.map diag diag := by ext x <;> rfl
  rw [hfun, ceBoolPairMeasure, diagonalBoolMeasure_def]
  exact (Measure.map_prod_map _ _ hdiag hdiag).symm

private lemma map_boolFourSwap_prod_self :
    ((ceBoolPairMeasure.prod ceBoolPairMeasure).map boolFourSwap) =
      ceBoolPairMeasure.prod ceBoolPairMeasure := by
  have hsing : ∀ q : (Bool × Bool) × (Bool × Bool),
      (ceBoolPairMeasure.prod ceBoolPairMeasure) {q} = (16 : ℝ≥0∞)⁻¹ := by
    intro q
    have hq : ({q} : Set ((Bool × Bool) × (Bool × Bool))) = {q.1} ×ˢ {q.2} := by
      ext r; cases r; cases q; simp
    rw [hq, Measure.prod_prod, ceBoolPairMeasure_singleton, ceBoolPairMeasure_singleton,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  ext s hs
  classical
  have hs_eq : s = ⋃ q ∈ s.toFinset, ({q} : Set ((Bool × Bool) × (Bool × Bool))) := by
    ext q; simp
  rw [Measure.map_apply boolFourSwap.measurable hs]
  have hpre : boolFourSwap ⁻¹' s =
      ⋃ q ∈ s.toFinset, ({boolFourSwap q} : Set ((Bool × Bool) × (Bool × Bool))) := by
    ext q; simp only [mem_preimage, mem_iUnion, Set.mem_toFinset, mem_singleton_iff]
    refine ⟨fun hq ↦ ⟨boolFourSwap q, hq, (boolFourSwap.left_inv q).symm⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩; exact hr
  rw [hpre, measure_biUnion_finset
    (fun a _ b _ hab ↦ disjoint_singleton.mpr (boolFourSwap.injective.ne hab))
    (fun _ _ ↦ measurableSet_singleton _)]
  conv_rhs =>
    rw [hs_eq, measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hsing, hsing]

private lemma mutualInfo_ceBoolPairMeasure :
    mutualInfo (ceBoolPairMeasure ⊗ₘ ceRISChannel.bobKernel ()) =
      ENNReal.ofReal (2 * Real.log 2) := by
  have hdiag_kl : klDiv diagonalBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal (Real.log 2) := by
    have hm := mutualInfo_diagonalBoolMeasure
    rwa [mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure] at hm
  rw [ceRISChannel_bobKernel, mutualInfo_compProd, bind_id_measure, ← renyiDiv_one,
    ← renyiDiv_map_measurableEquiv 1 boolFourSwap, map_boolFourSwap_compProd_id,
    map_boolFourSwap_prod_self, ceBoolPairMeasure, renyiDiv_prod, renyiDiv_one, hdiag_kl,
    ← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg one_le_two), two_mul]

/-- Genuine `RISWiretapChannel` counterexample to the printed upper-tail definition of the
reliability typical set: on a two-stream noiseless binary `RISWiretapChannel` with uniform input
law $Q_X$, all standing and local hypotheses (`HasFiniteInfoDensityMGF`, $\varepsilon > 0$,
$R + R_1 < I(X; Y)$, and $0 < \Gamma_2 < I(X; Y) + \varepsilon - R - R_1$) hold simultaneously at
$(n, L, L_1) = (1, 2, 1)$, yet `printedUpperTypicalSet` equals the entire block space and the
expected collision error equals $1 > \exp(-n \Gamma_2)$. -/
theorem exists_counterexample_printed_upper_typical_error_two :
    ∃ (T : RISWiretapChannel Unit Bool Bool 1 (fun _ ↦ Bool))
      (Q_X : Measure (Bool × Bool)) (_ : IsProbabilityMeasure Q_X)
      (n L L₁ : ℕ) (_ : NeZero L) (_ : NeZero L₁) (m : Fin L) (w : Fin L₁) (ε Γ₂ : ℝ),
      0 < n ∧ 0 < ε ∧ HasFiniteInfoDensityMGF Q_X (T.bobKernel ()) ∧
      infoRate n L + randomnessRate n L₁ < (mutualInfo (Q_X ⊗ₘ T.bobKernel ())).toReal ∧
      0 < Γ₂ ∧
      Γ₂ < (mutualInfo (Q_X ⊗ₘ T.bobKernel ())).toReal + ε -
        infoRate n L - randomnessRate n L₁ ∧
      printedUpperTypicalSet (T.bobKernel ()) Q_X n ε = Set.univ ∧
      ∫ C, printedErrorTwoProb (T.bobKernel ()) Q_X n ε (codebookEnc C) m w
        ∂randomCodebookMeasure Q_X n L L₁ = 1 ∧
      ¬ (∫ C, printedErrorTwoProb (T.bobKernel ()) Q_X n ε (codebookEnc C) m w
        ∂randomCodebookMeasure Q_X n L L₁ ≤ Real.exp (-(n : ℝ) * Γ₂)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hI_real : (mutualInfo (ceBoolPairMeasure ⊗ₘ ceRISChannel.bobKernel ())).toReal =
      2 * Real.log 2 := by
    rw [mutualInfo_ceBoolPairMeasure, ENNReal.toReal_ofReal (by positivity)]
  have hbind_bob : ceRISChannel.bobKernel () ∘ₘ ceBoolPairMeasure = ceBoolPairMeasure := by
    rw [ceRISChannel_bobKernel, bind_id_measure]
  have hmgf : HasFiniteInfoDensityMGF ceBoolPairMeasure (ceRISChannel.bobKernel ()) := by
    rw [hasFiniteInfoDensityMGF_iff]
    refine ⟨1, zero_lt_one, ?_⟩
    have hle : ∀ p : (Bool × Bool) × (Bool × Bool),
        Kernel.rnDeriv (ceRISChannel.bobKernel ())
          (Kernel.const (Bool × Bool) (ceRISChannel.bobKernel () ∘ₘ ceBoolPairMeasure))
          p.1 p.2 ^ (1 : ℝ) ≤ 4 := by
      intro p; rw [ENNReal.rpow_one, hbind_bob]
      exact rnDeriv_le_four_of_singleton_quarter _ ceBoolPairMeasure ceBoolPairMeasure_singleton
        p.1 p.2
    calc ∫⁻ p, Kernel.rnDeriv _ _ p.1 p.2 ^ (1 : ℝ) ∂_
        ≤ ∫⁻ _p, (4 : ℝ≥0∞) ∂(ceBoolPairMeasure ⊗ₘ ceRISChannel.bobKernel ()) := lintegral_mono hle
      _ = 4 := by simp
      _ < ⊤ := by norm_num
  have huniv : printedUpperTypicalSet (ceRISChannel.bobKernel ()) ceBoolPairMeasure 1 1 =
      Set.univ := by
    ext p
    simp only [mem_printedUpperTypicalSet_iff, mem_univ, iff_true, hI_real, Nat.cast_one, one_mul]
    rw [infoDensity_apply, hbind_bob]
    have h4 : Kernel.rnDeriv (memorylessKernel 1 (ceRISChannel.bobKernel ()))
        (Kernel.const (Fin 1 → Bool × Bool) (blockMeasure ceBoolPairMeasure 1)) p.1 p.2 ≤ 4 := by
      refine rnDeriv_le_four_of_singleton_quarter _ _ (fun y ↦ ?_) p.1 p.2
      have hy : ({y} : Set (Fin 1 → Bool × Bool)) = Set.univ.pi fun i ↦ {y i} := by
        ext z; simp [funext_iff]
      rw [hy, blockMeasure_pi, Fin.prod_univ_one, ceBoolPairMeasure_singleton]
    have h4_eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hlog4 : ENNReal.log (4 : ℝ≥0∞) = ((2 * Real.log 2 : ℝ) : EReal) := by
      rw [h4_eq, ENNReal.log_ofReal_of_pos (by positivity)]
      congr 1
      have h22 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h22, Real.log_pow, Nat.cast_ofNat]
    exact (ENNReal.log_monotone h4).trans (hlog4.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)))
  have herr_one : ∀ C : Fin 2 × Fin 1 → Fin 1 → Bool × Bool,
      printedErrorTwoProb (ceRISChannel.bobKernel ()) ceBoolPairMeasure 1 1 (codebookEnc C) 0 0 =
        1 := by
    intro C; rw [printedErrorTwoProb_apply, huniv]
    have hset : {y : Fin 1 → Bool × Bool | ∃ p : Fin 2 × Fin 1, p ≠ (0, 0) ∧
        (codebookEnc C p.1 p.2, y) ∈ (Set.univ : Set _)} = Set.univ :=
      eq_univ_of_forall fun _ ↦ ⟨(1, 0), ⟨by decide, trivial⟩⟩
    rw [hset]; simp
  have hint_one : ∫ C,
      printedErrorTwoProb (ceRISChannel.bobKernel ()) ceBoolPairMeasure 1 1 (codebookEnc C) 0 0
      ∂randomCodebookMeasure ceBoolPairMeasure 1 2 1 = 1 := by
    simp_rw [herr_one]; simp
  refine ⟨ceRISChannel, ceBoolPairMeasure, inferInstance, 1, 2, 1, inferInstance, inferInstance,
    0, 0, 1, 1, Nat.one_pos, zero_lt_one, hmgf, ?_, zero_lt_one, ?_, huniv, hint_one, ?_⟩
  · rw [hI_real, infoRate_def, randomnessRate_one_right]; norm_num; linarith
  · rw [hI_real, infoRate_def, randomnessRate_one_right]; norm_num; linarith
  · rw [hint_one, not_le, Nat.cast_one, neg_one_mul, Real.exp_lt_one_iff]; norm_num

end PrintedCounterexample

/-! ### Repaired Feinstein typical set, joint typicality decoder, and error splitting

Source correspondence: `sections/4-Main_Results.tex:204-216, 229-255, 274-279`. -/

section JointTypicalDecoding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- Lower-tail Feinstein reliability typical set
$\mathcal{T}'_{\varepsilon} = \{(x^n, y^n) : i(x^n; y^n) \ge n(I(X; Y) - \varepsilon)\}$. -/
noncomputable def reliabilityTypicalSet (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → Y)) :=
  {p | (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε) : ℝ) : EReal) ≤
    infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2}
/-- Unapplied definitional unfolding of `reliabilityTypicalSet`. -/
theorem reliabilityTypicalSet_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) :
    reliabilityTypicalSet κ Q_X n = fun ε ↦
      {p | (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε) : ℝ) : EReal) ≤
        infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2} := by rfl
/-- Membership characterization for `reliabilityTypicalSet`. -/
@[simp, grind =]
theorem mem_reliabilityTypicalSet_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (p : (Fin n → X) × (Fin n → Y)) :
    p ∈ reliabilityTypicalSet κ Q_X n ε ↔
      (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε) : ℝ) : EReal) ≤
        infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 := by rfl
/-- Measurability of `reliabilityTypicalSet` on `(Fin n → X) × (Fin n → Y)`. -/
theorem measurableSet_reliabilityTypicalSet (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    MeasurableSet (reliabilityTypicalSet κ Q_X n ε) :=
  measurableSet_le measurable_const
    (measurable_infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n))

/-- Lower-tail reliability atypical set $\mathcal{T}'^{c}_{\varepsilon}$, the complement of
`reliabilityTypicalSet`. -/
noncomputable def reliabilityAtypicalSet (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → Y)) :=
  (reliabilityTypicalSet κ Q_X n ε)ᶜ
/-- Unapplied definitional unfolding of `reliabilityAtypicalSet`. -/
theorem reliabilityAtypicalSet_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) :
    reliabilityAtypicalSet κ Q_X n = fun ε ↦ (reliabilityTypicalSet κ Q_X n ε)ᶜ := by rfl
/-- Membership characterization for `reliabilityAtypicalSet`. -/
@[simp, grind =]
theorem mem_reliabilityAtypicalSet_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (p : (Fin n → X) × (Fin n → Y)) :
    p ∈ reliabilityAtypicalSet κ Q_X n ε ↔
      infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 <
        (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε) : ℝ) : EReal) := by
  rw [reliabilityAtypicalSet, mem_compl_iff, mem_reliabilityTypicalSet_iff, not_le]
/-- Measurability of `reliabilityAtypicalSet` on `(Fin n → X) × (Fin n → Y)`. -/
theorem measurableSet_reliabilityAtypicalSet (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    MeasurableSet (reliabilityAtypicalSet κ Q_X n ε) :=
  (measurableSet_reliabilityTypicalSet κ Q_X n ε).compl

/-- Output slice
$\mathcal{T}'_{\varepsilon}(x^n) = \{y^n : (x^n, y^n) \in \mathcal{T}'_\varepsilon\}$ of
`reliabilityTypicalSet` at a fixed input block $x^n$. -/
noncomputable def reliabilityTypicalSlice (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) : Set (Fin n → Y) :=
  Prod.mk x ⁻¹' reliabilityTypicalSet κ Q_X n ε
/-- Unapplied definitional unfolding of `reliabilityTypicalSlice`. -/
theorem reliabilityTypicalSlice_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    reliabilityTypicalSlice κ Q_X n ε =
      fun x ↦ Prod.mk x ⁻¹' reliabilityTypicalSet κ Q_X n ε := by rfl
/-- Membership characterization for `reliabilityTypicalSlice`. -/
@[simp, grind =]
theorem mem_reliabilityTypicalSlice_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) (y : Fin n → Y) :
    y ∈ reliabilityTypicalSlice κ Q_X n ε x ↔
      (x, y) ∈ reliabilityTypicalSet κ Q_X n ε := by rfl
/-- Measurability of `reliabilityTypicalSlice` for any input block $x^n$. -/
theorem measurableSet_reliabilityTypicalSlice (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    MeasurableSet (reliabilityTypicalSlice κ Q_X n ε x) :=
  measurable_prodMk_left (measurableSet_reliabilityTypicalSet κ Q_X n ε)

/-- Output slice
$\mathcal{T}'^{c}_{\varepsilon}(x^n) = \{y^n : (x^n, y^n) \in \mathcal{T}'^{c}_\varepsilon\}$
of `reliabilityAtypicalSet` at a fixed input block $x^n$. -/
noncomputable def reliabilityAtypicalSlice (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) : Set (Fin n → Y) :=
  Prod.mk x ⁻¹' reliabilityAtypicalSet κ Q_X n ε
/-- Unapplied definitional unfolding of `reliabilityAtypicalSlice`. -/
theorem reliabilityAtypicalSlice_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    reliabilityAtypicalSlice κ Q_X n ε =
      fun x ↦ Prod.mk x ⁻¹' reliabilityAtypicalSet κ Q_X n ε := by rfl
/-- Membership characterization for `reliabilityAtypicalSlice`. -/
@[simp, grind =]
theorem mem_reliabilityAtypicalSlice_iff (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) (y : Fin n → Y) :
    y ∈ reliabilityAtypicalSlice κ Q_X n ε x ↔
      (x, y) ∈ reliabilityAtypicalSet κ Q_X n ε := by rfl
/-- `reliabilityAtypicalSlice` is the complement of `reliabilityTypicalSlice`. -/
theorem reliabilityAtypicalSlice_eq_compl (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    reliabilityAtypicalSlice κ Q_X n ε x = (reliabilityTypicalSlice κ Q_X n ε x)ᶜ := by rfl
/-- Measurability of `reliabilityAtypicalSlice` for any input block $x^n$. -/
theorem measurableSet_reliabilityAtypicalSlice (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    MeasurableSet (reliabilityAtypicalSlice κ Q_X n ε x) :=
  measurable_prodMk_left (measurableSet_reliabilityAtypicalSet κ Q_X n ε)

/-- Joint-typicality pair decoder returning the unique index pair $(m, w)$ whose codeword is
jointly typical with $y^n$, and defaulting to $(0, 0)$ otherwise. -/
noncomputable def jointTypicalPairDecoder (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) (y : Fin n → Y) : Fin L × Fin L₁ := by
  classical
  exact if h : ∃! p : Fin L × Fin L₁, (enc p.1 p.2, y) ∈ reliabilityTypicalSet κ Q_X n ε then
    h.choose
  else
    (0, 0)

/-- When $(m, w)$ is the unique index pair whose codeword is jointly typical with $y^n$,
`jointTypicalPairDecoder` outputs $(m, w)$. -/
theorem jointTypicalPairDecoder_eq_of_unique (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) {m : Fin L} {w : Fin L₁} {y : Fin n → Y}
    (hmw : (enc m w, y) ∈ reliabilityTypicalSet κ Q_X n ε)
    (hother : ∀ p : Fin L × Fin L₁, p ≠ (m, w) →
      (enc p.1 p.2, y) ∉ reliabilityTypicalSet κ Q_X n ε) :
    jointTypicalPairDecoder κ Q_X n ε enc y = (m, w) := by
  have hex : ∃! p : Fin L × Fin L₁, (enc p.1 p.2, y) ∈ reliabilityTypicalSet κ Q_X n ε :=
    ⟨(m, w), hmw, fun p hp ↦ by_contra fun hne ↦ hother p hne hp⟩
  dsimp only [jointTypicalPairDecoder]
  split_ifs
  exact by_contra fun hne ↦ hother hex.choose hne hex.choose_spec.1

/-- When no unique index pair is jointly typical with $y^n$, `jointTypicalPairDecoder` outputs the
default pair $(0, 0)$. -/
theorem jointTypicalPairDecoder_eq_default (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) {y : Fin n → Y}
    (hnot : ¬ ∃! p : Fin L × Fin L₁, (enc p.1 p.2, y) ∈ reliabilityTypicalSet κ Q_X n ε) :
    jointTypicalPairDecoder κ Q_X n ε enc y = (0, 0) := by
  dsimp only [jointTypicalPairDecoder]
  split_ifs
  rfl

private noncomputable def uniqueTypicalEvent {Ω : Type*} (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (encOf : Ω → Fin L → Fin L₁ → Fin n → X) (p : Fin L × Fin L₁) : Set (Ω × (Fin n → Y)) :=
  {q | (encOf q.1 p.1 p.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε} ∩
    ⋂ r ∈ Finset.univ.erase p,
      {q | (encOf q.1 r.1 r.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε}ᶜ

private lemma measurableSet_uniqueTypicalEvent {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel X Y) [IsMarkovKernel κ] (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    {encOf : Ω → Fin L → Fin L₁ → Fin n → X}
    (henc : ∀ (m : Fin L) (w : Fin L₁), Measurable (fun ω ↦ encOf ω m w))
    (p : Fin L × Fin L₁) :
    MeasurableSet (uniqueTypicalEvent κ Q_X n ε encOf p) :=
  ((((henc p.1 p.2).comp measurable_fst).prodMk measurable_snd)
    (measurableSet_reliabilityTypicalSet κ Q_X n ε)).inter
    (Finset.measurableSet_biInter _ fun r _ ↦
      ((((henc r.1 r.2).comp measurable_fst).prodMk measurable_snd)
        (measurableSet_reliabilityTypicalSet κ Q_X n ε)).compl)

private lemma measurable_jointTypicalPairDecoder_param {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel X Y) [IsMarkovKernel κ] (Q_X : Measure X) (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} [NeZero L] [NeZero L₁] {encOf : Ω → Fin L → Fin L₁ → Fin n → X}
    (henc : ∀ (m : Fin L) (w : Fin L₁), Measurable (fun ω ↦ encOf ω m w)) :
    Measurable (fun q : Ω × (Fin n → Y) ↦
      jointTypicalPairDecoder κ Q_X n ε (encOf q.1) q.2) := by
  let U := uniqueTypicalEvent κ Q_X n ε encOf
  have hU_meas : ∀ p, MeasurableSet (U p) := measurableSet_uniqueTypicalEvent κ Q_X n ε henc
  have hmem_U : ∀ (q : Ω × (Fin n → Y)) (p : Fin L × Fin L₁),
      q ∈ U p ↔ (encOf q.1 p.1 p.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε ∧
        ∀ r : Fin L × Fin L₁, r ≠ p →
          (encOf q.1 r.1 r.2, q.2) ∉ reliabilityTypicalSet κ Q_X n ε := by
    intro q p; simp [U, uniqueTypicalEvent, Finset.mem_erase]
  have hex_iff : ∀ q : Ω × (Fin n → Y),
      (∃! p : Fin L × Fin L₁, (encOf q.1 p.1 p.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε) ↔
        q ∈ ⋃ p : Fin L × Fin L₁, U p := by
    intro q; simp only [mem_iUnion, hmem_U]
    refine ⟨fun ⟨p, hp, huniq⟩ ↦ ⟨p, hp, fun r hrp hr ↦ hrp (huniq r hr)⟩, ?_⟩
    rintro ⟨p, hp, hother⟩; exact ⟨p, hp, fun r hr ↦ by_contra fun hne ↦ hother r hne hr⟩
  have hpre : ∀ p : Fin L × Fin L₁,
      {q : Ω × (Fin n → Y) | jointTypicalPairDecoder κ Q_X n ε (encOf q.1) q.2 = p} =
        if p = (0, 0) then U (0, 0) ∪ (⋃ r, U r)ᶜ else U p := by
    intro p; ext q
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [↓reduceIte, Set.mem_ofPred, mem_union, mem_compl_iff, ← hex_iff]
      by_cases hex : ∃! r : Fin L × Fin L₁,
          (encOf q.1 r.1 r.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε
      · obtain ⟨⟨m_r, w_r⟩, hr, huniq⟩ := hex
        have hdec := jointTypicalPairDecoder_eq_of_unique κ Q_X n ε (encOf q.1) hr
          (fun p' hp' hm ↦ hp' (huniq p' hm))
        have hex' : ∃! p' : Fin L × Fin L₁,
            (encOf q.1 p'.1 p'.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε :=
          ⟨(m_r, w_r), hr, huniq⟩
        rw [hdec, hmem_U]
        refine ⟨fun hr0 ↦ Or.inl ?_, fun h ↦ ?_⟩
        · rw [← hr0]; exact ⟨hr, fun p' hp' hm ↦ hp' (huniq p' hm)⟩
        · rcases h with ⟨h0, _⟩ | hnot
          · exact (huniq (0, 0) h0).symm
          · exact False.elim (hnot hex')
      · rw [jointTypicalPairDecoder_eq_default κ Q_X n ε (encOf q.1) hex]
        exact ⟨fun _ ↦ Or.inr hex, fun _ ↦ rfl⟩
    · simp only [hp0, ↓reduceIte, Set.mem_ofPred, hmem_U]
      refine ⟨fun hdec ↦ ?_, fun ⟨hp_mem, hother⟩ ↦
        jointTypicalPairDecoder_eq_of_unique κ Q_X n ε (encOf q.1) hp_mem hother⟩
      by_cases hex : ∃! r : Fin L × Fin L₁,
          (encOf q.1 r.1 r.2, q.2) ∈ reliabilityTypicalSet κ Q_X n ε
      · obtain ⟨⟨m_r, w_r⟩, hr, huniq⟩ := hex
        have hr_eq := jointTypicalPairDecoder_eq_of_unique κ Q_X n ε (encOf q.1) hr
          (fun p' hp' hm ↦ hp' (huniq p' hm))
        have hrp : (m_r, w_r) = p := hr_eq.symm.trans hdec
        subst hrp; exact ⟨hr, fun p' hp' hm ↦ hp' (huniq p' hm)⟩
      · have h0 := jointTypicalPairDecoder_eq_default κ Q_X n ε (encOf q.1) hex
        exact False.elim (hp0 (hdec.symm.trans h0))
  intro s _hs
  classical
  have hs_eq : (fun q : Ω × (Fin n → Y) ↦
      jointTypicalPairDecoder κ Q_X n ε (encOf q.1) q.2) ⁻¹' s =
      ⋃ p ∈ (Finset.univ : Finset (Fin L × Fin L₁)).filter (· ∈ s),
        {q | jointTypicalPairDecoder κ Q_X n ε (encOf q.1) q.2 = p} := by
    ext q; simp
  rw [hs_eq]
  refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
  rw [hpre p]; split_ifs
  · exact (hU_meas (0, 0)).union (MeasurableSet.iUnion hU_meas).compl
  · exact hU_meas p

/-- Measurability of `jointTypicalPairDecoder` as a map `(Fin n → Y) → Fin L × Fin L₁`. -/
theorem measurable_jointTypicalPairDecoder (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) :
    Measurable (jointTypicalPairDecoder κ Q_X n ε enc) :=
  (measurable_jointTypicalPairDecoder_param (Ω := Unit) κ Q_X n ε (encOf := fun _ ↦ enc)
    (fun _ _ ↦ measurable_const)).comp
      ((measurable_const : Measurable fun _ : Fin n → Y ↦ ()).prodMk measurable_id)

/-- `WiretapCode` built from an encoder `enc` and `jointTypicalPairDecoder` by projecting to the
decoded message coordinate. -/
noncomputable def jointTypicalWiretapCode (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) : WiretapCode X Y n L L₁ :=
  ⟨enc, Prod.fst ∘ jointTypicalPairDecoder κ Q_X n ε enc,
    measurable_fst.comp (measurable_jointTypicalPairDecoder κ Q_X n ε enc)⟩
/-- Unapplied definitional unfolding of `jointTypicalWiretapCode`. -/
theorem jointTypicalWiretapCode_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) :
    jointTypicalWiretapCode κ Q_X n ε enc =
      ⟨enc, Prod.fst ∘ jointTypicalPairDecoder κ Q_X n ε enc,
        measurable_fst.comp (measurable_jointTypicalPairDecoder κ Q_X n ε enc)⟩ := by rfl
/-- Encoder field of `jointTypicalWiretapCode`. -/
@[simp, grind =]
theorem jointTypicalWiretapCode_encode (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) :
    (jointTypicalWiretapCode κ Q_X n ε enc).encode = enc := by rfl
/-- Decoder field of `jointTypicalWiretapCode`. -/
@[simp, grind =]
theorem jointTypicalWiretapCode_decode (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) :
    (jointTypicalWiretapCode κ Q_X n ε enc).decode =
      Prod.fst ∘ jointTypicalPairDecoder κ Q_X n ε enc := by rfl

/-- Average message-decoding error of `jointTypicalWiretapCode` is bounded above by the pair
decoding error of `jointTypicalPairDecoder`. -/
theorem avgDecodingError_jointTypical_le_pairDecodingError
    (κ : Kernel X Y) [IsMarkovKernel κ] (Q_X : Measure X) (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} [NeZero L] [NeZero L₁] (enc : Fin L → Fin L₁ → Fin n → X) :
    avgDecodingError κ (jointTypicalWiretapCode κ Q_X n ε enc) ≤
      pairDecodingError κ enc (jointTypicalPairDecoder κ Q_X n ε enc) :=
  avgDecodingError_le_pairDecodingError κ (jointTypicalWiretapCode κ Q_X n ε enc)
    (jointTypicalPairDecoder κ Q_X n ε enc) rfl

/-- Type-I decoding error probability $P_{\mathcal{E}_1}(m, w)$ that the received sequence is not
jointly typical with the transmitted codeword $x^n(m, w)$. -/
noncomputable def errorOneProb (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) : ℝ :=
  (memorylessKernel n κ (enc m w)).real (reliabilityAtypicalSlice κ Q_X n ε (enc m w))
/-- Unapplied definitional unfolding of `errorOneProb`. -/
theorem errorOneProb_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} (enc : Fin L → Fin L₁ → Fin n → X) :
    errorOneProb κ Q_X n ε enc = fun m w ↦
      (memorylessKernel n κ (enc m w)).real
        (reliabilityAtypicalSlice κ Q_X n ε (enc m w)) := by rfl
/-- Pointwise evaluation of `errorOneProb`. -/
@[simp, grind =]
theorem errorOneProb_apply (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) :
    errorOneProb κ Q_X n ε enc m w =
      (memorylessKernel n κ (enc m w)).real
        (reliabilityAtypicalSlice κ Q_X n ε (enc m w)) := by rfl

/-- Type-II collision error probability $P_{\mathcal{E}_2}(m, w)$ that the received sequence is
jointly typical with at least one competing codeword $x^n(m', w')$ for $(m', w') \ne (m, w)$. -/
noncomputable def errorTwoProb (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) : ℝ :=
  (memorylessKernel n κ (enc m w)).real
    (⋃ p ∈ Finset.univ.erase (m, w), reliabilityTypicalSlice κ Q_X n ε (enc p.1 p.2))
/-- Unapplied definitional unfolding of `errorTwoProb`. -/
theorem errorTwoProb_def (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} (enc : Fin L → Fin L₁ → Fin n → X) :
    errorTwoProb κ Q_X n ε enc = fun m w ↦
      (memorylessKernel n κ (enc m w)).real
        (⋃ p ∈ Finset.univ.erase (m, w), reliabilityTypicalSlice κ Q_X n ε (enc p.1 p.2)) := by rfl
/-- Pointwise evaluation of `errorTwoProb`. -/
@[simp, grind =]
theorem errorTwoProb_apply (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → Fin n → X) (m : Fin L) (w : Fin L₁) :
    errorTwoProb κ Q_X n ε enc m w =
      (memorylessKernel n κ (enc m w)).real
        (⋃ p ∈ Finset.univ.erase (m, w), reliabilityTypicalSlice κ Q_X n ε (enc p.1 p.2)) := by rfl

/-- Pointwise union-bound splitting of the pair decoding error into `errorOneProb` and
`errorTwoProb` averaged over all message-randomness pairs. -/
theorem pairDecodingError_le_avg_errorOne_add_errorTwo (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁]
    (enc : Fin L → Fin L₁ → Fin n → X) :
    pairDecodingError κ enc (jointTypicalPairDecoder κ Q_X n ε enc) ≤
      (1 / ((L : ℝ) * (L₁ : ℝ))) *
        ∑ w : Fin L₁, ∑ m : Fin L,
          (errorOneProb κ Q_X n ε enc m w + errorTwoProb κ Q_X n ε enc m w) := by
  rw [pairDecodingError_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦ ?_)
    (by positivity)
  have hsub : {y | jointTypicalPairDecoder κ Q_X n ε enc y ≠ (m, w)} ⊆
      reliabilityAtypicalSlice κ Q_X n ε (enc m w) ∪
        ⋃ p ∈ Finset.univ.erase (m, w), reliabilityTypicalSlice κ Q_X n ε (enc p.1 p.2) := by
    intro y hy
    by_cases hmw : (enc m w, y) ∈ reliabilityTypicalSet κ Q_X n ε
    · right
      have hex : ∃ p : Fin L × Fin L₁, p ≠ (m, w) ∧
          (enc p.1 p.2, y) ∈ reliabilityTypicalSet κ Q_X n ε := by
        by_contra hnone; push Not at hnone
        exact hy (jointTypicalPairDecoder_eq_of_unique κ Q_X n ε enc hmw hnone)
      obtain ⟨p, hp_ne, hp_mem⟩ := hex
      exact mem_biUnion (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p⟩) hp_mem
    · exact Or.inl hmw
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma measurable_kernel_slice_real {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (η : Kernel Ω γ) [IsMarkovKernel η] {E : Set (Ω × γ)} (hE : MeasurableSet E) :
    Measurable (fun ω : Ω ↦ (η ω).real (Prod.mk ω ⁻¹' E)) := by
  have heq : (fun ω : Ω ↦ (η ω).real (Prod.mk ω ⁻¹' E)) =
      fun ω : Ω ↦ ((Kernel.id ×ₖ η) ω E).toReal := by
    ext ω; rw [measureReal_def, Kernel.id_prod_apply' η ω hE]
  rw [heq]; exact ENNReal.measurable_toReal.comp ((Kernel.id ×ₖ η).measurable_coe hE)

/-- Measurability of `C ↦ errorOneProb κ Q_X n ε (codebookEnc C) m w` on the codebook space. -/
theorem measurable_errorOneProb_codebook (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    Measurable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      errorOneProb κ Q_X n ε (codebookEnc C) m w) := by
  let η : Kernel (Fin L × Fin L₁ → Fin n → X) (Fin n → Y) :=
    (memorylessKernel n κ).comap (fun C ↦ C (m, w)) (measurable_codeword (m, w))
  have hE : MeasurableSet {q : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Y) |
      (q.1 (m, w), q.2) ∈ reliabilityAtypicalSet κ Q_X n ε} :=
    (((measurable_codeword (m, w)).comp measurable_fst).prodMk measurable_snd)
      (measurableSet_reliabilityAtypicalSet κ Q_X n ε)
  simp_rw [errorOneProb_apply, codebookEnc_apply, reliabilityAtypicalSlice_def]
  exact measurable_kernel_slice_real η hE

/-- Integrability of `C ↦ errorOneProb κ Q_X n ε (codebookEnc C) m w` under
`randomCodebookMeasure Q_X n L L₁`. -/
theorem integrable_errorOneProb_codebook (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      errorOneProb κ Q_X n ε (codebookEnc C) m w) (randomCodebookMeasure Q_X n L L₁) :=
  Integrable.of_mem_Icc 0 1 (measurable_errorOneProb_codebook κ Q_X n ε m w).aemeasurable
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)

/-- Measurability of `C ↦ errorTwoProb κ Q_X n ε (codebookEnc C) m w` on the codebook space. -/
theorem measurable_errorTwoProb_codebook (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    Measurable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      errorTwoProb κ Q_X n ε (codebookEnc C) m w) := by
  let η : Kernel (Fin L × Fin L₁ → Fin n → X) (Fin n → Y) :=
    (memorylessKernel n κ).comap (fun C ↦ C (m, w)) (measurable_codeword (m, w))
  let E : Set ((Fin L × Fin L₁ → Fin n → X) × (Fin n → Y)) :=
    ⋃ p ∈ Finset.univ.erase (m, w), {q | (q.1 p, q.2) ∈ reliabilityTypicalSet κ Q_X n ε}
  have hE : MeasurableSet E :=
    Finset.measurableSet_biUnion _ fun p _ ↦
      (((measurable_codeword p).comp measurable_fst).prodMk measurable_snd)
        (measurableSet_reliabilityTypicalSet κ Q_X n ε)
  have hslice : ∀ C : Fin L × Fin L₁ → Fin n → X,
      Prod.mk C ⁻¹' E = ⋃ p ∈ Finset.univ.erase (m, w),
        reliabilityTypicalSlice κ Q_X n ε (C p) := by
    intro C; ext y; simp [E]
  simpa [errorTwoProb_apply, codebookEnc_apply, hslice, η] using
    measurable_kernel_slice_real η hE

/-- Integrability of `C ↦ errorTwoProb κ Q_X n ε (codebookEnc C) m w` under
`randomCodebookMeasure Q_X n L L₁`. -/
theorem integrable_errorTwoProb_codebook (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      errorTwoProb κ Q_X n ε (codebookEnc C) m w) (randomCodebookMeasure Q_X n L L₁) :=
  Integrable.of_mem_Icc 0 1 (measurable_errorTwoProb_codebook κ Q_X n ε m w).aemeasurable
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)

/-- Measurability of `C ↦ pairDecodingError κ (codebookEnc C) (jointTypicalPairDecoder ...)` on
the codebook space. -/
theorem measurable_pairDecodingError_jointTypical (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁] :
    Measurable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      pairDecodingError κ (codebookEnc C)
        (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))) := by
  have hjoint : Measurable (fun q : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Y) ↦
      jointTypicalPairDecoder κ Q_X n ε (codebookEnc q.1) q.2) :=
    measurable_jointTypicalPairDecoder_param κ Q_X n ε
      (fun m w ↦ by simpa [codebookEnc_apply] using measurable_codeword (m, w))
  simp_rw [pairDecodingError_def, codebookEnc_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun w _ ↦
    Finset.measurable_sum _ fun m _ ↦ ?_)
  let η : Kernel (Fin L × Fin L₁ → Fin n → X) (Fin n → Y) :=
    (memorylessKernel n κ).comap (fun C ↦ C (m, w)) (measurable_codeword (m, w))
  have hE : MeasurableSet {q : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Y) |
      jointTypicalPairDecoder κ Q_X n ε (codebookEnc q.1) q.2 ≠ (m, w)} :=
    hjoint (measurableSet_singleton (m, w)).compl
  simpa [η] using measurable_kernel_slice_real η hE

/-- Integrability of `C ↦ pairDecodingError κ (codebookEnc C) (jointTypicalPairDecoder ...)` under
`randomCodebookMeasure Q_X n L L₁`. -/
theorem integrable_pairDecodingError_jointTypical (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} [NeZero L] [NeZero L₁] :
    Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      pairDecodingError κ (codebookEnc C)
        (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C)))
      (randomCodebookMeasure Q_X n L L₁) :=
  Integrable.of_mem_Icc 0 1 (measurable_pairDecodingError_jointTypical κ Q_X n ε).aemeasurable
    (Eventually.of_forall fun _ ↦ ⟨pairDecodingError_nonneg _ _ _, pairDecodingError_le_one _ _ _⟩)

/-- Measurability of `C ↦ avgDecodingError κ (jointTypicalWiretapCode κ Q_X n ε (codebookEnc C))`
on the codebook space. -/
theorem measurable_avgDecodingError_jointTypical (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) {L L₁ : ℕ} [NeZero L] [NeZero L₁] :
    Measurable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      avgDecodingError κ (jointTypicalWiretapCode κ Q_X n ε (codebookEnc C))) := by
  have hjoint : Measurable (fun q : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Y) ↦
      (jointTypicalPairDecoder κ Q_X n ε (codebookEnc q.1) q.2).1) :=
    measurable_fst.comp (measurable_jointTypicalPairDecoder_param κ Q_X n ε
      (fun m w ↦ by simpa [codebookEnc_apply] using measurable_codeword (m, w)))
  simp_rw [avgDecodingError_def, jointTypicalWiretapCode_encode, jointTypicalWiretapCode_decode,
    Function.comp_apply, codebookEnc_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun w _ ↦
    Finset.measurable_sum _ fun m _ ↦ ?_)
  let η : Kernel (Fin L × Fin L₁ → Fin n → X) (Fin n → Y) :=
    (memorylessKernel n κ).comap (fun C ↦ C (m, w)) (measurable_codeword (m, w))
  have hE : MeasurableSet {q : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Y) |
      (jointTypicalPairDecoder κ Q_X n ε (codebookEnc q.1) q.2).1 ≠ m} :=
    hjoint (measurableSet_singleton m).compl
  simpa [η] using measurable_kernel_slice_real η hE

end JointTypicalDecoding

/-! ### Exponential bounds on Type-I and Type-II expected decoding errors

Source correspondence: `sections/4-Main_Results.tex:256-268` and
`sections/8-Appendix.tex:133-175`. -/

section ErrorBounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- Exponential bound on the random-codebook expectation of `errorOneProb` via Rényi tilting of
order $\alpha \in (0, 1)$: when $Q_X \otimes \kappa \ll Q_X \times (\kappa \circ Q_X)$,
$I(X; Y) < \infty$, and $\Gamma_1 \le (1 - \alpha)(\varepsilon - (I(X; Y) - D_\alpha))$, the
expected Type-I error probability is at most $\exp(-n \Gamma_1)$. -/
theorem errorOne_expect_le_exp {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X] {α ε Γ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) (hI : mutualInfo (Q_X ⊗ₘ κ) ≠ ⊤)
    (hΓ₁ : Γ₁ ≤ (1 - α) * (ε - ((mutualInfo (Q_X ⊗ₘ κ)).toReal -
      (renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X))).toReal)))
    (n : ℕ) {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    ∫ C, errorOneProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁ ≤
      Real.exp (-(n : ℝ) * Γ₁) := by
  let P := Q_X ⊗ₘ κ
  let Q := Q_X.prod (κ ∘ₘ Q_X)
  let P_n := blockMeasure Q_X n ⊗ₘ memorylessKernel n κ
  let Q_n := (blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)
  let A := reliabilityAtypicalSet κ Q_X n ε
  have hA : MeasurableSet A := measurableSet_reliabilityAtypicalSet κ Q_X n ε
  have hslice_meas : Measurable (fun x : Fin n → X ↦
      (memorylessKernel n κ x).real (reliabilityAtypicalSlice κ Q_X n ε x)) :=
    measurable_kernel_slice_real (memorylessKernel n κ) hA
  have hexp_eq : ∫ C, errorOneProb κ Q_X n ε (codebookEnc C) m w
      ∂randomCodebookMeasure Q_X n L L₁ = P_n.real A := by
    have hmap := map_codeword_randomCodebookMeasure Q_X n L L₁ (m, w)
    calc ∫ C, errorOneProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁
        = ∫ C, (memorylessKernel n κ (C (m, w))).real
            (reliabilityAtypicalSlice κ Q_X n ε (C (m, w)))
            ∂randomCodebookMeasure Q_X n L L₁ := by simp_rw [errorOneProb_apply, codebookEnc_apply]
      _ = ∫ x, (memorylessKernel n κ x).real (reliabilityAtypicalSlice κ Q_X n ε x)
            ∂((randomCodebookMeasure Q_X n L L₁).map fun C ↦ C (m, w)) :=
          (integral_map (measurable_codeword (m, w)).aemeasurable
            hslice_meas.aestronglyMeasurable).symm
      _ = ∫ x, (memorylessKernel n κ x (Prod.mk x ⁻¹' A)).toReal ∂blockMeasure Q_X n := by
          rw [hmap]; rfl
      _ = (∫⁻ x, memorylessKernel n κ x (Prod.mk x ⁻¹' A) ∂blockMeasure Q_X n).toReal :=
          integral_toReal ((memorylessKernel n κ).measurable_kernel_prodMk_left hA).aemeasurable
            (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
      _ = P_n.real A := by rw [measureReal_def, Measure.compProd_apply hA]
  rw [hexp_eq]
  have h_ac_n : P_n ≪ Q_n := ac_block_compProd h_ac n
  set θ : ℝ := (n : ℝ) * ((mutualInfo P).toReal - ε)
  have hae_bound : ∀ᵐ p ∂P_n, p ∈ A →
      ENNReal.ofReal (Real.exp ((α - 1) * θ)) ≤ P_n.rnDeriv Q_n p ^ (α - 1) := by
    filter_upwards [kernel_rnDeriv_ae_eq_compProd_rnDeriv h_ac_n] with p hp hmem
    have hlt : ENNReal.log (P_n.rnDeriv Q_n p) < (θ : EReal) := by
      have hm := (mem_reliabilityAtypicalSet_iff κ Q_X n ε p).mp hmem
      rwa [infoDensity_apply, hp] at hm
    have hr_le : P_n.rnDeriv Q_n p ≤ ENNReal.ofReal (Real.exp θ) := by
      have hexp_le := EReal.exp_monotone hlt.le
      rwa [ENNReal.exp_log, EReal.exp_coe] at hexp_le
    calc ENNReal.ofReal (Real.exp ((α - 1) * θ))
        = ENNReal.ofReal (Real.exp θ ^ (α - 1)) := by rw [← Real.exp_mul, mul_comm]
      _ = ENNReal.ofReal (Real.exp θ) ^ (α - 1) :=
          (ENNReal.ofReal_rpow_of_pos (Real.exp_pos θ)).symm
      _ ≤ P_n.rnDeriv Q_n p ^ (α - 1) := ENNReal.rpow_le_rpow_of_nonpos hr_le (by linarith)
  have hH_eq : ∫⁻ p, P_n.rnDeriv Q_n p ^ (α - 1) ∂P_n = hellingerIntegral α P_n Q_n := by
    rw [hellingerIntegral_of_pos_of_ac hα₀ h_ac_n,
      ← lintegral_rnDeriv_mul h_ac_n
        ((Measure.measurable_rnDeriv P_n Q_n).pow_const (α - 1)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top P_n Q_n] with p htop
    rcases eq_or_ne (P_n.rnDeriv Q_n p) 0 with h0 | hne0
    · rw [h0, zero_mul, ENNReal.zero_rpow_of_pos hα₀]
    · conv_lhs => arg 1; rw [← ENNReal.rpow_one (P_n.rnDeriv Q_n p)]
      rw [← ENNReal.rpow_add 1 (α - 1) hne0 htop, add_sub_cancel]
  have hmarkov : ENNReal.ofReal (Real.exp ((α - 1) * θ)) * P_n A ≤
      hellingerIntegral α P_n Q_n := by
    calc ENNReal.ofReal (Real.exp ((α - 1) * θ)) * P_n A
        = ∫⁻ _p in A, ENNReal.ofReal (Real.exp ((α - 1) * θ)) ∂P_n :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ p in A, P_n.rnDeriv Q_n p ^ (α - 1) ∂P_n := setLIntegral_mono_ae' hA hae_bound
      _ ≤ ∫⁻ p, P_n.rnDeriv Q_n p ^ (α - 1) ∂P_n := setLIntegral_le_lintegral A _
      _ = hellingerIntegral α P_n Q_n := hH_eq
  have hfin_1 : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤ := by
    have hle : renyiDiv (ENNReal.ofReal α) P Q ≤ renyiDiv 1 P Q :=
      renyiDiv_mono (ENNReal.ofReal_le_one.mpr hα₁.le)
    rw [renyiDiv_one, ← mutualInfo_compProd] at hle; exact (hle.trans_lt hI.lt_top).ne
  have hfin_n : renyiDiv (ENNReal.ofReal α) P_n Q_n ≠ ⊤ := by
    rw [renyiDiv_block_compProd]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin_1
  obtain ⟨hH_ne_top, hH_toReal⟩ :=
    hellingerIntegral_toReal_eq_exp_mul_renyiDiv (P := P_n) (Q := Q_n) hα₀ hα₁.ne hfin_n
  have hD_n : (renyiDiv (ENNReal.ofReal α) P_n Q_n).toReal =
      (n : ℝ) * (renyiDiv (ENNReal.ofReal α) P Q).toReal := by
    rw [renyiDiv_block_compProd, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hreal_le : Real.exp ((α - 1) * θ) * P_n.real A ≤
      Real.exp ((α - 1) * ((n : ℝ) * (renyiDiv (ENNReal.ofReal α) P Q).toReal)) := by
    have htr := ENNReal.toReal_mono hH_ne_top hmarkov
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
      hH_toReal, hD_n] at htr
  have hPA_le : P_n.real A ≤
      Real.exp (-(n : ℝ) * ((1 - α) * (ε - ((mutualInfo P).toReal -
        (renyiDiv (ENNReal.ofReal α) P Q).toReal)))) := by
    have hmul := mul_le_mul_of_nonneg_left hreal_le (Real.exp_pos (-((α - 1) * θ))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add]
      at hmul
    exact hmul.trans_eq (by congr 1; dsimp [θ]; ring)
  exact hPA_le.trans (Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith))

/-- Existence of a strictly positive Type-I reliability exponent $\Gamma_1 > 0$ for every
$\varepsilon > 0$ when $Q_X \otimes \kappa \ll Q_X \times (\kappa \circ Q_X)$ and
$I(X; Y) < \infty$. -/
theorem exists_errorOne_exp_bound {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X))
    (hI : mutualInfo (Q_X ⊗ₘ κ) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ₁ : ℝ, 0 < Γ₁ ∧
      ∀ (n L L₁ : ℕ) (m : Fin L) (w : Fin L₁),
        ∫ C, errorOneProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁ ≤
          Real.exp (-(n : ℝ) * Γ₁) := by
  obtain ⟨α, hα₀, hα₁, _hfin, hpos⟩ := exists_renyi_lower_exponent_pos Q_X κ hI hε
  exact ⟨_, hpos, fun n L L₁ m w ↦ errorOne_expect_le_exp hα₀ hα₁ h_ac hI le_rfl n m w⟩

/-- Cardinality-form bound on the random-codebook expectation of `errorTwoProb`: for any block
length $n$, threshold parameter $\varepsilon \in \mathbb{R}$, and pair $(m, w)$,
$\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}_2}(m, w)] \le L L_1 \exp(-n(I(X; Y) - \varepsilon))$. -/
theorem errorTwo_expect_le_mul_exp (κ : Kernel X Y) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (n : ℕ) (ε : ℝ)
    {L L₁ : ℕ} (m : Fin L) (w : Fin L₁) :
    ∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁ ≤
      ((L : ℝ) * (L₁ : ℝ)) *
        Real.exp (-(n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε)) := by
  let P_n := blockMeasure Q_X n ⊗ₘ memorylessKernel n κ
  let Q_n := (blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)
  let T_set := reliabilityTypicalSet κ Q_X n ε
  have hT : MeasurableSet T_set := measurableSet_reliabilityTypicalSet κ Q_X n ε
  let s : Finset (Fin L × Fin L₁) := Finset.univ.erase (m, w)
  let η₂ : Kernel ((Fin n → X) × (Fin n → X)) (Fin n → Y) :=
    Kernel.comap (memorylessKernel n κ) Prod.snd measurable_snd
  have hE₂ : MeasurableSet {r : ((Fin n → X) × (Fin n → X)) × (Fin n → Y) |
      (r.1.1, r.2) ∈ T_set} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hT
  let φ : (Fin n → X) × (Fin n → X) → ℝ := fun q ↦
    (memorylessKernel n κ q.2).real (reliabilityTypicalSlice κ Q_X n ε q.1)
  have hφ_meas : Measurable φ := by
    dsimp only [φ]; simp_rw [reliabilityTypicalSlice_def]
    exact measurable_kernel_slice_real η₂ hE₂
  have hterm_int : ∀ p ∈ s,
      Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦ φ (C p, C (m, w)))
        (randomCodebookMeasure Q_X n L L₁) := fun p _ ↦
    Integrable.of_mem_Icc 0 1
      (hφ_meas.comp ((measurable_codeword p).prodMk (measurable_codeword (m, w)))).aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hpw : ∀ C : Fin L × Fin L₁ → Fin n → X,
      errorTwoProb κ Q_X n ε (codebookEnc C) m w ≤ ∑ p ∈ s, φ (C p, C (m, w)) := by
    intro C; rw [errorTwoProb_apply]
    simpa [φ, codebookEnc_apply, s] using
      measureReal_biUnion_finset_le s (fun p ↦ reliabilityTypicalSlice κ Q_X n ε (C p))
  have hterm_eq : ∀ p ∈ s,
      ∫ C, φ (C p, C (m, w)) ∂randomCodebookMeasure Q_X n L L₁ = Q_n.real T_set := by
    intro p hp
    have hne : p ≠ (m, w) := Finset.ne_of_mem_erase hp
    have hpair := map_codeword_pair_randomCodebookMeasure Q_X hne (L := L) (L₁ := L₁) (n := n)
    have hmeas_q : Measurable (fun q : (Fin n → X) × (Fin n → X) ↦
        memorylessKernel n κ q.2 (reliabilityTypicalSlice κ Q_X n ε q.1)) := by
      have heq : (fun q : (Fin n → X) × (Fin n → X) ↦
          memorylessKernel n κ q.2 (reliabilityTypicalSlice κ Q_X n ε q.1)) =
          fun q ↦ (Kernel.id ×ₖ η₂) q {r | (r.1.1, r.2) ∈ T_set} := by
        ext q; rw [Kernel.id_prod_apply' η₂ q hE₂]; rfl
      rw [heq]; exact (Kernel.id ×ₖ η₂).measurable_coe hE₂
    have hlint : ∫⁻ q, memorylessKernel n κ q.2 (reliabilityTypicalSlice κ Q_X n ε q.1)
        ∂((blockMeasure Q_X n).prod (blockMeasure Q_X n)) = Q_n T_set := by
      rw [lintegral_prod _ hmeas_q.aemeasurable]
      have hinner : ∀ x' : Fin n → X,
          (∫⁻ x, memorylessKernel n κ x (reliabilityTypicalSlice κ Q_X n ε x')
            ∂blockMeasure Q_X n) =
          blockMeasure (κ ∘ₘ Q_X) n (Prod.mk x' ⁻¹' T_set) := fun x' ↦ by
        rw [← Measure.bind_apply (measurableSet_reliabilityTypicalSlice κ Q_X n ε x')
          (Kernel.aemeasurable _), memorylessKernel_comp_blockMeasure]; rfl
      simp_rw [hinner]; exact (Measure.prod_apply hT).symm
    calc ∫ C, φ (C p, C (m, w)) ∂randomCodebookMeasure Q_X n L L₁
        = ∫ q, φ q ∂((randomCodebookMeasure Q_X n L L₁).map fun C ↦ (C p, C (m, w))) :=
          (integral_map ((measurable_codeword p).prodMk (measurable_codeword (m, w))).aemeasurable
            hφ_meas.aestronglyMeasurable).symm
      _ = (∫⁻ q, memorylessKernel n κ q.2 (reliabilityTypicalSlice κ Q_X n ε q.1)
            ∂((blockMeasure Q_X n).prod (blockMeasure Q_X n))).toReal := by
          rw [hpair]
          exact integral_toReal hmeas_q.aemeasurable
            (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
      _ = Q_n.real T_set := by rw [hlint, measureReal_def]
  set θ : ℝ := (n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε)
  have hQn_le : Q_n.real T_set ≤ Real.exp (-θ) := by
    have hae_le : ∀ᵐ p ∂Q_n, p ∈ T_set → ENNReal.ofReal (Real.exp θ) ≤ P_n.rnDeriv Q_n p := by
      filter_upwards [kernel_rnDeriv_ae_eq_compProd_rnDeriv_prod
        (blockMeasure Q_X n) (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n)] with p hp hmem
      have hge := (mem_reliabilityTypicalSet_iff κ Q_X n ε p).mp hmem
      rw [infoDensity_apply, hp] at hge
      have hexp_le := EReal.exp_monotone hge
      rwa [EReal.exp_coe, ENNReal.exp_log] at hexp_le
    have hprod_le : ENNReal.ofReal (Real.exp θ) * Q_n T_set ≤ 1 := by
      calc ENNReal.ofReal (Real.exp θ) * Q_n T_set
          = ∫⁻ _p in T_set, ENNReal.ofReal (Real.exp θ) ∂Q_n := (setLIntegral_const T_set _).symm
        _ ≤ ∫⁻ p in T_set, P_n.rnDeriv Q_n p ∂Q_n := setLIntegral_mono_ae' hT hae_le
        _ ≤ ∫⁻ p, P_n.rnDeriv Q_n p ∂Q_n := setLIntegral_le_lintegral T_set _
        _ ≤ P_n Set.univ := Measure.lintegral_rnDeriv_le
        _ = 1 := measure_univ
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hprod_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos θ).le, ENNReal.toReal_one,
      ← measureReal_def] at htr
    have hmul := mul_le_mul_of_nonneg_left htr (Real.exp_pos (-θ)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  have hcard : (s.card : ℝ) ≤ (L : ℝ) * (L₁ : ℝ) := by
    have hle : s.card ≤ (Finset.univ : Finset (Fin L × Fin L₁)).card :=
      Finset.card_le_card (Finset.erase_subset (m, w) Finset.univ)
    exact_mod_cast hle.trans_eq (by simp)
  calc ∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁
      ≤ ∫ C, (∑ p ∈ s, φ (C p, C (m, w))) ∂randomCodebookMeasure Q_X n L L₁ :=
        integral_mono (integrable_errorTwoProb_codebook κ Q_X n ε m w)
          (integrable_sum_finset s hterm_int) hpw
    _ = ∑ p ∈ s, ∫ C, φ (C p, C (m, w)) ∂randomCodebookMeasure Q_X n L L₁ :=
        integral_sum_finset s hterm_int
    _ = (s.card : ℝ) * Q_n.real T_set := by
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) * (L₁ : ℝ)) * Real.exp (-θ) :=
        mul_le_mul hcard hQn_le measureReal_nonneg (by positivity)
    _ = ((L : ℝ) * (L₁ : ℝ)) *
          Real.exp (-(n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε)) := by
        dsimp [θ]; ring_nf

/-- Rate-form exponential bound on the random-codebook expectation of `errorTwoProb` for the
repaired lower-tail reliability set: when $n > 0$ and
$\Gamma_2 \le I(X; Y) - \varepsilon - R - R_1$, we have
$\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}_2}(m, w)] \le \exp(-n \Gamma_2)$. -/
theorem errorTwo_expect_le_exp {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X] {n : ℕ} (hn : 0 < n) {ε Γ₂ : ℝ}
    {L L₁ : ℕ} (m : Fin L) (w : Fin L₁)
    (hΓ₂ : Γ₂ ≤ (mutualInfo (Q_X ⊗ₘ κ)).toReal - ε - infoRate n L - randomnessRate n L₁) :
    ∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁ ≤
      Real.exp (-(n : ℝ) * Γ₂) := by
  calc ∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁
      ≤ ((L : ℝ) * (L₁ : ℝ)) *
          Real.exp (-(n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε)) :=
        errorTwo_expect_le_mul_exp κ Q_X n ε m w
    _ = Real.exp ((n : ℝ) * infoRate n L) * Real.exp ((n : ℝ) * randomnessRate n L₁) *
          Real.exp (-(n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε)) := by
        rw [exp_mul_infoRate hn m.pos, exp_mul_randomnessRate hn w.pos]
    _ = Real.exp (-(n : ℝ) *
          ((mutualInfo (Q_X ⊗ₘ κ)).toReal - ε - infoRate n L - randomnessRate n L₁)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(n : ℝ) * Γ₂) :=
        Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)

/-- Existence of a strictly positive Type-II reliability exponent $\Gamma_2 > 0$ whenever
$R + R_1 < I(X; Y) - \varepsilon$. -/
theorem exists_errorTwo_exp_bound {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X] {n L L₁ : ℕ} (hn : 0 < n) {ε : ℝ}
    (hR : infoRate n L + randomnessRate n L₁ < (mutualInfo (Q_X ⊗ₘ κ)).toReal - ε) :
    ∃ Γ₂ : ℝ, 0 < Γ₂ ∧
      Γ₂ < (mutualInfo (Q_X ⊗ₘ κ)).toReal - ε - infoRate n L - randomnessRate n L₁ ∧
      ∀ (m : Fin L) (w : Fin L₁),
        ∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w ∂randomCodebookMeasure Q_X n L L₁ ≤
          Real.exp (-(n : ℝ) * Γ₂) := by
  set δ := (mutualInfo (Q_X ⊗ₘ κ)).toReal - ε - infoRate n L - randomnessRate n L₁
  have hδ : 0 < δ := by dsimp [δ]; linarith
  exact ⟨δ / 2, half_pos hδ, half_lt_self hδ,
    fun m w ↦ errorTwo_expect_le_exp hn m w (half_le_self hδ.le)⟩

end ErrorBounds

/-! ### Exponential decay of expected decoding error and Markov high-probability reliability

Source correspondence: `sections/4-Main_Results.tex:219-225, 271-300`. -/

section ReliabilityMain

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- Ceiling-cardinality helper: for $x \ge 0$, $\lceil \exp(x) \rceil$ is nonzero and satisfies
$\lceil \exp(x) \rceil \le 2 \exp(x)$. -/
theorem nat_ceil_exp_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    0 < Nat.ceil (Real.exp x) ∧ (Nat.ceil (Real.exp x) : ℝ) ≤ 2 * Real.exp x := by
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  exact ⟨Nat.ceil_pos.mpr (Real.exp_pos x),
    (Nat.ceil_lt_add_one (Real.exp_pos x).le).le.trans (by linarith)⟩

/-- Exponential bound on the random-codebook expectation of `pairDecodingError`: under
`HasFiniteInfoDensityMGF Q_X κ` and $R_1 < I(X; Y) - R_s$, there exist $\varepsilon > 0$,
$\Gamma > 0$, and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all message/randomness
sizes $L \le 2 e^{n R_s}$, $L_1 \le 2 e^{n R_1}$,
$\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}'}(\mathcal{C}_n, D_n)] \le \exp(-n \Gamma)$. -/
theorem expect_pairDecodingError_eventually_le_exp
    {κ : Kernel X Y} [IsMarkovKernel κ] {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (hMGF : HasFiniteInfoDensityMGF Q_X κ) {R_s R₁ : ℝ}
    (hR₁ : R₁ < (mutualInfo (Q_X ⊗ₘ κ)).toReal - R_s) :
    ∃ (ε Γ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < Γ ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (L L₁ : ℕ) [NeZero L] [NeZero L₁],
        (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R_s) →
        (L₁ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R₁) →
        ∫ C, pairDecodingError κ (codebookEnc C)
          (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
          ∂randomCodebookMeasure Q_X n L L₁ ≤ Real.exp (-(n : ℝ) * Γ) := by
  set δ : ℝ := (mutualInfo (Q_X ⊗ₘ κ)).toReal - R_s - R₁
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨Γ₁, hΓ₁_pos, hE₁⟩ :=
    exists_errorOne_exp_bound hMGF.ac_compProd hMGF.mutualInfo_ne_top hε
  let Γ₂ : ℝ := δ / 4
  have hΓ₂_pos : 0 < Γ₂ := by positivity
  let Γ : ℝ := min Γ₁ Γ₂ / 2
  have hΓ_pos : 0 < Γ := half_pos (lt_min hΓ₁_pos hΓ₂_pos)
  let N₁ : ℕ := Nat.ceil ((8 * Real.log 2) / δ)
  let N₂ : ℕ := Nat.ceil (Real.log 2 / Γ)
  refine ⟨ε, Γ, max 1 (max N₁ N₂), hε, hΓ_pos, ?_⟩
  intro n hn L L₁ _ _ hL hL₁
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hn)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_N₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hn
  have hn_N₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn
  have hlog_bound : ∀ {K : ℕ} {R : ℝ}, 0 < K → (K : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) →
      Real.log (K : ℝ) / (n : ℝ) ≤ R + Real.log 2 / (n : ℝ) := by
    intro K R hK hKR
    have hle := Real.log_le_log (Nat.cast_pos.mpr hK) hKR
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hle
    calc Real.log (K : ℝ) / (n : ℝ)
        ≤ (Real.log 2 + (n : ℝ) * R) / (n : ℝ) := div_le_div_of_nonneg_right hle hn_real_pos.le
      _ = R + Real.log 2 / (n : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_real_pos.ne', add_comm]
  have hlogL : infoRate n L ≤ R_s + Real.log 2 / (n : ℝ) := by
    rw [infoRate_def]; exact hlog_bound (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have hlogL₁ : randomnessRate n L₁ ≤ R₁ + Real.log 2 / (n : ℝ) := by
    rw [randomnessRate_def]; exact hlog_bound (Nat.pos_of_ne_zero (NeZero.ne L₁)) hL₁
  have h2log : 2 * (Real.log 2 / (n : ℝ)) ≤ δ / 4 := by
    have hN₁_le : (8 * Real.log 2) / δ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_N₁)
    rw [div_le_iff₀ hδ] at hN₁_le; rw [mul_div_assoc', div_le_iff₀ hn_real_pos]; linarith
  have hΓ₂_le : Γ₂ ≤
      (mutualInfo (Q_X ⊗ₘ κ)).toReal - ε - infoRate n L - randomnessRate n L₁ := by
    dsimp [Γ₂, ε, δ] at *; linarith
  have hpair_int : ∀ (w : Fin L₁) (m : Fin L),
      Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
        errorOneProb κ Q_X n ε (codebookEnc C) m w +
          errorTwoProb κ Q_X n ε (codebookEnc C) m w)
        (randomCodebookMeasure Q_X n L L₁) := fun w m ↦
    (integrable_errorOneProb_codebook κ Q_X n ε m w).add
      (integrable_errorTwoProb_codebook κ Q_X n ε m w)
  have hsum_int : ∀ w : Fin L₁,
      Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
        ∑ m : Fin L, (errorOneProb κ Q_X n ε (codebookEnc C) m w +
          errorTwoProb κ Q_X n ε (codebookEnc C) m w))
        (randomCodebookMeasure Q_X n L L₁) := fun w ↦
    integrable_sum_finset _ fun m _ ↦ hpair_int w m
  have havg_bound : ∫ C, pairDecodingError κ (codebookEnc C)
      (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
      ∂randomCodebookMeasure Q_X n L L₁ ≤
      Real.exp (-(n : ℝ) * Γ₁) + Real.exp (-(n : ℝ) * Γ₂) := by
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hL₁_ne : (L₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L₁)
    calc ∫ C, pairDecodingError κ (codebookEnc C)
            (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
            ∂randomCodebookMeasure Q_X n L L₁
        ≤ ∫ C, ((1 / ((L : ℝ) * (L₁ : ℝ))) *
            ∑ w : Fin L₁, ∑ m : Fin L,
              (errorOneProb κ Q_X n ε (codebookEnc C) m w +
                errorTwoProb κ Q_X n ε (codebookEnc C) m w))
            ∂randomCodebookMeasure Q_X n L L₁ :=
          integral_mono (integrable_pairDecodingError_jointTypical κ Q_X n ε)
            ((integrable_sum_finset _ fun w _ ↦ hsum_int w).const_mul _)
            (fun C ↦ pairDecodingError_le_avg_errorOne_add_errorTwo κ Q_X n ε (codebookEnc C))
      _ = (1 / ((L : ℝ) * (L₁ : ℝ))) *
            ∑ w : Fin L₁, ∑ m : Fin L,
              ((∫ C, errorOneProb κ Q_X n ε (codebookEnc C) m w
                  ∂randomCodebookMeasure Q_X n L L₁) +
               (∫ C, errorTwoProb κ Q_X n ε (codebookEnc C) m w
                  ∂randomCodebookMeasure Q_X n L L₁)) := by
          rw [integral_const_mul, integral_sum_finset _ fun w _ ↦ hsum_int w]
          congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [integral_sum_finset _ fun m _ ↦ hpair_int w m]
          exact Finset.sum_congr rfl fun m _ ↦
            integral_add (integrable_errorOneProb_codebook κ Q_X n ε m w)
              (integrable_errorTwoProb_codebook κ Q_X n ε m w)
      _ ≤ (1 / ((L : ℝ) * (L₁ : ℝ))) *
            ∑ _w : Fin L₁, ∑ _m : Fin L,
              (Real.exp (-(n : ℝ) * Γ₁) + Real.exp (-(n : ℝ) * Γ₂)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦
              add_le_add (hE₁ n L L₁ m w) (errorTwo_expect_le_exp hn_pos m w hΓ₂_le))
            (by positivity)
      _ = Real.exp (-(n : ℝ) * Γ₁) + Real.exp (-(n : ℝ) * Γ₂) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          field_simp
  have h2_le_exp : 2 ≤ Real.exp ((n : ℝ) * Γ) := by
    have hN₂_le : Real.log 2 / Γ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_N₂)
    rw [div_le_iff₀ hΓ_pos] at hN₂_le
    exact (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr hN₂_le)
  have hexp₁ : Real.exp (-(n : ℝ) * Γ₁) ≤ Real.exp (-(n : ℝ) * min Γ₁ Γ₂) :=
    Real.exp_le_exp.mpr (by have := min_le_left Γ₁ Γ₂; nlinarith [hn_real_pos.le])
  have hexp₂ : Real.exp (-(n : ℝ) * Γ₂) ≤ Real.exp (-(n : ℝ) * min Γ₁ Γ₂) :=
    Real.exp_le_exp.mpr (by have := min_le_right Γ₁ Γ₂; nlinarith [hn_real_pos.le])
  calc ∫ C, pairDecodingError κ (codebookEnc C)
          (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
          ∂randomCodebookMeasure Q_X n L L₁
      ≤ Real.exp (-(n : ℝ) * Γ₁) + Real.exp (-(n : ℝ) * Γ₂) := havg_bound
    _ ≤ 2 * Real.exp (-(n : ℝ) * min Γ₁ Γ₂) := by linarith
    _ ≤ Real.exp ((n : ℝ) * Γ) * Real.exp (-(n : ℝ) * min Γ₁ Γ₂) :=
        mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * Γ) := by rw [← Real.exp_add]; congr 1; dsimp [Γ]; ring

/-- Quantitative Markov tail step converting an exponential expectation bound
$\mathbb{E}[P_{\mathcal{E}'}] \le \exp(-n \Gamma)$ into high-probability exponential reliability
bounds for both `pairDecodingError` and `avgDecodingError` with $\gamma_2 = \Gamma - \gamma_1$. -/
theorem pairDecodingError_markov_step
    {κ : Kernel X Y} [IsMarkovKernel κ] {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    {n L L₁ : ℕ} [NeZero L] [NeZero L₁] {ε Γ γ₁ : ℝ}
    (hexp : ∫ C, pairDecodingError κ (codebookEnc C)
      (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
      ∂randomCodebookMeasure Q_X n L L₁ ≤ Real.exp (-(n : ℝ) * Γ)) :
    (randomCodebookMeasure Q_X n L L₁).real
        {C | Real.exp (-(n : ℝ) * γ₁) ≤ pairDecodingError κ (codebookEnc C)
          (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))} ≤
        Real.exp (-(n : ℝ) * (Γ - γ₁)) ∧
      (randomCodebookMeasure Q_X n L L₁).real
        {C | Real.exp (-(n : ℝ) * γ₁) ≤
          avgDecodingError κ (jointTypicalWiretapCode κ Q_X n ε (codebookEnc C))} ≤
        Real.exp (-(n : ℝ) * (Γ - γ₁)) := by
  let P_C := randomCodebookMeasure Q_X n L L₁
  let f : (Fin L × Fin L₁ → Fin n → X) → ℝ := fun C ↦
    pairDecodingError κ (codebookEnc C) (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))
  have hf_meas : Measurable f := measurable_pairDecodingError_jointTypical κ Q_X n ε
  have hf_int : Integrable f P_C := integrable_pairDecodingError_jointTypical κ Q_X n ε
  set a : ℝ := Real.exp (-(n : ℝ) * γ₁)
  have ha_pos : 0 < a := Real.exp_pos _
  have hmarkov_enn : ENNReal.ofReal a * P_C {C | a ≤ f C} ≤ ENNReal.ofReal (∫ C, f C ∂P_C) := by
    have hset : {C | a ≤ f C} = {C | ENNReal.ofReal a ≤ ENNReal.ofReal (f C)} := by
      ext C; exact (ENNReal.ofReal_le_ofReal_iff (pairDecodingError_nonneg _ _ _)).symm
    rw [hset, ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ ↦ pairDecodingError_nonneg _ _ _)]
    exact mul_meas_ge_le_lintegral₀ hf_meas.ennreal_ofReal.aemeasurable (ENNReal.ofReal a)
  have hmarkov_real : a * P_C.real {C | a ≤ f C} ≤ ∫ C, f C ∂P_C := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_enn
    have hint_nn : 0 ≤ ∫ C, f C ∂P_C := integral_nonneg fun _ ↦ pairDecodingError_nonneg _ _ _
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le,
      ENNReal.toReal_ofReal hint_nn, ← measureReal_def] at htr
  have hpair_tail : P_C.real {C | a ≤ f C} ≤ Real.exp (-(n : ℝ) * (Γ - γ₁)) := by
    have hmul := mul_le_mul_of_nonneg_left (hmarkov_real.trans hexp)
      (Real.exp_pos ((n : ℝ) * γ₁)).le
    have hcancel : Real.exp ((n : ℝ) * γ₁) * a = 1 := by
      dsimp [a]; rw [← Real.exp_add]
      have h0 : (n : ℝ) * γ₁ + -(n : ℝ) * γ₁ = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul, ← Real.exp_add] at hmul
    exact hmul.trans_eq (by congr 1; ring)
  refine ⟨hpair_tail, (measureReal_mono fun C hC ↦ ?_).trans hpair_tail⟩
  exact hC.trans (avgDecodingError_jointTypical_le_pairDecodingError κ Q_X n ε (codebookEnc C))

/-- High-probability exponential reliability bound over the random codebook ensemble: under
`HasFiniteInfoDensityMGF Q_X κ` and $R_1 < I(X; Y) - R_s$, there exist $\varepsilon > 0$,
$\gamma_1 > 0$, $\gamma_2 > 0$, and $N_0 \in \mathbb{N}$ such that both `pairDecodingError` and
`avgDecodingError` exceed $\exp(-n \gamma_1)$ with probability at most $\exp(-n \gamma_2)$ for all
$n \ge N_0$. -/
theorem avgDecodingError_markov_tail
    {κ : Kernel X Y} [IsMarkovKernel κ] {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (hMGF : HasFiniteInfoDensityMGF Q_X κ) {R_s R₁ : ℝ}
    (hR₁ : R₁ < (mutualInfo (Q_X ⊗ₘ κ)).toReal - R_s) :
    ∃ (ε γ₁ γ₂ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (L L₁ : ℕ) [NeZero L] [NeZero L₁],
        (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R_s) →
        (L₁ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R₁) →
        (randomCodebookMeasure Q_X n L L₁).real
            {C | Real.exp (-(n : ℝ) * γ₁) ≤ pairDecodingError κ (codebookEnc C)
              (jointTypicalPairDecoder κ Q_X n ε (codebookEnc C))} ≤
            Real.exp (-(n : ℝ) * γ₂) ∧
          (randomCodebookMeasure Q_X n L L₁).real
            {C | Real.exp (-(n : ℝ) * γ₁) ≤
              avgDecodingError κ (jointTypicalWiretapCode κ Q_X n ε (codebookEnc C))} ≤
            Real.exp (-(n : ℝ) * γ₂) := by
  obtain ⟨ε, Γ, N₀, hε, hΓ, hbound⟩ := expect_pairDecodingError_eventually_le_exp hMGF hR₁
  refine ⟨ε, Γ / 2, Γ - Γ / 2, N₀, hε, half_pos hΓ, by linarith, ?_⟩
  intro n hn L L₁ _ _ hL hL₁
  exact pairDecodingError_markov_step (hbound hn L L₁ hL hL₁)

end ReliabilityMain

/-! ### Specializations to `RISWiretapChannel`

Source correspondence: `sections/4-Main_Results.tex:219-225, 288-300`. -/

section RISReliability

variable {Θ X Y : Type*} {d : ℕ} {Z : Fin d → Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [∀ j, MeasurableSpace (Z j)]

/-- Specialization of `expect_pairDecodingError_eventually_le_exp` to Bob's two-stream transition
kernel `T.bobKernel θ` of an `RISWiretapChannel`. -/
theorem ris_expect_pairDecodingError_eventually_le_exp [MeasurableSpace.CountablyGenerated Y]
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    {Q_X : Measure (X × X)} [IsProbabilityMeasure Q_X]
    (hMGF : HasFiniteInfoDensityMGF Q_X (T.bobKernel θ)) {R_s R₁ : ℝ}
    (hR₁ : R₁ < (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal - R_s) :
    ∃ (ε Γ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < Γ ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (L L₁ : ℕ) [NeZero L] [NeZero L₁],
        (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R_s) →
        (L₁ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R₁) →
        ∫ C, pairDecodingError (T.bobKernel θ) (codebookEnc C)
          (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codebookEnc C))
          ∂randomCodebookMeasure Q_X n L L₁ ≤ Real.exp (-(n : ℝ) * Γ) :=
  expect_pairDecodingError_eventually_le_exp (κ := T.bobKernel θ) hMGF hR₁

/-- Specialization of `avgDecodingError_markov_tail` to Bob's two-stream transition kernel
`T.bobKernel θ` of an `RISWiretapChannel`. -/
theorem ris_avgDecodingError_markov_tail [MeasurableSpace.CountablyGenerated Y]
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    {Q_X : Measure (X × X)} [IsProbabilityMeasure Q_X]
    (hMGF : HasFiniteInfoDensityMGF Q_X (T.bobKernel θ)) {R_s R₁ : ℝ}
    (hR₁ : R₁ < (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal - R_s) :
    ∃ (ε γ₁ γ₂ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (L L₁ : ℕ) [NeZero L] [NeZero L₁],
        (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R_s) →
        (L₁ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R₁) →
        (randomCodebookMeasure Q_X n L L₁).real
            {C | Real.exp (-(n : ℝ) * γ₁) ≤ pairDecodingError (T.bobKernel θ) (codebookEnc C)
              (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codebookEnc C))} ≤
            Real.exp (-(n : ℝ) * γ₂) ∧
          (randomCodebookMeasure Q_X n L L₁).real
            {C | Real.exp (-(n : ℝ) * γ₁) ≤ avgDecodingError (T.bobKernel θ)
              (jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc C))} ≤
            Real.exp (-(n : ℝ) * γ₂) :=
  avgDecodingError_markov_tail (κ := T.bobKernel θ) hMGF hR₁

end RISReliability

end Papers.arxiv_2501_18236
