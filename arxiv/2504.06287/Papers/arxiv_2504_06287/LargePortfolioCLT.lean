module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.DissociatedArrayCLT
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2504_06287.Moments

import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large-Portfolio Central Limit Theorems and Mixture Approximations

Formalizes Theorem 8 (Section 3.2, `Risk-model.tex`) and Remark 9 (Section 3.2) of
`arXiv:2504.06287v2`: counterexample without `0 < tauSq P G` (`exists_thm2_counterexample`),
repaired `thm2_a`/`thm2_b`, and `rmk2_normalMixture_cdf_approx`. Note: `Risk-model.tex:493-515`
omits `0 < tauSq P G` (`Risk-model.tex:1178`). Uses only standard Lean axioms.
-/

public section
namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Counterexample to Literal Theorem 8 (Section 3.2, without `0 < tauSq P G`) -/
section Counterexample

/-- Sample space for the `τ² = 0` counterexample: `Option ℕ`-indexed fair coin sequences. -/
abbrev CounterexOmega : Type := Option ℕ → ℕ → Bool
private noncomputable def ceCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
private noncomputable def ceSliceProb : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ ceCoin
private instance : IsProbabilityMeasure ceCoin := by rw [ceCoin]; infer_instance
private instance : IsProbabilityMeasure ceSliceProb := by rw [ceSliceProb]; infer_instance

/-- Product probability measure on `CounterexOmega` making all slices i.i.d. -/
noncomputable def counterexProb : Measure CounterexOmega := Measure.infinitePi fun _ ↦ ceSliceProb
/-- Unfolding identity for `counterexProb`. -/
theorem counterexProb_def : counterexProb = Measure.infinitePi fun _ : Option ℕ ↦
    Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false
      ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ := by rfl
/-- `counterexProb` is a probability measure. -/
instance instIsProbabilityMeasureCounterexProb : IsProbabilityMeasure counterexProb := by
  rw [counterexProb_def]; infer_instance

/-- Deterministic counting process with `N 0 = 0` and `N t = 1` for `t ≥ 1`. -/
noncomputable def counterexN (t : ℝ≥0) (_ω : CounterexOmega) : ℕ := if (1 : ℝ≥0) ≤ t then 1 else 0
/-- Unfolding identity for `counterexN`. -/
theorem counterexN_def (t : ℝ≥0) (ω : CounterexOmega) :
    counterexN t ω = if (1 : ℝ≥0) ≤ t then 1 else 0 := by rfl
/-- Evaluation of `counterexN` at `t = 0`. -/
@[simp] theorem counterexN_zero (ω : CounterexOmega) : counterexN 0 ω = 0 := by
  simp [counterexN_def]
/-- Evaluation of `counterexN` at `t = 1`. -/
@[simp] theorem counterexN_one (ω : CounterexOmega) : counterexN 1 ω = 1 := by simp [counterexN_def]

private def ceInd (p : ℕ × ℕ) (u : ℕ → Bool) : ℕ := if p.1 ≠ p.2 ∧ u p.1 = u p.2 then 1 else 0
private def ceVal (p : ℕ × ℕ) (u : ℕ → Bool) : ℝ := (ceInd p u : ℝ)

/-- Prototype indicator array `I(i, j) = 1_{i ≠ j ∧ ξ_i = ξ_j}`. -/
def counterexI (p : ℕ × ℕ) (ω : CounterexOmega) : ℕ := ceInd p (ω none)
/-- Unfolding identity for `counterexI`. -/
theorem counterexI_def (p : ℕ × ℕ) (ω : CounterexOmega) :
    counterexI p ω = if p.1 ≠ p.2 ∧ ω none p.1 = ω none p.2 then 1 else 0 := by rfl
/-- Prototype unit expenditure array `Z ≡ 1`. -/
def counterexZ (_p : ℕ × ℕ) (_ω : CounterexOmega) : ℝ := 1
/-- Unfolding identity for `counterexZ`. -/
theorem counterexZ_def (p : ℕ × ℕ) (ω : CounterexOmega) : counterexZ p ω = 1 := by rfl
/-- Prototype loss array `G(i, j) = (I(i, j) : ℝ)`. -/
def counterexG (p : ℕ × ℕ) (ω : CounterexOmega) : ℝ := ceVal p (ω none)
/-- Unfolding identity for `counterexG`. -/
theorem counterexG_def (p : ℕ × ℕ) (ω : CounterexOmega) :
    counterexG p ω = (counterexI p ω : ℝ) := by rfl
/-- Copy indicator array `Iₖ k (i, j) = 1_{i ≠ j ∧ ξ_{k,i} = ξ_{k,j}}`. -/
def counterexIk (k : ℕ) (p : ℕ × ℕ) (ω : CounterexOmega) : ℕ := ceInd p (ω (some k))
/-- Unfolding identity for `counterexIk`. -/
theorem counterexIk_def (k : ℕ) (p : ℕ × ℕ) (ω : CounterexOmega) :
    counterexIk k p ω = if p.1 ≠ p.2 ∧ ω (some k) p.1 = ω (some k) p.2 then 1 else 0 := by rfl
/-- Copy unit expenditure array `Zₖ ≡ 1`. -/
def counterexZk (_k : ℕ) (_p : ℕ × ℕ) (_ω : CounterexOmega) : ℝ := 1
/-- Unfolding identity for `counterexZk`. -/
theorem counterexZk_def (k : ℕ) (p : ℕ × ℕ) (ω : CounterexOmega) : counterexZk k p ω = 1 := by rfl
/-- Copy loss array `Gₖ k (i, j) = (Iₖ k (i, j) : ℝ)`. -/
def counterexGk (k : ℕ) (p : ℕ × ℕ) (ω : CounterexOmega) : ℝ := ceVal p (ω (some k))
/-- Unfolding identity for `counterexGk`. -/
theorem counterexGk_def (k : ℕ) (p : ℕ × ℕ) (ω : CounterexOmega) :
    counterexGk k p ω = (counterexIk k p ω : ℝ) := by rfl

private lemma measurable_ceInd (p : ℕ × ℕ) : Measurable (ceInd p) :=
  (show ceInd p = (fun ab : Bool × Bool ↦ if p.1 ≠ p.2 ∧ ab.1 = ab.2 then 1 else 0) ∘
      fun u : ℕ → Bool ↦ (u p.1, u p.2) from rfl) ▸ (measurable_of_countable _).comp
    ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
private lemma measurable_ceVal (p : ℕ × ℕ) : Measurable (ceVal p) :=
  measurable_from_nat.comp (measurable_ceInd p)
private lemma measurable_ceTriple : Measurable (fun u : ℕ → Bool ↦ (fun p ↦ ceVal p u,
    fun p ↦ ceInd p u, fun _ : ℕ × ℕ ↦ (1 : ℝ))) := (Measurable.of_eval measurable_ceVal).prodMk
  ((Measurable.of_eval measurable_ceInd).prodMk measurable_const)
private lemma ceCoin_singleton (b : Bool) : ceCoin {b} = (1 / 2 : ℝ≥0∞) := by
  have h : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_num
  cases b <;> [rw [ceCoin, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]; rw [ceCoin, bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)]] <;>
    (rw [h, ENNReal.coe_inj]; ext; simp [unitInterval.symm]); norm_num

/-- `counterexProb` is atomless (`NullSingletonClass`). -/
theorem counterexProb_nullSingletonClass : NullSingletonClass counterexProb := by
  refine ⟨fun ω ↦ le_antisymm ((measure_mono (show {ω} ⊆ (fun x : CounterexOmega ↦ x none) ⁻¹'
      {ω none} from fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl)).trans ?_) bot_le⟩
  rw [← Measure.map_apply (measurable_pi_apply none) (measurableSet_singleton _), counterexProb,
    Measure.infinitePi_map_eval]
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) fun n ↦ (measure_mono (show {ω none} ⊆
      (Finset.range n : Set ℕ).pi fun i ↦ {ω none i} from fun _ hu _ _ ↦ by
        rw [Set.mem_singleton_iff.mp hu]; rfl)).trans (by rw [ceSliceProb,
          Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]; simp [ceCoin_singleton,
          Finset.prod_const, Finset.card_range])

/-- `counterexN` is a counting process. -/
theorem counterex_isCountingProcess : IsCountingProcess counterexN := by
  rw [isCountingProcess_def]
  refine ⟨fun _ ↦ measurable_const, counterexN_zero, fun _ _ _ hst ↦ ?_, fun _ t ↦ ?_⟩
  · simp only [counterexN_def]
    split_ifs with hs ht
    exacts [le_rfl, absurd (hs.trans hst) ht, Nat.zero_le _, le_rfl]
  · rcases lt_or_ge t (1 : ℝ≥0) with ht | ht
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)) fun s hs ↦ by
          simp [counterexN_def, not_le.mpr hs, not_le.mpr ht])
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
        simp [counterexN_def, ht, ht.trans hs])

/-- `counterexG` satisfies `Assumption1`. -/
theorem counterex_assumption1 : Assumption1 counterexProb counterexG := by
  rw [assumption1_def]
  refine ⟨?_, fun p ↦ (measurable_ceVal p).comp (measurable_pi_apply none), fun p ↦
    MemLp.of_bound ((measurable_ceVal p).comp (measurable_pi_apply none)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by dsimp [counterexG, ceVal, ceInd]; split_ifs <;> norm_num)⟩
  rw [TauCeti.Probability.jointlyExchangeable_iff]; intro σ
  let π : CounterexOmega → ℕ → Bool := fun ω ↦ ω none
  let e : (ℕ → Bool) → ℕ → Bool := Equiv.piCongrLeft (fun _ ↦ Bool) σ.symm
  have he (u : ℕ → Bool) (i : ℕ) : e u i = u (σ i) := by
    simpa [e] using Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) σ.symm u (σ i)
  have hmπ : Measurable π := measurable_pi_apply none
  have he_m : Measurable e :=
    Measurable.of_eval fun i ↦ by simp_rw [he]; exact measurable_pi_apply (σ i)
  have hΦ : Measurable fun u p ↦ ceVal p u := Measurable.of_eval measurable_ceVal
  have hnone : counterexProb.map π = ceSliceProb := Measure.infinitePi_map_eval _ none
  have hmap_e : ceSliceProb.map e = ceSliceProb :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ceCoin) σ.symm
  rw [show (fun ω p ↦ counterexG (σ p.1, σ p.2) ω) = (fun u p ↦ ceVal p u) ∘ e ∘ π by
      ext ω p; simp [counterexG, ceVal, ceInd, π, he, σ.injective.ne_iff],
    ← Measure.map_map hΦ (he_m.comp hmπ), ← Measure.map_map he_m hmπ, hnone, hmap_e, ← hnone,
    Measure.map_map hΦ hmπ]; rfl

/-- `counterexG` satisfies `Assumption2`. -/
theorem counterex_assumption2 : Assumption2 counterexProb counterexG := by
  rw [assumption2_def, TauCeti.Probability.jointlyDissociated_iff]; intro e e' hdisj
  let ψ (f : ℕ → ℕ) (v : ↥(Set.range f) → Bool) (p : ℕ × ℕ) : ℝ :=
    ((if f p.1 ≠ f p.2 ∧ v ⟨f p.1, ⟨p.1, rfl⟩⟩ = v ⟨f p.2, ⟨p.2, rfl⟩⟩ then 1 else 0 : ℕ) : ℝ)
  have hψ (f : ℕ → ℕ) : Measurable (ψ f) := Measurable.of_eval fun p ↦ (show (fun v :
      ↥(Set.range f) → Bool ↦ ψ f v p) = (fun ab : Bool × Bool ↦ ((if f p.1 ≠ f p.2 ∧
      ab.1 = ab.2 then 1 else 0 : ℕ) : ℝ)) ∘ fun v ↦ (v ⟨f p.1, ⟨p.1, rfl⟩⟩,
      v ⟨f p.2, ⟨p.2, rfl⟩⟩) from rfl) ▸ (measurable_of_countable _).comp
    ((measurable_pi_apply (⟨f p.1, ⟨p.1, rfl⟩⟩ : ↥(Set.range f))).prodMk
      (measurable_pi_apply (⟨f p.2, ⟨p.2, rfl⟩⟩ : ↥(Set.range f))))
  let f (g : ℕ → ℕ) (u : ℕ → Bool) (p : ℕ × ℕ) : ℝ := ceVal (g p.1, g p.2) u
  have hm (g : ℕ → ℕ) : Measurable (f g) := Measurable.of_eval fun p ↦ measurable_ceVal _
  let π : CounterexOmega → ℕ → Bool := fun ω ↦ ω none
  have hmπ : Measurable π := measurable_pi_apply none
  change (f e ∘ π) ⟂ᵢ[counterexProb] (f e' ∘ π)
  rw [indepFun_iff_map_prod_eq_prod_map_map ((hm e).comp hmπ).aemeasurable
    ((hm e').comp hmπ).aemeasurable, show (fun ω ↦ ((f e ∘ π) ω, (f e' ∘ π) ω)) =
      (fun u ↦ (f e u, f e' u)) ∘ π from rfl, ← Measure.map_map ((hm e).prodMk (hm e')) hmπ,
    ← Measure.map_map (hm e) hmπ, ← Measure.map_map (hm e') hmπ,
    show counterexProb.map π = ceSliceProb from Measure.infinitePi_map_eval _ none]
  exact ((TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ceCoin) hdisj).comp
    (hψ e) (hψ e')).map_prod_eq_prod_map_map (hm e).aemeasurable (hm e').aemeasurable

/-- `counterexN` satisfies `Assumption3`. -/
theorem counterex_assumption3 : Assumption3 counterexProb counterexN := by
  rw [assumption3_def]; exact fun t ↦ (show (fun ω ↦ (counterexN t ω : ℝ)) =
    fun _ ↦ if (1 : ℝ≥0) ≤ t then 1 else 0 by ext ω; simp [counterexN_def]) ▸ memLp_const _

/-- The counterexample tuple satisfies `Assumption4`. -/
theorem counterex_assumption4 : Assumption4 counterexProb counterexN counterexI counterexZ
    counterexG counterexIk counterexZk counterexGk := by
  have hI (x : Option ℕ) : IsLossIndicators (fun p (ω : CounterexOmega) ↦ ceInd p (ω x)) := by
    rw [isLossIndicators_def]; exact ⟨fun p ↦ (measurable_ceInd p).comp (measurable_pi_apply x),
      fun p ω ↦ by dsimp [ceInd]; split_ifs <;> simp⟩
  have hZ : IsLossExpenditures (fun (_ : ℕ × ℕ) (_ : CounterexOmega) ↦ (1 : ℝ)) := by
    rw [isLossExpenditures_def]; exact ⟨fun _ ↦ measurable_const, fun _ _ ↦ zero_le_one⟩
  refine Assumption4.mk' (hI none) hZ (fun p ω ↦ by simp [counterexG_def, counterexZ_def,
      actualLoss_def]) (fun k ↦ hI (some k)) (fun _ ↦ hZ) (fun k p ω ↦ by simp [counterexGk_def,
      counterexZk_def, actualLoss_def]) (fun k ↦ (Measure.identDistrib_eval_infinitePi
      ceSliceProb (some k) none).comp measurable_ceTriple)
    (by rw [show (fun ω (t : ℝ≥0) ↦ counterexN t ω) = fun _ (t : ℝ≥0) ↦ if (1 : ℝ≥0) ≤ t then 1
          else 0 by ext ω t; rw [counterexN_def]]; exact indepFun_const_left _ _) ?_
  have hiid := (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Option ℕ ↦
    ceSliceProb)).comp (fun (_ : Option ℕ) u ↦ (fun p ↦ ceVal p u, fun p ↦ ceInd p u,
    fun _ ↦ (1 : ℝ))) fun _ ↦ measurable_ceTriple
  rw [counterexProb]; convert hiid using 2 with x ω; cases x <;> rfl

private lemma ceIntegral_coin (g : Bool → ℝ) : ∫ b : Bool, g b ∂ceCoin = (1 / 2 : ℝ) * g true +
    (1 / 2 : ℝ) * g false := by rw [ceCoin, integral_bernoulliMeasure]; norm_num [smul_eq_mul]
private lemma ceIntegral_map {α : Type*} [MeasurableSpace α] (π : (ℕ → Bool) → α)
    (hπ : Measurable π) {ν : Measure α} (hmap : ceSliceProb.map π = ν) (f : α → ℝ)
    (hf : Measurable f) : ∫ ω : CounterexOmega, f (π (ω none)) ∂counterexProb = ∫ x, f x ∂ν := by
  rw [← hmap, ← (Measure.infinitePi_map_eval _ none : counterexProb.map (fun ω : CounterexOmega ↦
      ω none) = ceSliceProb), Measure.map_map hπ (measurable_pi_apply none), integral_map
    (hπ.comp (measurable_pi_apply none)).aemeasurable hf.aestronglyMeasurable]; rfl
private lemma counterex_integral_offDiag : ∫ ω, counterexG (0, 1) ω ∂counterexProb = 1 / 2 := by
  let F : Bool × Bool → ℝ := fun ab ↦ if ab.1 = ab.2 then 1 else 0
  rw [show counterexG (0, 1) = fun ω ↦ F ((ω none) 0, (ω none) 1) by ext ω; simp [F, counterexG,
      ceVal, ceInd], ceIntegral_map _ ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      (Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)) F (measurable_of_countable F),
    integral_prod F (Integrable.of_finite (μ := ceCoin.prod _))]
  simp_rw [ceIntegral_coin]; norm_num [F]
private lemma counterex_variance_offDiag : Var[counterexG (0, 1); counterexProb] = 1 / 4 := by
  rw [variance_eq_sub (counterex_assumption1.memLp (0, 1)), show (∫ ω, (counterexG (0, 1) ^ 2) ω
      ∂counterexProb) = 1 / 2 by
    rw [show counterexG (0, 1) ^ 2 = counterexG (0, 1) by
      ext ω; dsimp [counterexG, ceVal, ceInd]; split_ifs <;> norm_num, counterex_integral_offDiag],
    counterex_integral_offDiag]; norm_num
private lemma counterex_cov_01_02 : cov[counterexG (0, 1), counterexG (0, 2); counterexProb] =
    0 := by
  rw [covariance_eq_sub (counterex_assumption1.memLp (0, 1)) (counterex_assumption1.memLp (0, 2)),
    jointlyExchangeable_integral_offDiag counterex_assumption1.jointlyExchangeable
      (fun p ↦ (counterex_assumption1.measurable p).aemeasurable) (by decide : (0 : ℕ) ≠ 2),
    counterex_integral_offDiag]
  have hind : (fun u : ℕ → Bool ↦ u 0) ⟂ᵢ[ceSliceProb] (fun u ↦ (u 1, u 2)) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ceCoin)
      (Set.disjoint_singleton_left.mpr (by decide : (0 : ℕ) ∉ ({1, 2} : Set ℕ)))).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ↥({0} : Set ℕ))) ((measurable_pi_apply
        (⟨1, by simp⟩ : ↥({1, 2} : Set ℕ))).prodMk (measurable_pi_apply
        (⟨2, by simp⟩ : ↥({1, 2} : Set ℕ))))
  let F : Bool × Bool × Bool → ℝ := fun abc ↦
    (if abc.1 = abc.2.1 then (1 : ℝ) else 0) * if abc.1 = abc.2.2 then 1 else 0
  have hprod : ∫ ω, counterexG (0, 1) ω * counterexG (0, 2) ω ∂counterexProb = 1 / 4 := by
    rw [show (fun ω : CounterexOmega ↦ counterexG (0, 1) ω * counterexG (0, 2) ω) = fun ω ↦ F
          ((ω none) 0, ((ω none) 1, (ω none) 2)) by ext ω; simp [F, counterexG, ceVal, ceInd],
      ceIntegral_map _ ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk
        (measurable_pi_apply 2))) (by rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply
          0).aemeasurable ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)).aemeasurable,
        ceSliceProb, Measure.infinitePi_map_eval _ 0, Measure.infinitePi_map_eval_prod
        (by decide : (1 : ℕ) ≠ 2)]) F (measurable_of_countable F), integral_prod F
        (Integrable.of_finite (μ := ceCoin.prod _))]
    simp_rw [integral_prod _ (Integrable.of_finite (μ := ceCoin.prod ceCoin)), ceIntegral_coin]
    norm_num [F]
  simp_rw [Pi.mul_apply]; rw [hprod]; norm_num
private lemma counterexG_swap (i j : ℕ) : counterexG (i, j) = counterexG (j, i) := by
  ext ω; simp only [counterexG_def, counterexI_def, ne_comm, eq_comm]

/-- Asymptotic cubic variance coefficient `tauSq` vanishes for the counterexample array. -/
theorem counterex_tauSq : tauSq counterexProb counterexG = 0 := by
  rw [tauSq_def, counterexG_swap 1 0, counterexG_swap 2 0, counterex_cov_01_02]; norm_num

/-- Closed-form mean `muL counterexProb counterexG n = n * (n - 1) / 2`. -/
theorem counterex_muL (n : ℕ) : muL counterexProb counterexG n = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [muL_eq counterex_assumption1 n]; simp_rw [show ∀ ω, counterexG (0, 0) ω = 0 from fun ω ↦ by
    simp [counterexG_def, counterexI_def], integral_zero, counterex_integral_offDiag]; ring

/-- Closed-form variance `sigmaLSq counterexProb counterexG n = n * (n - 1) / 2`. -/
theorem counterex_sigmaLSq (n : ℕ) : sigmaLSq counterexProb counterexG n =
    (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h00 : counterexG (0, 0) = 0 := by ext ω; simp [counterexG_def, counterexI_def]
  rw [sigmaLSq_eq_variance_sum_sq counterex_assumption1 counterex_assumption2 n, counterex_tauSq,
    h00, variance_zero, covariance_zero_left, covariance_zero_left, counterex_variance_offDiag,
    counterexG_swap 1 0, covariance_self (counterex_assumption1.measurable (0, 1)).aemeasurable,
    counterex_variance_offDiag]; ring

/-- For all `n ≥ 2`, `sigmaLSq counterexProb counterexG n > 0`. -/
theorem counterex_sigmaLSq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sigmaLSq counterexProb counterexG n := by
  rw [counterex_sigmaLSq n]; have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith

/-- Uniform deterministic lower bound `-1` on the standardized single-event loss for `n ≥ 2`. -/
theorem counterex_lower_bound {n : ℕ} (hn : 2 ≤ n) (ω : CounterexOmega) :
    (-1 : ℝ) ≤ (fixedCountTotalLoss counterexGk n 1 ω - muL counterexProb counterexG n) /
      Real.sqrt (sigmaLSq counterexProb counterexG n) := by
  let s : ℕ → ℝ := fun i ↦ if ω (some 0) i then 1 else -1
  let T : ℝ := ∑ i ∈ Finset.range n, s i
  have hterm (i j : ℕ) : counterexGk 0 (i, j) ω = (1 + s i * s j) / 2 - if i = j then 1 else 0 :=
    by rcases eq_or_ne i j with rfl | hij
       · cases h1 : ω (some 0) i <;> simp [counterexGk_def, counterexIk_def, s, h1]
       · cases h1 : ω (some 0) i <;> cases h2 : ω (some 0) j <;>
           simp [counterexGk_def, counterexIk_def, s, hij, h1, h2]
  have hdiag : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i = j then (1 : ℝ) else 0) = n :=
    (Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.sum_ite_eq (Finset.range n) i, ite_eq_left_iff.mpr (absurd hi)]).trans (by simp)
  have hmul : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, s i * s j) = T ^ 2 := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have htot : fixedCountTotalLoss counterexGk n 1 ω = ((n : ℝ) ^ 2 + T ^ 2) / 2 - (n : ℝ) := by
    rw [fixedCountTotalLoss_eq_sum_eventLoss, Finset.sum_range_one, eventLoss_def]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rw [hdiag, hmul]; ring
  have hsqrt : (n : ℝ) / 2 ≤ √(sigmaLSq counterexProb counterexG n) := Real.le_sqrt_of_sq_le
    (by rw [counterex_sigmaLSq n]; have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (counterex_sigmaLSq_pos hn)), htot, counterex_muL n]
  nlinarith [sq_nonneg T]

/-- Literal Theorem 8(a) (Section 3.2) fails without `0 < tauSq P G` (at `m = 1`). -/
theorem not_thm2_a_without_tauSq_pos :
    ¬ TendstoInDistribution (fun n ω ↦ (fixedCountTotalLoss counterexGk n 1 ω -
        (1 : ℝ) * muL counterexProb counterexG n) / Real.sqrt (sigmaLSq counterexProb counterexG n))
      atTop (id : ℝ → ℝ) (fun _ ↦ counterexProb) (gaussianReal 0 1) := by
  intro hconv
  have : NullSingletonClass ((gaussianReal 0 1).map id) :=
    Measure.map_id ▸ nullSingletonClass_gaussianReal one_ne_zero
  have hcdf := hconv.tendsto_cdf (-2); rw [Measure.map_id] at hcdf
  refine (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-2)).ne'
    (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hcdf).symm
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Measure.cdf_map counterexProb _ (((measurable_fixedCountTotalLoss
      counterex_assumption4.measurable_copy n 1).sub_const _).div_const _).aemeasurable (-2),
    show ((fun ω : CounterexOmega ↦ (fixedCountTotalLoss counterexGk n 1 ω - (1 : ℝ) * muL
        counterexProb counterexG n) / √(sigmaLSq counterexProb counterexG n)) ⁻¹' Set.Iic (-2)) =
      ∅ by ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
        not_le]; have hlb := counterex_lower_bound hn ω; rw [one_mul]; linarith,
    measureReal_empty]

/-- Literal Theorem 8(b) (Section 3.2) fails without `0 < tauSq P G` (at `t = 1`). -/
theorem not_thm2_b_without_tauSq_pos :
    ¬ TendstoInDistribution (fun n ω ↦ (totalLoss counterexGk counterexN n 1 ω -
        (counterexN 1 ω : ℝ) * muL counterexProb counterexG n) /
        Real.sqrt (sigmaLSq counterexProb counterexG n)) atTop (id : ℝ → ℝ)
      (fun _ ↦ counterexProb) (normalMixture (counterexProb.map (counterexN 1)) 0 1) := by
  have hfun : (fun n ω ↦ (totalLoss counterexGk counterexN n 1 ω - (counterexN 1 ω : ℝ) *
      muL counterexProb counterexG n) / √(sigmaLSq counterexProb counterexG n)) = fun n ω ↦
      (fixedCountTotalLoss counterexGk n 1 ω - (1 : ℝ) * muL counterexProb counterexG n) /
        √(sigmaLSq counterexProb counterexG n) := by
    ext n ω; rw [totalLoss_eq_fixedCountTotalLoss, counterexN_one]; simp
  have hmix : normalMixture (counterexProb.map (counterexN 1)) 0 1 = gaussianReal 0 1 := by
    rw [normalMixture_def, show counterexProb.map (counterexN 1) = Measure.dirac 1 by
      rw [show counterexN 1 = fun _ ↦ (1 : ℕ) from funext counterexN_one, Measure.map_const,
        measure_univ, one_smul], Measure.dirac_bind (measurable_of_countable _)]; simp
  convert not_thm2_a_without_tauSq_pos using 2

/-- Bundled witness showing literal Theorem 8(a) and 8(b) (Section 3.2) fail when `0 < tauSq
P G` is omitted. -/
theorem exists_thm2_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : NullSingletonClass P) (N : ℝ≥0 → Ω → ℕ) (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ)
      (G : ℕ × ℕ → Ω → ℝ) (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ)
      (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ), IsCountingProcess N ∧ Assumption1 P G ∧ Assumption2 P G ∧
      Assumption3 P N ∧ Assumption4 P N I Z G Iₖ Zₖ Gₖ ∧ (∀ n ≥ 2, 0 < sigmaLSq P G n) ∧
      tauSq P G = 0 ∧ ¬ TendstoInDistribution (fun n ω ↦ (fixedCountTotalLoss Gₖ n 1 ω -
        (1 : ℝ) * muL P G n) / Real.sqrt (sigmaLSq P G n)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 1) ∧ ¬ TendstoInDistribution (fun n ω ↦ (totalLoss Gₖ N n 1 ω -
        (N 1 ω : ℝ) * muL P G n) / Real.sqrt (sigmaLSq P G n)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (normalMixture (P.map (N 1)) 0 1) :=
  ⟨CounterexOmega, inferInstance, counterexProb, inferInstance, counterexProb_nullSingletonClass,
    counterexN, counterexI, counterexZ, counterexG, counterexIk, counterexZk, counterexGk,
    counterex_isCountingProcess, counterex_assumption1, counterex_assumption2,
    counterex_assumption3, counterex_assumption4, fun _ hn ↦ counterex_sigmaLSq_pos hn,
    counterex_tauSq, not_thm2_a_without_tauSq_pos, not_thm2_b_without_tauSq_pos⟩

end Counterexample

/-! ## Shared Counting Decomposition Helpers & Repaired Theorem 8 (Section 3.2) -/
section Theorem2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

private lemma aemeasurable_counting_of_assumption3 (h3 : Assumption3 P N) (t : ℝ≥0) :
    AEMeasurable (N t) P := let g := (h3.memLp t).aestronglyMeasurable.mk fun ω ↦ (N t ω : ℝ)
  ⟨fun ω ↦ Nat.floor (g ω), Nat.measurable_floor.comp
      (h3.memLp t).aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    (h3.memLp t).aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ by
      dsimp only; change (N t ω : ℝ) = g ω at hω; rw [← hω, Nat.floor_natCast]⟩
private lemma nullMeasurableSet_counting (h3 : Assumption3 P N) (t : ℝ≥0) (m : ℕ) :
    NullMeasurableSet (N t ⁻¹' {m}) P :=
  (aemeasurable_counting_of_assumption3 h3 t).nullMeasurableSet_preimage (measurableSet_singleton m)
private lemma pairwise_aedisjoint_counting (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    Pairwise fun i j ↦ AEDisjoint P (N t ⁻¹' {i}) (N t ⁻¹' {j}) := fun _ _ hij ↦
  Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj))
private lemma summable_measureReal_counting [IsProbabilityMeasure P] (h3 : Assumption3 P N)
    (t : ℝ≥0) : Summable fun m : ℕ ↦ P.real (N t ⁻¹' {m}) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using (hasSum_integral_iUnion_ae
    (nullMeasurableSet_counting h3 t) (pairwise_aedisjoint_counting P N t)
    (integrable_const (1 : ℝ)).integrableOn).summable
private lemma aemeasurable_stopped_of_countable {E : Type*} [MeasurableSpace E]
    {f : ℕ → Ω → E} (hf : ∀ m, Measurable (f m)) (h3 : Assumption3 P N) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ f (N t ω) ω) P := let hN := aemeasurable_counting_of_assumption3 h3 t
  ⟨fun ω ↦ f (hN.mk (N t) ω) ω, fun s hs ↦ (show (fun ω ↦ f (hN.mk (N t) ω) ω) ⁻¹' s =
        ⋃ m : ℕ, (hN.mk (N t) ⁻¹' {m}) ∩ (f m ⁻¹' s) by ext ω; simp) ▸
      MeasurableSet.iUnion fun m ↦ (hN.measurable_mk (measurableSet_singleton m)).inter (hf m hs),
    hN.ae_eq_mk.mono fun ω hω ↦ by dsimp only; change N t ω = hN.mk (N t) ω at hω; rw [hω]⟩
private lemma aemeasurable_totalLoss (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) : AEMeasurable (totalLoss Gₖ N n t) P :=
  (show totalLoss Gₖ N n t = fun ω ↦ fixedCountTotalLoss Gₖ n (N t ω) ω by ext ω; simp
    [totalLoss_eq_fixedCountTotalLoss]) ▸ aemeasurable_stopped_of_countable
    (fun m ↦ measurable_fixedCountTotalLoss h4.measurable_copy n m) h3 t
private lemma integral_stopped_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) (F : ℕ → (ℕ → ℝ) → E) (hF : ∀ m, Measurable (F m))
    (hbdd : ∀ m y, ‖F m y‖ ≤ 1) : ∫ ω, F (N t ω) (fun k ↦ eventLoss Gₖ n k ω) ∂P =
      ∑' m : ℕ, P.real (N t ⁻¹' {m}) • ∫ ω, F m (fun k ↦ eventLoss Gₖ n k ω) ∂P := by
  let g (m : ℕ) (ω : Ω) : E := F m fun k ↦ eventLoss Gₖ n k ω
  have hg (m : ℕ) : Measurable (g m) := (hF m).comp
    (Measurable.of_eval fun k ↦ measurable_eventLoss (h4.measurable_copy k) n)
  have hf_on : IntegrableOn (fun ω ↦ F (N t ω) fun k ↦ eventLoss Gₖ n k ω)
      (⋃ m : ℕ, N t ⁻¹' {m}) P := (Integrable.of_bound (aemeasurable_stopped_of_countable hg h3
    t).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ hbdd _ _)).integrableOn
  have hsum := hasSum_integral_iUnion_ae (nullMeasurableSet_counting h3 t)
    (pairwise_aedisjoint_counting P N t) hf_on
  rw [show (⋃ m : ℕ, N t ⁻¹' {m}) = Set.univ by ext ω; simp, Measure.restrict_univ] at hsum
  rw [← hsum.tsum_eq]; refine tsum_congr fun m ↦ ?_
  let s : Set Ω := N t ⁻¹' {m}; have hm := nullMeasurableSet_counting h3 t m
  have hind : (s.indicator fun _ ↦ (1 : ℝ)) ⟂ᵢ[P] g m := (show s.indicator (fun _ ↦ (1 : ℝ)) =
      (fun k : ℕ ↦ if k = m then (1 : ℝ) else 0) ∘ N t by ext ω; by_cases hω : N t ω = m <;>
      simp [s, Set.indicator, hω]) ▸ (h4.indepFun_counting_eventLoss n t).comp
    (measurable_of_countable _) (hF m)
  have hae : (fun ω ↦ F (N t ω) (fun k ↦ eventLoss Gₖ n k ω)) =ᵐ[P.restrict s] g m :=
    (ae_restrict_mem₀ hm).mono fun ω hω ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [g, hω]
  rw [integral_congr_ae hae, ← integral_indicator₀ hm, show s.indicator (g m) =
      (s.indicator fun _ ↦ (1 : ℝ)) • g m by ext ω; by_cases hω : ω ∈ s <;> simp
      [Set.indicator, hω], hind.integral_smul_eq_smul_integral
    (aestronglyMeasurable_const.indicator₀ hm) (hg m).aestronglyMeasurable,
    integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]

private lemma map_counting_singleton_real (h3 : Assumption3 P N) (t : ℝ≥0) (m : ℕ) :
    (P.map (N t)).real {m} = P.real (N t ⁻¹' {m}) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable
    (aemeasurable_counting_of_assumption3 h3 t) (measurableSet_singleton m)]
private lemma norm_cexp_mul_I_le (u x : ℝ) : ‖Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact (Complex.norm_exp_ofReal_mul_I _).le
private lemma normalMixture_eq_sum_measure (ν : Measure ℕ) (μ : ℝ) (σSq : ℝ≥0) : normalMixture
    ν μ σSq = Measure.sum fun m : ℕ ↦ ν {m} • gaussianReal ((m : ℝ) * μ) (m • σSq) := by
  ext s hs; rw [normalMixture_apply_eq_tsum ν μ σSq hs, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
private lemma charFun_normalMixture (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : ℝ) (σSq : ℝ≥0)
    (u : ℝ) : charFun (normalMixture ν μ σSq) u =
      ∑' m : ℕ, (ν.real {m} : ℂ) * charFun (gaussianReal ((m : ℝ) * μ) (m • σSq)) u := by
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * x * Complex.I))
      (normalMixture ν μ σSq) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ norm_cexp_mul_I_le u x)
  rw [charFun_apply_real, normalMixture_eq_sum_measure, integral_sum_measure
    (by rwa [← normalMixture_eq_sum_measure])]
  exact tsum_congr fun m ↦ by
    rw [integral_smul_measure, charFun_apply_real, Complex.real_smul, measureReal_def]

/-- **Theorem 8(a)** (Section 3.2, repaired with `0 < tauSq P G`): for every `m : ℕ`, the
standardized
fixed-count portfolio loss converges in distribution as `n → ∞` to `gaussianReal 0 (m : ℝ≥0)`. -/
theorem thm2_a [IsProbabilityMeasure P] (h1 : Assumption1 P G) (h2 : Assumption2 P G)
    (_h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (hτ : 0 < tauSq P G) (m : ℕ) :
    TendstoInDistribution (fun n ω ↦ (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) /
        Real.sqrt (sigmaLSq P G n)) atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (m : ℝ≥0)) := by
  let H (n k : ℕ) (ω : Ω) : ℝ := (eventLoss Gₖ n k ω - muL P G n) / √(sigmaLSq P G n)
  let H0 (n : ℕ) (ω : Ω) : ℝ :=
    ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) - muL P G n) / √(sigmaLSq P G n)
  have hH0 : TendstoInDistribution H0 atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    rw [tauSq_def] at hτ; convert tendstoInDistribution_sum_sq_div_sqrt_variance
      h1.jointlyExchangeable h2.jointlyDissociated h1.measurable h1.memLp (by simpa only
      [jointArrayAsympVar_def] using hτ) using 2 with n ω; simp only [H0, muL_def, sigmaLSq_def]
  refine TendstoInDistribution.of_tendsto_charFun_filter (fun n ↦ (((measurable_fixedCountTotalLoss
    h4.measurable_copy n m).sub_const _).div_const _).aemeasurable) aemeasurable_id fun u ↦ ?_
  have hcf (n : ℕ) : charFun (P.map fun ω ↦ (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) /
      √(sigmaLSq P G n)) u = charFun (P.map (H0 n)) u ^ m := by
    have hind : iIndepFun (H n) P := (h4.iIndepFun_eventLoss n).comp (fun _ x ↦ (x - muL P G n) /
      √(sigmaLSq P G n)) fun _ ↦ (measurable_id.sub_const _).div_const _
    have hid (k : ℕ) : IdentDistrib (H n k) (H0 n) P P :=
      (h4.identDistrib_eventLoss n k).comp ((measurable_id.sub_const _).div_const _)
    rw [show (fun ω ↦ (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) / √(sigmaLSq P G n)) =
          fun ω ↦ ∑ k ∈ Finset.range m, H n k ω by ext ω; simp only [H, Finset.sum_sub_distrib,
            fixedCountTotalLoss_eq_sum_eventLoss, ← Finset.sum_div, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul],
      congrArg (fun f ↦ f u) ((hind.precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
        (s := Finset.range m) fun k _ ↦ (((measurable_eventLoss (h4.measurable_copy k) n).sub_const
          _).div_const _).aemeasurable), Finset.prod_apply, Finset.prod_congr rfl fun k _ ↦ by
        rw [(hid k).map_eq], Finset.prod_const, Finset.card_range]
  rw [show charFun ((gaussianReal 0 (m : ℝ≥0)).map id) u = charFun (gaussianReal 0 1) u ^ m by
    rw [Measure.map_id, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring]
  simpa only [hcf, Measure.map_id] using (hH0.tendsto_charFun_filter u).pow m

/-- **Theorem 8(b)** (Section 3.2, repaired with `0 < tauSq P G`): for every `t : ℝ≥0`, the
standardized dynamic
total loss converges in distribution as `n → ∞` to `normalMixture (P.map (N t)) 0 1`. -/
theorem thm2_b [IsProbabilityMeasure P] (h1 : Assumption1 P G) (h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (hτ : 0 < tauSq P G) (t : ℝ≥0) :
    TendstoInDistribution (fun n ω ↦ (totalLoss Gₖ N n t ω - (N t ω : ℝ) * muL P G n) /
        Real.sqrt (sigmaLSq P G n)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (normalMixture (P.map (N t)) 0 1) := by
  have : IsProbabilityMeasure (P.map (N t)) := (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_counting_of_assumption3 h3 t)).mpr inferInstance
  let X (n m : ℕ) (ω : Ω) : ℝ :=
    (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) / √(sigmaLSq P G n)
  have hX (n m : ℕ) : Measurable (X n m) :=
    ((measurable_fixedCountTotalLoss h4.measurable_copy n m).sub_const _).div_const _
  have hY (n : ℕ) : AEMeasurable (fun ω ↦ (totalLoss Gₖ N n t ω - (N t ω : ℝ) * muL P G n) /
      √(sigmaLSq P G n)) P := ((aemeasurable_totalLoss h3 h4 n t).sub
    ((h3.memLp t).aestronglyMeasurable.aemeasurable.mul_const _)).div_const _
  refine TendstoInDistribution.of_tendsto_charFun_filter hY aemeasurable_id fun u ↦ ?_
  rw [Measure.map_id, charFun_normalMixture (P.map (N t)) 0 1 u]
  have hcf (n : ℕ) : charFun (P.map fun ω ↦ (totalLoss Gₖ N n t ω - (N t ω : ℝ) * muL P G n) /
      √(sigmaLSq P G n)) u = ∑' m : ℕ, (P.real (N t ⁻¹' {m}) : ℂ) * charFun (P.map (X n m)) u := by
    let g (x : ℝ) : ℂ := Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)
    let F (m : ℕ) (y : ℕ → ℝ) : ℂ :=
      g (((∑ k ∈ Finset.range m, y k) - (m : ℝ) * muL P G n) / √(sigmaLSq P G n))
    have hg : Continuous g := by fun_prop
    rw [charFun_apply_real, integral_map (hY n) hg.aestronglyMeasurable, show (fun ω ↦ g ((totalLoss
          Gₖ N n t ω - (N t ω : ℝ) * muL P G n) / √(sigmaLSq P G n))) = fun ω ↦ F (N t ω) fun k ↦
          eventLoss Gₖ n k ω by ext ω; simp [F, totalLoss_eq_sum_eventLoss],
      integral_stopped_eq_tsum h3 h4 n t F (fun _ ↦ hg.measurable.comp
        (((Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).sub_const _).div_const _))
        fun _ _ ↦ norm_cexp_mul_I_le _ _]
    exact tsum_congr fun m ↦ by rw [Complex.real_smul, charFun_apply_real, integral_map
      (hX n m).aemeasurable hg.aestronglyMeasurable]; congr 2; ext ω; simp [F, X,
      fixedCountTotalLoss_eq_sum_eventLoss]
  simp_rw [hcf]
  refine tendsto_tsum_of_dominated_convergence (summable_measureReal_counting h3 t) (fun m ↦ ?_)
    (Eventually.of_forall fun n m ↦ by
      have : IsProbabilityMeasure (P.map (X n m)) :=
        (Measure.isProbabilityMeasure_map_iff (hX n m).aemeasurable).mpr inferInstance
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right measureReal_nonneg (norm_charFun_le_one u))
  rw [map_counting_singleton_real h3 t m, mul_zero, nsmul_eq_mul, mul_one]
  simpa only [Measure.map_id] using tendsto_const_nhds.mul
    ((thm2_a h1 h2 h3 h4 hτ m).tendsto_charFun_filter u)

/-! ## Remark 9 (Section 3.2): Uniform Kolmogorov Approximation by Normal Mixture -/

private lemma cdf_gaussianReal_linear {m : ℕ} (hm : m ≠ 0) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : ℝ) : cdf (gaussianReal ((m : ℝ) * μ) (m • v)) x =
      cdf (gaussianReal 0 (m : ℝ≥0)) ((x - (m : ℝ) * μ) / Real.sqrt (v : ℝ)) := by
  have hm_nn : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hv' : m • v ≠ 0 := by simpa [smul_eq_mul] using mul_ne_zero hm_nn hv
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv' x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hm_nn]
  congr 1; simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, sub_zero]
  rw [Real.sqrt_mul (Nat.cast_nonneg m), div_div, mul_comm (Real.sqrt (v : ℝ)) (Real.sqrt m)]
private lemma measureReal_totalLoss_le_eq_tsum [IsProbabilityMeasure P]
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    P.real {ω | totalLoss Gₖ N n t ω ≤ x} =
      ∑' m : ℕ, P.real (N t ⁻¹' {m}) * P.real {ω | fixedCountTotalLoss Gₖ n m ω ≤ x} := by
  let F (m : ℕ) (y : ℕ → ℝ) : ℝ := if ∑ k ∈ Finset.range m, y k ≤ x then 1 else 0
  have hP (s : Set Ω) (hs : NullMeasurableSet s P) (f : Ω → ℝ)
      (hf : s.indicator (fun _ ↦ 1) = f) : P.real s = ∫ ω, f ω ∂P := by
    rw [← hf, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [hP {ω | totalLoss Gₖ N n t ω ≤ x} ((aemeasurable_totalLoss h3 h4 n
      t).nullMeasurableSet_preimage measurableSet_Iic) (fun ω ↦ F (N t ω) fun k ↦
      eventLoss Gₖ n k ω) (by ext ω; dsimp [F]; simp [Set.indicator,
      totalLoss_eq_sum_eventLoss]), integral_stopped_eq_tsum h3 h4 n t F (fun _ ↦
      Measurable.ite ((Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
      measurableSet_Iic) measurable_const measurable_const) fun _ _ ↦ by
      dsimp [F]; split_ifs <;> norm_num]
  exact tsum_congr fun m ↦ by rw [smul_eq_mul, hP {ω | fixedCountTotalLoss Gₖ n m ω ≤ x}
    ((measurable_fixedCountTotalLoss h4.measurable_copy n m) measurableSet_Iic).nullMeasurableSet
    (fun ω ↦ F m fun k ↦ eventLoss Gₖ n k ω) (by ext ω; dsimp [F]; simp [Set.indicator,
    fixedCountTotalLoss_eq_sum_eventLoss])]

/-- **Remark 9** (Section 3.2): under `Assumption1`–`Assumption4` and `0 < tauSq P G`, for
every `t : ℝ≥0` the
distribution function of `totalLoss Gₖ N n t` converges uniformly in Kolmogorov distance as `n → ∞`
to that of `normalMixture (P.map (N t)) (muL P G n) (sigmaLSq P G n).toNNReal`. -/
theorem rmk2_normalMixture_cdf_approx [IsProbabilityMeasure P]
    (h1 : Assumption1 P G) (h2 : Assumption2 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (hτ : 0 < tauSq P G) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | totalLoss Gₖ N n t ω ≤ x} -
        cdf (normalMixture (P.map (N t)) (muL P G n) (sigmaLSq P G n).toNNReal) x|))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map (N t)) := (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_counting_of_assumption3 h3 t)).mpr inferInstance
  let Z (n m : ℕ) (ω : Ω) : ℝ :=
    (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) / √(sigmaLSq P G n)
  let d (n m : ℕ) : ℝ := if m = 0 then 0 else
    sSup (Set.range fun y : ℝ ↦ |P.real {ω | Z n m ω ≤ y} - cdf (gaussianReal 0 (m : ℝ≥0)) y|)
  have hd_mem (n m : ℕ) : d n m ∈ Set.Icc 0 1 := by
    dsimp [d]; split_ifs; · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨Real.sSup_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ abs_nonneg _, csSup_le (Set.range_nonempty _)
      fun _ ⟨y, hy⟩ ↦ ?_⟩
    let S : Set Ω := {ω | Z n m ω ≤ y}; have hS0 : 0 ≤ P.real S := measureReal_nonneg
    have hS1 : P.real S ≤ 1 := measureReal_le_one; rw [← hy, abs_sub_le_iff]
    exact ⟨by linarith [cdf_nonneg (gaussianReal 0 (m : ℝ≥0)) y],
      by linarith [cdf_le_one (gaussianReal 0 (m : ℝ≥0)) y]⟩
  have hprob := summable_measureReal_counting h3 t
  have hs_mul (f : ℕ → ℝ) (hf : ∀ m, f m ∈ Set.Icc 0 1) : Summable fun m ↦ P.real (N t ⁻¹' {m}) *
      f m := hprob.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (hf m).1) fun m ↦
    mul_le_of_le_one_right measureReal_nonneg (hf m).2
  have hsig : ∀ᶠ n in atTop, 0 < sigmaLSq P G n := by
    rw [tauSq_def] at hτ
    simpa only [sigmaLSq_def] using eventually_pos_variance_sum_sq_of_jointArrayAsympVar_pos
      h1.jointlyExchangeable h2.jointlyDissociated h1.measurable h1.memLp
      (by simpa only [jointArrayAsympVar_def] using hτ)
  have hle_sum : ∀ᶠ n in atTop, sSup (Set.range fun x : ℝ ↦ |P.real {ω | totalLoss Gₖ N n t ω ≤ x} -
        cdf (normalMixture (P.map (N t)) (muL P G n) (sigmaLSq P G n).toNNReal) x|) ≤
      ∑' m : ℕ, P.real (N t ⁻¹' {m}) * d n m := by
    filter_upwards [hsig] with n hn
    refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_; rw [← hx]; dsimp only
    rw [measureReal_totalLoss_le_eq_tsum h3 h4 n t x, cdf_normalMixture_eq_tsum]
    simp_rw [map_counting_singleton_real h3 t]
    have hsum1 := hs_mul (fun m ↦ P.real {ω | fixedCountTotalLoss Gₖ n m ω ≤ x})
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    have hsum2 := hs_mul (fun m ↦ cdf (gaussianReal ((m : ℝ) * muL P G n)
      (m • (sigmaLSq P G n).toNNReal)) x) fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    rw [← hsum1.tsum_sub hsum2]
    refine (norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm).trans (Summable.tsum_le_tsum
      (fun m ↦ ?_) (hsum1.sub hsum2).norm (hs_mul (d n) (hd_mem n)))
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rcases eq_or_ne m 0 with rfl | hm
    · rw [show P.real {ω | fixedCountTotalLoss Gₖ n 0 ω ≤ x} = if 0 ≤ x then 1 else 0 by
          by_cases hx0 : 0 ≤ x <;> simp [fixedCountTotalLoss_eq_sum_eventLoss, hx0], Nat.cast_zero,
        zero_mul, zero_smul, TauCeti.Probability.cdf_gaussianReal_zero, sub_self,
          abs_zero]; simp [d]
    · let y := (x - (m : ℝ) * muL P G n) / Real.sqrt (sigmaLSq P G n)
      rw [show {ω : Ω | fixedCountTotalLoss Gₖ n m ω ≤ x} = {ω : Ω | Z n m ω ≤ y} by
          ext ω; simp only [Z, y, Set.mem_ofPred_eq, div_le_div_iff_of_pos_right
            (Real.sqrt_pos.mpr hn)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
        cdf_gaussianReal_linear hm (muL P G n) (by simpa [ne_eq, Real.toNNReal_eq_zero]
          using hn.not_ge) x, Real.coe_toNNReal _ hn.le, show d n m = sSup (Set.range fun y : ℝ ↦
          |P.real {ω | Z n m ω ≤ y} - cdf (gaussianReal 0 (m : ℝ≥0)) y|) by simp [d, hm]]
      exact le_csSup (bddAbove_range_abs_sub_of_Icc (fun _ ↦ ⟨measureReal_nonneg,
        measureReal_le_one⟩) fun z ↦ (isCdf_cdf _).mem_Icc z) ⟨y, rfl⟩
  have hterm (m : ℕ) : Tendsto (fun n : ℕ ↦ P.real (N t ⁻¹' {m}) * d n m) atTop (𝓝 0) := by
    rcases eq_or_ne m 0 with rfl | hm; · simp [d]
    have hX (n : ℕ) : AEMeasurable (Z n m) P := (((measurable_fixedCountTotalLoss
      h4.measurable_copy n m).sub_const _).div_const _).aemeasurable
    have hc := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (Nat.cast_ne_zero.mpr hm) hX (HasLaw.id (μ := gaussianReal 0 (m : ℝ≥0)))).mp
      (thm2_a h1 h2 h3 h4 hτ m)
    simpa only [mul_zero] using tendsto_const_nhds.mul (hc.congr fun n ↦ by simp [d, hm])
  have hbound : ∀ᶠ n in atTop, ∀ m : ℕ, ‖P.real (N t ⁻¹' {m}) * d n m‖ ≤ P.real (N t ⁻¹' {m}) :=
    Eventually.of_forall fun n m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (hd_mem n m).1]
      exact mul_le_of_le_one_right measureReal_nonneg (hd_mem n m).2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸
    abs_nonneg _) hle_sum (by simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hprob hterm hbound)

end Theorem2
end Papers.arxiv_2504_06287
