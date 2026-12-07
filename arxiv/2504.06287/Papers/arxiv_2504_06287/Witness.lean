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

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2504_06287.Defs

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2504_06287.Examples
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Count
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Unconditional Non-Vacuity Witness for the Collective Risk Model

Constructs an explicit atomless (`NullSingletonClass`) probability space `(Ω, P)` supporting a
rate-`1` homogeneous Poisson claim-count process `N` and column-driven `Bernoulli(1/2)` risk
arrays simultaneously satisfying `IsCountingProcess`, `IsHomogeneousPoissonProcess`,
`Assumption1`–`Assumption4`, `0 < tauSq P G`, `0 < sigmaLSq P G n`, `0 < sigmaSSq P Gₖ N n t`,
and `N(t) → ∞` almost surely.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section NonVacuousWitness

private noncomputable def witnessCoinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℕ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp0, hp1⟩

private lemma witnessCoinMeasure_singleton_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    witnessCoinMeasure p hp0 hp1 {1} = ENNReal.ofReal p := by
  rw [witnessCoinMeasure, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1)
    rfl (by simp)]
  have hnn : unitInterval.toNNReal ⟨p, hp0, hp1⟩ = Real.toNNReal p := by ext; simp [hp0]
  rw [hnn, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp0]

private lemma witness_iIndepFun_comp_mp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Y : ∀ i, Ω → β i} (hY : iIndepFun Y P) (hYm : ∀ i, Measurable (Y i))
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    iIndepFun (fun i ω' ↦ Y i (f ω')) P' := by
  classical
  rw [iIndepFun_iff] at hY ⊢; intro S s hs
  choose t₀ ht₀ hteq₀ using fun i (hi : i ∈ S) ↦ MeasurableSpace.measurableSet_comap.mp (hs i hi)
  let t : ∀ i, Set (β i) := fun i ↦ if hi : i ∈ S then t₀ i hi else Set.univ
  have ht : ∀ i, MeasurableSet (t i) := fun i ↦ by
    dsimp only [t]; split_ifs with hi; exacts [ht₀ i hi, MeasurableSet.univ]
  have hteq : ∀ i ∈ S, (fun ω' ↦ Y i (f ω')) ⁻¹' t i = s i := fun i hi ↦ by
    dsimp only [t]; split_ifs; exact hteq₀ i hi
  have hmset : ∀ i, MeasurableSet (Y i ⁻¹' t i) := fun i ↦ (ht i).preimage (hYm i)
  have hpre : (⋂ i ∈ S, s i) = f ⁻¹' (⋂ i ∈ S, Y i ⁻¹' t i) := by
    ext ω'; simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₂_congr fun i hi ↦ by rw [← hteq i hi]; rfl
  have hinter : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' t i) :=
    MeasurableSet.biInter S.countable_toSet fun i _ ↦ hmset i
  rw [hpre, hf.measure_preimage hinter.nullMeasurableSet, hY S (fun i _ ↦ ⟨t i, ht i, rfl⟩)]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [← hteq i hi]; exact (hf.measure_preimage (hmset i).nullMeasurableSet).symm

private lemma witness_ae_renewalCountNat_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, TauCeti.Probability.renewalCountNat E 0 ω = 0 := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_law,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law 0)] with ω htop hpos
  exact (TauCeti.Probability.renewalCountNat_eq_iff htop).mpr
    ⟨by simp [TauCeti.Probability.arrival_zero],
      by simpa [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero] using hpos⟩

private abbrev WitnessOmega : Type := (ℕ → ℝ≥0) × (Option ℕ → ℕ → ℕ)

private noncomputable def witnessExpProb : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1
private lemma witnessExpProb_def :
    witnessExpProb = Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1 := rfl

private noncomputable def witnessCoin : Measure ℕ :=
  witnessCoinMeasure (1 / 2) (by norm_num) (by norm_num)
private lemma witnessCoin_def :
    witnessCoin = witnessCoinMeasure (1 / 2) (by norm_num) (by norm_num) := rfl

private noncomputable def witnessArrayProb : Measure (Option ℕ → ℕ → ℕ) :=
  Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin
private lemma witnessArrayProb_def :
    witnessArrayProb =
      Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin := rfl

private instance : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
private instance : IsProbabilityMeasure witnessExpProb := by
  rw [witnessExpProb_def]; infer_instance
private instance : IsProbabilityMeasure witnessCoin := by
  rw [witnessCoin_def, witnessCoinMeasure]; infer_instance
private instance : IsProbabilityMeasure witnessArrayProb := by
  rw [witnessArrayProb_def]; infer_instance

private noncomputable def witnessProb : Measure WitnessOmega := witnessExpProb.prod witnessArrayProb
private lemma witnessProb_def : witnessProb = witnessExpProb.prod witnessArrayProb := rfl
private instance : IsProbabilityMeasure witnessProb := by rw [witnessProb_def]; infer_instance

attribute [local irreducible] witnessExpProb witnessCoin witnessArrayProb witnessProb

private lemma witnessProb_nullSingletonClass : NullSingletonClass witnessProb := by
  have hExp1 : NullSingletonClass (TauCeti.Probability.nnrealExpMeasure 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.nnrealExpMeasure_def 1,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton x)]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [show Real.toNNReal ⁻¹' {0} = Set.Iic (0 : ℝ) by ext y; simp [Real.toNNReal_eq_zero]]
      have hae := TauCeti.Probability.ae_pos_expMeasure 1
      rw [ae_iff] at hae; convert hae using 2; ext y; simp
    · have hpre : Real.toNNReal ⁻¹' {x} = {(x : ℝ)} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Real.toNNReal_coe⟩
        rw [← h, Real.coe_toNNReal y (le_of_not_ge fun hy ↦ hx (by
          have := Real.toNNReal_of_nonpos hy; rw [this] at h; exact h.symm))]
      rw [hpre, measure_singleton]⟩
  have hExp : NullSingletonClass witnessExpProb := ⟨fun x ↦ le_antisymm (by
    calc witnessExpProb {x}
        ≤ witnessExpProb.map (Function.eval 0) {x 0} := by
          rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (x 0))]
          exact measure_mono fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl
      _ = TauCeti.Probability.nnrealExpMeasure 1 {x 0} :=
          by rw [witnessExpProb_def, Measure.infinitePi_map_eval]
      _ = 0 := hExp1.measure_singleton (x 0)) bot_le⟩
  refine ⟨fun x ↦ le_antisymm ?_ bot_le⟩
  calc witnessProb {x}
      ≤ witnessProb ({x.1} ×ˢ Set.univ) :=
        measure_mono fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact ⟨rfl, trivial⟩
    _ = witnessExpProb {x.1} * witnessArrayProb Set.univ := by
        rw [witnessProb_def, Measure.prod_prod]
    _ = 0 := by simp [hExp.measure_singleton x.1]

private noncomputable def witnessN (t : ℝ≥0) (ω : WitnessOmega) : ℕ :=
  poissonRenewalCount (fun n (ω' : WitnessOmega) ↦ ω'.1 n) t ω

private def witnessBit (x : Option ℕ) (j : ℕ) (ω : WitnessOmega) : ℕ :=
  if ω.2 x j = 1 then 1 else 0

private def witnessI (p : ℕ × ℕ) (ω : WitnessOmega) : ℕ := witnessBit none p.2 ω
private def witnessZ (_p : ℕ × ℕ) (_ω : WitnessOmega) : ℝ := 1
private noncomputable def witnessG (p : ℕ × ℕ) (ω : WitnessOmega) : ℝ :=
  actualLoss witnessI witnessZ p ω
private def witnessIk (k : ℕ) (p : ℕ × ℕ) (ω : WitnessOmega) : ℕ := witnessBit (some k) p.2 ω
private def witnessZk (_k : ℕ) (_p : ℕ × ℕ) (_ω : WitnessOmega) : ℝ := 1
private noncomputable def witnessGk (k : ℕ) : ℕ × ℕ → WitnessOmega → ℝ :=
  actualLoss (witnessIk k) (witnessZk k)

private lemma witness_mp_snd :
    MeasurePreserving (Prod.snd : WitnessOmega → Option ℕ → ℕ → ℕ)
      witnessProb witnessArrayProb :=
  ⟨measurable_snd, by rw [witnessProb_def, Measure.map_snd_prod]; simp⟩

private lemma witness_mp_bit (x : Option ℕ) (j : ℕ) :
    MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x j) witnessProb witnessCoin := by
  have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x j) witnessArrayProb witnessCoin := by
    rw [witnessArrayProb_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ witnessCoin) j).comp
      (measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x)
  exact h1.comp witness_mp_snd

private lemma witness_mp_exp (n : ℕ) :
    MeasurePreserving (fun ω : WitnessOmega ↦ ω.1 n)
      witnessProb (TauCeti.Probability.nnrealExpMeasure 1) := by
  have h1 : MeasurePreserving (fun u : ℕ → ℝ≥0 ↦ u n)
      witnessExpProb (TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [witnessExpProb_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) n
  exact h1.comp ⟨measurable_fst, by rw [witnessProb_def, Measure.map_fst_prod]; simp⟩

private lemma witness_bit_measurable (x : Option ℕ) (j : ℕ) :
    Measurable (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) :=
  measurable_from_nat.comp ((measurable_of_countable (fun m : ℕ ↦ if m =
    1 then (1 : ℕ) else 0)).comp
    (witness_mp_bit x j).measurable)

private lemma witness_bit_map (x : Option ℕ) (j : ℕ) :
    witnessProb.map (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) =
      witnessCoin.map (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) := by
  have hfun : (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) =
      (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) ∘ fun ω : WitnessOmega ↦ ω.2 x j := by
    ext ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]
  rw [hfun, ← Measure.map_map (measurable_of_countable _) (witness_mp_bit x j).measurable,
    (witness_mp_bit x j).map_eq]

private lemma witness_bit_indep (x : Option ℕ) :
    iIndepFun (fun j (ω : WitnessOmega) ↦ (witnessBit x j ω : ℝ)) witnessProb := by
  have hmp : MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x)
      witnessProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
    have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x)
        witnessArrayProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
      rw [witnessArrayProb_def]
      exact measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x
    exact h1.comp witness_mp_snd
  have h1 := (witness_iIndepFun_comp_mp
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ witnessCoin))
    (fun _ ↦ measurable_pi_apply _) hmp).comp (fun _ (m : ℕ) ↦ if m = 1 then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)
  convert h1 using 1
  ext j ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]

private lemma witness_bit_memLp (x : Option ℕ) (j : ℕ) :
    MemLp (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) 2 witnessProb :=
  MemLp.of_bound (witness_bit_measurable x j).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ by by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h])

private lemma witness_bit_variance (x : Option ℕ) (j : ℕ) :
    Var[fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ); witnessProb] = 1 / 4 := by
  have hint : ∫ ω : WitnessOmega, (witnessBit x j ω : ℝ) ∂witnessProb = 1 / 2 := by
    change ∫ ω : WitnessOmega, id (witnessBit x j ω : ℝ) ∂witnessProb = 1 / 2
    rw [← integral_map (witness_bit_measurable x j).aemeasurable aestronglyMeasurable_id,
      witness_bit_map x j,
      integral_map (measurable_of_countable _).aemeasurable aestronglyMeasurable_id]
    have hind : (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) =
        ({1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) := by ext m; simp [Set.indicator]
    simp only [id_eq, hind]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton 1), smul_eq_mul, mul_one,
      measureReal_def, witnessCoin_def, witnessCoinMeasure_singleton_one]
    norm_num
  rw [variance_eq_sub (witness_bit_memLp x j)]
  have hsq : (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ) ^ 2) =
      fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ) := by
    ext ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]
  simp only [Pi.pow_apply, hsq, hint]; norm_num

private lemma witness_interarrival_indep :
    iIndepFun (fun n (ω : WitnessOmega) ↦ ω.1 n) witnessProb := by
  have h1 : iIndepFun (fun n (u : ℕ → ℝ≥0) ↦ u n) witnessExpProb := by
    rw [witnessExpProb_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)
  exact witness_iIndepFun_comp_mp h1 (fun _ ↦ measurable_pi_apply _)
    ⟨measurable_fst, by rw [witnessProb_def, Measure.map_fst_prod]; simp⟩

private lemma witness_interarrival_law (n : ℕ) :
    HasLaw (fun ω : WitnessOmega ↦ (ω.1 n : ℝ)) (expMeasure 1) witnessProb := by
  refine ⟨(NNReal.continuous_coe.measurable.comp (witness_mp_exp n).measurable).aemeasurable, ?_⟩
  have hfun : (fun ω : WitnessOmega ↦ (ω.1 n : ℝ)) =
      NNReal.toReal ∘ fun ω : WitnessOmega ↦ ω.1 n := rfl
  have hcongr : Measure.map (NNReal.toReal ∘ Real.toNNReal) (expMeasure 1) =
      Measure.map id (expMeasure 1) :=
    Measure.map_congr ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦
      Real.coe_toNNReal x hx.le)
  rw [hfun, ← Measure.map_map NNReal.continuous_coe.measurable (witness_mp_exp n).measurable,
    (witness_mp_exp n).map_eq, TauCeti.Probability.nnrealExpMeasure_def 1,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal,
    hcongr, Measure.map_id]

private lemma witness_assumption1_2 :
    Assumption1 witnessProb witnessG ∧ Assumption2 witnessProb witnessG := by
  have hG_eq : ∀ p ω, witnessG p ω = (witnessBit none p.2 ω : ℝ) := fun p ω ↦ by
    simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hex := exa2_b measurable_id (fun _ hx ↦ hx) (witness_bit_measurable none)
    (fun j ω ↦ Nat.cast_nonneg _) (witness_bit_indep none) fun j ↦
    ⟨(witness_bit_measurable none j).aemeasurable, (witness_bit_measurable none 0).aemeasurable,
      (witness_bit_map none j).trans (witness_bit_map none 0).symm⟩
  have hG_com : witnessG = comonotonicLossExpenditures id
      (fun j (ω : WitnessOmega) ↦ (witnessBit none j ω : ℝ)) := by
    ext p ω; rw [hG_eq p ω, comonotonicLossExpenditures_apply]; rfl
  rw [hG_com]
  exact ⟨(assumption1_def _ _).mpr ⟨hex.2.1, hex.1.measurable, fun p ↦
    (witness_bit_memLp none p.2).ae_eq
      (ae_of_all _ fun ω ↦ (comonotonicLossExpenditures_apply _ _ _ _).symm)⟩,
    (assumption2_def _ _).mpr hex.2.2⟩

private lemma witness_triple_slice_eq (u : ℕ → ℕ) (I : ℕ × ℕ → ℕ) (Z G : ℕ × ℕ → ℝ)
    (hI : ∀ p, I p = if u p.2 = 1 then 1 else 0) (hZ : ∀ p, Z p = 1)
    (hG : ∀ p, G p = (I p : ℝ) * Z p) :
    (fun p ↦ if u p.2 = 1 then (1 : ℝ) else 0, fun p ↦ if u p.2 = 1 then (1 : ℕ) else 0,
      fun _ ↦ (1 : ℝ)) = (G, I, Z) := by
  refine Prod.ext (funext fun p ↦ ?_)
    (Prod.ext (funext fun p ↦ (hI p).symm) (funext fun p ↦ (hZ p).symm))
  simp only [hG p, hI p, hZ p, mul_one]; rw [apply_ite Nat.cast]; norm_num

private lemma witness_assumption4 :
    Assumption4 witnessProb witnessN witnessI witnessZ witnessG
      witnessIk witnessZk witnessGk := by
  have hI_m : ∀ x (p : ℕ × ℕ), Measurable (fun ω : WitnessOmega ↦ witnessBit x p.2 ω) :=
    fun x p ↦ (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℕ) else 0)).comp
      (witness_mp_bit x p.2).measurable
  have hI_01 : ∀ x (p : ℕ × ℕ) ω, witnessBit x p.2 ω = 0 ∨ witnessBit x p.2 ω = 1 :=
    fun x p ω ↦ by by_cases h : ω.2 x p.2 = 1 <;> simp [witnessBit, h]
  have hZ : IsLossExpenditures witnessZ :=
    (isLossExpenditures_def _).mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ zero_le_one⟩
  let tripleOfSlice (u : ℕ → ℕ) : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) :=
    (fun p ↦ if u p.2 = 1 then 1 else 0, fun p ↦ if u p.2 = 1 then 1 else 0, fun _ ↦ 1)
  have htriple_m : Measurable tripleOfSlice :=
    (Measurable.of_eval fun p : ℕ × ℕ ↦
      (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply p.2)).prodMk
    ((Measurable.of_eval fun p : ℕ × ℕ ↦
      (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℕ) else 0)).comp
        (measurable_pi_apply p.2)).prodMk
      (Measurable.of_eval fun _ : ℕ × ℕ ↦ measurable_const))
  have hslice_mp : ∀ x : Option ℕ, MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x)
      witnessProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := fun x ↦ by
    have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x)
        witnessArrayProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
      rw [witnessArrayProb_def]
      exact measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x
    exact h1.comp witness_mp_snd
  have hslice_law : ∀ x : Option ℕ, HasLaw (fun ω : WitnessOmega ↦ ω.2 x)
      (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) witnessProb := fun x ↦
    ⟨(hslice_mp x).measurable.aemeasurable, (hslice_mp x).map_eq⟩
  have hident : ∀ k : ℕ, IdentDistrib
      (fun ω : WitnessOmega ↦
        (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      (fun ω : WitnessOmega ↦
        (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω))
      witnessProb witnessProb := fun k ↦ by
    have hcomp := ((hslice_law (some k)).identDistrib (hslice_law none)).comp htriple_m
    have hL : (tripleOfSlice ∘ fun ω : WitnessOmega ↦ ω.2 (some k)) =
        fun ω ↦ (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω) :=
      funext fun ω ↦ witness_triple_slice_eq (ω.2 (some k)) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)
    have hR : (tripleOfSlice ∘ fun ω : WitnessOmega ↦ ω.2 none) =
        fun ω ↦ (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω) :=
      funext fun ω ↦ witness_triple_slice_eq (ω.2 none) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)
    rwa [hL, hR] at hcomp
  have hN_ind : IndepFun (fun ω t ↦ witnessN t ω)
      (fun ω (x : Option ℕ) ↦ match x with
        | none => (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω)
        | some k => (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      witnessProb := by
    let φ₁ : (ℕ → ℝ≥0) → ℝ≥0 → ℕ := fun u t ↦
      poissonRenewalCount (fun n (w : ℕ → ℝ≥0) ↦ w n) t u
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun t ↦
      (TauCeti.Probability.measurable_renewalCountNat measurable_pi_apply t).sub
        (TauCeti.Probability.measurable_renewalCountNat measurable_pi_apply 0)
    let φ₂ : (Option ℕ → ℕ → ℕ) → Option ℕ →
        (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) := fun v x ↦ tripleOfSlice (v x)
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun x ↦ htriple_m.comp (measurable_pi_apply x)
    have hprod : IndepFun (fun ω : WitnessOmega ↦ φ₁ ω.1)
        (fun ω : WitnessOmega ↦ φ₂ ω.2) witnessProb := by
      rw [witnessProb_def]; exact ProbabilityTheory.indepFun_prod hφ₁ hφ₂
    refine hprod.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · ext t; dsimp only [φ₁, witnessN]; rw [poissonRenewalCount_apply, poissonRenewalCount_apply]
      rw [TauCeti.Probability.renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) Prod.fst t ω,
        TauCeti.Probability.renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) Prod.fst 0 ω]
    · refine funext fun x ↦ ?_
      rcases x with _ | k
      · exact witness_triple_slice_eq (ω.2 none) _ _ _
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)
      · exact witness_triple_slice_eq (ω.2 (some k)) _ _ _
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)
  have harr_ind : iIndepFun
      (fun (x : Option ℕ) (ω : WitnessOmega) ↦ match x with
        | none => (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω)
        | some k => (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      witnessProb := by
    have hev0 : iIndepFun (fun (x : Option ℕ) (v : Option ℕ → ℕ → ℕ) ↦ v x) witnessArrayProb := by
      rw [witnessArrayProb_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin)
    have hev := (witness_iIndepFun_comp_mp hev0 (fun _ ↦ measurable_pi_apply _)
      witness_mp_snd).comp (fun _ ↦ tripleOfSlice) (fun _ ↦ htriple_m)
    convert hev using 1
    refine funext fun x ↦ funext fun ω ↦ ?_
    rcases x with _ | k
    · exact (witness_triple_slice_eq (ω.2 none) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)).symm
    · exact (witness_triple_slice_eq (ω.2 (some k)) _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)).symm
  exact Assumption4.mk' ((isLossIndicators_def _).mpr ⟨hI_m none, hI_01 none⟩) hZ (fun _ _ ↦ rfl)
    (fun k ↦ (isLossIndicators_def _).mpr ⟨hI_m (some k), hI_01 (some k)⟩) (fun _ ↦ hZ)
    (fun _ _ _ ↦ rfl) hident hN_ind harr_ind

private lemma witness_tauSq_pos : 0 < tauSq witnessProb witnessG := by
  have hG_eq : ∀ i j : ℕ, witnessG (i, j) = fun ω ↦ (witnessBit none j ω : ℝ) := fun i j ↦ by
    ext ω; simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hmem := witness_bit_memLp none
  have hind : ∀ i j : ℕ, i ≠ j →
      cov[fun ω : WitnessOmega ↦ (witnessBit none i ω : ℝ),
        fun ω : WitnessOmega ↦ (witnessBit none j ω : ℝ); witnessProb] = 0 :=
    fun i j hij ↦ ((witness_bit_indep none).indepFun hij).covariance_eq_zero (hmem i) (hmem j)
  rw [tauSq_def, hG_eq 0 1, hG_eq 0 2, hG_eq 1 0, hG_eq 2 0, hind 1 2 (by decide),
    hind 1 0 (by decide), hind 0 2 (by decide),
    covariance_self (hmem 0).aestronglyMeasurable.aemeasurable, witness_bit_variance none 0]
  norm_num

private lemma witness_sigmaLSq_pos {n : ℕ} (hn : n ≥ 1) :
    0 < sigmaLSq witnessProb witnessG n := by
  have hG_eq : ∀ p ω, witnessG p ω = (witnessBit none p.2 ω : ℝ) := fun p ω ↦ by
    simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hval : sigmaLSq witnessProb witnessG n = (n : ℝ) ^ 3 / 4 := by
    rw [sigmaLSq_def, show (fun ω : WitnessOmega ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        witnessG (i, j) ω) = fun ω : WitnessOmega ↦ (n : ℝ) *
        (∑ j ∈ Finset.range n, fun ω' : WitnessOmega ↦ (witnessBit none j ω' : ℝ)) ω by
      ext ω; simp [hG_eq, Finset.sum_const, nsmul_eq_mul], variance_const_mul,
      IndepFun.variance_sum (fun j _ ↦ witness_bit_memLp none j)
        (fun i _ j _ hij ↦ (witness_bit_indep none).indepFun hij)]
    simp_rw [witness_bit_variance none, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hval]; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

/-- **Unconditional non-vacuity witness**: constructs an explicit atomless (`NullSingletonClass`)
probability space `(Ω, P)` with a rate-`1` homogeneous Poisson process `N`, `Bernoulli(1/2)`
column-driven indicator arrays `I`, unit expenditures `Z ≡ 1`, and losses `G = I * Z`
simultaneously satisfying `IsProbabilityMeasure P`, `NullSingletonClass P`,
`IsCountingProcess N`, `IsHomogeneousPoissonProcess P N 1`, `Assumption1 P G`,
`Assumption2 P G`, `Assumption3 P N`, `Assumption4 P N I Z G Iₖ Zₖ Gₖ`, `0 < tauSq P G`,
`∀ n ≥ 1, 0 < sigmaLSq P G n`, `∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq P Gₖ N n t`, and
`∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop`. -/
theorem exists_collective_risk_model_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ)
      (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
      (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ NullSingletonClass P ∧ IsCountingProcess N ∧
      IsHomogeneousPoissonProcess P N 1 ∧ Assumption1 P G ∧ Assumption2 P G ∧
      Assumption3 P N ∧ Assumption4 P N I Z G Iₖ Zₖ Gₖ ∧ 0 < tauSq P G ∧
      (∀ n ≥ 1, 0 < sigmaLSq P G n) ∧ (∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq P Gₖ N n t) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop) := by
  have hE_meas : ∀ n, Measurable (fun ω : WitnessOmega ↦ ω.1 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hN := exa3_b_of_expMeasure zero_lt_one hE_meas
    witness_interarrival_indep witness_interarrival_law
  change IsCountingProcess witnessN ∧ IsHomogeneousPoissonProcess witnessProb witnessN 1 ∧
    Assumption3 witnessProb witnessN ∧
    (∀ᵐ ω ∂witnessProb, Tendsto (fun t : ℝ≥0 ↦ (witnessN t ω : ℝ) / (t : ℝ)) atTop (𝓝 (1 : ℝ))) ∧
    (∀ᵐ ω ∂witnessProb, Tendsto (fun t : ℝ≥0 ↦ witnessN t ω) atTop atTop) at hN
  have h12 := witness_assumption1_2
  have h4 := witness_assumption4
  have hsigS : ∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq witnessProb witnessGk witnessN n t := by
    intro n hn t ht
    rw [sigmaSSq_eq h12.1 hN.2.2.1 h4 n t]
    have hterm1 : 0 ≤ sigmaNSq witnessProb witnessN t * (muL witnessProb witnessG n) ^ 2 :=
      mul_nonneg (sigmaNSq_nonneg _ _ _) (sq_nonneg _)
    have hmuN : muN witnessProb witnessN t = (t : ℝ) := by
      rw [muN_def]
      have hae : (fun ω : WitnessOmega ↦ (witnessN t ω : ℝ)) =ᵐ[witnessProb]
          fun ω ↦ (TauCeti.Probability.renewalCountNat (fun n ω' ↦ ω'.1 n) t ω : ℝ) :=
        (witness_ae_renewalCountNat_zero (r := 1)
          witness_interarrival_indep witness_interarrival_law).mono
          fun ω hω ↦ by dsimp only [witnessN]; rw [poissonRenewalCount_apply, hω, Nat.sub_zero]
      rw [integral_congr_ae hae,
        TauCeti.Probability.integral_renewalCountNat_of_expMeasure (r := 1)
          witness_interarrival_indep witness_interarrival_law t]
      simp
    have hterm2 : 0 < muN witnessProb witnessN t * sigmaLSq witnessProb witnessG n := by
      rw [hmuN]; exact mul_pos (NNReal.coe_pos.mpr ht) (witness_sigmaLSq_pos hn)
    linarith
  exact ⟨WitnessOmega, inferInstance, witnessProb, witnessN, witnessI, witnessZ, witnessG,
    witnessIk, witnessZk, witnessGk, inferInstance, witnessProb_nullSingletonClass,
    hN.1, hN.2.1, h12.1, h12.2, hN.2.2.1, h4, witness_tauSq_pos,
    fun _ hn ↦ witness_sigmaLSq_pos hn, hsigS, hN.2.2.2.2⟩

end NonVacuousWitness

end Papers.arxiv_2504_06287
