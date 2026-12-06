module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maroussia Slavtchova-Bojkova, Penka
   Mayster, "Transformation of the discrete stable process via branching reproduction
   environment", arXiv:2503.23180, https://arxiv.org/abs/2503.23180. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23180.ImmigrationProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Sevastyanov's Integral Representation for $\Phi(t, s) = \mathbb{E}[s^{Y(t)}]$

This module proves under standard Lean axioms Sevastyanov's integral representation for the
probability generating function of the discrete-stable branching process with immigration $Y(t)$
constructed in `Papers.arxiv_2503_23180.ImmigrationProcess`, following Maroussia
Slavtchova-Bojkova and Penka Mayster, *"Transformation of the discrete stable process via
branching reproduction environment"*, `arXiv:2503.23180v1`:

1. **Renewal conditioning and Fubini factorization**: conditional generating function of $Y(t)$
   given the arrival sequence, Volterra renewal equation on the rate-$\theta$ exponential arrival
   process, and exact generating-function identity
   $\mathbb{E}[s^{Y(t)}] = \exp\bigl(-\theta \int_0^t (1 - F(u, s))^\gamma\,\mathrm{d}u\bigr)$
   (`pgf_branchingImmProcess`).
2. **Distributional corollaries**: extinction probability $\mathbb{P}(Y(t) = 0) = \Phi(t, 0)$
   (`probReal_branchingImmProcess_eq_zero`), Laplace transform
   $\mathbb{E}[e^{-u Y(t)}] = \Phi(t, e^{-u})$ (`integral_exp_neg_mul_branchingImmProcess`),
   and infinite first moment $\mathbb{E}[Y(t)] = \infty$ for $0 < \gamma < 1$ and $t > 0$
   (`not_integrable_natCast_branchingImmProcess`).

## Main declarations

- `Papers.arxiv_2503_23180.pgf_branchingImmProcess`
- `Papers.arxiv_2503_23180.probReal_branchingImmProcess_eq_zero`
- `Papers.arxiv_2503_23180.integral_exp_neg_mul_branchingImmProcess`
- `Papers.arxiv_2503_23180.not_integrable_natCast_branchingImmProcess`

## Source correspondence

- `main.tex`, Section 1.2 (lines 123–129) and Section 3
  (lines 208–218): Sevastyanov's integral representation $\Phi(t, s) = \mathbb{E}[s^{Y(t)}]$
  (Eq. (4)), infinite mean of $Y(t)$, extinction probability $\Phi(t, 0)$, and
  Laplace transform $\Psi(t, \lambda) = \Phi(t, e^{-\lambda z})$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2503_23180

private def unitUniformMeasure : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := by
  refine ⟨?_⟩
  rw [unitUniformMeasure, Measure.restrict_apply_univ, Real.volume_Ico]; norm_num

private theorem measurable_comp_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : Ω → ℕ} {g : ℕ → Ω → α} (hN : Measurable N) (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω ↦ g (N ω) ω := by
  intro A hA
  have hpre : (fun ω ↦ g (N ω) ω) ⁻¹' A = ⋃ n : ℕ, N ⁻¹' {n} ∩ g n ⁻¹' A := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter (hg n hA)

private theorem map_toReal_nnrealExpMeasure (θ : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure θ).map NNReal.toReal = expMeasure θ := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure θ] with x hx
  exact Real.coe_toNNReal x hx.le

/-! ### 4. Sevastyanov's integral representation for $\Phi(t, s) = \mathbb{E}[s^{Y(t)}]$ -/

section IntegralRepresentation

private abbrev seqT : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k x ↦ x k

private def seqCons (v : ℝ≥0) (y : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => v
  | k + 1 => y k

private def seqShift (x : ℕ → ℝ≥0) : ℕ → ℝ≥0 := fun k ↦ x (k + 1)

private theorem measurable_seqCons :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ seqCons p.1 p.2 :=
  measurable_pi_iff.mpr fun
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

private theorem measurable_seqShift : Measurable seqShift :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)

private theorem seqCons_zero_shift (x : ℕ → ℝ≥0) : seqCons (x 0) (seqShift x) = x := by
  ext n; cases n <;> rfl

private theorem infinitePi_map_zero_shift (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ (x 0, seqShift x)) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hdisj : Disjoint ({0} : Set ℕ) (Ici 1) := by simp
  have hφ : Measurable fun f : ({0} : Set ℕ) → ℝ≥0 ↦ f ⟨0, rfl⟩ := measurable_pi_apply _
  have hψ : Measurable fun g : Ici (1 : ℕ) → ℝ≥0 ↦ fun k : ℕ ↦ g ⟨k + 1, Nat.le_add_left 1 k⟩ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hind : IndepFun (fun x : ℕ → ℝ≥0 ↦ x 0) seqShift (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj).comp hφ hψ
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_seqShift.aemeasurable, Measure.infinitePi_map_eval]
  exact congrArg _ (Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective)

private theorem map_seqCons_prod_infinitePi (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map (fun p ↦ seqCons p.1 p.2) =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
  rw [← infinitePi_map_zero_shift μ,
    Measure.map_map measurable_seqCons ((measurable_pi_apply 0).prodMk measurable_seqShift)]
  simp_rw [Function.comp_def, seqCons_zero_shift]; exact Measure.map_id

private theorem arrival_seqCons_succ (v : ℝ≥0) (y : ℕ → ℝ≥0) (k : ℕ) :
    TauCeti.Probability.arrival seqT (k + 1) (seqCons v y) =
      v + TauCeti.Probability.arrival seqT k y := by
  induction k with
  | zero => simp [TauCeti.Probability.arrival_succ, seqCons]
  | succ k ih =>
    rw [TauCeti.Probability.arrival_succ, ih, TauCeti.Probability.arrival_succ, add_assoc]; rfl

private theorem tendsto_arrival_seqCons_iff (v : ℝ≥0) (y : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n (seqCons v y)) atTop atTop ↔
      Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n y) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [arrival_seqCons_succ]
  refine ⟨fun h ↦ tendsto_atTop.mpr fun b ↦ ?_, tendsto_atTop_mono fun _ ↦ le_add_self⟩
  filter_upwards [tendsto_atTop.mp h (v + b)] with k hk
  exact (add_le_add_iff_left v).mp hk

private theorem prod_Icc_one_succ {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 (m + 1), g i) = g 1 * ∏ k ∈ Finset.Icc 1 m, g (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), ih]
    conv_rhs => rw [h2, Finset.prod_insert (by simp)]
    rw [mul_left_comm (g (m + 1 + 1))]

private theorem measurable_renewalCountNat_uncurry :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ TauCeti.Probability.renewalCountNat seqT p.1 p.2 := by
  simp only [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCount_def]
  have htend : MeasurableSet
      {p : ℝ≥0 × (ℕ → ℝ≥0) |
        Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n p.2) atTop atTop} :=
    (measurableSet_tendsto atTop fun n ↦
      TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k) n).preimage
      measurable_snd
  have hrc : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      ∑' n : ℕ, if TauCeti.Probability.arrival seqT (n + 1) p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0 :=
    Measurable.tsum fun n ↦ Measurable.ite
      (measurableSet_le ((TauCeti.Probability.measurable_arrival
        (fun k ↦ measurable_pi_apply k) (n + 1)).comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  exact Measurable.ite htend hrc.ennreal_toReal.nat_floor measurable_const

private def renewalProdAux (γ β K s : ℝ) (t : ℝ≥0) (x : ℕ → ℝ≥0) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (TauCeti.Probability.renewalCountNat seqT t x),
    sibuyaPGF γ (mbpPGF β K ((t - TauCeti.Probability.arrival seqT i x : ℝ≥0) : ℝ) s)

private theorem abs_sibuyaPGF_mbpPGF_le_one {γ β K u s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hK : 0 < K) (hu : 0 ≤ u) (hs : s ∈ Icc (-1) 1) :
    |sibuyaPGF γ (mbpPGF β K u s)| ≤ 1 := by
  have hm := mbpPGF_mem_Icc hβ0 hK hu hs
  rw [← pgf_sibuyaLaw hγ0 hγ1 hm, TauCeti.Probability.pgf_def, ← Real.norm_eq_abs]
  have hbound : ∀ k : ℕ, ‖(mbpPGF β K u s) ^ k‖ ≤ 1 := fun k ↦ by
    simpa only [norm_pow, Real.norm_eq_abs] using pow_le_one₀ (abs_nonneg _) (abs_le.mpr hm)
  simpa using norm_integral_le_of_norm_le_const
    (μ := sibuyaLaw γ hγ0 hγ1) (C := (1 : ℝ)) (ae_of_all _ hbound)

private theorem prod_abs_le_one {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ S, |g i| ≤ 1) : |∏ i ∈ S, g i| ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hg a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

private theorem abs_renewalProdAux_le_one {γ β K s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hK : 0 < K) (hs : s ∈ Icc (-1) 1) (t : ℝ≥0) (x : ℕ → ℝ≥0) :
    |renewalProdAux γ β K s t x| ≤ 1 :=
  prod_abs_le_one _ _ fun _ _ ↦ abs_sibuyaPGF_mbpPGF_le_one hγ0 hγ1 hβ0 hK (t - _).coe_nonneg hs

private theorem continuousOn_sibuyaPGF_mbpPGF {γ β K s : ℝ} (hγ0 : 0 < γ) (hβ0 : 0 < β)
    (hK : 0 < K) (hs : s ≤ 1) :
    ContinuousOn (fun u : ℝ ↦ sibuyaPGF γ (mbpPGF β K u s)) (Ici 0) := by
  simp_rw [sibuyaPGF_def]
  exact continuousOn_const.sub (continuousOn_one_sub_mbpPGF_rpow hγ0 hβ0 hK hs)

private theorem measurable_renewalProdAux_uncurry {γ β K s : ℝ} (hγ0 : 0 < γ) (hβ0 : 0 < β)
    (hK : 0 < K) (hs : s ≤ 1) :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalProdAux γ β K s p.1 p.2 := by
  have hc_nn : Continuous fun u : ℝ≥0 ↦ sibuyaPGF γ (mbpPGF β K (u : ℝ) s) :=
    (continuousOn_sibuyaPGF_mbpPGF hγ0 hβ0 hK hs).comp_continuous
      NNReal.continuous_coe fun u ↦ u.coe_nonneg
  refine measurable_comp_nat (α := ℝ) measurable_renewalCountNat_uncurry fun n ↦
    Finset.measurable_prod (Finset.Icc 1 n) fun i _ ↦ hc_nn.measurable.comp
      (measurable_fst.sub ((TauCeti.Probability.measurable_arrival
        (fun k ↦ measurable_pi_apply k) i).comp measurable_snd))

private theorem renewalProdAux_seqCons_of_gt {γ β K s : ℝ} {t v : ℝ≥0} (htv : t < v)
    (y : ℕ → ℝ≥0) : renewalProdAux γ β K s t (seqCons v y) = 1 := by
  have hrc : TauCeti.Probability.renewalCountNat seqT t (seqCons v y) = 0 := by
    by_cases hy : Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n (seqCons v y)) atTop atTop
    · refine (TauCeti.Probability.renewalCountNat_eq_iff hy).mpr ⟨by simp, ?_⟩
      simpa [TauCeti.Probability.arrival_succ, seqCons] using htv
    · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto seqT hy t
  simp [renewalProdAux, hrc]

private theorem renewalProdAux_seqCons_of_le {γ β K s : ℝ} {t v : ℝ≥0} (hvt : v ≤ t)
    {y : ℕ → ℝ≥0} (hy : Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n y) atTop atTop) :
    renewalProdAux γ β K s t (seqCons v y) =
      sibuyaPGF γ (mbpPGF β K ((t - v : ℝ≥0) : ℝ) s) * renewalProdAux γ β K s (t - v) y := by
  have hcons := (tendsto_arrival_seqCons_iff v y).mpr hy
  let m := TauCeti.Probability.renewalCountNat seqT (t - v) y
  obtain ⟨hm_lo, hm_hi⟩ := (TauCeti.Probability.renewalCountNat_eq_iff hy).mp (rfl : _ = m)
  have hrc : TauCeti.Probability.renewalCountNat seqT t (seqCons v y) = m + 1 := by
    refine (TauCeti.Probability.renewalCountNat_eq_iff hcons).mpr ⟨?_, ?_⟩
    · rw [arrival_seqCons_succ]
      exact (add_le_add_right hm_lo v).trans_eq (add_tsub_cancel_of_le hvt)
    · rw [arrival_seqCons_succ]
      exact (add_tsub_cancel_of_le hvt).symm.trans_lt (add_lt_add_right hm_hi v)
  rw [renewalProdAux, hrc, prod_Icc_one_succ]
  congr 1
  · simp [TauCeti.Probability.arrival_succ, seqCons]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [arrival_seqCons_succ, tsub_add_eq_tsub_tsub]

private theorem integral_renewalProdAux_eq_transformedPGF {θ γ β K : ℝ} (hθ : 0 < θ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hK : 0 < K) {s : ℝ} (hs : s ∈ Icc (-1) 1)
    (t : ℝ≥0) :
    (∫ x, renewalProdAux γ β K s t x ∂arrivalSeqMeasure θ) =
      transformedPGF θ γ β K (t : ℝ) s := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  let _ := isProbabilityMeasure_expMeasure hθ
  let c : ℝ → ℝ := fun u ↦ sibuyaPGF γ (mbpPGF β K u s)
  have hc_contOn : ContinuousOn c (Ici 0) := continuousOn_sibuyaPGF_mbpPGF hγ0 hβ0 hK hs.2
  have hc_abs : ∀ u : ℝ, 0 ≤ u → |c u| ≤ 1 :=
    fun u hu ↦ abs_sibuyaPGF_mbpPGF_le_one hγ0 hγ1 hβ0 hK hu hs
  have hH_meas : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalProdAux γ β K s p.1 p.2 :=
    measurable_renewalProdAux_uncurry hγ0 hβ0 hK hs.2
  let ψ_nn : ℝ≥0 → ℝ := fun u ↦ ∫ x, renewalProdAux γ β K s u x ∂arrivalSeqMeasure θ
  have hψ_nn_meas : Measurable ψ_nn := hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hψ_nn_abs : ∀ u : ℝ≥0, |ψ_nn u| ≤ 1 := fun u ↦ by
    rw [← Real.norm_eq_abs]
    have hb := norm_integral_le_of_norm_le_const (μ := arrivalSeqMeasure θ) (C := (1 : ℝ))
      (f := renewalProdAux γ β K s u) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_renewalProdAux_le_one hγ0 hγ1 hβ0 hK hs u x)
    simpa using hb
  let ψ : ℝ → ℝ := fun x ↦ ψ_nn (Real.toNNReal x)
  have hψ_meas : Measurable ψ := hψ_nn_meas.comp measurable_real_toNNReal
  have hψ_abs : ∀ x : ℝ, |ψ x| ≤ 1 := fun x ↦ hψ_nn_abs (Real.toNNReal x)
  have hae_nonexp : ∀ᵐ y ∂arrivalSeqMeasure θ,
      Tendsto (fun n ↦ TauCeti.Probability.arrival seqT n y) atTop atTop := by
    have hind : iIndepFun seqT (arrivalSeqMeasure θ) := by
      rw [arrivalSeqMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    have hlaw : ∀ n, HasLaw (fun y : ℕ → ℝ≥0 ↦ (seqT n y : ℝ))
        (expMeasure ((Real.toNNReal θ : ℝ≥0) : ℝ)) (arrivalSeqMeasure θ) := fun n ↦ by
      have heval : HasLaw (fun y : ℕ → ℝ≥0 ↦ y n) (TauCeti.Probability.nnrealExpMeasure θ)
          (arrivalSeqMeasure θ) :=
        ⟨(measurable_pi_apply n).aemeasurable, by
          rw [arrivalSeqMeasure_def, Measure.infinitePi_map_eval]⟩
      have hcomp := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure θ)
        (X := NNReal.toReal) measurable_coe_nnreal_real.aemeasurable).fun_comp heval
      simpa only [map_toReal_nnrealExpMeasure, Real.coe_toNNReal θ hθ.le] using hcomp
    exact TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hind hlaw
  -- Volterra integral equation on `[0, ∞)`
  have hvolterra : ∀ x : ℝ, 0 ≤ x →
      Real.exp (θ * x) * ψ x =
        1 + θ * ∫ u in (0 : ℝ)..x, c u * (Real.exp (θ * u) * ψ u) := by
    intro x hx
    let u₀ : ℝ≥0 := Real.toNNReal x
    have hu₀_coe : (u₀ : ℝ) = x := Real.coe_toNNReal x hx
    have hmeas_u₀ : Measurable (renewalProdAux γ β K s u₀) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    have hprod_int : Integrable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        renewalProdAux γ β K s u₀ (seqCons p.1 p.2))
        ((TauCeti.Probability.nnrealExpMeasure θ).prod (arrivalSeqMeasure θ)) :=
      Integrable.of_bound (hmeas_u₀.comp measurable_seqCons).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]
          exact abs_renewalProdAux_le_one hγ0 hγ1 hβ0 hK hs u₀ (seqCons p.1 p.2))
    have hstep1 : ψ x =
        ∫ v, (if v ≤ u₀ then c ((u₀ - v : ℝ≥0) : ℝ) * ψ_nn (u₀ - v) else 1)
          ∂TauCeti.Probability.nnrealExpMeasure θ := by
      change (∫ z, renewalProdAux γ β K s u₀ z ∂arrivalSeqMeasure θ) = _
      have hmap_eq := (map_seqCons_prod_infinitePi (TauCeti.Probability.nnrealExpMeasure θ)).symm
      rw [arrivalSeqMeasure_def] at hprod_int
      rw [arrivalSeqMeasure_def, hmap_eq,
        integral_map measurable_seqCons.aemeasurable hmeas_u₀.aestronglyMeasurable,
        integral_prod _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      by_cases hv : v ≤ u₀
      · rw [ite_eq_left hv]
        have hae_v : (fun y ↦ renewalProdAux γ β K s u₀ (seqCons v y)) =ᵐ[arrivalSeqMeasure θ]
            fun y ↦ c ((u₀ - v : ℝ≥0) : ℝ) * renewalProdAux γ β K s (u₀ - v) y := by
          filter_upwards [hae_nonexp] with y hy using renewalProdAux_seqCons_of_le hv hy
        rw [arrivalSeqMeasure_def] at hae_v
        rw [integral_congr_ae hae_v, integral_const_mul, ← arrivalSeqMeasure_def]
      · rw [ite_eq_right hv]
        simp_rw [renewalProdAux_seqCons_of_gt (not_le.mp hv)]; simp
    let g_nn : ℝ≥0 → ℝ := fun v ↦
      if v ≤ u₀ then c ((u₀ - v : ℝ≥0) : ℝ) * ψ_nn (u₀ - v) else 1
    have hg_nn_meas : Measurable g_nn := by
      have hc_nn : Continuous fun w : ℝ≥0 ↦ c (w : ℝ) :=
        hc_contOn.comp_continuous NNReal.continuous_coe fun w ↦ w.coe_nonneg
      exact Measurable.ite measurableSet_Iic
        ((hc_nn.measurable.comp (measurable_const.sub measurable_id)).mul
          (hψ_nn_meas.comp (measurable_const.sub measurable_id))) measurable_const
    rw [hstep1, TauCeti.Probability.nnrealExpMeasure_def,
      integral_map measurable_real_toNNReal.aemeasurable hg_nn_meas.aestronglyMeasurable,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ]
    simp only [smul_eq_mul]
    let K_int : ℝ → ℝ := fun r ↦ (θ * Real.exp (-(θ * r))) * g_nn (Real.toNNReal r)
    have hK_dom : IntegrableOn (fun r : ℝ ↦ θ * Real.exp (-(θ * r))) (Ioi 0) := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hθ
        (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
    have hK_int : IntegrableOn K_int (Ioi 0) := by
      refine hK_dom.mono'
        ((by fun_prop : Measurable fun r ↦ θ * Real.exp (-(θ * r))).mul
          (hg_nn_meas.comp measurable_real_toNNReal)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hg_bound : |g_nn (Real.toNNReal r)| ≤ 1 := by
        dsimp only [g_nn]
        split_ifs with hle
        · rw [abs_mul]
          exact (mul_le_mul (hc_abs _ (u₀ - _).coe_nonneg) (hψ_nn_abs _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hθ (Real.exp_pos _))]
      exact mul_le_of_le_one_right (mul_pos hθ (Real.exp_pos _)).le hg_bound
    rw [← intervalIntegral.integral_interval_add_Ioi hK_int
      (hK_int.mono_set (Ioi_subset_Ioi hx))]
    have htail : (∫ r in Ioi x, K_int r) = Real.exp (-(θ * x)) := by
      have hcongr : EqOn K_int (fun r ↦ θ * Real.exp (-(θ * r))) (Ioi x) := fun r (hr : x < r) ↦ by
        have hnot : ¬ Real.toNNReal r ≤ u₀ := by
          rw [Real.toNNReal_le_iff_le_coe, hu₀_coe]; linarith
        simp [K_int, g_nn, hnot]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hind_tail := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ
        ((Ioi x).indicator (1 : ℝ → ℝ))
      simp only [smul_eq_mul] at hind_tail
      have hrestrict : (∫ r in Ioi (0 : ℝ),
          (θ * Real.exp (-(θ * r))) * (Ioi x).indicator (1 : ℝ → ℝ) r) =
          ∫ r in Ioi x, θ * Real.exp (-(θ * r)) := by
        have hfun : (fun r ↦ (θ * Real.exp (-(θ * r))) * (Ioi x).indicator (1 : ℝ → ℝ) r) =
            (Ioi x).indicator (fun r ↦ θ * Real.exp (-(θ * r))) := by
          ext r; by_cases hr : r ∈ Ioi x <;> simp [hr]
        rw [hfun, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hx)]
      rw [← hrestrict, ← hind_tail, integral_indicator_one measurableSet_Ioi,
        TauCeti.Probability.measureReal_Ioi_expMeasure hθ x, ite_eq_left hx]
    have hconv : (∫ r in (0 : ℝ)..x, K_int r) =
        Real.exp (-(θ * x)) * (θ * ∫ u in (0 : ℝ)..x, c u * (Real.exp (θ * u) * ψ u)) := by
      have hcongr : (∫ r in (0 : ℝ)..x, K_int r) =
          ∫ r in (0 : ℝ)..x, (θ * Real.exp (-(θ * r))) * (c (x - r) * ψ (x - r)) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
        rw [uIoc_of_le hx] at hr
        have hle : Real.toNNReal r ≤ u₀ := by
          rw [Real.toNNReal_le_iff_le_coe, hu₀_coe]; exact hr.2
        have hsub_coe : ((u₀ - Real.toNNReal r : ℝ≥0) : ℝ) = x - r := by
          rw [NNReal.coe_sub hle, hu₀_coe, Real.coe_toNNReal r hr.1.le]
        have hsub_nn : u₀ - Real.toNNReal r = Real.toNNReal (x - r) := by
          ext; rw [hsub_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
        dsimp only [K_int, g_nn]; rw [ite_eq_left hle, hsub_coe, hsub_nn]
      rw [hcongr]
      have hshift := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (θ * Real.exp (-(θ * (x - u)))) * (c u * ψ u)) x (a := (0 : ℝ)) (b := x)
      simp only [sub_self, sub_zero] at hshift
      have hsub_id : (∫ r in (0 : ℝ)..x, (θ * Real.exp (-(θ * r))) * (c (x - r) * ψ (x - r))) =
          ∫ r in (0 : ℝ)..x, (θ * Real.exp (-(θ * (x - (x - r))))) * (c (x - r) * ψ (x - r)) := by
        congr 1; ext r; ring_nf
      rw [hsub_id, hshift]
      have hfactor : (fun u : ℝ ↦ (θ * Real.exp (-(θ * (x - u)))) * (c u * ψ u)) =
          fun u ↦ (Real.exp (-(θ * x)) * θ) * (c u * (Real.exp (θ * u) * ψ u)) := by
        ext u
        have hexp : Real.exp (-(θ * (x - u))) = Real.exp (-(θ * x)) * Real.exp (θ * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hfactor, intervalIntegral.integral_const_mul, mul_assoc]
    change Real.exp (θ * x) * ((∫ r in (0 : ℝ)..x, K_int r) + ∫ r in Ioi x, K_int r) = _
    rw [hconv, htail]
    have hexp_cancel : Real.exp (θ * x) * Real.exp (-(θ * x)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (θ * x) *
          (Real.exp (-(θ * x)) * (θ * ∫ u in (0 : ℝ)..x, c u * (Real.exp (θ * u) * ψ u)) +
            Real.exp (-(θ * x)))
          = (Real.exp (θ * x) * Real.exp (-(θ * x))) +
              (Real.exp (θ * x) * Real.exp (-(θ * x))) *
                (θ * ∫ u in (0 : ℝ)..x, c u * (Real.exp (θ * u) * ψ u)) := by ring
      _ = 1 + θ * ∫ u in (0 : ℝ)..x, c u * (Real.exp (θ * u) * ψ u) := by
          rw [hexp_cancel, one_mul]
  -- Continuity and FTC uniqueness for `Φ_aux x := Real.exp (θ * x) * ψ x`
  let Φ_aux : ℝ → ℝ := fun x ↦ Real.exp (θ * x) * ψ x
  let g_aux : ℝ → ℝ := fun u ↦ c u * Φ_aux u
  have hg_aux_meas : Measurable g_aux := by
    have hc_meas : Measurable c := by
      change Measurable fun u : ℝ ↦ sibuyaPGF γ (mbpPGF β K u s)
      simp_rw [sibuyaPGF_def, one_sub_mbpPGF]; fun_prop
    exact hc_meas.mul ((Real.continuous_exp.measurable.comp (measurable_const_mul θ)).mul hψ_meas)
  have hg_aux_norm : ∀ B u : ℝ, 0 ≤ u → u ≤ B → ‖g_aux u‖ ≤ Real.exp (θ * B) := by
    intro B u hu0 huB
    dsimp only [g_aux, Φ_aux]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |c u| * (Real.exp (θ * u) * |ψ u|) ≤ 1 * (Real.exp (θ * B) * 1) :=
      mul_le_mul (hc_abs u hu0)
        (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huB hθ.le))
          (hψ_abs u) (abs_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one
    linarith
  have hg_aux_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g_aux volume a b := by
    intro a b ha hb
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
      hg_aux_meas.aestronglyMeasurable (M := Real.exp (θ * max a b)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc] at hu
    exact hg_aux_norm (max a b) u ((le_min ha hb).trans hu.1.le) hu.2
  have hΦ_Icc : ∀ B : ℝ, 0 ≤ B → ContinuousOn Φ_aux (Icc 0 B) := fun B _ ↦ by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let L : ℝ := θ * Real.exp (θ * B) + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun y hy hdist ↦ ?_⟩
    have hdiff : Φ_aux y - Φ_aux x = θ * ∫ u in x..y, g_aux u := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_aux_int 0 x le_rfl hx.1) (hg_aux_int x y hx.1 hy.1)
      dsimp only [Φ_aux]
      rw [hvolterra y hy.1, hvolterra x hx.1, ← hadj]; ring
    have hint_bound : ‖∫ u in x..y, g_aux u‖ ≤ Real.exp (θ * B) * |y - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [uIoc] at hu
      exact hg_aux_norm B u ((le_min hx.1 hy.1).trans hu.1.le) (hu.2.trans (max_le hx.2 hy.2))
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hθ, ← Real.norm_eq_abs]
    have hle1 := mul_le_mul_of_nonneg_left hint_bound hθ.le
    have hle2 : θ * (Real.exp (θ * B) * |y - x|) ≤ L * dist y x := by
      rw [Real.dist_eq]; dsimp only [L]; nlinarith [abs_nonneg (y - x)]
    have hlt3 : L * dist y x < ε := by
      simpa [mul_div_cancel₀ ε hL.ne'] using mul_lt_mul_of_pos_left hdist hL
    linarith
  have hΦ_contOn : ContinuousOn Φ_aux (Ici 0) := fun x (hx : 0 ≤ x) ↦ by
    have hmem : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iic_mem_nhds (lt_add_one x))
    exact (hΦ_Icc (x + 1) (by linarith) x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem
  let c_ext : ℝ → ℝ := fun u ↦ c (max u 0)
  let Φ_ext : ℝ → ℝ := fun u ↦ Φ_aux (max u 0)
  have hc_ext : Continuous c_ext :=
    hc_contOn.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hΦ_ext : Continuous Φ_ext :=
    hΦ_contOn.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  let W : ℝ → ℝ := fun x ↦
    (1 + θ * ∫ u in (0 : ℝ)..x, c_ext u * Φ_ext u) *
      Real.exp (-θ * ∫ u in (0 : ℝ)..x, c_ext u)
  have hW_deriv : ∀ x ∈ uIcc 0 (t : ℝ), HasDerivAt W 0 x := by
    intro x hx
    rw [uIcc_of_le t.coe_nonneg] at hx
    have hx0 : 0 ≤ x := hx.1
    have hd1 := ((hc_ext.mul hΦ_ext).integral_hasStrictDerivAt 0 x).hasDerivAt
    have hd2 := (hc_ext.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hleft : HasDerivAt (fun z ↦ 1 + θ * ∫ u in (0 : ℝ)..z, c_ext u * Φ_ext u)
        (θ * (c_ext x * Φ_ext x)) x := by simpa using (hd1.const_mul θ).const_add 1
    have hright : HasDerivAt (fun z ↦ Real.exp (-θ * ∫ u in (0 : ℝ)..z, c_ext u))
        (Real.exp (-θ * ∫ u in (0 : ℝ)..x, c_ext u) * (-θ * c_ext x)) x := by
      simpa [mul_comm] using (hd2.const_mul (-θ)).exp
    refine (hleft.mul hright).congr_deriv ?_
    have hint_eq : (∫ u in (0 : ℝ)..x, c_ext u * Φ_ext u) = ∫ u in (0 : ℝ)..x, g_aux u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hx0] at hu; dsimp only [c_ext, Φ_ext, g_aux]; rw [max_eq_left hu.1]
    have hΦx : 1 + θ * ∫ u in (0 : ℝ)..x, c_ext u * Φ_ext u = Φ_ext x := by
      rw [hint_eq, ← hvolterra x hx0]; dsimp only [Φ_ext]; rw [max_eq_left hx0]
    rw [hΦx]; ring
  have hW_const : W (t : ℝ) - W 0 = 0 := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
      intervalIntegrable_const).symm
  have hW0 : W 0 = 1 := by simp [W]
  have hWt : W (t : ℝ) = 1 := by linarith
  have hint_c_eq : (∫ u in (0 : ℝ)..(t : ℝ), c_ext u) = ∫ u in (0 : ℝ)..(t : ℝ), c u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu; dsimp only [c_ext]; rw [max_eq_left hu.1]
  have hint_g_eq : (∫ u in (0 : ℝ)..(t : ℝ), c_ext u * Φ_ext u) =
      ∫ u in (0 : ℝ)..(t : ℝ), g_aux u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu; dsimp only [c_ext, Φ_ext, g_aux]; rw [max_eq_left hu.1]
  have hWt_eval : W (t : ℝ) =
      (Real.exp (θ * (t : ℝ)) * ψ (t : ℝ)) * Real.exp (-θ * ∫ u in (0 : ℝ)..(t : ℝ), c u) := by
    dsimp only [W]; rw [hint_g_eq, hint_c_eq, ← hvolterra (t : ℝ) t.coe_nonneg]
  rw [hWt_eval] at hWt
  have hψ_t : ψ (t : ℝ) = Real.exp (-θ * ((t : ℝ) - ∫ u in (0 : ℝ)..(t : ℝ), c u)) := by
    have hmul := congrArg
      (fun z ↦ z * (Real.exp (-(θ * (t : ℝ))) * Real.exp (θ * ∫ u in (0 : ℝ)..(t : ℝ), c u))) hWt
    have hexp_lhs : ((Real.exp (θ * (t : ℝ)) * ψ (t : ℝ)) *
        Real.exp (-θ * ∫ u in (0 : ℝ)..(t : ℝ), c u)) *
        (Real.exp (-(θ * (t : ℝ))) * Real.exp (θ * ∫ u in (0 : ℝ)..(t : ℝ), c u)) =
        ψ (t : ℝ) := by
      have h1 : Real.exp (θ * (t : ℝ)) * Real.exp (-(θ * (t : ℝ))) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : Real.exp (-θ * ∫ u in (0 : ℝ)..(t : ℝ), c u) *
          Real.exp (θ * ∫ u in (0 : ℝ)..(t : ℝ), c u) = 1 := by rw [← Real.exp_add]; simp
      calc
        ((Real.exp (θ * (t : ℝ)) * ψ (t : ℝ)) * Real.exp (-θ * ∫ u in (0 : ℝ)..(t : ℝ), c u)) *
            (Real.exp (-(θ * (t : ℝ))) * Real.exp (θ * ∫ u in (0 : ℝ)..(t : ℝ), c u))
            = ψ (t : ℝ) * (Real.exp (θ * (t : ℝ)) * Real.exp (-(θ * (t : ℝ)))) *
                (Real.exp (-θ * ∫ u in (0 : ℝ)..(t : ℝ), c u) *
                  Real.exp (θ * ∫ u in (0 : ℝ)..(t : ℝ), c u)) := by ring
        _ = ψ (t : ℝ) := by rw [h1, h2, mul_one, mul_one]
    rw [hexp_lhs, one_mul, ← Real.exp_add] at hmul
    exact hmul.trans (by congr 1; ring)
  have hc_int : IntervalIntegrable c volume 0 (t : ℝ) :=
    (hc_contOn.mono (Icc_subset_Ici_self : Icc 0 (t : ℝ) ⊆ Ici 0)).intervalIntegrable_of_Icc
      t.coe_nonneg
  have hsub_int : (t : ℝ) - (∫ u in (0 : ℝ)..(t : ℝ), c u) =
      ∫ u in (0 : ℝ)..(t : ℝ), (1 - mbpPGF β K u s) ^ γ := by
    calc
      (t : ℝ) - ∫ u in (0 : ℝ)..(t : ℝ), c u
          = (∫ _ in (0 : ℝ)..(t : ℝ), (1 : ℝ)) - ∫ u in (0 : ℝ)..(t : ℝ), c u := by simp
      _ = ∫ u in (0 : ℝ)..(t : ℝ), (1 - c u) :=
            (intervalIntegral.integral_sub intervalIntegrable_const hc_int).symm
      _ = ∫ u in (0 : ℝ)..(t : ℝ), (1 - mbpPGF β K u s) ^ γ := by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            dsimp only [c]; rw [sibuyaPGF_def]; ring
  have hψ_eq_nn : ψ (t : ℝ) = ψ_nn t := by dsimp only [ψ]; rw [Real.toNNReal_coe]
  change ψ_nn t = _
  rw [← hψ_eq_nn, hψ_t, hsub_int, transformedPGF_def]

/-- **Sevastyanov's integral representation**: for $\theta > 0$, $0 < \gamma \le 1$,
$0 < \beta \le 1$, $K > 0$, $t \in \mathbb{R}_{\ge 0}$, and $s \in [-1, 1]$, the probability
generating function of $Y(t)$ equals
$\Phi(t, s) = \exp\bigl(-\theta \int_0^t (1 - F(u, s))^\gamma\,\mathrm{d}u\bigr)$. -/
theorem pgf_branchingImmProcess {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf (branchingImmProcess β K hβ0 hβ1 hK t)
      (modelMeasure θ γ hθ hγ0 hγ1) s = transformedPGF θ γ β K (t : ℝ) s := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  have hs_abs : |s| ≤ 1 := abs_le.mpr hs
  have hint : Integrable (fun ω ↦ s ^ branchingImmProcess β K hβ0 hβ1 hK t ω)
      (modelMeasure θ γ hθ hγ0 hγ1) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_branchingImmProcess β K hβ0 hβ1 hK t).aemeasurable hs_abs
  rw [modelMeasure_def] at hint
  rw [TauCeti.Probability.pgf_def, modelMeasure_def, integral_prod _ hint]
  -- Step 1 & Step 2: integrate over `(batchSeqMeasure.prod seedSeqMeasure)` for each fixed `x`
  have hinner (x : ℕ → ℝ≥0) :
      (∫ yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)),
        s ^ branchingImmProcess β K hβ0 hβ1 hK t (x, yz)
          ∂((batchSeqMeasure γ hγ0 hγ1).prod seedSeqMeasure)) =
        renewalProdAux γ β K s t x := by
    have hmeas_yz : Measurable fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦
        s ^ branchingImmProcess β K hβ0 hβ1 hK t (x, yz) :=
      ((measurable_branchingImmProcess β K hβ0 hβ1 hK t).const_pow s).comp
        (measurable_const.prodMk measurable_id)
    have hint_yz : Integrable (fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦
        s ^ branchingImmProcess β K hβ0 hβ1 hK t (x, yz))
        ((batchSeqMeasure γ hγ0 hγ1).prod seedSeqMeasure) :=
      Integrable.of_bound hmeas_yz.aestronglyMeasurable 1 (ae_of_all _ fun yz ↦ by
        simpa only [Real.norm_eq_abs, abs_pow] using pow_le_one₀ (abs_nonneg s) hs_abs)
    rw [integral_prod _ hint_yz]
    let n := TauCeti.Probability.renewalCountNat seqT t x
    -- Step 1: integrate over `z ∂seedSeqMeasure` for fixed `y`
    have hstep1 (y : ℕ → ℕ) :
        (∫ z : ℕ × ℕ → (List ℕ → ℝ × ℝ), s ^ branchingImmProcess β K hβ0 hβ1 hK t (x, (y, z))
          ∂seedSeqMeasure) =
          ∏ i ∈ Finset.Icc 1 n,
            (mbpPGF β K ((t - TauCeti.Probability.arrival seqT i x : ℝ≥0) : ℝ) s) ^ (y i) := by
      let u_age : ℕ × ℕ → ℝ≥0 := fun ij ↦ t - TauCeti.Probability.arrival seqT ij.1 x
      let Z : (ℕ × ℕ) → (ℕ × ℕ → (List ℕ → ℝ × ℝ)) → ℕ := fun ij z ↦
        ProbabilityTheory.bhPopSize (mbpTreeConfig β K hβ0 hβ1 hK (z ij)) (u_age ij)
      have hZ_meas (ij : ℕ × ℕ) : Measurable (Z ij) :=
        (ProbabilityTheory.measurable_bhPopSize (u_age ij)).comp
          ((measurable_mbpTreeConfig β K hβ0 hβ1 hK).comp (measurable_pi_apply ij))
      let μ_tree : Measure (List ℕ → ℝ × ℝ) :=
        Measure.infinitePi fun _ : List ℕ ↦ unitUniformMeasure.prod unitUniformMeasure
      let _ : IsProbabilityMeasure μ_tree := by
        dsimp only [μ_tree]; infer_instance
      have hZ_indep : iIndepFun Z seedSeqMeasure := by
        have heval : iIndepFun (fun (ij : ℕ × ℕ) (z : ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ z ij)
            seedSeqMeasure := by
          rw [seedSeqMeasure_def]
          change iIndepFun (fun (ij : ℕ × ℕ) (z : ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ z ij)
            (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ_tree)
          exact TauCeti.Probability.iIndepFun_eval_infinitePi _
        exact heval.comp
          (fun ij tr ↦ ProbabilityTheory.bhPopSize (mbpTreeConfig β K hβ0 hβ1 hK tr) (u_age ij))
          fun ij ↦ (ProbabilityTheory.measurable_bhPopSize (u_age ij)).comp
            (measurable_mbpTreeConfig β K hβ0 hβ1 hK)
      have hZ_pgf (ij : ℕ × ℕ) : TauCeti.Probability.pgf (Z ij) seedSeqMeasure s =
          mbpPGF β K (u_age ij : ℝ) s := by
        have heval_law : HasLaw (fun z : ℕ × ℕ → (List ℕ → ℝ × ℝ) ↦ z ij) μ_tree
            seedSeqMeasure := by
          refine ⟨(measurable_pi_apply ij).aemeasurable, ?_⟩
          rw [seedSeqMeasure_def]
          change (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ_tree).map (fun z ↦ z ij) = μ_tree
          exact Measure.infinitePi_map_eval _ ij
        have hlaw_Z : HasLaw (Z ij)
            (mbpLaw β K hβ0 hβ1 hK (u_age ij : ℝ) (u_age ij).coe_nonneg) seedSeqMeasure :=
          (hasLaw_bhPopSize_offspringLaw_nnrealExpMeasure hβ0 hβ1 hK (u_age ij)).comp
            ((hasLaw_mbpTreeConfig β K hβ0 hβ1 hK).comp heval_law)
        rw [TauCeti.Probability.HasLaw.pgf_eq hlaw_Z,
          pgf_mbpLaw hβ0 hβ1 hK (u_age ij).coe_nonneg hs]
      let emb : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ :=
        ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by cases p; cases q; cases h; rfl⟩
      have hemb (a b : ℕ) : emb ⟨a, b⟩ = (a, b) := rfl
      let S : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 n).sigma fun i ↦ Finset.Icc 1 (y i)).map emb
      have hsum_eq : (fun z : ℕ × ℕ → (List ℕ → ℝ × ℝ) ↦
          s ^ branchingImmProcess β K hβ0 hβ1 hK t (x, (y, z))) =
          fun z ↦ s ^ ((∑ ij ∈ S, Z ij) z) := by
        ext z
        congr 1
        have hinter : interarrival = fun k (w : ModelSpace) ↦ seqT k w.1 := by
          funext k w; exact interarrival_def k w
        have hrc : arrivalCount t (x, (y, z)) = n := by
          rw [arrivalCount_def]
          exact (congrFun (congrFun (congrArg TauCeti.Probability.renewalCountNat hinter) t)
            (x, (y, z))).trans
            (TauCeti.Probability.renewalCountNat_comp seqT Prod.fst t (x, (y, z)))
        have harr (i : ℕ) : arrivalTime i (x, (y, z)) = TauCeti.Probability.arrival seqT i x := by
          rw [arrivalTime_def, TauCeti.Probability.arrival_def, TauCeti.Probability.arrival_def]
          exact Finset.sum_congr rfl fun k _ ↦ interarrival_def k (x, (y, z))
        simp only [branchingImmProcess_def, hrc, immigrantBatch_def, mbpCopy_def, mbpTree_def,
          harr, S, Finset.sum_apply, Finset.sum_map, Finset.sum_sigma, hemb, Z, u_age]
      rw [hsum_eq, ← TauCeti.Probability.pgf_def,
        TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hZ_indep S
          (fun ij _ ↦ (hZ_meas ij).aemeasurable) hs_abs]
      simp only [S, Finset.prod_map, Finset.prod_sigma, hemb, hZ_pgf]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [u_age]
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    simp_rw [hstep1]
    -- Step 2: integrate `∏ i ∈ Icc 1 n, a_i ^ (y i)` over `y ∂batchSeqMeasure`
    let a : ℕ → ℝ := fun i ↦ mbpPGF β K ((t - TauCeti.Probability.arrival seqT i x : ℝ≥0) : ℝ) s
    let I_set := Finset.Icc 1 n
    let Y_sub : I_set → (ℕ → ℕ) → ℝ := fun i y ↦ (a i.1) ^ (y i.1)
    have hY_indep : iIndepFun Y_sub (batchSeqMeasure γ hγ0 hγ1) := by
      have heval : iIndepFun (fun (i : ℕ) (y : ℕ → ℕ) ↦ y i) (batchSeqMeasure γ hγ0 hγ1) := by
        rw [batchSeqMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
      have hsub := heval.precomp (Subtype.val_injective (p := (· ∈ I_set)))
      exact hsub.comp (fun i (k : ℕ) ↦ (a i.1) ^ k) fun i ↦ measurable_id.const_pow _
    have hY_meas : ∀ i : I_set, AEStronglyMeasurable (Y_sub i) (batchSeqMeasure γ hγ0 hγ1) :=
      fun i ↦ ((measurable_pi_apply i.1).const_pow (a i.1)).aestronglyMeasurable
    calc
      (∫ y : ℕ → ℕ, ∏ i ∈ I_set, (a i) ^ (y i) ∂batchSeqMeasure γ hγ0 hγ1)
          = ∫ y : ℕ → ℕ, ∏ i : I_set, Y_sub i y ∂batchSeqMeasure γ hγ0 hγ1 :=
            integral_congr_ae (ae_of_all _ fun y ↦
              (Finset.prod_coe_sort I_set fun i ↦ (a i) ^ (y i)).symm)
      _ = ∏ i : I_set, ∫ y : ℕ → ℕ, Y_sub i y ∂batchSeqMeasure γ hγ0 hγ1 :=
            hY_indep.integral_fun_prod_eq_prod_integral hY_meas
      _ = ∏ i ∈ I_set, ∫ y : ℕ → ℕ, (a i) ^ (y i) ∂batchSeqMeasure γ hγ0 hγ1 :=
            Finset.prod_coe_sort I_set fun i ↦ ∫ y : ℕ → ℕ, (a i) ^ (y i) ∂batchSeqMeasure γ hγ0 hγ1
      _ = renewalProdAux γ β K s t x := by
            rw [renewalProdAux]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have ha_mem : a i ∈ Icc (-1) 1 := mbpPGF_mem_Icc hβ0 hK (t - _).coe_nonneg hs
            have hlaw_yi : HasLaw (fun y : ℕ → ℕ ↦ y i) (sibuyaLaw γ hγ0 hγ1)
                (batchSeqMeasure γ hγ0 hγ1) :=
              ⟨(measurable_pi_apply i).aemeasurable, by
                rw [batchSeqMeasure_def, Measure.infinitePi_map_eval]⟩
            rw [← TauCeti.Probability.pgf_def, TauCeti.Probability.HasLaw.pgf_eq hlaw_yi,
              pgf_sibuyaLaw hγ0 hγ1 ha_mem]
  simp_rw [hinner]
  exact integral_renewalProdAux_eq_transformedPGF hθ hγ0 hγ1 hβ0 hK hs t

/-- Extinction (empty-population) probability of $Y(t)$ at time $t \in \mathbb{R}_{\ge 0}$:
$\mathbb{P}(Y(t) = 0) = \Phi(t, 0)$. -/
theorem probReal_branchingImmProcess_eq_zero {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0) :
    (modelMeasure θ γ hθ hγ0 hγ1).real {ω | branchingImmProcess β K hβ0 hβ1 hK t ω = 0} =
      transformedPGF θ γ β K (t : ℝ) 0 := by
  have hm := measurable_branchingImmProcess β K hβ0 hβ1 hK t
  have h0_mem : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  rw [← pgf_branchingImmProcess hθ hγ0 hγ1 hβ0 hβ1 hK t h0_mem,
    ← TauCeti.Probability.pgf_map hm.aemeasurable 0, TauCeti.Probability.pgf_zero,
    Measure.real, Measure.real, Measure.map_apply hm (measurableSet_singleton 0)]
  rfl

/-- Laplace transform of the population size $Y(t)$ evaluated at any nonnegative exponent $u \ge 0$:
$\mathbb{E}[\exp(-u Y(t))] = \Phi(t, e^{-u})$. -/
theorem integral_exp_neg_mul_branchingImmProcess {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    (∫ ω, Real.exp (-u * (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ))
      ∂modelMeasure θ γ hθ hγ0 hγ1) =
      transformedPGF θ γ β K (t : ℝ) (Real.exp (-u)) := by
  have hexp_mem : Real.exp (-u) ∈ Icc (-1) 1 :=
    ⟨by linarith [Real.exp_pos (-u)], Real.exp_le_one_iff.mpr (by linarith)⟩
  rw [← pgf_branchingImmProcess hθ hγ0 hγ1 hβ0 hβ1 hK t hexp_mem, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem one_sub_pow_le_mul_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    1 - s ^ n ≤ (n : ℝ) * (1 - s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : s ^ n ≤ 1 := pow_le_one₀ hs0 hs1
    have hsplit : 1 - s ^ (n + 1) = (1 - s ^ n) + s ^ n * (1 - s) := by rw [pow_succ]; ring
    have hstep : s ^ n * (1 - s) ≤ 1 * (1 - s) :=
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hs1)
    push_cast; linarith

private theorem half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1x : 0 < 1 + x := by linarith
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv_le : Real.exp (-x) ≤ (1 + x)⁻¹ := Real.exp_neg x ▸ inv_anti₀ h1x hexp_ge
  have hfrac : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [h1x.ne']; ring]
    exact div_le_div_of_nonneg_left hx0 h1x (by linarith)
  linarith

/-- For $\theta > 0$, $0 < \gamma < 1$, $0 < \beta \le 1$, $K > 0$, and $t > 0$, the branching
process with immigration $Y(t)$ has infinite first moment under `modelMeasure`. -/
theorem not_integrable_natCast_branchingImmProcess {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) {t : ℝ≥0} (ht : 0 < t) :
    ¬ Integrable (fun ω ↦ (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ))
      (modelMeasure θ γ hθ hγ0 hγ1.le) := by
  intro hint
  let P := modelMeasure θ γ hθ hγ0 hγ1.le
  let M : ℝ := ∫ ω, (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ) ∂P
  have ht_real : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hA : 0 < branchingScale β K := branchingScale_pos hβ0 hK
  let B₀ : ℝ := 1 + (t : ℝ) / branchingScale β K
  have hB₀ : 0 < B₀ := by positivity
  let c₀ : ℝ := θ * (t : ℝ) * B₀ ^ (-γ / β)
  have hc₀ : 0 < c₀ := mul_pos (mul_pos hθ ht_real) (Real.rpow_pos_of_pos hB₀ _)
  have hupper : ∀ s ∈ Ico (0 : ℝ) 1,
      1 - transformedPGF θ γ β K (t : ℝ) s ≤ M * (1 - s) := by
    intro s hs
    have hs_Icc : s ∈ Icc (-1) 1 := ⟨by linarith [hs.1], hs.2.le⟩
    have hpow_int : Integrable (fun ω ↦ s ^ branchingImmProcess β K hβ0 hβ1 hK t ω) P :=
      TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_branchingImmProcess β K hβ0 hβ1 hK t).aemeasurable (abs_le.mpr hs_Icc)
    have hlhs : 1 - transformedPGF θ γ β K (t : ℝ) s =
        ∫ ω, (1 - s ^ branchingImmProcess β K hβ0 hβ1 hK t ω) ∂P := by
      dsimp only [P] at hpow_int ⊢
      rw [← pgf_branchingImmProcess hθ hγ0 hγ1.le hβ0 hβ1 hK t hs_Icc,
        TauCeti.Probability.pgf_def, integral_sub (integrable_const (1 : ℝ)) hpow_int,
        integral_const, probReal_univ, one_smul]
    have hrhs : M * (1 - s) =
        ∫ ω, (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ) * (1 - s) ∂P := by
      rw [integral_mul_const]
    rw [hlhs, hrhs]
    exact integral_mono ((integrable_const 1).sub hpow_int) (hint.mul_const (1 - s)) fun ω ↦
      one_sub_pow_le_mul_one_sub hs.1 hs.2.le _
  have hlower_int : ∀ s ∈ Ico (0 : ℝ) 1,
      c₀ * (1 - s) ^ γ ≤ θ * ∫ u in (0 : ℝ)..(t : ℝ), (1 - mbpPGF β K u s) ^ γ := by
    intro s hs
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have hpoint : ∀ u ∈ Icc (0 : ℝ) (t : ℝ),
        (1 - s) ^ γ * B₀ ^ (-γ / β) ≤ (1 - mbpPGF β K u s) ^ γ := by
      intro u hu
      have hBu_pos : 0 < branchingAux β K u s := branchingAux_pos hβ0 hK hu.1 hs.2.le
      have hBu_le : branchingAux β K u s ≤ B₀ := by
        rw [branchingAux_def]
        have hrpow_le : (1 - s) ^ β ≤ 1 := Real.rpow_le_one h1s_pos.le (by linarith [hs.1]) hβ0.le
        have hmul_le : u * (1 - s) ^ β ≤ (t : ℝ) := by
          simpa using mul_le_mul hu.2 hrpow_le (Real.rpow_nonneg h1s_pos.le β) ht_real.le
        dsimp only [B₀]
        linarith [div_le_div_of_nonneg_right hmul_le hA.le]
      have hpow_ge : B₀ ^ (-1 / β) ≤ (branchingAux β K u s) ^ (-1 / β) :=
        Real.rpow_le_rpow_of_nonpos hBu_pos hBu_le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le)
      have h1F_ge : (1 - s) * B₀ ^ (-1 / β) ≤ 1 - mbpPGF β K u s := by
        rw [show 1 - mbpPGF β K u s = (1 - s) * (branchingAux β K u s) ^ (-1 / β) by
          rw [mbpPGF_def]; ring]
        exact mul_le_mul_of_nonneg_left hpow_ge h1s_pos.le
      have hbase_rpow : ((1 - s) * B₀ ^ (-1 / β)) ^ γ = (1 - s) ^ γ * B₀ ^ (-γ / β) := by
        rw [Real.mul_rpow h1s_pos.le (Real.rpow_nonneg hB₀.le _), ← Real.rpow_mul hB₀.le]
        congr 2; ring
      rw [← hbase_rpow]
      exact Real.rpow_le_rpow (mul_nonneg h1s_pos.le (Real.rpow_nonneg hB₀.le _)) h1F_ge hγ0.le
    have hint_le := intervalIntegral.integral_mono_on ht_real.le intervalIntegrable_const
      (intervalIntegrable_one_sub_mbpPGF_rpow hγ0 hβ0 hK ht_real.le hs.2.le) hpoint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    dsimp only [c₀]; linarith [mul_le_mul_of_nonneg_left hint_le hθ.le]
  have hsub_tendsto : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((continuous_id (X := ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds)
    exact tendsto_nhdsWithin_iff.mpr
      ⟨h1, by filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1) using sub_pos.mpr hs⟩
  have hrpow_zero : Tendsto (fun s : ℝ ↦ c₀ * (1 - s) ^ γ) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ0.le)).tendsto
      rw [Real.zero_rpow hγ0.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using (h0.comp hsub_tendsto).const_mul c₀
  have hblow : Tendsto (fun s : ℝ ↦ (c₀ / 2) / (1 - s) ^ (1 - γ)) (𝓝[<] 1) atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ x ^ (-(1 - γ))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (sub_pos.mpr hγ1))
    refine ((hinv.comp hsub_tendsto).const_mul_atTop (half_pos hc₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    dsimp only [Function.comp_def]
    rw [Real.rpow_neg (sub_pos.mpr hs).le, ← div_eq_mul_inv]
  have hev : ∀ᶠ s in 𝓝[<] 1,
      s ∈ Ioo (0 : ℝ) 1 ∧ c₀ * (1 - s) ^ γ ≤ 1 ∧ M < (c₀ / 2) / (1 - s) ^ (1 - γ) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      ((hrpow_zero.eventually (Iic_mem_nhds zero_lt_one)).and (hblow.eventually_gt_atTop M))
  obtain ⟨s₀, hs₀_mem, hs₀_le1, hs₀_gt⟩ := hev.exists
  have hs₀_Ico : s₀ ∈ Ico (0 : ℝ) 1 := ⟨hs₀_mem.1.le, hs₀_mem.2⟩
  have h1s₀ : 0 < 1 - s₀ := sub_pos.mpr hs₀_mem.2
  have hx0 : 0 ≤ c₀ * (1 - s₀) ^ γ := mul_nonneg hc₀.le (Real.rpow_nonneg h1s₀.le γ)
  have hexp_le : transformedPGF θ γ β K (t : ℝ) s₀ ≤ Real.exp (-(c₀ * (1 - s₀) ^ γ)) := by
    rw [transformedPGF_def]; exact Real.exp_le_exp.mpr (by linarith [hlower_int s₀ hs₀_Ico])
  have hineq : (c₀ / 2) * (1 - s₀) ^ γ ≤ M * (1 - s₀) :=
    (by linarith [half_le_one_sub_exp_neg hx0 hs₀_le1] :
      (c₀ / 2) * (1 - s₀) ^ γ ≤ 1 - transformedPGF θ γ β K (t : ℝ) s₀).trans (hupper s₀ hs₀_Ico)
  have hsplit : 1 - s₀ = (1 - s₀) ^ γ * (1 - s₀) ^ (1 - γ) := by
    rw [← Real.rpow_add h1s₀]; ring_nf; exact (Real.rpow_one _).symm
  have hcancel : c₀ / 2 ≤ M * (1 - s₀) ^ (1 - γ) := by
    have hmul : (1 - s₀) ^ γ * (c₀ / 2) ≤ (1 - s₀) ^ γ * (M * (1 - s₀) ^ (1 - γ)) := by
      calc
        (1 - s₀) ^ γ * (c₀ / 2) = (c₀ / 2) * (1 - s₀) ^ γ := mul_comm _ _
        _ ≤ M * (1 - s₀) := hineq
        _ = M * ((1 - s₀) ^ γ * (1 - s₀) ^ (1 - γ)) := by rw [← hsplit]
        _ = (1 - s₀) ^ γ * (M * (1 - s₀) ^ (1 - γ)) := by ring
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos h1s₀ γ)
  exact not_lt_of_ge ((div_le_iff₀ (Real.rpow_pos_of_pos h1s₀ (1 - γ))).mpr hcancel) hs₀_gt

end IntegralRepresentation

end Papers.arxiv_2503_23180

end

end
