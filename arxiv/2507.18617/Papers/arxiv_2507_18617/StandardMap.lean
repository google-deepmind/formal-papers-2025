module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.Defs
public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Chirikov Standard Map on the Two-Torus

Formalization of Section 4.3 (`\label{sec_stdMap}`, `main.tex:426, 432`) and the Supplementary
Material initial condition of Karve, Rose, and Campbell on
$\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$:

- `Papers.arxiv_2507_18617.sinAddCircle`, `Papers.arxiv_2507_18617.chirikovTorusMap`:
  continuous, measurable torus map intertwining `Dynamics.chirikovStandardMap`.
- `Papers.arxiv_2507_18617.chirikovTorusHaar`,
  `Papers.arxiv_2507_18617.measurePreserving_chirikovTorusMap`,
  `Papers.arxiv_2507_18617.chirikovStandardMap_jacobian_det_one`: product Haar preservation
  and unit Jacobian determinant via exact monotone twist structure.
- `Papers.arxiv_2507_18617.chirikovTorusMap_fixed_origin`,
  `Papers.arxiv_2507_18617.chirikovTorusMap_fixed_pi_zero`,
  `Papers.arxiv_2507_18617.chirikovJacobianTrace`, `chirikovStandardMap_jacobian_trace`,
  `Papers.arxiv_2507_18617.stickyInitialPoint`: fixed points, stability trace, sticky point.
- `Papers.arxiv_2507_18617.standardMapObservable`,
  `Papers.arxiv_2507_18617.timeAvgDriftVar`,
  `Papers.arxiv_2507_18617.meanDriftVar_dirac`: observable $O(x, p) = x p$, Dirac ensembles,
  `main.tex:432` Cesàro variance $\bar{\sigma}_N^2$, exponent $\gamma = 0$, and periodic
  saturation.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex`, Section 4.3 (`\label{sec_stdMap}`, `main.tex:411–435`,
  `main.tex:426, 432`) and Supplementary Material (`main.tex:455`).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2507_18617

public section

local instance instFactTwoPiPosStandardMap : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Torus standard map and quotient compatibility -/

/-- Smooth lift of $\sin : \mathbb{R} \to \mathbb{R}$ to `AddCircle (2 * Real.pi)`. -/
noncomputable def sinAddCircle : AddCircle (2 * Real.pi) → ℝ :=
  Quotient.lift Real.sin fun x y h ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.leftRel_apply).mp h)
    have hk' : -x + y = (k : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk.symm
    rw [show y = x + (k : ℝ) * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi]

@[simp, grind =] theorem sinAddCircle_coe (x : ℝ) :
    sinAddCircle (x : AddCircle (2 * Real.pi)) = Real.sin x := by rfl

@[simp] theorem sinAddCircle_zero : sinAddCircle 0 = 0 := by simpa using sinAddCircle_coe 0

theorem sinAddCircle_pi : sinAddCircle (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
  simp [sinAddCircle_coe]

theorem continuous_sinAddCircle : Continuous sinAddCircle :=
  continuous_quot_lift _ Real.continuous_sin

theorem measurable_sinAddCircle : Measurable sinAddCircle := continuous_sinAddCircle.measurable

/-- Chirikov standard map on `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)` with
nonlinearity parameter $K$: $(x, p) \mapsto (x + p + K \sin x, p + K \sin x) \pmod{2\pi}$. -/
noncomputable def chirikovTorusMap (K : ℝ)
    (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
  (z.1 + z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)),
    z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)))

theorem chirikovTorusMap_def (K : ℝ) : chirikovTorusMap K = fun z ↦
    (z.1 + z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)),
      z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi))) := by rfl

@[simp, grind =]
theorem chirikovTorusMap_apply (K : ℝ) (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    chirikovTorusMap K z = (z.1 + z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)),
      z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi))) := by rfl

/-- Quotient projection $\mathbb{R}^2 \to \mathbb{T}^2$ intertwines
`Dynamics.chirikovStandardMap K` with `chirikovTorusMap K`. -/
theorem chirikovTorusMap_coe (K x p : ℝ) :
    chirikovTorusMap K ((x : AddCircle (2 * Real.pi)), (p : AddCircle (2 * Real.pi))) =
      (((Dynamics.chirikovStandardMap K (x, p)).1 : AddCircle (2 * Real.pi)),
        ((Dynamics.chirikovStandardMap K (x, p)).2 : AddCircle (2 * Real.pi))) := by
  simp only [chirikovTorusMap_apply, sinAddCircle_coe, Dynamics.chirikovStandardMap_fst,
    Dynamics.chirikovStandardMap_snd, AddCircle.coe_add]

theorem chirikovTorusMap_iterate_coe (K : ℝ) (n : ℕ) (x p : ℝ) :
    (chirikovTorusMap K)^[n] ((x : AddCircle (2 * Real.pi)), (p : AddCircle (2 * Real.pi))) =
      ((((Dynamics.chirikovStandardMap K)^[n] (x, p)).1 : AddCircle (2 * Real.pi)),
        (((Dynamics.chirikovStandardMap K)^[n] (x, p)).2 : AddCircle (2 * Real.pi))) := by
  induction n generalizing x p with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chirikovTorusMap_coe, ih]

theorem continuous_chirikovTorusMap (K : ℝ) : Continuous (chirikovTorusMap K) := by
  rw [chirikovTorusMap_def]
  have hkick : Continuous fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)) := (AddCircle.continuous_mk' _).comp
    (continuous_const.mul (continuous_sinAddCircle.comp continuous_fst))
  exact ((continuous_fst.add continuous_snd).add hkick).prodMk (continuous_snd.add hkick)

theorem measurable_chirikovTorusMap (K : ℝ) : Measurable (chirikovTorusMap K) :=
  (continuous_chirikovTorusMap K).measurable

/-! ### 2. Haar probability measure preservation and exact twist Jacobian -/

/-- Normalized product Haar probability measure on
`AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`. -/
noncomputable def chirikovTorusHaar :
    Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

theorem chirikovTorusHaar_def :
    chirikovTorusHaar = AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by rfl

theorem isProbabilityMeasure_chirikovTorusHaar : IsProbabilityMeasure chirikovTorusHaar := by
  rw [chirikovTorusHaar_def]; infer_instance

instance instIsProbabilityMeasureChirikovTorusHaar : IsProbabilityMeasure chirikovTorusHaar :=
  isProbabilityMeasure_chirikovTorusHaar

/-- The Chirikov torus standard map preserves the product Haar probability measure for all
nonlinearity parameters $K \in \mathbb{R}$. -/
theorem measurePreserving_chirikovTorusMap (K : ℝ) :
    MeasurePreserving (chirikovTorusMap K) chirikovTorusHaar chirikovTorusHaar := by
  let shearV : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
    fun z ↦ (z.1, z.2 + (K * sinAddCircle z.1 : AddCircle (2 * Real.pi)))
  let shearH : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) := fun z ↦ (z.1 + z.2, z.2)
  let skew : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) := fun q ↦ (q.1, q.2 + q.1)
  have hgm : Measurable (Function.uncurry fun x p : AddCircle (2 * Real.pi) ↦
      p + (K * sinAddCircle x : AddCircle (2 * Real.pi))) := measurable_snd.add
    ((AddCircle.continuous_mk' _).measurable.comp
      ((continuous_const.mul continuous_sinAddCircle).measurable.comp measurable_fst))
  have hV : MeasurePreserving shearV chirikovTorusHaar chirikovTorusHaar := by
    rw [chirikovTorusHaar_def]
    exact (MeasurePreserving.id AddCircle.haarAddCircle).skew_product hgm (ae_of_all _ fun x ↦
      (measurePreserving_add_right AddCircle.haarAddCircle
        (K * sinAddCircle x : AddCircle (2 * Real.pi))).map_eq)
  have hskew : MeasurePreserving skew (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (MeasurePreserving.id AddCircle.haarAddCircle).skew_product (measurable_snd.add measurable_fst)
      (ae_of_all _ fun u ↦ (measurePreserving_add_right AddCircle.haarAddCircle u).map_eq)
  have hH : MeasurePreserving shearH chirikovTorusHaar chirikovTorusHaar := by
    rw [chirikovTorusHaar_def, show shearH = Prod.swap ∘ skew ∘ Prod.swap by
      ext z <;> simp [shearH, skew, add_comm]]
    exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
  rw [show chirikovTorusMap K = shearH ∘ shearV by
    ext z <;> simp [chirikovTorusMap_apply, shearH, shearV, add_assoc]]
  exact hH.comp hV

theorem chirikovStandardMap_deriv_fst_x (K x p : ℝ) :
    deriv (fun x' ↦ (Dynamics.chirikovStandardMap K (x', p)).1) x = 1 + K * Real.cos x := by
  simp only [Dynamics.chirikovStandardMap_fst]
  exact (((hasDerivAt_id x).add_const p).fun_add ((Real.hasDerivAt_sin x).const_mul K)).deriv

theorem chirikovStandardMap_deriv_snd_p (K x p : ℝ) :
    deriv (fun p' ↦ (Dynamics.chirikovStandardMap K (x, p')).2) p = 1 := by
  simp only [Dynamics.chirikovStandardMap_snd]
  exact ((hasDerivAt_id p).add_const (K * Real.sin x)).deriv

/-- Unit Jacobian determinant of the lifted Chirikov standard map via its exact monotone twist
structure in `PaperLib.Dynamics.Hamiltonian.TwistMap.Basic`. -/
theorem chirikovStandardMap_jacobian_det_one (K x p : ℝ) :
    deriv (fun x' ↦ (Dynamics.chirikovStandardMap K (x', p)).1) x *
        deriv (fun p' ↦ (Dynamics.chirikovStandardMap K (x, p')).2) p -
      deriv (fun p' ↦ (Dynamics.chirikovStandardMap K (x, p')).1) p *
        deriv (fun x' ↦ (Dynamics.chirikovStandardMap K (x', p)).2) x = 1 := by
  have hF : ContDiff ℝ 2 (Dynamics.chirikovStandardMap K) := by
    rw [show Dynamics.chirikovStandardMap K = fun z : ℝ × ℝ ↦ (z.1 + z.2 + K * Real.sin z.1,
      z.2 + K * Real.sin z.1) from funext (Dynamics.chirikovStandardMap_def K)]; fun_prop
  have hS : ContDiff ℝ 2 (Dynamics.chirikovPotential K) := by
    rw [Dynamics.chirikovPotential_def]; fun_prop
  exact (Dynamics.isExactMonotoneTwistMap_chirikovStandardMap K).jacobian_det_eq_one hF hS x p

/-! ### 3. Fixed points, trace classification, and supplementary initial condition -/

theorem chirikovTorusMap_fixed_origin (K : ℝ) : chirikovTorusMap K (0, 0) = (0, 0) := by
  simp [chirikovTorusMap_apply]

theorem chirikovTorusMap_fixed_pi_zero (K : ℝ) :
    chirikovTorusMap K ((Real.pi : AddCircle (2 * Real.pi)), 0) =
      ((Real.pi : AddCircle (2 * Real.pi)), 0) := by simp [chirikovTorusMap_apply]

theorem coe_pi_ne_zero_addCircle_two_pi : (Real.pi : AddCircle (2 * Real.pi)) ≠ 0 := by
  intro h
  have hpi : (Real.pi : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨le_rfl, by simpa using Real.two_pi_pos⟩
  linarith [Real.pi_pos, (AddCircle.coe_eq_coe_iff_of_mem_Ico hpi h0).mp (by simpa using h)]

/-- Trace $2 + K \cos x$ of the Jacobian matrix of the Chirikov standard map at $(x, p)$. -/
noncomputable def chirikovJacobianTrace (K x : ℝ) : ℝ := 2 + K * Real.cos x

theorem chirikovJacobianTrace_def (K x : ℝ) :
    chirikovJacobianTrace K x = 2 + K * Real.cos x := by rfl

theorem chirikovStandardMap_jacobian_trace (K x p : ℝ) :
    deriv (fun x' ↦ (Dynamics.chirikovStandardMap K (x', p)).1) x +
      deriv (fun p' ↦ (Dynamics.chirikovStandardMap K (x, p')).2) p = 2 + K * Real.cos x := by
  rw [chirikovStandardMap_deriv_fst_x, chirikovStandardMap_deriv_snd_p]; ring

theorem chirikovJacobianTrace_pi_elliptic {K : ℝ} (hK0 : 0 < K) (hK4 : K < 4) :
    |chirikovJacobianTrace K Real.pi| < 2 := by
  rw [chirikovJacobianTrace_def, Real.cos_pi, mul_neg_one, abs_lt]; constructor <;> linarith

theorem chirikovJacobianTrace_zero_hyperbolic {K : ℝ} (hK : 0 < K) :
    2 < chirikovJacobianTrace K 0 := by
  rw [chirikovJacobianTrace_def, Real.cos_zero, mul_one]; linarith

/-- Sticky-trajectory initial point $(x_0, p_0) = (5.490807, 0)$ on the torus. -/
noncomputable def stickyInitialPoint :
    AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) := ((5.490807 : ℝ), 0)

theorem stickyInitialPoint_def :
    stickyInitialPoint = (((5.490807 : ℝ) : AddCircle (2 * Real.pi)), 0) := by rfl

theorem stickyInitialPoint_mem_Ico : (5.490807 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
  ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

/-! ### 4. Canonical observable, Dirac ensembles, and time-averaged drift variance -/

/-- Canonical standard-map observable $O(x, p) = x p$ using representatives in $[0, 2\pi)$. -/
noncomputable def standardMapObservable
    (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  (AddCircle.equivIco (2 * Real.pi) 0 z.1 : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 z.2 : ℝ)

theorem standardMapObservable_def : standardMapObservable = fun z ↦
    (AddCircle.equivIco (2 * Real.pi) 0 z.1 : ℝ) *
      (AddCircle.equivIco (2 * Real.pi) 0 z.2 : ℝ) := by rfl

@[simp, grind =]
theorem standardMapObservable_apply (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    standardMapObservable z = (AddCircle.equivIco (2 * Real.pi) 0 z.1 : ℝ) *
      (AddCircle.equivIco (2 * Real.pi) 0 z.2 : ℝ) := by rfl

theorem standardMapObservable_coe_of_mem {x p : ℝ}
    (hx : x ∈ Set.Ico 0 (2 * Real.pi)) (hp : p ∈ Set.Ico 0 (2 * Real.pi)) :
    standardMapObservable ((x : AddCircle (2 * Real.pi)), (p : AddCircle (2 * Real.pi))) =
      x * p := by
  rw [← zero_add (2 * Real.pi)] at hx hp
  simp [standardMapObservable_apply, AddCircle.equivIco_coe_of_mem hx,
    AddCircle.equivIco_coe_of_mem hp]

theorem standardMapObservable_nonneg (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    0 ≤ standardMapObservable z :=
  mul_nonneg (AddCircle.equivIco (2 * Real.pi) 0 z.1).2.1
    (AddCircle.equivIco (2 * Real.pi) 0 z.2).2.1

theorem standardMapObservable_le (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    standardMapObservable z ≤ (2 * Real.pi) ^ 2 := by
  have h1 := (AddCircle.equivIco (2 * Real.pi) 0 z.1).2
  have h2 := (AddCircle.equivIco (2 * Real.pi) 0 z.2).2
  rw [standardMapObservable_apply]; nlinarith [h1.1, h1.2, h2.1, h2.2, Real.two_pi_pos]

theorem standardMapObservable_snd_zero (x : AddCircle (2 * Real.pi)) :
    standardMapObservable (x, 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨le_rfl, by simpa using Real.two_pi_pos⟩
  rw [standardMapObservable_apply, ← AddCircle.coe_zero, AddCircle.equivIco_coe_of_mem h0]; simp

theorem standardMapObservable_stickyInitialPoint :
    standardMapObservable stickyInitialPoint = 0 := by
  rw [stickyInitialPoint_def, standardMapObservable_snd_zero]

theorem measurable_standardMapObservable : Measurable standardMapObservable := by
  have hm : Measurable (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco _ 0 θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  rw [standardMapObservable_def]; exact (hm.comp measurable_fst).mul (hm.comp measurable_snd)

theorem integrable_standardMapObservable : Integrable standardMapObservable chirikovTorusHaar :=
  Integrable.of_bound measurable_standardMapObservable.aestronglyMeasurable ((2 * Real.pi) ^ 2)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (standardMapObservable_nonneg z)]; exact standardMapObservable_le z)

/-- Time-averaged trajectory drift variance
$\bar{\sigma}^2_N(z_0) = \frac{1}{N+1} \sum_{n=0}^N \sigma_n^2(z_0)$. -/
noncomputable def timeAvgDriftVar {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (z₀ : M) : ℝ :=
  finiteSeqMean (fun n ↦ observableDriftVar f O n z₀) N

theorem timeAvgDriftVar_def {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (z₀ : M) :
    timeAvgDriftVar f O N z₀ = finiteSeqMean (fun n ↦ observableDriftVar f O n z₀) N := by rfl

@[simp] theorem observableDriftVar_zero {M : Type*} (f : M → M) (O : M → ℝ) (z₀ : M) :
    observableDriftVar f O 0 z₀ = 0 := by
  simp [observableDriftVar_def, finiteSeqVar_def, finiteSeqMean_def]

@[simp] theorem timeAvgDriftVar_zero {M : Type*} (f : M → M) (O : M → ℝ) (z₀ : M) :
    timeAvgDriftVar f O 0 z₀ = 0 := by simp [timeAvgDriftVar_def, finiteSeqMean_def]

theorem timeAvgDriftVar_nonneg {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (z₀ : M) :
    0 ≤ timeAvgDriftVar f O N z₀ := by
  rw [timeAvgDriftVar_def, finiteSeqMean_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ observableDriftVar_nonneg f O n z₀)

/-- Ensemble drift variance for a Dirac point-mass initial distribution equals trajectory drift
variance at $z_0$ (measurable version). -/
theorem meanDriftVar_dirac {M : Type*} [MeasurableSpace M] (f : M → M) (O : M → ℝ) (N : ℕ)
    (z₀ : M) (hmeas : Measurable (observableDriftVar f O N)) :
    meanDriftVar (Measure.dirac z₀) f O N = observableDriftVar f O N z₀ := by
  rw [meanDriftVar_def, integral_dirac' _ z₀ hmeas.stronglyMeasurable]

/-- Ensemble drift variance for a Dirac point-mass initial distribution equals trajectory drift
variance at $z_0$ when singletons are measurable. -/
theorem meanDriftVar_dirac_of_singleton {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (f : M → M) (O : M → ℝ) (N : ℕ) (z₀ : M) :
    meanDriftVar (Measure.dirac z₀) f O N = observableDriftVar f O N z₀ := by
  rw [meanDriftVar_def, integral_dirac _ z₀]

/-! #### Fixed points and regular exponent $\gamma = 0$ -/

theorem observableTimeAvg_eq_of_fixedPt {M : Type*} {f : M → M} {z₀ : M} (hf : f z₀ = z₀)
    (O : M → ℝ) : observableTimeAvg f O z₀ = O z₀ :=
  observableTimeAvg_eq_of_tendsto (by
    rw [show (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) z₀) = fun _ ↦ O z₀ from
      funext fun N ↦ Function.IsFixedPt.birkhoffAverage_eq ℝ hf O (by positivity)]
    exact tendsto_const_nhds)

theorem observableDrift_eq_zero_of_fixedPt {M : Type*} {f : M → M} {z₀ : M} (hf : f z₀ = z₀)
    (O : M → ℝ) (n : ℕ) : observableDrift f O n z₀ = 0 := by
  rw [observableDrift_def, observableTimeAvg_eq_of_fixedPt hf]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Function.iterate_fixed hf, sub_self]

theorem observableDriftVar_eq_zero_of_fixedPt {M : Type*} {f : M → M} {z₀ : M} (hf : f z₀ = z₀)
    (O : M → ℝ) (N : ℕ) : observableDriftVar f O N z₀ = 0 := by
  simp [observableDriftVar_def, finiteSeqVar_eq_mean_sq_sub, finiteSeqMean_def,
    observableDrift_eq_zero_of_fixedPt hf]

theorem timeAvgDriftVar_eq_zero_of_fixedPt {M : Type*} {f : M → M} {z₀ : M} (hf : f z₀ = z₀)
    (O : M → ℝ) (N : ℕ) : timeAvgDriftVar f O N z₀ = 0 := by
  simp [timeAvgDriftVar_def, finiteSeqMean_def, observableDriftVar_eq_zero_of_fixedPt hf]

theorem timeAvgDriftVar_chirikovTorusMap_origin (K : ℝ) (O : _ → ℝ) (N : ℕ) :
    timeAvgDriftVar (chirikovTorusMap K) O N (0, 0) = 0 :=
  timeAvgDriftVar_eq_zero_of_fixedPt (chirikovTorusMap_fixed_origin K) O N

theorem timeAvgDriftVar_chirikovTorusMap_pi_zero (K : ℝ) (O : _ → ℝ) (N : ℕ) :
    timeAvgDriftVar (chirikovTorusMap K) O N ((Real.pi : AddCircle (2 * Real.pi)), 0) = 0 :=
  timeAvgDriftVar_eq_zero_of_fixedPt (chirikovTorusMap_fixed_pi_zero K) O N

/-- Cesàro limit: if trajectory drift variance converges to $L$, then its time average
$\bar{\sigma}_N^2(z_0)$ also converges to $L$. -/
theorem timeAvgDriftVar_tendsto_of_observableDriftVar_tendsto {M : Type*} {f : M → M}
    {O : M → ℝ} {z₀ : M} {L : ℝ}
    (ht : Tendsto (fun n : ℕ ↦ observableDriftVar f O n z₀) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ timeAvgDriftVar f O N z₀) atTop (𝓝 L) := by
  simpa only [timeAvgDriftVar_def, finiteSeqMean_def, Function.comp_def] using
    ht.cesaro.comp (tendsto_add_atTop_nat 1)

/-- Regular diffusion exponent $\gamma = 0$: if $\sigma_n^2(z_0) \to L > 0$, then
$\ln \bar{\sigma}_N^2(z_0) / \ln N \to 0$. -/
theorem timeAvgDiffusionExponent_tendsto_zero_of_tendsto_pos {M : Type*} {f : M → M}
    {O : M → ℝ} {z₀ : M} {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun n : ℕ ↦ observableDriftVar f O n z₀) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ Real.log (timeAvgDriftVar f O N z₀) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
  ((Real.continuousAt_log hL.ne').tendsto.comp
    (timeAvgDriftVar_tendsto_of_observableDriftVar_tendsto ht)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-! #### Periodic-orbit saturation and integrable rational rotations -/

private lemma finiteSeqMean_le_of_le {a : ℕ → ℝ} {B : ℝ} {N : ℕ} (ha : ∀ n ≤ N, a n ≤ B) :
    finiteSeqMean a N ≤ B := by
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hs : ∑ n ∈ Finset.range (N + 1), a n ≤ ((N + 1 : ℕ) : ℝ) * B :=
    (Finset.sum_le_sum fun n hn ↦ ha n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
      (by simp)
  rw [finiteSeqMean_def]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)

private lemma sum_range_periodic_sub_mean {u : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, u (n + p) = u n) (q r : ℕ) :
    ∑ m ∈ Finset.range (q * p + r), (u m - (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, u k) =
      ∑ m ∈ Finset.range r, (u m - (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, u k) := by
  have hblk : ∑ k ∈ Finset.range p, (u k - (p : ℝ)⁻¹ * ∑ j ∈ Finset.range p, u j) = 0 := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show (q + 1) * p + r = p + (q * p + r) by ring, Finset.sum_range_add, hblk, zero_add]
      simpa [add_comm p, hper] using ih

private lemma sum_range_periodic_sub_mean_abs_le {u : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, u (n + p) = u n) (n : ℕ) :
    |∑ m ∈ Finset.range n, (u m - (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, u k)| ≤
      ∑ k ∈ Finset.range p, |u k - (p : ℝ)⁻¹ * ∑ j ∈ Finset.range p, u j| := by
  rw [show n = n / p * p + n % p by rw [mul_comm, Nat.div_add_mod],
    sum_range_periodic_sub_mean hp hper (n / p) (n % p)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.mod_lt n hp).le) fun _ _ _ ↦ abs_nonneg _)

private lemma tendsto_finiteSeqMean_of_periodic {u : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, u (n + p) = u n) :
    Tendsto (fun N ↦ finiteSeqMean u N) atTop (𝓝 ((p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, u k)) := by
  set L := (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, u k
  set C := ∑ k ∈ Finset.range p, |u k - L|
  have hle : ∀ N : ℕ, |finiteSeqMean u N - L| ≤ C / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [show finiteSeqMean u N - L = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1), (u m - L)
      by rw [finiteSeqMean_def]; simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; field_simp,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (sum_range_periodic_sub_mean_abs_le hp hper (N + 1))
      (inv_nonneg.mpr hN1.le)
  have hC0 : Tendsto (fun N : ℕ ↦ C / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hC0)
    (by simpa using tendsto_const_nhds.add hC0) ?_ ?_ <;>
    · filter_upwards with N; have hN := hle N; push_cast at hN
      first | linarith [(abs_sub_le_iff.mp hN).2] | linarith [(abs_sub_le_iff.mp hN).1]

private lemma observable_iterate_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hper : f^[p] z₀ = z₀) (O : M → ℝ) (n : ℕ) : O (f^[n + p] z₀) = O (f^[n] z₀) := by
  rw [Function.iterate_add_apply, hper]

/-- Exact time average of any observable along a $p$-periodic orbit ($p > 0$). -/
theorem observableTimeAvg_eq_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) :
    observableTimeAvg f O z₀ = (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, O (f^[k] z₀) :=
  observableTimeAvg_eq_of_tendsto (by
    rw [show (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) z₀) =
        fun N ↦ finiteSeqMean (fun n ↦ O (f^[n] z₀)) N from
      funext fun N ↦ by simp [birkhoffAverage, birkhoffSum, finiteSeqMean_def, smul_eq_mul]]
    exact tendsto_finiteSeqMean_of_periodic hp (observable_iterate_periodic hper O))

theorem observableDrift_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ} (hp : 0 < p)
    (hper : f^[p] z₀ = z₀) (O : M → ℝ) (n : ℕ) :
    observableDrift f O (n + p) z₀ = observableDrift f O n z₀ := by
  rw [observableDrift_def, observableDrift_def, observableTimeAvg_eq_of_periodic hp hper O,
    show n + p + 1 = 1 * p + (n + 1) by ring]
  exact sum_range_periodic_sub_mean hp (observable_iterate_periodic hper O) 1 (n + 1)

/-- Along any $p$-periodic orbit ($p > 0$), cumulative observable drift is uniformly bounded by the
total oscillation over one period. -/
theorem observableDrift_abs_le_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) (n : ℕ) :
    |observableDrift f O n z₀| ≤
      ∑ k ∈ Finset.range p, |O (f^[k] z₀) - observableTimeAvg f O z₀| := by
  rw [observableDrift_def, observableTimeAvg_eq_of_periodic hp hper O]
  exact sum_range_periodic_sub_mean_abs_le hp (observable_iterate_periodic hper O) (n + 1)

theorem observableDriftVar_le_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) (N : ℕ) :
    observableDriftVar f O N z₀ ≤
      (∑ k ∈ Finset.range p, |O (f^[k] z₀) - observableTimeAvg f O z₀|) ^ 2 := by
  rw [observableDriftVar_def]
  refine (finiteSeqVar_le_mean_sq _ N).trans (finiteSeqMean_le_of_le fun n _ ↦ ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (observableDrift_abs_le_of_periodic hp hper O n) 2

/-- Periodic-orbit saturation: along any $p$-periodic orbit ($p > 0$), the time-averaged drift
variance $\bar{\sigma}_N^2(z_0)$ is uniformly bounded for all $N \in \mathbb{N}$. -/
theorem timeAvgDriftVar_le_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) (N : ℕ) :
    timeAvgDriftVar f O N z₀ ≤
      (∑ k ∈ Finset.range p, |O (f^[k] z₀) - observableTimeAvg f O z₀|) ^ 2 :=
  finiteSeqMean_le_of_le fun n _ ↦ observableDriftVar_le_of_periodic hp hper O n

/-- Convergence of trajectory drift variance along a $p$-periodic orbit ($p > 0$) to the
single-period variance of the cumulative drift. -/
theorem observableDriftVar_tendsto_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) :
    Tendsto (fun N : ℕ ↦ observableDriftVar f O N z₀) atTop
      (𝓝 (finiteSeqVar (fun n ↦ observableDrift f O n z₀) (p - 1))) := by
  set a : ℕ → ℝ := fun n ↦ observableDrift f O n z₀
  have ha : ∀ n, a (n + p) = a n := observableDrift_periodic hp hper O
  have h1 := tendsto_finiteSeqMean_of_periodic hp ha
  have h2 := tendsto_finiteSeqMean_of_periodic (u := fun n ↦ (a n) ^ 2) hp fun n ↦ by rw [ha n]
  rw [show finiteSeqVar a (p - 1) = (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, (a k) ^ 2 -
    ((p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, a k) ^ 2 by
      simp [finiteSeqVar_def, finiteSeqMean_def, Nat.sub_add_cancel hp]]
  simpa only [observableDriftVar_def, finiteSeqVar_def] using h2.sub (h1.pow 2)

theorem timeAvgDriftVar_tendsto_of_periodic {M : Type*} {f : M → M} {z₀ : M} {p : ℕ}
    (hp : 0 < p) (hper : f^[p] z₀ = z₀) (O : M → ℝ) :
    Tendsto (fun N : ℕ ↦ timeAvgDriftVar f O N z₀) atTop
      (𝓝 (finiteSeqVar (fun n ↦ observableDrift f O n z₀) (p - 1))) :=
  timeAvgDriftVar_tendsto_of_observableDriftVar_tendsto
    (observableDriftVar_tendsto_of_periodic hp hper O)

theorem timeAvgDiffusionExponent_tendsto_zero_of_periodic {M : Type*} {f : M → M} {z₀ : M}
    {p : ℕ} (hp : 0 < p) (hper : f^[p] z₀ = z₀) {O : M → ℝ}
    (hpos : 0 < finiteSeqVar (fun n ↦ observableDrift f O n z₀) (p - 1)) :
    Tendsto (fun N : ℕ ↦ Real.log (timeAvgDriftVar f O N z₀) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
  timeAvgDiffusionExponent_tendsto_zero_of_tendsto_pos hpos
    (observableDriftVar_tendsto_of_periodic hp hper O)

/-- Explicit $n$-step iterate of the integrable ($K = 0$) Chirikov torus standard map. -/
theorem chirikovTorusMap_zero_iterate (n : ℕ)
    (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    (chirikovTorusMap 0)^[n] z = (z.1 + n • z.2, z.2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]; simp [chirikovTorusMap_apply, succ_nsmul', add_assoc]

/-- Every rational momentum $p_0 = (m/q) \cdot 2\pi \pmod{2\pi}$ produces a periodic orbit of the
integrable ($K = 0$) Chirikov standard map. -/
theorem chirikovTorusMap_zero_periodic_of_rat (x₀ : AddCircle (2 * Real.pi)) (m : ℤ)
    {q : ℕ} (hq : 0 < q) :
    (chirikovTorusMap 0)^[q] (x₀, (((m : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) :
        AddCircle (2 * Real.pi))) =
      (x₀, (((m : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [chirikovTorusMap_zero_iterate, show q • (((m : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) :
      AddCircle (2 * Real.pi)) = 0 by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show (q : ℝ) * ((m : ℝ) / (q : ℝ) * (2 * Real.pi)) =
        (m : ℝ) * (2 * Real.pi) by field_simp, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero], add_zero]

theorem timeAvgDriftVar_chirikovTorusMap_zero_rat_le (x₀ : AddCircle (2 * Real.pi)) (m : ℤ)
    {q : ℕ} (hq : 0 < q) (O : _ → ℝ) (N : ℕ) :
    timeAvgDriftVar (chirikovTorusMap 0) O N
        (x₀, (((m : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))) ≤
      (∑ k ∈ Finset.range q, |O ((chirikovTorusMap 0)^[k] (x₀, (((m : ℝ) / (q : ℝ) *
        (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)))) - observableTimeAvg (chirikovTorusMap 0) O
        (x₀, (((m : ℝ) / (q : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)))|) ^ 2 :=
  timeAvgDriftVar_le_of_periodic hq (chirikovTorusMap_zero_periodic_of_rat x₀ m hq) O N

end

end Papers.arxiv_2507_18617
