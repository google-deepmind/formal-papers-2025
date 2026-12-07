module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10027.DiracEvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nonsingular Pushforwards for Social Transition Families and Singular-Dirac Counterexample

This module proves that all four parametric social transition families (`phiLeft`, `phiRight`,
`phiAway`, `phiToward`) of Table 1 satisfy `QuasiMeasurePreserving` on
$[0, 1]^2 \to [0, 1]$ unconditionally across the full parameter interval $\gamma \in [0, 1]$,
deduces unconditional global $C^1([0, \infty); L^1([0, 1]))$ well-posedness corollaries, identifies
the Radon–Nikodym pushforward density of `phiLeft` with the explicit Jacobian-weighted pullback
coefficient `repairedPhiLeftGainCoeff` of Appendix G, and constructs a compiling smooth-data
counterexample showing that Theorem 1 genuinely requires nonsingularity
(`QuasiMeasurePreserving`) when specialized to singular Dirac-delta transition kernels under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.10027».eq_initial_of_hasDerivWithinAt_zero_Icc`,
  `Papers.«arxiv-2512.10027».eq_initial_of_hasDerivWithinAt_zero_Ici`, and
  `Papers.«arxiv-2512.10027».exp_decay_of_hasDerivWithinAt_Ici`: real ODE conservation and
  exponential-decay helpers on $[0, T]$ and $[0, \infty)$.
- `Papers.«arxiv-2512.10027».quasiMeasurePreserving_phiLeft`,
  `Papers.«arxiv-2512.10027».quasiMeasurePreserving_phiRight`,
  `Papers.«arxiv-2512.10027».quasiMeasurePreserving_phiAway`, and
  `Papers.«arxiv-2512.10027».quasiMeasurePreserving_phiToward`: unconditional
  `QuasiMeasurePreserving` theorems on $[0, 1]^2 \to [0, 1]$ for all $\gamma \in [0, 1]$.
- `Papers.«arxiv-2512.10027».existsUnique_singleSub_phiLeft_Ici`,
  `Papers.«arxiv-2512.10027».existsUnique_singleSub_phiRight_Ici`,
  `Papers.«arxiv-2512.10027».existsUnique_singleSub_phiAway_Ici`, and
  `Papers.«arxiv-2512.10027».existsUnique_singleSub_phiToward_Ici`: global $[0, \infty)$ $C^1$
  well-posedness, positivity preservation, and unit-mass conservation for single-subsystem
  social-dynamics equations on $[0, 1]$.
- `Papers.«arxiv-2512.10027».diracGain_phiLeft_ae_eq_repairedPhiLeftGainCoeff`: almost-everywhere
  identification between the Radon–Nikodym pushforward density `diracGain` for `phiLeft` and the
  explicit Jacobian-weighted coefficient `repairedPhiLeftGainCoeff` for $0 < \gamma < 1$.
- `Papers.«arxiv-2512.10027».not_quasiMeasurePreserving_const_half` and
  `Papers.«arxiv-2512.10027».not_exists_L1_weak_solution_const_half_dirac`: smooth-data
  counterexample showing that the constant transition map $\phi(x, y) = 1/2$ satisfies unit Dirac
  mass conservation (Equation (2)), yet admits no continuous $L^1([0, 1])$-valued
  weak solution on $[0, T]$ ($T > 0$) from smooth unit-mass initial density $f_0 \equiv 1$ under
  constant encounter rate $\eta \equiv 1$.

## Source correspondence

- `main.tex`, Theorem 1 (lines 202–217), Section 3.1 / Table 1 (lines 300–382),
  Appendix B (Equation (11), lines 1052–1056), and Appendix G (lines 1524–1546).
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### Real ODE conservation and exponential-decay helpers on `[0, T]` and `[0, ∞)` -/

/-- Any scalar function on $[0, T]$ whose within-interval derivative vanishes identically equals
its initial value across $[0, T]$. -/
theorem eq_initial_of_hasDerivWithinAt_zero_Icc {g : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    g t = g 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      ContinuousOn.mono (fun s hs ↦ (hd s hs).continuousWithinAt) (Set.Icc_subset_Icc_right ht.2)
    have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦
      (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
    rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
    exact hslope.elim sub_eq_zero.mp (fun h0 ↦ absurd h0 ht_pos.ne')

/-- Any scalar function on $[0, \infty)$ whose within-ray derivative vanishes identically equals
its initial value for every $t \ge 0$. -/
theorem eq_initial_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt g 0 (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    g t = g 0 := by
  have hd_sub : ∀ s ∈ Set.Icc 0 (t + 1), HasDerivWithinAt g 0 (Set.Icc 0 (t + 1)) s :=
    fun s hs ↦ (hd s hs.1).mono (fun u hu ↦ hu.1)
  exact eq_initial_of_hasDerivWithinAt_zero_Icc hd_sub ⟨ht, by linarith⟩

/-- Exact solution $g(t) = g(0) e^{-c t}$ for any scalar function satisfying $g'(t) = -c\,g(t)$ on
$[0, \infty)$. -/
theorem exp_decay_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt g (-c * g t) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    g t = g 0 * Real.exp (-c * t) := by
  have haux : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt (fun τ ↦ Real.exp (c * τ) * g τ) 0 (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (c * τ))
        (c * Real.exp (c * s)) (Set.Ici 0) s := by
      have hlin : HasDerivAt (fun τ ↦ c * τ) c s := by simpa using (hasDerivAt_id s).const_mul c
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    have hmul := hexp.mul (hd s hs)
    exact hmul.congr_deriv (by ring)
  have heq : Real.exp (c * t) * g t = Real.exp (c * 0) * g 0 :=
    eq_initial_of_hasDerivWithinAt_zero_Ici haux ht
  rw [mul_zero, Real.exp_zero, one_mul] at heq
  calc
    g t = Real.exp (-c * t) * (Real.exp (c * t) * g t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -c * t + c * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    _ = Real.exp (-c * t) * g 0 := by rw [heq]
    _ = g 0 * Real.exp (-c * t) := mul_comm _ _

/-! ### Unconditional `QuasiMeasurePreserving` for the four social transition families -/

private lemma volume_preimage_affine_eq_zero {c d : ℝ} (hc : c ≠ 0) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE : volume E = 0) :
    volume ((fun x : ℝ ↦ c * x + d) ⁻¹' E) = 0 := by
  let F : Set ℝ := (fun z : ℝ ↦ z + d) ⁻¹' E
  have hF_meas : MeasurableSet F := (measurable_id.add_const d) hE_meas
  have hF_zero : volume F = 0 := by
    simpa only [F, measure_preimage_add_right] using hE
  have hpre : (fun x : ℝ ↦ c * x + d) ⁻¹' E = (c * ·) ⁻¹' F := rfl
  rw [hpre]
  have hsmul : (ENNReal.ofReal |c| • Measure.map (c * ·) volume) F = volume F :=
    congrArg (fun μ : Measure ℝ ↦ μ F) (Real.smul_map_volume_mul_left hc)
  rw [smul_apply, Measure.map_apply (measurable_const_mul c) hF_meas,
    smul_eq_mul, hF_zero] at hsmul
  exact (mul_eq_zero.mp hsmul).resolve_left (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'

private lemma ae_restrict_Icc_mem_Ioo :
    ∀ᵐ y ∂(Measure.restrict volume (Set.Icc (0 : ℝ) 1)), y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem : ∀ᵐ y ∂(Measure.restrict volume (Set.Icc (0 : ℝ) 1)), y ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hne0 : ∀ᵐ y ∂(Measure.restrict volume (Set.Icc (0 : ℝ) 1)), y ≠ (0 : ℝ) :=
    ae_iff.mpr (by simp)
  have hne1 : ∀ᵐ y ∂(Measure.restrict volume (Set.Icc (0 : ℝ) 1)), y ≠ (1 : ℝ) :=
    ae_iff.mpr (by simp)
  filter_upwards [hmem, hne0, hne1] with y hy hy0 hy1
  exact ⟨lt_of_le_of_ne hy.1 hy0.symm, lt_of_le_of_ne hy.2 hy1⟩

private lemma prod_unitInterval_preimage_null_of_slice {φ : ℝ → ℝ → ℝ}
    (hφ_meas : Measurable (Function.uncurry φ))
    {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hslice : ∀ y ∈ Set.Ioo (0 : ℝ) 1, volume ((fun x : ℝ ↦ φ x y) ⁻¹' E) = 0) :
    ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) (Function.uncurry φ ⁻¹' E) = 0 := by
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hs : MeasurableSet (Function.uncurry φ ⁻¹' E) := hφ_meas hE_meas
  rw [Measure.prod_apply_symm hs]
  have hae : (fun y : ℝ ↦ μ ((fun x : ℝ ↦ (x, y)) ⁻¹' (Function.uncurry φ ⁻¹' E))) =ᵐ[μ] 0 := by
    filter_upwards [ae_restrict_Icc_mem_Ioo] with y hy
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' (Function.uncurry φ ⁻¹' E) =
        (fun x : ℝ ↦ φ x y) ⁻¹' E := rfl
    have hs_slice : MeasurableSet ((fun x : ℝ ↦ φ x y) ⁻¹' E) :=
      (hφ_meas.comp (measurable_id.prodMk measurable_const)) hE_meas
    rw [Pi.zero_apply, hpre, Measure.restrict_apply hs_slice]
    exact measure_mono_null Set.inter_subset_left (hslice y hy)
  rw [lintegral_congr_ae hae]
  simp

/-- Unconditional `QuasiMeasurePreserving` property of `phiLeft γ` on $[0, 1]^2 \to [0, 1]$ for
every $\gamma \in [0, 1]$. -/
theorem quasiMeasurePreserving_phiLeft {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    QuasiMeasurePreserving (Function.uncurry (phiLeft γ))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine quasiMeasurePreserving_of_null_preimage measurableSet_Icc measurableSet_Icc
    measurableSet_Icc (measurable_uncurry_phiLeft γ)
    (fun _ hx _ hy ↦ phiLeft_mem_Icc hγ0 hγ1 hx hy) (fun hE_meas _ hE_zero ↦ ?_)
  refine prod_unitInterval_preimage_null_of_slice (measurable_uncurry_phiLeft γ) hE_meas
    fun y hy ↦ ?_
  have hc : 1 - γ * y ≠ 0 := by
    have hlt : γ * y < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hy.1.le hγ1) hy.2
    linarith
  have hfun : (fun x : ℝ ↦ phiLeft γ x y) = fun x : ℝ ↦ (1 - γ * y) * x + 0 := by
    ext x; rw [phiLeft_def]; ring
  rw [hfun]
  exact volume_preimage_affine_eq_zero hc hE_meas hE_zero

/-- Unconditional `QuasiMeasurePreserving` property of `phiRight γ` on $[0, 1]^2 \to [0, 1]$ for
every $\gamma \in [0, 1]$. -/
theorem quasiMeasurePreserving_phiRight {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    QuasiMeasurePreserving (Function.uncurry (phiRight γ))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine quasiMeasurePreserving_of_null_preimage measurableSet_Icc measurableSet_Icc
    measurableSet_Icc (measurable_uncurry_phiRight γ)
    (fun _ hx _ hy ↦ phiRight_mem_Icc hγ0 hγ1 hx hy) (fun hE_meas _ hE_zero ↦ ?_)
  refine prod_unitInterval_preimage_null_of_slice (measurable_uncurry_phiRight γ) hE_meas
    fun y hy ↦ ?_
  have hc : 1 - γ * (1 - y) ≠ 0 := by
    have h1y_nn : 0 ≤ 1 - y := by linarith [hy.2]
    have h1y_lt : 1 - y < 1 := by linarith [hy.1]
    have hlt : γ * (1 - y) < 1 := lt_of_le_of_lt (mul_le_of_le_one_left h1y_nn hγ1) h1y_lt
    linarith
  have hfun : (fun x : ℝ ↦ phiRight γ x y) =
      fun x : ℝ ↦ (1 - γ * (1 - y)) * x + γ * (1 - y) := by
    ext x; rw [phiRight_def]; ring
  rw [hfun]
  exact volume_preimage_affine_eq_zero hc hE_meas hE_zero

/-- Unconditional `QuasiMeasurePreserving` property of `phiAway γ a` on $[0, 1]^2 \to [0, 1]$ for
every $\gamma \in [0, 1]$ and every threshold $a \in \mathbb{R}$. -/
theorem quasiMeasurePreserving_phiAway {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : ℝ) :
    QuasiMeasurePreserving (Function.uncurry (phiAway γ a))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine quasiMeasurePreserving_of_null_preimage measurableSet_Icc measurableSet_Icc
    measurableSet_Icc (measurable_uncurry_phiAway γ a)
    (fun _ hx _ hy ↦ phiAway_mem_Icc hγ0 hγ1 hx hy) (fun {E} hE_meas _ hE_zero ↦ ?_)
  refine prod_unitInterval_preimage_null_of_slice (measurable_uncurry_phiAway γ a) hE_meas
    fun y hy ↦ ?_
  have hsub : (fun x : ℝ ↦ phiAway γ a x y) ⁻¹' E ⊆
      ((fun x : ℝ ↦ (1 - γ * y) * x + 0) ⁻¹' E) ∪
        ((fun x : ℝ ↦ (1 - γ * (1 - y)) * x + γ * (1 - y)) ⁻¹' E) := by
    intro x hx
    simp only [mem_preimage, mem_union] at hx ⊢
    by_cases hxa : x ≤ a
    · left
      rw [phiAway_of_le hxa, phiLeft_def] at hx
      convert hx using 1; ring
    · right
      rw [phiAway_of_gt (not_le.mp hxa), phiRight_def] at hx
      convert hx using 1; ring
  have hc1 : 1 - γ * y ≠ 0 := by
    linarith [lt_of_le_of_lt (mul_le_of_le_one_left hy.1.le hγ1) hy.2]
  have hc2 : 1 - γ * (1 - y) ≠ 0 := by
    have h1y_nn : 0 ≤ 1 - y := by linarith [hy.2]
    have h1y_lt : 1 - y < 1 := by linarith [hy.1]
    linarith [lt_of_le_of_lt (mul_le_of_le_one_left h1y_nn hγ1) h1y_lt]
  exact measure_mono_null hsub (measure_union_null
    (volume_preimage_affine_eq_zero hc1 hE_meas hE_zero)
    (volume_preimage_affine_eq_zero hc2 hE_meas hE_zero))

/-- Unconditional `QuasiMeasurePreserving` property of `phiToward γ a` on $[0, 1]^2 \to [0, 1]$ for
every $\gamma \in [0, 1]$ and $a \in [0, 1]$. -/
theorem quasiMeasurePreserving_phiToward {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    QuasiMeasurePreserving (Function.uncurry (phiToward γ a))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine quasiMeasurePreserving_of_null_preimage measurableSet_Icc measurableSet_Icc
    measurableSet_Icc (measurable_uncurry_phiToward γ a)
    (fun _ hx _ hy ↦ phiToward_mem_Icc hγ0 hγ1 ha hx hy) (fun {E} hE_meas _ hE_zero ↦ ?_)
  refine prod_unitInterval_preimage_null_of_slice (measurable_uncurry_phiToward γ a) hE_meas
    fun y hy ↦ ?_
  have hsub : (fun x : ℝ ↦ phiToward γ a x y) ⁻¹' E ⊆
      ((fun x : ℝ ↦ (1 - γ * (1 - y)) * x + γ * a * (1 - y)) ⁻¹' E) ∪
        ((fun x : ℝ ↦ (1 - γ * y) * x + γ * a * y) ⁻¹' E) := by
    intro x hx
    simp only [mem_preimage, mem_union] at hx ⊢
    by_cases hxa : x ≤ a
    · left
      rw [phiToward_of_le hxa] at hx
      convert hx using 1; ring
    · right
      rw [phiToward_of_gt (not_le.mp hxa)] at hx
      convert hx using 1; ring
  have hc1 : 1 - γ * (1 - y) ≠ 0 := by
    have h1y_nn : 0 ≤ 1 - y := by linarith [hy.2]
    have h1y_lt : 1 - y < 1 := by linarith [hy.1]
    linarith [lt_of_le_of_lt (mul_le_of_le_one_left h1y_nn hγ1) h1y_lt]
  have hc2 : 1 - γ * y ≠ 0 := by
    linarith [lt_of_le_of_lt (mul_le_of_le_one_left hy.1.le hγ1) hy.2]
  exact measure_mono_null hsub (measure_union_null
    (volume_preimage_affine_eq_zero hc1 hE_meas hE_zero)
    (volume_preimage_affine_eq_zero hc2 hE_meas hE_zero))

/-! ### Single-subsystem global $C^1$ well-posedness corollaries on $[0, 1]$ -/

/-- Global $C^1([0, \infty); L^1([0, 1]))$ existence, uniqueness, positivity, and unit-mass
conservation for the single-subsystem Dirac-delta kinetic equation ($\eta \equiv 1$ on
$D_0 = [0, 1]$) with any nonsingular transition map $\phi_0$. -/
theorem existsUnique_singleSub_unitInterval_dirac_Ici {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    {f₀ : KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ φ₀) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
            (fun _ _ ↦ 0) (fun _ _ ↦ φ₀) (fun _ _ _ _ ↦ 1) (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_dirac_kinetic_solution_Ici (Cη := 1)
    (fun _ ↦ measurableSet_Icc) (fun _ _ ↦ measurable_const)
    (fun _ _ _ _ _ _ ↦ zero_le_one) zero_lt_one (fun _ _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ hφ₀_qmp) hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1$ well-posedness on $[0, \infty)$ for the single-subsystem lowering
model `phiLeft γ` ($\gamma \in [0, 1]$). -/
theorem existsUnique_singleSub_phiLeft_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f₀ : KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
            (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_singleSub_unitInterval_dirac_Ici (quasiMeasurePreserving_phiLeft hγ0 hγ1)
    hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1$ well-posedness on $[0, \infty)$ for the single-subsystem reinforcing
model `phiRight γ` ($\gamma \in [0, 1]$). -/
theorem existsUnique_singleSub_phiRight_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f₀ : KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
            (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_singleSub_unitInterval_dirac_Ici (quasiMeasurePreserving_phiRight hγ0 hγ1)
    hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1$ well-posedness on $[0, \infty)$ for the single-subsystem repulsive
threshold model `phiAway γ a` ($\gamma \in [0, 1]$, $a \in \mathbb{R}$). -/
theorem existsUnique_singleSub_phiAway_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : ℝ)
    {f₀ : KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
            (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_singleSub_unitInterval_dirac_Ici (quasiMeasurePreserving_phiAway hγ0 hγ1 a)
    hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1$ well-posedness on $[0, \infty)$ for the single-subsystem attractive
threshold model `phiToward γ a` ($\gamma \in [0, 1]$, $a \in [0, 1]$). -/
theorem existsUnique_singleSub_phiToward_Ici {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f₀ : KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
            (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_singleSub_unitInterval_dirac_Ici (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    hf₀_nonneg hf₀_mass

/-! ### Radon–Nikodym consistency with Appendix G's `repairedPhiLeftGainCoeff` -/

/-- Almost-everywhere agreement on $[0, 1]$ between the Radon–Nikodym pushforward density
`diracGain` for `phiLeft γ` ($0 < \gamma < 1$) and the explicit Jacobian-weighted line-integral
density `repairedPhiLeftGainCoeff γ η Bp Bq`. -/
theorem diracGain_phiLeft_ae_eq_repairedPhiLeftGainCoeff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {η : ℝ → ℝ → ℝ} (hη_cont : Continuous (Function.uncurry η))
    (hη_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η x y)
    {Bp Bq : ℝ → ℝ} (hBp : Continuous Bp) (hBq : Continuous Bq) :
    let D₁ : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let hBp_lp : MemLp Bp 1 (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
      memLp_one_iff_integrable.mpr (hBp.continuousOn.integrableOn_compact isCompact_Icc)
    let hBq_lp : MemLp Bq 1 (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
      memLp_one_iff_integrable.mpr (hBq.continuousOn.integrableOn_compact isCompact_Icc)
    let uBp : KineticSpace 1 D₁ := WithLp.toLp 1 fun _ ↦ hBp_lp.toLp Bp
    let uBq : KineticSpace 1 D₁ := WithLp.toLp 1 fun _ ↦ hBq_lp.toLp Bq
    (diracGain D₁ (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ ↦ η) uBp uBq 0 : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)]
      repairedPhiLeftGainCoeff γ η Bp Bq := by
  intro D₁ hBp_lp hBq_lp uBp uBq
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hK2 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Cη, hCη⟩ := hK2.exists_bound_of_continuousOn hη_cont.continuousOn
  have hη_bdd : ∀ (h k : Fin 1), ∀ x ∈ D₁ h, ∀ y ∈ D₁ k, η x y ≤ Cη := fun _ _ x hx y hy ↦
    (le_abs_self (η x y)).trans (by simpa [Real.norm_eq_abs] using hCη (x, y) ⟨hx, hy⟩)
  let g : ℝ → ℝ → ℝ := fun x y ↦ η x y * Bp x * Bq y
  have hg_cont : Continuous (Function.uncurry g) := by
    have h : Function.uncurry g = fun p : ℝ × ℝ ↦ Function.uncurry η p * Bp p.1 * Bq p.2 := rfl
    rw [h]
    exact (hη_cont.mul (hBp.comp continuous_fst)).mul (hBq.comp continuous_snd)
  have hg_int : IntegrableOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      volume := hg_cont.continuousOn.integrableOn_compact hK2
  have hrep_int : Integrable (repairedPhiLeftGainCoeff γ η Bp Bq) μ := by
    obtain ⟨MB, hMB⟩ := hK2.exists_bound_of_continuousOn hg_cont.continuousOn
    have hmeas : StronglyMeasurable (repairedPhiLeftGainCoeff γ η Bp Bq) := by
      have hbody : Measurable (fun q : ℝ × ℝ ↦
          if q.2 ∈ Set.Icc 0 (min 1 ((1 - q.1) / γ)) then
            (1 - γ * q.2)⁻¹ * (η (q.1 / (1 - γ * q.2)) q.2 *
              Bp (q.1 / (1 - γ * q.2)) * Bq q.2)
          else 0) := by
        have hset : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ min 1 ((1 - q.1) / γ)} :=
          (measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_const.min ((measurable_const.sub measurable_fst).div_const γ)))
        have harg : Measurable (fun q : ℝ × ℝ ↦ q.1 / (1 - γ * q.2)) :=
          measurable_fst.div (measurable_const.sub (measurable_const.mul measurable_snd))
        have hinner : Measurable (fun q : ℝ × ℝ ↦
            (1 - γ * q.2)⁻¹ * (η (q.1 / (1 - γ * q.2)) q.2 *
              Bp (q.1 / (1 - γ * q.2)) * Bq q.2)) :=
          (measurable_const.sub (measurable_const.mul measurable_snd)).inv.mul
            (((hη_cont.measurable.comp (harg.prodMk measurable_snd)).mul
              (hBp.measurable.comp harg)).mul (hBq.measurable.comp measurable_snd))
        exact Measurable.ite hset hinner measurable_const
      have heq : repairedPhiLeftGainCoeff γ η Bp Bq = fun u ↦
          ∫ y, (if y ∈ Set.Icc 0 (min 1 ((1 - u) / γ)) then
            (1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y)
          else 0) ∂volume := by
        ext u
        rw [repairedPhiLeftGainCoeff_def, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Set.Icc 0 (min 1 ((1 - u) / γ)) <;> simp [hy]
      rw [heq]
      exact hbody.stronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 - γ)⁻¹ * |MB|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [repairedPhiLeftGainCoeff_def, Real.norm_eq_abs]
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    have hsub_y : Set.Icc 0 (min 1 ((1 - u) / γ)) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun y hy ↦ ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    have hden_ne : ∀ z ∈ Set.Icc 0 (min 1 ((1 - u) / γ)), 1 - γ * z ≠ 0 := by
      intro z hz
      have hz1 : z ≤ 1 := hz.2.trans (min_le_left _ _)
      linarith [mul_le_of_le_one_right hγ0.le hz1]
    have hden_cont : ContinuousOn (fun y : ℝ ↦ 1 - γ * y)
        (Set.Icc 0 (min 1 ((1 - u) / γ))) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    have harg_cont : ContinuousOn (fun y : ℝ ↦ u / (1 - γ * y))
        (Set.Icc 0 (min 1 ((1 - u) / γ))) :=
      continuousOn_const.div hden_cont hden_ne
    have hint_y : IntegrableOn (fun y ↦
        (1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y))
        (Set.Icc 0 (min 1 ((1 - u) / γ))) volume :=
      ((hden_cont.inv₀ hden_ne).mul
        (((hη_cont.comp_continuousOn (harg_cont.prodMk continuousOn_id)).mul
          (hBp.comp_continuousOn harg_cont)).mul hBq.continuousOn)).integrableOn_compact
        isCompact_Icc
    calc
      |∫ y in Set.Icc 0 (min 1 ((1 - u) / γ)),
          (1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y)|
        ≤ ∫ y in Set.Icc 0 (min 1 ((1 - u) / γ)),
            ‖(1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Icc 0 (min 1 ((1 - u) / γ)), (1 - γ)⁻¹ * |MB| := by
          refine setIntegral_mono_on hint_y.norm (integrableOn_const (by simp)) measurableSet_Icc
            fun y hy ↦ ?_
          have hyI : y ∈ Set.Icc (0 : ℝ) 1 := hsub_y hy
          have h1γy_ge : 1 - γ ≤ 1 - γ * y := by linarith [mul_le_of_le_one_right hγ0.le hyI.2]
          have h1γy_pos : 0 < 1 - γ * y := lt_of_lt_of_le h1γ_pos h1γy_ge
          have hinv_le : (1 - γ * y)⁻¹ ≤ (1 - γ)⁻¹ := inv_anti₀ h1γ_pos h1γy_ge
          have hxI : u / (1 - γ * y) ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg hu.1 h1γy_pos.le, (div_le_one h1γy_pos).mpr ?_⟩
            have hy_up : γ * y ≤ 1 - u :=
              (le_div_iff₀' hγ0).mp (hy.2.trans (min_le_right _ _))
            linarith
          have hg_le : ‖g (u / (1 - γ * y)) y‖ ≤ |MB| :=
            (hMB (u / (1 - γ * y), y) ⟨hxI, hyI⟩).trans (le_abs_self MB)
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr h1γy_pos.le)]
          exact mul_le_mul hinv_le hg_le (norm_nonneg _) (inv_nonneg.mpr h1γ_pos.le)
      _ ≤ (1 - γ)⁻¹ * |MB| := by
          rw [setIntegral_const, Real.volume_real_Icc, sub_zero, smul_eq_mul]
          have hlen_le : max (min 1 ((1 - u) / γ)) 0 ≤ 1 :=
            max_le (min_le_left _ _) zero_le_one
          exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr h1γ_pos.le) (abs_nonneg _))
            hlen_le
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ hrep_int.integrableOn) fun s hs _ ↦ ?_
  let ψ : ℝ → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ1 : ∀ x, |ψ x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]
  have hind : ∀ w : ℝ → ℝ, (∫ u in s, w u ∂μ) = ∫ u in Set.Icc (0 : ℝ) 1, ψ u * w u := by
    intro w
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ s <;> simp [ψ, hu]
  rw [hind, hind, integral_test_mul_diracGain (fun _ ↦ measurableSet_Icc)
    (fun _ _ ↦ hη_cont.measurable) (fun _ _ x hx y hy ↦ hη_nonneg x hx y hy) hη_bdd
    (fun _ _ ↦ quasiMeasurePreserving_phiLeft hγ0.le hγ1.le) uBp uBq 0 hψ_meas ⟨1, hψ1⟩]
  simp only [Fin.sum_univ_one, Fin.isValue, ↓reduceIte]
  simp_rw [repairedPhiLeftGainCoeff_def]
  have hψ_norm1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖ψ u‖ ≤ 1 := fun u _ ↦ by
    simpa [Real.norm_eq_abs] using hψ1 u
  have hpull := setIntegral_phiLeft_pullback hγ0 hγ1 hg_cont.measurable hg_int hψ_meas hψ_norm1
  dsimp only [g] at hpull
  rw [← hpull]
  have huBp_ae : (uBp 0 : ℝ → ℝ) =ᵐ[μ] Bp := hBp_lp.coeFn_toLp
  have huBq_ae : (uBq 0 : ℝ → ℝ) =ᵐ[μ] Bq := hBq_lp.coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [huBp_ae] with x hx
  refine integral_congr_ae ?_
  filter_upwards [huBq_ae] with y hy
  rw [hx, hy]; ring

/-! ### Compiling Singular-Dirac Counterexample for Theorem 1 (`README.md#formalization-notes`) -/

/-- The constant transition map $\phi(x, y) = 1/2$ maps $[0, 1]^2$ into $[0, 1]$ and assigns unit
Dirac mass to $[0, 1]$ for all $(x, y) \in [0, 1]^2$, yet fails `QuasiMeasurePreserving` on
$[0, 1]^2 \to [0, 1]$ because it collapses Lebesgue measure onto the null singleton $\{1/2\}$. -/
theorem not_quasiMeasurePreserving_const_half :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (diracTransitionMeasure (fun _ _ ↦ (1 / 2 : ℝ)) x y).real (Set.Icc (0 : ℝ) 1) = 1) ∧
    ¬ QuasiMeasurePreserving (Function.uncurry (fun _ _ : ℝ ↦ (1 / 2 : ℝ)))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨fun x _ y _ ↦ ?_, fun hqmp ↦ ?_⟩
  · rw [measureReal_diracTransitionMeasure_eq_ite (fun _ _ ↦ (1 / 2 : ℝ)) measurableSet_Icc x y]
    norm_num
  · let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
    have hsing_zero : μ {(1 / 2 : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton (1 / 2 : ℝ))
    have hmap_zero : Measure.map (Function.uncurry (fun _ _ : ℝ ↦ (1 / 2 : ℝ)))
        (μ.prod μ) {(1 / 2 : ℝ)} = 0 :=
      hqmp.absolutelyContinuous hsing_zero
    have hfn : Function.uncurry (fun _ _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ) := rfl
    rw [hfn, Measure.map_apply measurable_const (measurableSet_singleton _)] at hmap_zero
    have hpre : (fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)) ⁻¹' {(1 / 2 : ℝ)} = Set.univ := by
      ext ⟨x, y⟩; simp
    have huniv : (μ.prod μ) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have h1 : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
      rw [h1, mul_one]
    rw [hpre, huniv] at hmap_zero
    exact one_ne_zero hmap_zero

/-- Smooth constant unit-density initial state $f_0 \equiv 1$ in $L^1([0, 1])$. -/
noncomputable def unitConstInitialState :
    KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) :=
  WithLp.toLp 1 fun _ ↦
    (memLp_one_iff_integrable.mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)).toLp
      (fun _ ↦ (1 : ℝ))

/-- Unfolding identity for `unitConstInitialState`. -/
theorem unitConstInitialState_def :
    unitConstInitialState = WithLp.toLp 1 fun _ ↦
      (memLp_one_iff_integrable.mpr
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)).toLp
        (fun _ ↦ (1 : ℝ)) := by rfl

/-- Almost-everywhere evaluation of `unitConstInitialState` on $[0, 1]$ as the constant function
$1$. -/
theorem unitConstInitialState_coeFn_ae :
    (unitConstInitialState 0 : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
  (memLp_one_iff_integrable.mpr
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)).coeFn_toLp

/-- `unitConstInitialState` is componentwise non-negative and has unit total mass
$\int_0^1 f_0(u)\,du = 1$. -/
theorem isNonnegState_and_totalMass_unitConstInitialState :
    IsNonnegState unitConstInitialState ∧ totalMass unitConstInitialState = 1 := by
  refine ⟨?_, ?_⟩
  · rw [isNonnegState_iff]; intro i; rw [Subsingleton.elim i 0]
    filter_upwards [unitConstInitialState_coeFn_ae] with u hu
    rw [Pi.zero_apply, hu]; exact zero_le_one
  · rw [totalMass_def, Fin.sum_univ_one, subsystemMass_def,
      integral_congr_ae unitConstInitialState_coeFn_ae]
    simp [Real.volume_real_Icc]

/-- For the constant transition map $\phi(x, y) = 1/2 \in [0, 1]$, constant positive bounded
encounter rate $\eta \equiv 1$, and smooth non-negative unit-mass initial state
`unitConstInitialState` ($f_0 \equiv 1$), for every $T > 0$ **no** trajectory
$f : \mathbb{R} \to L^1([0, 1])$ with $f(0) = f_0$ satisfies the weak test-function kinetic
evolution equation on $[0, T]$ (because the measure-valued evolution
$(1 - e^{-t})\delta_{1/2} + e^{-t}\,\mathrm{Leb}|_{[0,1]}$ immediately forms a singular point mass
at $u = 1/2$). -/
theorem not_exists_L1_weak_solution_const_half_dirac {T : ℝ} (hT : 0 < T) :
    ¬ ∃ f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
      f 0 = unitConstInitialState ∧
      ∀ ψ : ℝ → ℝ, Continuous ψ → ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u)
          ((∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              ψ (1 / 2) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) -
            ∫ u in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              ψ u * (f t 0 : ℝ → ℝ) u * (f t 0 : ℝ → ℝ) y)
          (Set.Icc 0 T) t := by
  rintro ⟨f, hf0, hweak⟩
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  let m : ℝ → ℝ := fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, (f τ 0 : ℝ → ℝ) u
  have hm0 : m 0 = 1 := by
    have h1 := isNonnegState_and_totalMass_unitConstInitialState.2
    rw [totalMass_def, Fin.sum_univ_one, subsystemMass_def] at h1
    simpa [m, hf0] using h1
  have hm_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt m 0 (Set.Icc 0 T) t := by
    intro t ht
    have hd := hweak (fun _ ↦ 1) continuous_const t ht
    simp only [one_mul] at hd
    exact hd.congr_deriv (sub_self _)
  have hm_one : ∀ t ∈ Set.Icc 0 T, m t = 1 := fun t ht ↦
    (eq_initial_of_hasDerivWithinAt_zero_Icc hm_deriv ht).trans hm0
  let ψseq : ℕ → ℝ → ℝ := fun k u ↦ max 0 (1 - (k : ℝ) * |u - 1 / 2|)
  have hψ_cont : ∀ k, Continuous (ψseq k) := fun k ↦
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have hψ_half : ∀ k, ψseq k (1 / 2) = 1 := fun k ↦ by simp [ψseq]
  have hψ_bdd : ∀ k u, |ψseq k u| ≤ 1 := fun k u ↦ by
    have hnn : 0 ≤ ψseq k u := le_max_left 0 _
    have hle : ψseq k u ≤ 1 :=
      max_le zero_le_one (by linarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (u - 1 / 2))])
    rw [abs_of_nonneg hnn]
    exact hle
  let g : ℕ → ℝ → ℝ := fun k τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψseq k u * (f τ 0 : ℝ → ℝ) u
  have hg_sol : ∀ k, g k T = 1 - Real.exp (-T) + Real.exp (-T) * g k 0 := by
    intro k
    have hg_ode : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (g k) (1 - g k t) (Set.Icc 0 T) t := by
      intro t ht
      have hd := hweak (ψseq k) (hψ_cont k) t ht
      refine hd.congr_deriv ?_
      rw [hψ_half k]
      have hgain : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
          1 * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) = m t * m t := by
        simp_rw [one_mul, integral_const_mul, integral_mul_const]
        rfl
      have hloss : (∫ u in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
          ψseq k u * (f t 0 : ℝ → ℝ) u * (f t 0 : ℝ → ℝ) y) = g k t * m t := by
        simp_rw [integral_const_mul, integral_mul_const]
        rfl
      rw [hgain, hloss, hm_one t ht, mul_one, mul_one]
    have haux : ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ Real.exp τ * (g k τ - 1)) 0 (Set.Icc 0 T) t := by
      intro t ht
      have hexp : HasDerivWithinAt Real.exp (Real.exp t) (Set.Icc 0 T) t :=
        (Real.hasDerivAt_exp t).hasDerivWithinAt
      have hsub : HasDerivWithinAt (fun τ ↦ g k τ - 1) (1 - g k t) (Set.Icc 0 T) t :=
        (hg_ode t ht).sub_const 1
      exact (hexp.mul hsub).congr_deriv (by ring)
    have hconst : Real.exp T * (g k T - 1) = Real.exp 0 * (g k 0 - 1) :=
      eq_initial_of_hasDerivWithinAt_zero_Icc haux ⟨hT.le, le_rfl⟩
    rw [Real.exp_zero, one_mul] at hconst
    have hmul : Real.exp (-T) * (Real.exp T * (g k T - 1)) = Real.exp (-T) * (g k 0 - 1) :=
      congrArg (Real.exp (-T) * ·) hconst
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    linarith
  have hψ_tendsto : ∀ u ≠ (1 / 2 : ℝ), Tendsto (fun k : ℕ ↦ ψseq k u) atTop (𝓝 0) := by
    intro u hu
    have hpos : 0 < |u - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hu)
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    obtain ⟨K, hK⟩ := exists_nat_gt (|u - 1 / 2|⁻¹)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_gt : |u - 1 / 2|⁻¹ < (k : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hk)
    have hmul_gt : 1 < (k : ℝ) * |u - 1 / 2| := by
      calc
        1 = |u - 1 / 2|⁻¹ * |u - 1 / 2| := (inv_mul_cancel₀ hpos.ne').symm
        _ < (k : ℝ) * |u - 1 / 2| := mul_lt_mul_of_pos_right hk_gt hpos
    exact (max_eq_left (by linarith)).symm
  have hae_ne : ∀ᵐ u ∂μ, u ≠ (1 / 2 : ℝ) :=
    ae_iff.mpr (by simp [μ])
  have hg_lim : ∀ τ : ℝ, Tendsto (fun k : ℕ ↦ g k τ) atTop (𝓝 0) := by
    intro τ
    have h0 : (0 : ℝ) = ∫ _ in Set.Icc (0 : ℝ) 1, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖(f τ 0 : ℝ → ℝ) u‖)
      (fun k ↦ ((hψ_cont k).measurable.aestronglyMeasurable.mul
        (L1.integrable_coeFn (f τ 0)).aestronglyMeasurable))
      (L1.integrable_coeFn (f τ 0)).norm
      (fun k ↦ Eventually.of_forall fun u ↦ ?_)
      ?_
    · rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hψ_bdd k u) (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [hae_ne] with u hu
      simpa using (hψ_tendsto u hu).mul_const ((f τ 0 : ℝ → ℝ) u)
  have hrhs_lim : Tendsto (fun k : ℕ ↦ 1 - Real.exp (-T) + Real.exp (-T) * g k 0)
      atTop (𝓝 (1 - Real.exp (-T))) := by
    simpa using tendsto_const_nhds.add ((hg_lim 0).const_mul (Real.exp (-T)))
  have hlhs_lim : Tendsto (fun k : ℕ ↦ 1 - Real.exp (-T) + Real.exp (-T) * g k 0)
      atTop (𝓝 0) := by
    simpa [funext hg_sol] using hg_lim T
  have heq : (0 : ℝ) = 1 - Real.exp (-T) := tendsto_nhds_unique hlhs_lim hrhs_lim
  have hexp_lt : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

end Papers.arxiv_2512_10027
