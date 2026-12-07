module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.VariationalLSC
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Existence of Optimal BV Controls (Theorem 3.1)

Direct-method existence of an optimal bounded-variation control $u^* \in \mathscr{U}_{\mathrm{ad}}$
and its corresponding Carathéodory trajectory $x^*$ (**Theorem 3.1**,
`\label{thm:optControlsExist}`) solving `\eqref{eq:optControlProb}` in Section 3.1
(`\label{sec:OptControl}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09075».exists_optimalControl`: **Theorem 3.1** (reduced-cost minimization over
  $\mathscr{U}_{\mathrm{ad}}$).
* `Papers.«arxiv-2509.09075».exists_optimalControl_trajectory`: **Theorem 3.1**
  (`\eqref{eq:optControlProb}`, joint optimal control-trajectory minimization).

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 3
  (`\label{sec:OptControl}`), Theorem 3.1 (`\label{thm:optControlsExist}`, lines 334–358).
  Step 1 (`\eqref{eq:gonnaTakeALimit}`, line 347) in `WeakL2Convergence` uses the repaired
  integration-by-parts minus sign of `SatisfiesBehavioralWeakEq` (see
  `README.md#formalization-notes`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

private theorem continuousOn_memLp_two_Icc {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg.norm
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) M₀ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hM₀ ⟨t, ht, rfl⟩

/-- **Theorem 3.1 (`\label{thm:optControlsExist}`, reduced-cost form)**: if `r` is convex and
lower semicontinuous on $\mathbb{R}^6_{\ge 0}$, `ℓ` is convex and lower semicontinuous on
$U_{\mathrm{ad}}$, and `x₀` has nonnegative components, there exists an optimal control
$u^* \in \mathscr{U}_{\mathrm{ad}}$ minimizing $u \mapsto J(\mathcal{S}(u), u)$ over
$\mathscr{U}_{\mathrm{ad}}$. -/
theorem exists_optimalControl
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hM : 0 ≤ M) (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {r : EuclideanSpace ℝ (Fin 6) → ℝ} {ℓ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
    (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
    (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
    (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax)) :
    ∃ uStar ∈ admissibleControls αMax ηMax μMax νMax M T,
      IsMinOn (reducedCost b δ β γ ξ μStar r ℓ T x₀)
        (admissibleControls αMax ηMax μMax νMax M T) uStar := by
  let Uad := admissibleControls αMax ηMax μMax νMax M T
  let Jred := reducedCost b δ β γ ξ μStar r ℓ T x₀
  have hU_ne : (Jred '' Uad).Nonempty :=
    ⟨Jred 0, 0, zero_mem_admissibleControls T hα0 hη0 hμ0 hν0 hM, rfl⟩
  have hbdd : BddBelow (Jred '' Uad) :=
    bddBelow_reducedCost_admissibleControls
      hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc
  let J₀ : ℝ := sInf (Jred '' Uad)
  -- Minimizing sequence `u_seq k ∈ Uad` with `Jred (u_seq k) → J₀`
  have hmin_seq : ∀ k : ℕ, ∃ u ∈ Uad, Jred u < J₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨val, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hU_ne
      (lt_add_of_pos_right J₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨u, hu, hlt⟩
  choose u_seq hu_seq hJ_lt using hmin_seq
  have hu_seq_m : ∀ k, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) :=
    fun k ↦ (mem_admissibleControls_iff.mp (hu_seq k)).2.1
  have hJ_upper : Tendsto (fun k : ℕ ↦ J₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 J₀) := by
    simpa using (tendsto_const_nhds (x := J₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hJ_tend : Tendsto (fun k ↦ Jred (u_seq k)) atTop (𝓝 J₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ_upper
      (fun k ↦ csInf_le hbdd ⟨u_seq k, hu_seq k, rfl⟩) (fun k ↦ (hJ_lt k).le)
  -- Uniform `L^2` bound on `u_seq` and extraction of a weakly convergent subsequence
  let C_u : ℝ := max 0 (αMax + ηMax + μMax + νMax)
  have hu_L2_bdd : ∀ k, ∫ t in 0..T, ‖u_seq k t‖ ^ 2 ≤ (C_u * Real.sqrt T) ^ 2 := fun k ↦ by
    have hk_lp := (hu_seq_m k).memLp 2
    have hiv : IntervalIntegrable (fun t ↦ ‖u_seq k t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hk_lp.integrable_norm_pow two_ne_zero)
    have hae : (fun t ↦ ‖u_seq k t‖ ^ 2) ≤ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ C_u ^ 2 := by
      filter_upwards [(hu_seq_m k).ae_mem] with t ht
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_of_mem_admissibleControlBox ht).trans (le_max_right _ _)) 2
    calc ∫ t in 0..T, ‖u_seq k t‖ ^ 2
        ≤ ∫ _t in 0..T, C_u ^ 2 :=
            intervalIntegral.integral_mono_ae_restrict hT hiv intervalIntegrable_const hae
      _ = (C_u * Real.sqrt T) ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow,
              Real.sq_sqrt hT, mul_comm]
  obtain ⟨φ, uStar, hφ, hu_weak⟩ :=
    exists_subseq_isWeakL2Tendsto hT (fun k ↦ (hu_seq_m k).memLp 2) hu_L2_bdd
  -- Step 2: `uStar ∈ Uad` and `x_sub k := S(u_seq (φ k)) → xStar := S(uStar)` strongly in `L^2`
  obtain ⟨huStar_mem, hx_L2⟩ :=
    tendsto_L2_controlToState_of_weakL2 hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      (fun k ↦ hu_seq (φ k)) hu_weak
  let x_sub := fun k ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq (φ k))
  let xStar := controlToState b δ β γ ξ μStar T x₀ uStar
  have hx_sub_lp : ∀ k, MemLp (x_sub k) 2 (volume.restrict (Icc 0 T)) := fun k ↦
    continuousOn_memLp_two_Icc
      (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        (hu_seq_m (φ k))).1.continuousOn
  have hxStar_lp : MemLp xStar 2 (volume.restrict (Icc 0 T)) :=
    continuousOn_memLp_two_Icc
      (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        (mem_admissibleControls_iff.mp huStar_mem).2.1).1.continuousOn
  have hx_weak : IsWeakL2Tendsto T x_sub xStar :=
    isWeakL2Tendsto_of_tendsto_L2 hT hx_sub_lp hxStar_lp hx_L2
  -- Step 3: Weak lower semicontinuity of state and control integral functionals
  let B : ℝ := max (totalPop x₀) (b / δ)
  let bState : Fin 6 → ℝ := fun _ ↦ B
  have hbState : ∀ i : Fin 6, 0 ≤ bState i :=
    fun _ ↦ (totalPop_nonneg hx₀).trans (le_max_left _ _)
  have hState_sub : {z : EuclideanSpace ℝ (Fin 6) | ∀ i : Fin 6, z i ∈ Icc 0 (bState i)} ⊆
      ODE.nonnegOrthant (Fin 6) := fun z hz i ↦ (hz i).1
  have hx_box : ∀ k, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ i : Fin 6, x_sub k t i ∈ Icc 0 (bState i) := fun k ↦ by
    obtain ⟨_, hnn, _, htot⟩ :=
      isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        (hu_seq_m (φ k))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht i
    exact ⟨hnn t ht i, (coord_le_totalPop (hnn t ht) i).trans (htot t ht)⟩
  let bCtrl : Fin 4 → ℝ := ![αMax, ηMax, μMax, νMax]
  have hbCtrl : ∀ i : Fin 4, 0 ≤ bCtrl i :=
    fun i ↦ by fin_cases i <;> simp [bCtrl, hα0, hη0, hμ0, hν0]
  have hCtrl_sub : {z : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, z i ∈ Icc 0 (bCtrl i)} ⊆
      admissibleControlBox αMax ηMax μMax νMax := fun z hz ↦
    mem_admissibleControlBox_iff.mpr ⟨hz 0, hz 1, hz 2, hz 3⟩
  have hu_box : ∀ k, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ i : Fin 4, u_seq (φ k) t i ∈ Icc 0 (bCtrl i) := fun k ↦ by
    filter_upwards [(hu_seq_m (φ k)).ae_mem] with t ht i
    have hbox := mem_admissibleControlBox_iff.mp ht
    fin_cases i <;> simp only [bCtrl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.reduceFinMk]
    · exact hbox.1
    · exact hbox.2.1
    · exact hbox.2.2.1
    · exact hbox.2.2.2
  obtain ⟨hr_seq_int, hr_star_int, hr_lim, hr_bdd_low, hr_bdd_up⟩ :=
    integral_le_liminf_of_isWeakL2Tendsto hbState hState_sub hr_conv hr_lsc hT hx_box hx_weak
  obtain ⟨hℓ_seq_int, hℓ_star_int, hℓ_lim, hℓ_bdd_low, hℓ_bdd_up⟩ :=
    integral_le_liminf_of_isWeakL2Tendsto hbCtrl hCtrl_sub hℓ_conv hℓ_lsc hT hu_box hu_weak
  have hJ_star_split : Jred uStar =
      (∫ t in 0..T, r (xStar t)) + ∫ t in 0..T, ℓ (uStar t) := by
    dsimp only [Jred]
    rw [reducedCost_apply]
    exact intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr_star_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hℓ_star_int)
  have hJ_sub_split :
      ((fun k ↦ ∫ t in 0..T, r (x_sub k t)) + fun k ↦ ∫ t in 0..T, ℓ (u_seq (φ k) t)) =
      fun k ↦ Jred (u_seq (φ k)) := funext fun k ↦ by
    dsimp only [Pi.add_apply, Jred]
    rw [reducedCost_apply]
    exact (intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hr_seq_int k))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hℓ_seq_int k))).symm
  have hJ_le_J0 : Jred uStar ≤ J₀ := by
    calc Jred uStar
        = (∫ t in 0..T, r (xStar t)) + ∫ t in 0..T, ℓ (uStar t) := hJ_star_split
      _ ≤ Filter.liminf (fun k ↦ ∫ t in 0..T, r (x_sub k t)) atTop +
          Filter.liminf (fun k ↦ ∫ t in 0..T, ℓ (u_seq (φ k) t)) atTop :=
            add_le_add hr_lim hℓ_lim
      _ ≤ Filter.liminf
            ((fun k ↦ ∫ t in 0..T, r (x_sub k t)) +
              fun k ↦ ∫ t in 0..T, ℓ (u_seq (φ k) t)) atTop :=
            le_liminf_add hr_bdd_low hr_bdd_up hℓ_bdd_low hℓ_bdd_up.isCobounded_ge
      _ = J₀ := by rw [hJ_sub_split]; exact (hJ_tend.comp hφ.tendsto_atTop).liminf_eq
  refine ⟨uStar, huStar_mem, fun u hu ↦ hJ_le_J0.trans (csInf_le hbdd ⟨u, hu, rfl⟩)⟩

/-- **Theorem 3.1 (`\label{thm:optControlsExist}`, state-and-control problem
`\eqref{eq:optControlProb}`)**:
assuming `r` and `ℓ` are proper, convex, and lower semicontinuous and `x₀` has nonnegative
components, there exist an optimal control $u^* \in \mathscr{U}_{\mathrm{ad}}$ and its unique
nonnegative Carathéodory trajectory $x^*$ solving `\eqref{eq:optControlProb}` against all
admissible control-trajectory pairs $(x, u)$. -/
theorem exists_optimalControl_trajectory
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hM : 0 ≤ M) (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {r : EuclideanSpace ℝ (Fin 6) → ℝ} {ℓ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
    (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
    (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
    (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax)) :
    ∃ uStar ∈ admissibleControls αMax ηMax μMax νMax M T,
      ∃ xStar : ℝ → EuclideanSpace ℝ (Fin 6),
        IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ uStar xStar ∧
        (∀ t ∈ Icc 0 T, xStar t ∈ ODE.nonnegOrthant (Fin 6)) ∧
        ∀ u ∈ admissibleControls αMax ηMax μMax νMax M T,
          ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
            IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x →
            costFunctional r ℓ T xStar uStar ≤ costFunctional r ℓ T x u := by
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_optimalControl hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hM hT hx₀
      hr_conv hr_lsc hℓ_conv hℓ_lsc
  let xStar := controlToState b δ β γ ξ μStar T x₀ uStar
  obtain ⟨hxStar_sol, hxStar_nn, _, _⟩ :=
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      (mem_admissibleControls_iff.mp huStar).2.1
  refine ⟨uStar, huStar, xStar, hxStar_sol, hxStar_nn, fun u hu x hx ↦ ?_⟩
  have hu_meas := (mem_admissibleControls_iff.mp hu).2.1
  have hxu_sol := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
    hν0 hT hx₀ hu_meas).1
  have heqOn := hxu_sol.eqOn hu_meas hu_meas EventuallyEq.rfl hx
  have hae : controlToState b δ β γ ξ μStar T x₀ u =ᵐ[volume.restrict (Icc 0 T)] x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact heqOn ht
  rw [← costFunctional_congr_ae hT hae EventuallyEq.rfl, ← reducedCost_def, ← reducedCost_def]
  exact hmin hu

end Papers.arxiv_2509_09075
