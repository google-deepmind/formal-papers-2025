module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.GaugeChern
public import Papers.arxiv_2502_08641.OptimalWannier
public import PaperLib.Analysis.ODE.ParametricAnalytic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Stage 1 and Stage 2 Parallel-Transport Frame Construction and First Chern Number (Section 6)

This file formalizes the two-dimensional parallel-transport Bloch frame construction and the
topological obstruction criterion from Sections 6.1 and 6.2 of Hanwen Zhang, *"Constructing
optimal Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* Stage 1 (`sec:stage1`, `lem:stage1`): `stage1RawCurve`, `stage1Phase`, and
  `stage1LineAssignment`, constructing a real-analytic $1$-periodic eigenvector curve along
  $\gamma_0(\kappa_1) = \mathbf{k}(\kappa_1, -1/2)$.
* Stage 2 (`sec:stage2`, `lem:stage21`, `lem:topo`, `thm:stage2`): `stage2RawKappa`, `stage2Raw`,
  `stage2Factor`, `stage2PhaseLift`, and `stage2Assignment`, proving joint analyticity, winding
  number formula and integrality of `firstChernNumber` (`chernNumber12_eq_windingIntegral`),
  obstruction equivalence `stage2Phase_periodic_iff_chern_eq_zero`, and global periodicity when
  `firstChernNumber M = 0`.
* `exists_periodicAnalyticBlochFrame_iff_firstChernNumber_eq_zero` (`thm:chern`): equivalence of
  the existence of a global real-analytic $\Lambda^*$-periodic Bloch frame with
  `firstChernNumber M = 0`.
* `zero_berryCurvature_stage2_optimal` (`rmk:hwann`): when `berryCurvatureXY M = 0` everywhere,
  `stage2Assignment` already has divergence-free Berry connection and optimal Wannier variance.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Analyticity, Eigenvalue, and Periodicity Helpers -/

section Helpers

private lemma dotProduct_smul_eq {n : Type*} [Fintype n] (c : ℂ) (v : n → ℂ) :
    star (c • v) ⬝ᵥ (c • v) = (star c * c) * (star v ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_smul_unit {n : Type*} [Fintype n] (c : ℂ) (hc : star c * c = 1)
    (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) : star (c • v) ⬝ᵥ (c • v) = 1 := by
  rw [dotProduct_smul_eq, hc, hv, mul_one]

private lemma star_mul_self_of_smul {n : Type*} [Fintype n] (c : ℂ) {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (hcv : star (c • v) ⬝ᵥ (c • v) = 1) : star c * c = 1 := by
  rwa [dotProduct_smul_eq, hv, mul_one] at hcv

/-- Existence of a unit-norm eigenvector `v₀` for `M.H k` with eigenvalue `M.E k`. -/
theorem exists_unit_eigenvector {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ v₀ : n → ℂ, M.H k *ᵥ v₀ = (M.E k : ℂ) • v₀ ∧ star v₀ ⬝ᵥ v₀ = 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (M.E_simple k).1
  have hre_sum : (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp
  have him_zero : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_eq_zero fun i _ ↦ by simp; ring
  have hre_pos : 0 < (star v ⬝ᵥ v).re := by
    rw [hre_sum]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let c : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  refine ⟨(c⁻¹ : ℂ) • v, by rw [Matrix.mulVec_smul, hv_eig, smul_comm], ?_⟩
  have hnorm_re : (star v ⬝ᵥ v : ℂ) = ((star v ⬝ᵥ v).re : ℂ) := Complex.ext rfl him_zero
  rw [dotProduct_smul_eq, show star (c⁻¹ : ℂ) * (c⁻¹ : ℂ) = ((c ^ 2)⁻¹ : ℂ) by simp [sq],
    hnorm_re]
  norm_cast; rw [Real.sq_sqrt hre_pos.le, inv_mul_cancel₀ hre_pos.ne']

private lemma kEquiv_symm_pair (L : Lattice2D) (k : EuclideanSpace ℝ (Fin 2)) :
    L.kEquiv ![L.kEquiv.symm k 0, L.kEquiv.symm k 1] = k := by
  have hvec : ![L.kEquiv.symm k 0, L.kEquiv.symm k 1] = L.kEquiv.symm k := by
    ext i; fin_cases i <;> rfl
  rw [hvec, L.kEquiv.apply_symm_apply]

private lemma kEquiv_shift_int (L : Lattice2D) (κ₁ κ₂ : ℝ) (m₁ m₂ : ℤ) :
    L.kEquiv ![κ₁ + (m₁ : ℝ), κ₂ + (m₂ : ℝ)] = L.kEquiv ![κ₁, κ₂] + L.recVec ![m₁, m₂] := by
  have heq : (![κ₁ + (m₁ : ℝ), κ₂ + (m₂ : ℝ)] : Fin 2 → ℝ) =
      ![κ₁, κ₂] + fun i : Fin 2 ↦ ((![m₁, m₂] : Fin 2 → ℤ) i : ℝ) := by
    ext i; fin_cases i <;> rfl
  rw [heq, map_add, L.kEquiv_int_eq_recVec]

private lemma kEquiv_shift_fst (L : Lattice2D) (κ₁ κ₂ : ℝ) (m : ℤ) :
    L.kEquiv ![κ₁ + (m : ℝ), κ₂] = L.kEquiv ![κ₁, κ₂] + L.recVec ![m, 0] := by
  simpa using kEquiv_shift_int L κ₁ κ₂ m 0

private lemma kEquiv_shift_snd (L : Lattice2D) (κ₁ κ₂ : ℝ) (m : ℤ) :
    L.kEquiv ![κ₁, κ₂ + (m : ℝ)] = L.kEquiv ![κ₁, κ₂] + L.recVec ![0, m] := by
  simpa using kEquiv_shift_int L κ₁ κ₂ 0 m

private lemma analyticOnNhd_kEquiv_swap (L : Lattice2D) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ L.kEquiv ![p.2, p.1]) Set.univ := fun p _ ↦ by
  rw [show (fun q : ℝ × ℝ ↦ L.kEquiv ![q.2, q.1]) = fun q ↦ q.2 • L.b₁ + q.1 • L.b₂ from
    funext fun q ↦ by simp [L.kEquiv_apply]]
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p).smul analyticAt_const).add
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).smul analyticAt_const)

private lemma analyticOnNhd_kappaDeriv1 {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : AnalyticOnNhd ℝ f Set.univ) : AnalyticOnNhd ℝ (kappaDeriv1 L f) Set.univ :=
  analyticOnNhd_fderiv_apply hf L.b₁

private lemma analyticOnNhd_kappaDeriv2 {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : AnalyticOnNhd ℝ f Set.univ) : AnalyticOnNhd ℝ (kappaDeriv2 L f) Set.univ :=
  analyticOnNhd_fderiv_apply hf L.b₂

private lemma isReciprocalPeriodic_kappaDeriv1 {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (kappaDeriv1 L f) := hf.fderiv_apply L.b₁

private lemma isReciprocalPeriodic_kappaDeriv2 {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (kappaDeriv2 L f) := hf.fderiv_apply L.b₂

private lemma analyticOnNhd_gamma0 (L : Lattice2D) :
    AnalyticOnNhd ℝ (fun κ₁ : ℝ ↦ L.kEquiv ![κ₁, -1 / 2]) Set.univ := fun κ₁ _ ↦ by
  rw [show (fun t : ℝ ↦ L.kEquiv ![t, -1 / 2]) = fun t ↦ t • L.b₁ + (-1 / 2 : ℝ) • L.b₂ from
    funext fun t ↦ by simp [L.kEquiv_apply]]
  exact (analyticAt_id.smul analyticAt_const).add analyticAt_const

private lemma analyticOnNhd_line_snd (L : Lattice2D) (κ₁ : ℝ) :
    AnalyticOnNhd ℝ (fun κ₂ : ℝ ↦ L.kEquiv ![κ₁, κ₂]) Set.univ := fun κ₂ _ ↦ by
  rw [show (fun t : ℝ ↦ L.kEquiv ![κ₁, t]) = fun t ↦ κ₁ • L.b₁ + t • L.b₂ from
    funext fun t ↦ by simp [L.kEquiv_apply]]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private lemma hasDerivAt_projector_gamma0 {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (κ₁ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ M.projector (L.kEquiv ![t, -1 / 2]))
      (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2])) κ₁ :=
  hasDerivAt_comp_kEquiv_fst L (M.projector_analyticOnNhd _ trivial).differentiableAt

private lemma hasDerivAt_projector_line_snd {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (κ₁ κ₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ M.projector (L.kEquiv ![κ₁, t]))
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂])) κ₂ :=
  hasDerivAt_comp_kEquiv_snd L (M.projector_analyticOnNhd _ trivial).differentiableAt

private lemma exp_I_im_log_eq_of_norm_eq_one {z : ℂ} (hz : star z * z = 1) :
    Complex.exp (Complex.I * ((Complex.log z).im : ℂ)) = z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [Complex.mul_re, sq] using congrArg Complex.re hz
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hlog : Complex.log z = Complex.I * ((Complex.log z).im : ℂ) :=
    Complex.ext (by simp [Complex.log_re, hnorm]) (by simp)
  rw [← hlog, Complex.exp_log hz_ne]

private lemma exp_neg_I_mul_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]; simp

private lemma star_exp_neg_I_mul_self (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp

private lemma periodic_int_of_step {E : Type*} (f : ℝ → E)
    (hstep : ∀ x : ℝ, f (x + 1) = f x) (x : ℝ) (m : ℤ) : f (x + (m : ℝ)) = f x := by
  have hnat : ∀ (k : ℕ) (y : ℝ), f (y + (k : ℝ)) = f y := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; push_cast; rw [← add_assoc, hstep, ih]
  cases m with
  | ofNat k => simpa using hnat k x
  | negSucc k => rw [← hnat (k + 1) (x + (Int.negSucc k : ℝ))]; congr 1; push_cast; ring

private lemma analyticOnNhd_berryConnection_dir {n : Type*} [Fintype n]
    {u d : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ)
    (hd : AnalyticOnNhd ℝ d Set.univ) :
    AnalyticOnNhd ℝ (fun y ↦ (Complex.I * (star (u y) ⬝ᵥ d y)).re) Set.univ := fun k hk ↦ by
  have hsum : (fun y ↦ star (u y) ⬝ᵥ d y) =
      fun y ↦ ∑ i : n, Complex.conjCLE (u y i) * d y i := by ext y; simp [dotProduct]
  have hdot : AnalyticAt ℝ (fun y ↦ star (u y) ⬝ᵥ d y) k := by
    rw [hsum]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
          (hu k hk))).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
          (hd k hk))
  exact (Complex.reCLM.analyticAt _).comp (analyticAt_const.mul hdot)

private lemma analyticOnNhd_berryConnection1 {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (berryConnection1 L u) Set.univ :=
  (show berryConnection1 L u = fun y ↦ (Complex.I * (star (u y) ⬝ᵥ kappaDeriv1 L u y)).re from
    funext fun y ↦ berryConnection1_def L u y) ▸
    analyticOnNhd_berryConnection_dir hu (analyticOnNhd_kappaDeriv1 hu)

private lemma analyticOnNhd_berryConnection2 {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (berryConnection2 L u) Set.univ :=
  (show berryConnection2 L u = fun y ↦ (Complex.I * (star (u y) ⬝ᵥ kappaDeriv2 L u y)).re from
    funext fun y ↦ berryConnection2_def L u y) ▸
    analyticOnNhd_berryConnection_dir hu (analyticOnNhd_kappaDeriv2 hu)

private lemma isReciprocalPeriodic_berryConnection1 {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (berryConnection1 L u) := fun k m ↦ by
  simp only [berryConnection1_def, hu k m, isReciprocalPeriodic_kappaDeriv1 hu k m]

private lemma isReciprocalPeriodic_berryConnection2 {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (berryConnection2 L u) := fun k m ↦ by
  simp only [berryConnection2_def, hu k m, isReciprocalPeriodic_kappaDeriv2 hu k m]

end Helpers

/-! ### 2. Stage 1: Analytic Periodic Frame on the Line $\gamma_0$ (`sec:stage1`, `lem:stage1`) -/

section Stage1

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private lemma exists_stage1RawCurve (v₀ : n → ℂ) :
    ∃ u : ℝ → n → ℂ, u (-1 / 2) = v₀ ∧ AnalyticOnNhd ℝ u Set.univ ∧
      (∀ κ₁ : ℝ, HasDerivAt u (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ u κ₁)
        κ₁) ∧
      ∀ w : ℝ → n → ℂ, w (-1 / 2) = v₀ →
        (∀ κ₁ : ℝ,
          HasDerivAt w (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ w κ₁) κ₁) →
        Set.EqOn w u Set.univ := by
  obtain ⟨u, hu0, hua, hud, huu⟩ := Matrix.exists_analyticOnNhd_hasDerivAt_mulVec isOpen_univ
    convex_univ (Set.mem_univ (-1 / 2 : ℝ))
    (fun κ₁ _ ↦ (analyticOnNhd_kappaDeriv1 M.projector_analyticOnNhd _ trivial).comp
      (analyticOnNhd_gamma0 L κ₁ trivial)) v₀
  exact ⟨u, hu0, hua, fun κ₁ ↦ hud κ₁ trivial, fun w hw0 hwd ↦ huu w hw0 fun κ₁ _ ↦ hwd κ₁⟩

/-- Stage 1 parallel-transport curve `u(k(κ₁, -1/2))` along `γ₀` solving `∂_{κ₁} u = ∂_{κ₁} P u`
with `u(k(-1/2, -1/2)) = v₀` (`eq:dvk11`, `eq:dvk10`). -/
def stage1RawCurve (v₀ : n → ℂ) : ℝ → n → ℂ := Classical.choose (exists_stage1RawCurve M v₀)

theorem stage1RawCurve_init (v₀ : n → ℂ) : stage1RawCurve M v₀ (-1 / 2) = v₀ :=
  (Classical.choose_spec (exists_stage1RawCurve M v₀)).1

theorem stage1RawCurve_analyticOnNhd (v₀ : n → ℂ) :
    AnalyticOnNhd ℝ (stage1RawCurve M v₀) Set.univ :=
  (Classical.choose_spec (exists_stage1RawCurve M v₀)).2.1

theorem stage1RawCurve_hasDerivAt (v₀ : n → ℂ) (κ₁ : ℝ) :
    HasDerivAt (stage1RawCurve M v₀)
      (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1RawCurve M v₀ κ₁) κ₁ :=
  (Classical.choose_spec (exists_stage1RawCurve M v₀)).2.2.1 κ₁

theorem stage1RawCurve_unique (v₀ : n → ℂ) {w : ℝ → n → ℂ} (hw0 : w (-1 / 2) = v₀)
    (hwd : ∀ κ₁ : ℝ,
      HasDerivAt w (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ w κ₁) κ₁) :
    ∀ κ₁ : ℝ, w κ₁ = stage1RawCurve M v₀ κ₁ :=
  fun κ₁ ↦ (Classical.choose_spec (exists_stage1RawCurve M v₀)).2.2.2 w hw0 hwd (Set.mem_univ κ₁)

/-- Full Kato parallel-transport specification of `stage1RawCurve M v₀` (`eq:dvk11`, `eq:dvk10`,
`thm:katoode`) when `v₀` is a normalized eigenvector at `k⁰ = L.kEquiv ![-1/2, -1/2]`. -/
theorem stage1RawCurve_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    stage1RawCurve M v₀ (-1 / 2) = v₀ ∧
      AnalyticOnNhd ℝ (stage1RawCurve M v₀) Set.univ ∧
      (∀ κ₁ : ℝ, M.H (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1RawCurve M v₀ κ₁ =
        (M.E (L.kEquiv ![κ₁, -1 / 2]) : ℂ) • stage1RawCurve M v₀ κ₁) ∧
      (∀ κ₁ : ℝ, star (stage1RawCurve M v₀ κ₁) ⬝ᵥ stage1RawCurve M v₀ κ₁ = 1) ∧
      (∀ κ₁ : ℝ, HasDerivAt (stage1RawCurve M v₀)
        (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1RawCurve M v₀ κ₁) κ₁) ∧
      (∀ κ₁ : ℝ, star (stage1RawCurve M v₀ κ₁) ⬝ᵥ deriv (stage1RawCurve M v₀) κ₁ = 0) := by
  obtain ⟨v, hv0, _, hv_eig, hv_der, hv_hor, hv_norm, _⟩ :=
    exists_unique_kato_curve M isOpen_univ convex_univ (Set.mem_univ (-1 / 2 : ℝ))
      (analyticOnNhd_gamma0 L) hv₀_eig
  have heq : ∀ κ₁ : ℝ, v κ₁ = stage1RawCurve M v₀ κ₁ :=
    stage1RawCurve_unique M v₀ hv0 fun κ₁ ↦
      (hasDerivAt_projector_gamma0 M κ₁).deriv ▸ hv_der κ₁ (Set.mem_univ κ₁)
  refine ⟨stage1RawCurve_init M v₀, stage1RawCurve_analyticOnNhd M v₀,
    fun κ₁ ↦ by rw [← heq κ₁]; exact hv_eig κ₁ (Set.mem_univ κ₁),
    fun κ₁ ↦ by rw [← heq κ₁, hv_norm κ₁ (Set.mem_univ κ₁), hv₀_norm],
    stage1RawCurve_hasDerivAt M v₀, fun κ₁ ↦ ?_⟩
  rw [← (funext heq : v = stage1RawCurve M v₀)]
  exact hv_hor κ₁ (Set.mem_univ κ₁)

/-- Stage 1 Berry phase correction `φ₁ = -i log (u(k(-1/2, -1/2))^* u(k(1/2, -1/2)))`
(`eq:phik2`, `eq:logphik2`). -/
def stage1Phase (v₀ : n → ℂ) : ℝ :=
  (Complex.log (star (stage1RawCurve M v₀ (-1 / 2)) ⬝ᵥ stage1RawCurve M v₀ (1 / 2))).im

theorem stage1Phase_def (v₀ : n → ℂ) :
    stage1Phase M v₀ =
      (Complex.log (star (stage1RawCurve M v₀ (-1 / 2)) ⬝ᵥ stage1RawCurve M v₀ (1 / 2))).im := by
  rw [stage1Phase]

/-- Endpoint phase relation `u(k(1/2, -1/2)) = exp(i φ₁) u(k(-1/2, -1/2))` (`eq:phik2`). -/
theorem stage1RawCurve_half_eq_exp_smul {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    stage1RawCurve M v₀ (1 / 2) =
      Complex.exp (Complex.I * (stage1Phase M v₀ : ℂ)) • stage1RawCurve M v₀ (-1 / 2) := by
  obtain ⟨_, _, h_eig, h_norm, _, _⟩ := stage1RawCurve_spec M hv₀_eig hv₀_norm
  have h12_eq : (![1 / 2, -1 / 2] : Fin 2 → ℝ) = ![-1 / 2 + ((1 : ℤ) : ℝ), -1 / 2] := by
    ext i; fin_cases i <;> norm_num
  have h_eig_half : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ stage1RawCurve M v₀ (1 / 2) =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • stage1RawCurve M v₀ (1 / 2) := by
    have h := h_eig (1 / 2)
    rwa [h12_eq, kEquiv_shift_fst, M.H_periodic, M.E_periodic] at h
  have hne : stage1RawCurve M v₀ (-1 / 2) ≠ 0 := fun h0 ↦ by
    have h1 := h_norm (-1 / 2); simp [h0] at h1
  obtain ⟨c, hc⟩ := (M.E_simple (L.kEquiv ![-1 / 2, -1 / 2])).2
    (stage1RawCurve M v₀ (-1 / 2)) (stage1RawCurve M v₀ (1 / 2))
    (h_eig (-1 / 2)) h_eig_half hne
  have hc_dot : star (stage1RawCurve M v₀ (-1 / 2)) ⬝ᵥ stage1RawCurve M v₀ (1 / 2) = c := by
    rw [hc, dotProduct_smul, h_norm (-1 / 2), smul_eq_mul, mul_one]
  have hcc : star c * c = 1 :=
    star_mul_self_of_smul c (h_norm (-1 / 2)) (hc ▸ h_norm (1 / 2))
  rw [stage1Phase_def, hc_dot, exp_I_im_log_eq_of_norm_eq_one hcc, hc]

/-- Stage 1 periodic analytic eigenvector assignment along `γ₀` (`eq:stage1gt`):
`\tilde{u}(k(κ₁, -1/2)) = exp(-i φ₁ (κ₁ + 1/2)) u(k(κ₁, -1/2))`. -/
def stage1LineAssignment (v₀ : n → ℂ) (κ₁ : ℝ) : n → ℂ :=
  Complex.exp (-Complex.I * ((stage1Phase M v₀ * (κ₁ + 1 / 2) : ℝ) : ℂ)) •
    stage1RawCurve M v₀ κ₁

theorem stage1LineAssignment_def (v₀ : n → ℂ) :
    stage1LineAssignment M v₀ = fun κ₁ ↦
      Complex.exp (-Complex.I * ((stage1Phase M v₀ * (κ₁ + 1 / 2) : ℝ) : ℂ)) •
        stage1RawCurve M v₀ κ₁ := by
  ext κ₁ i; rw [stage1LineAssignment]

@[simp]
theorem stage1LineAssignment_apply (v₀ : n → ℂ) (κ₁ : ℝ) :
    stage1LineAssignment M v₀ κ₁ =
      Complex.exp (-Complex.I * ((stage1Phase M v₀ * (κ₁ + 1 / 2) : ℝ) : ℂ)) •
        stage1RawCurve M v₀ κ₁ := by
  rw [stage1LineAssignment]

theorem stage1LineAssignment_init (v₀ : n → ℂ) :
    stage1LineAssignment M v₀ (-1 / 2) = v₀ := by
  rw [stage1LineAssignment_apply, stage1RawCurve_init,
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]; simp

theorem stage1LineAssignment_analyticOnNhd (v₀ : n → ℂ) :
    AnalyticOnNhd ℝ (stage1LineAssignment M v₀) Set.univ := fun κ₁ _ ↦ by
  have hexp : AnalyticAt ℝ (fun t : ℝ ↦
      Complex.exp (-Complex.I * ((stage1Phase M v₀ * (t + 1 / 2) : ℝ) : ℂ))) κ₁ :=
    ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_const.mul (analyticAt_id.add analyticAt_const))))
  rw [stage1LineAssignment_def]
  exact hexp.smul (stage1RawCurve_analyticOnNhd M v₀ κ₁ trivial)

theorem stage1LineAssignment_hasDerivAt (v₀ : n → ℂ) (κ₁ : ℝ) :
    HasDerivAt (stage1LineAssignment M v₀)
      (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1LineAssignment M v₀ κ₁ -
        (Complex.I * (stage1Phase M v₀ : ℂ)) • stage1LineAssignment M v₀ κ₁) κ₁ := by
  have harg : HasDerivAt
      (fun t : ℝ ↦ -Complex.I * ((stage1Phase M v₀ * (t + 1 / 2) : ℝ) : ℂ))
      (-Complex.I * (stage1Phase M v₀ : ℂ)) κ₁ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ₁
      (((hasDerivAt_id κ₁).add_const (1 / 2 : ℝ)).const_mul (stage1Phase M v₀))).const_mul
      (-Complex.I)
  have hexp' : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((stage1Phase M v₀ * (t + 1 / 2) : ℝ) : ℂ)))
      ((-Complex.I * (stage1Phase M v₀ : ℂ)) *
        Complex.exp (-Complex.I * ((stage1Phase M v₀ * (κ₁ + 1 / 2) : ℝ) : ℂ))) κ₁ :=
    harg.cexp.congr_deriv (mul_comm _ _)
  refine (hexp'.smul (stage1RawCurve_hasDerivAt M v₀ κ₁)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (stage1LineAssignment_apply M v₀ t).symm) |>.congr_deriv ?_
  ext i
  simp only [stage1LineAssignment_apply, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem stage1LineAssignment_unique (v₀ : n → ℂ) {w : ℝ → n → ℂ} (hw0 : w (-1 / 2) = v₀)
    (hwd : ∀ κ₁ : ℝ, HasDerivAt w
      (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ w κ₁ -
        (Complex.I * (stage1Phase M v₀ : ℂ)) • w κ₁) κ₁) :
    ∀ κ₁ : ℝ, w κ₁ = stage1LineAssignment M v₀ κ₁ := by
  classical
  let Q : ℝ → Matrix n n ℂ := fun κ₁ ↦
    kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) -
      (Complex.I * (stage1Phase M v₀ : ℂ)) • (1 : Matrix n n ℂ)
  have hQ_an : AnalyticOnNhd ℝ Q Set.univ := fun κ₁ _ ↦
    ((analyticOnNhd_kappaDeriv1 M.projector_analyticOnNhd _ trivial).comp
      (analyticOnNhd_gamma0 L κ₁ trivial)).sub analyticAt_const
  have hQ_mul : ∀ (κ₁ : ℝ) (z : n → ℂ),
      Q κ₁ *ᵥ z = kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ z -
        (Complex.I * (stage1Phase M v₀ : ℂ)) • z := fun κ₁ z ↦ by
    simp [Q, Matrix.sub_mulVec, Matrix.smul_mulVec]
  intro κ₁
  exact ODE.eqOn_of_hasDerivAt_linearODE convex_univ (Set.mem_univ (-1 / 2 : ℝ))
    hQ_an.continuousOn (hw0.trans (stage1LineAssignment_init M v₀).symm)
    (fun t _ ↦ by rw [hQ_mul]; exact hwd t)
    (fun t _ ↦ by rw [hQ_mul]; exact stage1LineAssignment_hasDerivAt M v₀ t)
    (Set.mem_univ κ₁)

/-- Stage 1 specification (`lem:stage1` + Corollary, `eq:uperk1`, `eq:dvk1`, `eq:ud1perk1`,
`eq:udperk1`): `stage1LineAssignment M v₀` and its conjugate transpose are real-analytic,
$1$-periodic normalized eigenvector branches along `γ₀` solving `eq:dvk1`. -/
theorem stage1LineAssignment_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    AnalyticOnNhd ℝ (stage1LineAssignment M v₀) Set.univ ∧
      AnalyticOnNhd ℝ (fun κ₁ ↦ star (stage1LineAssignment M v₀ κ₁)) Set.univ ∧
      (∀ κ₁ : ℝ, M.H (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1LineAssignment M v₀ κ₁ =
        (M.E (L.kEquiv ![κ₁, -1 / 2]) : ℂ) • stage1LineAssignment M v₀ κ₁) ∧
      (∀ κ₁ : ℝ, star (stage1LineAssignment M v₀ κ₁) ⬝ᵥ stage1LineAssignment M v₀ κ₁ = 1) ∧
      (∀ κ₁ : ℝ, HasDerivAt (stage1LineAssignment M v₀)
        (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage1LineAssignment M v₀ κ₁ -
          (Complex.I * (stage1Phase M v₀ : ℂ)) • stage1LineAssignment M v₀ κ₁) κ₁) ∧
      (∀ (κ₁ : ℝ) (m : ℤ),
        stage1LineAssignment M v₀ (κ₁ + (m : ℝ)) = stage1LineAssignment M v₀ κ₁) ∧
      (∀ (κ₁ : ℝ) (m : ℤ),
        star (stage1LineAssignment M v₀ (κ₁ + (m : ℝ))) =
          star (stage1LineAssignment M v₀ κ₁)) := by
  obtain ⟨_, _, h_eig, h_norm, _, _⟩ := stage1RawCurve_spec M hv₀_eig hv₀_norm
  have hu_an := stage1LineAssignment_analyticOnNhd M v₀
  have hmatch : stage1LineAssignment M v₀ (1 / 2) = stage1LineAssignment M v₀ (-1 / 2) := by
    rw [stage1LineAssignment_apply, stage1LineAssignment_init,
      stage1RawCurve_half_eq_exp_smul M hv₀_eig hv₀_norm, stage1RawCurve_init, smul_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one, exp_neg_I_mul_exp_I, one_smul]
  have hstep : ∀ κ₁ : ℝ, stage1LineAssignment M v₀ (κ₁ + 1) = stage1LineAssignment M v₀ κ₁ := by
    let w : ℝ → n → ℂ := fun κ₁ ↦ stage1LineAssignment M v₀ (κ₁ + 1)
    have hw0 : w (-1 / 2) = v₀ := by
      dsimp only [w]
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hmatch, stage1LineAssignment_init]
    have hwd : ∀ κ₁ : ℝ, HasDerivAt w
        (kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) *ᵥ w κ₁ -
          (Complex.I * (stage1Phase M v₀ : ℂ)) • w κ₁) κ₁ := fun κ₁ ↦ by
      have hd := (stage1LineAssignment_hasDerivAt M v₀ (κ₁ + 1)).scomp κ₁
        ((hasDerivAt_id κ₁).add_const (1 : ℝ))
      have hP : kappaDeriv1 L M.projector (L.kEquiv ![κ₁ + 1, -1 / 2]) =
          kappaDeriv1 L M.projector (L.kEquiv ![κ₁, -1 / 2]) := by
        have h1 : (![κ₁ + 1, -1 / 2] : Fin 2 → ℝ) = ![κ₁ + ((1 : ℤ) : ℝ), -1 / 2] := by
          ext i; fin_cases i <;> norm_num
        rw [h1, kEquiv_shift_fst]; exact isReciprocalPeriodic_kappaDeriv1 M.projector_periodic _ _
      exact hd.congr_deriv (by dsimp only [w]; rw [hP, one_smul])
    exact stage1LineAssignment_unique M v₀ hw0 hwd
  have hper := periodic_int_of_step (stage1LineAssignment M v₀) hstep
  exact ⟨hu_an, ODE.analyticOnNhd_star_comp hu_an,
    fun κ₁ ↦ by rw [stage1LineAssignment_apply, Matrix.mulVec_smul, h_eig κ₁, smul_comm],
    fun κ₁ ↦ by
      rw [stage1LineAssignment_apply]
      exact dotProduct_smul_unit _ (star_exp_neg_I_mul_self _) _ (h_norm κ₁),
    stage1LineAssignment_hasDerivAt M v₀, hper, fun κ₁ m ↦ congrArg star (hper κ₁ m)⟩

end Stage1

/-! ### 3. Stage 2: Parallel Transport on Vertical Slices (`sec:stage2`, `lem:stage21`) -/

section Stage2Raw

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private lemma exists_stage2RawParam (v₀ : n → ℂ) :
    ∃ v : ℝ × ℝ → n → ℂ, AnalyticOnNhd ℝ v (Set.univ ×ˢ Set.univ) ∧
      (∀ κ₁ : ℝ, v (-1 / 2, κ₁) = stage1LineAssignment M v₀ κ₁) ∧
      (∀ κ₂ κ₁ : ℝ, HasDerivAt (fun τ ↦ v (τ, κ₁))
        (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ v (κ₂, κ₁)) κ₂) ∧
      ∀ w : ℝ × ℝ → n → ℂ, (∀ κ₁ : ℝ, w (-1 / 2, κ₁) = stage1LineAssignment M v₀ κ₁) →
        (∀ κ₂ κ₁ : ℝ, HasDerivAt (fun τ ↦ w (τ, κ₁))
          (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ w (κ₂, κ₁)) κ₂) →
        Set.EqOn w v (Set.univ ×ˢ Set.univ) := by
  obtain ⟨v, hv_an, hv_init, hv_ode, hv_uniq⟩ :=
    ODE.exists_unique_parametric_linearODE_analytic isOpen_univ convex_univ isOpen_univ
      (Set.mem_univ (-1 / 2 : ℝ))
      (fun p _ ↦ (analyticOnNhd_kappaDeriv2 M.projector_analyticOnNhd _ trivial).comp
        (analyticOnNhd_kEquiv_swap L p trivial))
      (stage1LineAssignment_analyticOnNhd M v₀)
  refine ⟨v, hv_an, fun κ₁ ↦ hv_init κ₁ trivial, fun κ₂ κ₁ ↦ hv_ode κ₂ trivial κ₁ trivial,
    fun w hw0 hwd ↦ hv_uniq w (fun κ₁ _ ↦ hw0 κ₁) fun κ₂ _ κ₁ _ ↦ hwd κ₂ κ₁⟩

/-- Stage 2 raw parallel-transport field in `(κ₁, κ₂)` coordinates solving
`∂_{κ₂} u(κ₁, κ₂) = ∂_{κ₂} P(κ₁, κ₂) u(κ₁, κ₂)` (`eq:dvk2`) with `u(κ₁, -1/2) = \tilde{u}(κ₁)`
(`eq:dvk20`). -/
def stage2RawKappa (v₀ : n → ℂ) (p : ℝ × ℝ) : n → ℂ :=
  Classical.choose (exists_stage2RawParam M v₀) (p.2, p.1)

theorem stage2RawKappa_init (v₀ : n → ℂ) (κ₁ : ℝ) :
    stage2RawKappa M v₀ (κ₁, -1 / 2) = stage1LineAssignment M v₀ κ₁ :=
  (Classical.choose_spec (exists_stage2RawParam M v₀)).2.1 κ₁

theorem stage2RawKappa_analyticOnNhd (v₀ : n → ℂ) :
    AnalyticOnNhd ℝ (stage2RawKappa M v₀) Set.univ := fun p _ ↦
  ((Classical.choose_spec (exists_stage2RawParam M v₀)).1
    (p.2, p.1) ⟨trivial, trivial⟩).comp_of_eq
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)) rfl

theorem stage2RawKappa_hasDerivAt (v₀ : n → ℂ) (κ₁ κ₂ : ℝ) :
    HasDerivAt (fun τ ↦ stage2RawKappa M v₀ (κ₁, τ))
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ stage2RawKappa M v₀ (κ₁, κ₂)) κ₂ :=
  (Classical.choose_spec (exists_stage2RawParam M v₀)).2.2.1 κ₂ κ₁

theorem stage2RawKappa_unique (v₀ : n → ℂ) (κ₁ : ℝ) {w : ℝ → n → ℂ}
    (hw0 : w (-1 / 2) = stage1LineAssignment M v₀ κ₁)
    (hwd : ∀ κ₂ : ℝ, HasDerivAt w
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ w κ₂) κ₂) :
    ∀ κ₂ : ℝ, w κ₂ = stage2RawKappa M v₀ (κ₁, κ₂) := fun κ₂ ↦ by
  have hQ_an : AnalyticOnNhd ℝ (fun τ ↦ kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ])) Set.univ :=
    fun τ _ ↦ (analyticOnNhd_kappaDeriv2 M.projector_analyticOnNhd _ trivial).comp
      (analyticOnNhd_line_snd L κ₁ τ trivial)
  exact ODE.eqOn_of_hasDerivAt_linearODE convex_univ (Set.mem_univ (-1 / 2 : ℝ))
    hQ_an.continuousOn (hw0.trans (stage2RawKappa_init M v₀ κ₁).symm)
    (fun τ _ ↦ hwd τ) (fun τ _ ↦ stage2RawKappa_hasDerivAt M v₀ κ₁ τ) (Set.mem_univ κ₂)

/-- Stage 2 raw parallel-transport field on `ℝ²` before the `κ₂`-periodicity gauge correction. -/
def stage2Raw (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : n → ℂ :=
  stage2RawKappa M v₀ (L.kEquiv.symm k 0, L.kEquiv.symm k 1)

theorem stage2Raw_def (v₀ : n → ℂ) :
    stage2Raw M v₀ = fun k ↦ stage2RawKappa M v₀ (L.kEquiv.symm k 0, L.kEquiv.symm k 1) := by
  ext k i; rw [stage2Raw]

@[simp]
theorem stage2Raw_apply (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    stage2Raw M v₀ k = stage2RawKappa M v₀ (L.kEquiv.symm k 0, L.kEquiv.symm k 1) := by
  rw [stage2Raw]

theorem stage2Raw_kEquiv (v₀ : n → ℂ) (κ₁ κ₂ : ℝ) :
    stage2Raw M v₀ (L.kEquiv ![κ₁, κ₂]) = stage2RawKappa M v₀ (κ₁, κ₂) := by
  rw [stage2Raw_apply, L.kEquiv.symm_apply_apply]; rfl

theorem stage2Raw_analyticOnNhd (v₀ : n → ℂ) : AnalyticOnNhd ℝ (stage2Raw M v₀) Set.univ :=
  fun k _ ↦ by
    have hcoord : AnalyticAt ℝ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (L.kEquiv.symm x 0, L.kEquiv.symm x 1)) k :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt _).comp_of_eq
        (L.kEquiv.symm.analyticAt k) rfl).prod
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt _).comp_of_eq
          (L.kEquiv.symm.analyticAt k) rfl)
    rw [stage2Raw_def]
    exact (stage2RawKappa_analyticOnNhd M v₀ _ trivial).comp hcoord

/-- Stage 2 raw field specification (`lem:stage21`): joint real-analyticity, normalized
eigenvector preservation, vertical parallel transport, and `κ₁`-periodicity for `u` and `u^*`. -/
theorem stage2Raw_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    AnalyticOnNhd ℝ (stage2RawKappa M v₀) Set.univ ∧
      AnalyticOnNhd ℝ (fun p ↦ star (stage2RawKappa M v₀ p)) Set.univ ∧
      AnalyticOnNhd ℝ (stage2Raw M v₀) Set.univ ∧
      AnalyticOnNhd ℝ (fun k ↦ star (stage2Raw M v₀ k)) Set.univ ∧
      IsBlochFrame M (stage2Raw M v₀) Set.univ ∧
      (∀ κ₁ κ₂ : ℝ, HasDerivAt (fun τ ↦ stage2RawKappa M v₀ (κ₁, τ))
        (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ stage2RawKappa M v₀ (κ₁, κ₂)) κ₂) ∧
      (∀ (κ₁ κ₂ : ℝ) (m : ℤ),
        stage2RawKappa M v₀ (κ₁ + (m : ℝ), κ₂) = stage2RawKappa M v₀ (κ₁, κ₂)) ∧
      (∀ (κ₁ κ₂ : ℝ) (m : ℤ),
        star (stage2RawKappa M v₀ (κ₁ + (m : ℝ), κ₂)) = star (stage2RawKappa M v₀ (κ₁, κ₂))) := by
  obtain ⟨_, _, hs1_eig, hs1_norm, _, hs1_per, _⟩ :=
    stage1LineAssignment_spec M hv₀_eig hv₀_norm
  have hκ_an := stage2RawKappa_analyticOnNhd M v₀
  have hk_an := stage2Raw_analyticOnNhd M v₀
  have hframe_κ : ∀ κ₁ κ₂ : ℝ,
      M.H (L.kEquiv ![κ₁, κ₂]) *ᵥ stage2RawKappa M v₀ (κ₁, κ₂) =
        (M.E (L.kEquiv ![κ₁, κ₂]) : ℂ) • stage2RawKappa M v₀ (κ₁, κ₂) ∧
      star (stage2RawKappa M v₀ (κ₁, κ₂)) ⬝ᵥ stage2RawKappa M v₀ (κ₁, κ₂) = 1 := fun κ₁ κ₂ ↦ by
    obtain ⟨w, hw0, _, hw_eig, hw_der, _, hw_norm, _⟩ :=
      exists_unique_kato_curve M isOpen_univ convex_univ (Set.mem_univ (-1 / 2 : ℝ))
        (analyticOnNhd_line_snd L κ₁) (hs1_eig κ₁)
    have heq := stage2RawKappa_unique M v₀ κ₁ hw0 fun τ ↦
      (hasDerivAt_projector_line_snd M κ₁ τ).deriv ▸ hw_der τ (Set.mem_univ τ)
    rw [← heq κ₂]
    exact ⟨hw_eig κ₂ (Set.mem_univ κ₂), (hw_norm κ₂ (Set.mem_univ κ₂)).trans (hs1_norm κ₁)⟩
  have hframe : IsBlochFrame M (stage2Raw M v₀) Set.univ :=
    (isBlochFrame_iff _ _ _).mpr fun k _ ↦ by
      rw [← kEquiv_symm_pair L k, stage2Raw_kEquiv]
      exact hframe_κ (L.kEquiv.symm k 0) (L.kEquiv.symm k 1)
  have hspec := Classical.choose_spec (exists_stage2RawParam M v₀)
  let M₂ : ℝ × ℝ → Matrix n n ℂ := fun p ↦ kappaDeriv2 L M.projector (L.kEquiv ![p.2, p.1])
  have hM₂_an : AnalyticOnNhd ℝ M₂ (Set.univ ×ˢ Set.univ) := fun p _ ↦
    (analyticOnNhd_kappaDeriv2 M.projector_analyticOnNhd _ trivial).comp
      (analyticOnNhd_kEquiv_swap L p trivial)
  have hM₂_cont : ∀ μ : ℝ, ContinuousOn (fun τ ↦ M₂ (τ, μ)) Set.univ := fun μ ↦
    hM₂_an.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ _ ↦ ⟨trivial, trivial⟩
  have hM₂_per : ∀ t ∈ (Set.univ : Set ℝ), ∀ μ : ℝ, M₂ (t, μ + 1) = M₂ (t, μ) := fun t _ μ ↦ by
    dsimp only [M₂]
    have h1 : (![μ + 1, t] : Fin 2 → ℝ) = ![μ + ((1 : ℤ) : ℝ), t] := by
      ext i; fin_cases i <;> norm_num
    rw [h1, kEquiv_shift_fst]; exact isReciprocalPeriodic_kappaDeriv2 M.projector_periodic _ _
  have hv₀_per : ∀ μ : ℝ, Classical.choose (exists_stage2RawParam M v₀) (-1 / 2, μ + 1) =
      Classical.choose (exists_stage2RawParam M v₀) (-1 / 2, μ) := fun μ ↦ by
    rw [hspec.2.1 (μ + 1), hspec.2.1 μ]; simpa using hs1_per μ 1
  refine ⟨hκ_an, ODE.analyticOnNhd_star_comp hκ_an, hk_an, ODE.analyticOnNhd_star_comp hk_an,
    hframe, stage2RawKappa_hasDerivAt M v₀, fun κ₁ κ₂ m ↦ ?_, fun κ₁ κ₂ m ↦ ?_⟩
  · simpa only [mul_one, stage2RawKappa] using ODE.parametric_linearODE_periodic_int_mul
      convex_univ (Set.mem_univ (-1 / 2 : ℝ)) hM₂_cont (fun t _ μ ↦ hspec.2.2.1 t μ)
      hM₂_per hv₀_per κ₂ trivial κ₁ m
  · simpa only [mul_one, stage2RawKappa] using (ODE.parametric_linearODE_star_periodic_int_mul
      convex_univ (Set.mem_univ (-1 / 2 : ℝ)) hM₂_an hspec.1 (fun t _ μ ↦ hspec.2.2.1 t μ)
      hM₂_per hv₀_per).2.2 κ₂ trivial κ₁ m

end Stage2Raw

/-! ### 4. Stage 2 Phase Factor, Continuous Phase Lift, and Winding Number (`sec:stage2`,
`lem:topo`) -/

section Stage2PhaseAndChern

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Stage 2 slice-holonomy phase factor `z(κ₁) = u(k(κ₁, -1/2))^* u(k(κ₁, 1/2))` (`eq:z`). -/
def stage2Factor (v₀ : n → ℂ) (κ₁ : ℝ) : ℂ :=
  star (stage2RawKappa M v₀ (κ₁, -1 / 2)) ⬝ᵥ stage2RawKappa M v₀ (κ₁, 1 / 2)

theorem stage2Factor_def (v₀ : n → ℂ) :
    stage2Factor M v₀ = fun κ₁ ↦
      star (stage2RawKappa M v₀ (κ₁, -1 / 2)) ⬝ᵥ stage2RawKappa M v₀ (κ₁, 1 / 2) := by
  ext κ₁; rw [stage2Factor]

@[simp]
theorem stage2Factor_apply (v₀ : n → ℂ) (κ₁ : ℝ) :
    stage2Factor M v₀ κ₁ =
      star (stage2RawKappa M v₀ (κ₁, -1 / 2)) ⬝ᵥ stage2RawKappa M v₀ (κ₁, 1 / 2) := by
  rw [stage2Factor]

theorem stage2Factor_analyticOnNhd (v₀ : n → ℂ) :
    AnalyticOnNhd ℝ (stage2Factor M v₀) Set.univ := fun κ₁ _ ↦ by
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ stage2RawKappa M v₀ (t, -1 / 2)) κ₁ :=
    (stage2RawKappa_analyticOnNhd M v₀ (κ₁, -1 / 2) trivial).comp_of_eq
      (analyticAt_id.prod (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (-1 / 2 : ℝ)) κ₁)) rfl
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ stage2RawKappa M v₀ (t, 1 / 2)) κ₁ :=
    (stage2RawKappa_analyticOnNhd M v₀ (κ₁, 1 / 2) trivial).comp_of_eq
      (analyticAt_id.prod (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (1 / 2 : ℝ)) κ₁)) rfl
  rw [stage2Factor_def, show (fun t : ℝ ↦ star (stage2RawKappa M v₀ (t, -1 / 2)) ⬝ᵥ
      stage2RawKappa M v₀ (t, 1 / 2)) = fun t ↦ ∑ i : n,
        Complex.conjCLE (stage2RawKappa M v₀ (t, -1 / 2) i) *
          stage2RawKappa M v₀ (t, 1 / 2) i from
    funext fun t ↦ by simp [dotProduct]]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp h1)).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp h2)

/-- Specification of `stage2Factor M v₀` (`eq:z`, `eq:zdiff`): analyticity, `1`-periodicity,
unit modulus, and `u(k(κ₁, 1/2)) = z(κ₁) u(k(κ₁, -1/2))`. -/
theorem stage2Factor_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    AnalyticOnNhd ℝ (stage2Factor M v₀) Set.univ ∧
      (∀ (κ₁ : ℝ) (m : ℤ), stage2Factor M v₀ (κ₁ + (m : ℝ)) = stage2Factor M v₀ κ₁) ∧
      (∀ κ₁ : ℝ, star (stage2Factor M v₀ κ₁) * stage2Factor M v₀ κ₁ = 1 ∧
        ‖stage2Factor M v₀ κ₁‖ = 1) ∧
      (∀ κ₁ : ℝ, stage2RawKappa M v₀ (κ₁, 1 / 2) =
        stage2Factor M v₀ κ₁ • stage2RawKappa M v₀ (κ₁, -1 / 2)) := by
  obtain ⟨_, _, _, _, hs2_frame, _, hs2_per, _⟩ := stage2Raw_spec M hv₀_eig hv₀_norm
  have hframe := (isBlochFrame_iff _ _ _).mp hs2_frame
  have hz_diff : ∀ κ₁ : ℝ, stage2RawKappa M v₀ (κ₁, 1 / 2) =
      stage2Factor M v₀ κ₁ • stage2RawKappa M v₀ (κ₁, -1 / 2) := fun κ₁ ↦ by
    have hm := hframe (L.kEquiv ![κ₁, -1 / 2]) trivial
    have hp := hframe (L.kEquiv ![κ₁, 1 / 2]) trivial
    rw [stage2Raw_kEquiv] at hm hp
    have h12_eq : (![κ₁, 1 / 2] : Fin 2 → ℝ) = ![κ₁, -1 / 2 + ((1 : ℤ) : ℝ)] := by
      ext i; fin_cases i <;> norm_num
    have hp_eig : M.H (L.kEquiv ![κ₁, -1 / 2]) *ᵥ stage2RawKappa M v₀ (κ₁, 1 / 2) =
        (M.E (L.kEquiv ![κ₁, -1 / 2]) : ℂ) • stage2RawKappa M v₀ (κ₁, 1 / 2) := by
      have h := hp.1
      rwa [h12_eq, kEquiv_shift_snd, M.H_periodic, M.E_periodic] at h
    have hne : stage2RawKappa M v₀ (κ₁, -1 / 2) ≠ 0 := fun h0 ↦ by
      have h1 := hm.2; simp [h0] at h1
    obtain ⟨c, hc⟩ := (M.E_simple (L.kEquiv ![κ₁, -1 / 2])).2 _ _ hm.1 hp_eig hne
    have hzc : stage2Factor M v₀ κ₁ = c := by
      rw [stage2Factor_apply, hc, dotProduct_smul, hm.2, smul_eq_mul, mul_one]
    rw [hzc, hc]
  have hz_unit : ∀ κ₁ : ℝ, star (stage2Factor M v₀ κ₁) * stage2Factor M v₀ κ₁ = 1 ∧
      ‖stage2Factor M v₀ κ₁‖ = 1 := fun κ₁ ↦ by
    have hm := hframe (L.kEquiv ![κ₁, -1 / 2]) trivial
    have hp := hframe (L.kEquiv ![κ₁, 1 / 2]) trivial
    rw [stage2Raw_kEquiv] at hm hp
    have h1 := star_mul_self_of_smul (stage2Factor M v₀ κ₁) hm.2 (hz_diff κ₁ ▸ hp.2)
    have hnorm_sq : ‖stage2Factor M v₀ κ₁‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re, sq] using congrArg Complex.re h1
    exact ⟨h1, by nlinarith [norm_nonneg (stage2Factor M v₀ κ₁)]⟩
  exact ⟨stage2Factor_analyticOnNhd M v₀,
    fun κ₁ m ↦ by simp only [stage2Factor_apply, hs2_per], hz_unit, hz_diff⟩

/-- Continuous real-analytic logarithmic phase lift `φ₂(κ₁)` of `stage2Factor M v₀`
(`eq:phitopo`): `Im(log z(-1/2)) + ∫_{-1/2}^{κ₁} Re(z'(s) / (i z(s))) ds`, satisfying
`exp(i φ₂(κ₁)) = z(κ₁)` everywhere. -/
def stage2PhaseLift (v₀ : n → ℂ) (κ₁ : ℝ) : ℝ :=
  (Complex.log (stage2Factor M v₀ (-1 / 2))).im +
    ∫ s in (-1 / 2 : ℝ)..κ₁,
      (deriv (stage2Factor M v₀) s / (Complex.I * stage2Factor M v₀ s)).re

theorem stage2PhaseLift_def (v₀ : n → ℂ) :
    stage2PhaseLift M v₀ = fun κ₁ ↦
      (Complex.log (stage2Factor M v₀ (-1 / 2))).im +
        ∫ s in (-1 / 2 : ℝ)..κ₁,
          (deriv (stage2Factor M v₀) s / (Complex.I * stage2Factor M v₀ s)).re := by
  ext κ₁; rw [stage2PhaseLift]

@[simp]
theorem stage2PhaseLift_apply (v₀ : n → ℂ) (κ₁ : ℝ) :
    stage2PhaseLift M v₀ κ₁ =
      (Complex.log (stage2Factor M v₀ (-1 / 2))).im +
        ∫ s in (-1 / 2 : ℝ)..κ₁,
          (deriv (stage2Factor M v₀) s / (Complex.I * stage2Factor M v₀ s)).re := by
  rw [stage2PhaseLift]

theorem stage2PhaseLift_init (v₀ : n → ℂ) :
    stage2PhaseLift M v₀ (-1 / 2) = (Complex.log (stage2Factor M v₀ (-1 / 2))).im := by
  simp [stage2PhaseLift_apply]

private lemma deriv_stage2Factor_eq_pure_im {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf_unit : ∀ s, star (f s) * f s = 1) (s : ℝ) :
    ((deriv f s / (Complex.I * f s)).re : ℂ) = deriv f s / (Complex.I * f s) := by
  have hd_const : HasDerivAt (fun t ↦ star (f t) * f t) 0 s :=
    (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hf_unit t)
  have hsum0 : star (deriv f s) * f s + star (f s) * deriv f s = 0 :=
    ((hf s).hasDerivAt.star.mul (hf s).hasDerivAt).unique hd_const
  have hconj : star (deriv f s) * f s = star (star (f s) * deriv f s) := by
    simp [star_mul', mul_comm]
  have hre0 : (star (f s) * deriv f s).re = 0 := by
    have hre := congrArg Complex.re (hconj ▸ hsum0)
    rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    rw [Complex.star_def]; linarith
  have hf_ne : f s ≠ 0 := fun h0 ↦ by have h := hf_unit s; simp [h0] at h
  have hmul : -Complex.I * (star (f s) * deriv f s) * (Complex.I * f s) = deriv f s := by
    rw [show -Complex.I * (star (f s) * deriv f s) * (Complex.I * f s) =
      (-Complex.I * Complex.I) * (deriv f s * (star (f s) * f s)) by ring,
      neg_mul, Complex.I_mul_I, hf_unit s]
    ring
  have hdiv : deriv f s / (Complex.I * f s) = -Complex.I * (star (f s) * deriv f s) :=
    (eq_div_of_mul_eq (mul_ne_zero Complex.I_ne_zero hf_ne) hmul).symm
  have him : (-Complex.I * (star (f s) * deriv f s)).im = 0 := by
    rw [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, zero_add,
      Complex.neg_im, Complex.I_im, hre0, mul_zero]
  rw [hdiv]; exact Complex.ext rfl him.symm

private lemma continuous_deriv_of_analyticOnNhd_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ) : Continuous (deriv f) := by
  have heq : deriv f = fun s ↦ fderiv ℝ f s 1 := funext fun s ↦
    (hf s trivial).differentiableAt.hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact ((hf.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Specification of `stage2PhaseLift M v₀` (`eq:phitopo`): global real-analyticity,
derivative identity, and `exp(i φ₂(κ₁)) = stage2Factor M v₀ κ₁`. -/
theorem stage2PhaseLift_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    AnalyticOnNhd ℝ (stage2PhaseLift M v₀) Set.univ ∧
      (∀ κ₁ : ℝ, HasDerivAt (stage2PhaseLift M v₀)
        (deriv (stage2Factor M v₀) κ₁ / (Complex.I * stage2Factor M v₀ κ₁)).re κ₁) ∧
      (∀ κ₁ : ℝ, ((deriv (stage2PhaseLift M v₀) κ₁ : ℝ) : ℂ) =
        deriv (stage2Factor M v₀) κ₁ / (Complex.I * stage2Factor M v₀ κ₁)) ∧
      (∀ κ₁ : ℝ, Complex.exp (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) =
        stage2Factor M v₀ κ₁) ∧
      (∀ κ₁ : ℝ, deriv (stage2Factor M v₀) κ₁ =
        Complex.I * ((deriv (stage2PhaseLift M v₀) κ₁ : ℝ) : ℂ) * stage2Factor M v₀ κ₁) := by
  obtain ⟨hz_an, _, hz_unit, _⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  let z := stage2Factor M v₀; let φ₂ := stage2PhaseLift M v₀
  have hz_diff : Differentiable ℝ z := fun s ↦ (hz_an s trivial).differentiableAt
  have hz_ne : ∀ s : ℝ, z s ≠ 0 := fun s h0 ↦ by
    have h := (hz_unit s).1; change star (z s) * z s = 1 at h; rw [h0] at h; simp at h
  let g_int : ℝ → ℝ := fun s ↦ (deriv z s / (Complex.I * z s)).re
  have hg_cont : Continuous g_int := Complex.continuous_re.comp
    ((continuous_deriv_of_analyticOnNhd_real hz_an).div
      (continuous_const.mul hz_an.continuous) fun s ↦ mul_ne_zero Complex.I_ne_zero (hz_ne s))
  have hφ_deriv : ∀ κ₁ : ℝ, HasDerivAt φ₂ (g_int κ₁) κ₁ := fun κ₁ ↦
    ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (-1 / 2) κ₁)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add
        (Complex.log (z (-1 / 2))).im).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (stage2PhaseLift_apply M v₀ t).symm)
  have hder_c : ∀ κ₁ : ℝ, ((deriv φ₂ κ₁ : ℝ) : ℂ) = deriv z κ₁ / (Complex.I * z κ₁) :=
    fun κ₁ ↦ by
      rw [(hφ_deriv κ₁).deriv]
      exact deriv_stage2Factor_eq_pure_im hz_diff (fun s ↦ (hz_unit s).1) κ₁
  have hexp_eq : ∀ κ₁ : ℝ, Complex.exp (Complex.I * (φ₂ κ₁ : ℂ)) = z κ₁ := by
    let F : ℝ → ℂ := fun κ₁ ↦ Complex.exp (-Complex.I * (φ₂ κ₁ : ℂ)) * z κ₁
    have hF_deriv : ∀ κ₁ : ℝ, HasDerivAt F 0 κ₁ := fun κ₁ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (φ₂ t : ℂ))
          (-Complex.I * ((deriv φ₂ κ₁ : ℝ) : ℂ)) κ₁ := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ₁
          ((hφ_deriv κ₁).deriv ▸ hφ_deriv κ₁)).const_mul (-Complex.I)
      refine (harg.cexp.mul (hz_diff κ₁).hasDerivAt).congr_deriv ?_
      rw [hder_c κ₁]; field_simp [Complex.I_ne_zero, hz_ne κ₁]; ring
    have hF_init : F (-1 / 2) = 1 := by
      have hexp0 : Complex.exp (Complex.I * ((Complex.log (z (-1 / 2))).im : ℂ)) = z (-1 / 2) :=
        exp_I_im_log_eq_of_norm_eq_one (hz_unit (-1 / 2)).1
      dsimp only [F, φ₂]; rw [stage2PhaseLift_init]
      conv_lhs => rhs; rw [← hexp0]
      exact exp_neg_I_mul_exp_I _
    intro κ₁
    have hF1 : Complex.exp (-Complex.I * (φ₂ κ₁ : ℂ)) * z κ₁ = 1 :=
      (is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
        (fun t ↦ (hF_deriv t).deriv) κ₁ (-1 / 2)).trans hF_init
    have hmul := congrArg (fun w ↦ Complex.exp (Complex.I * (φ₂ κ₁ : ℂ)) * w) hF1
    rw [← mul_assoc, ← Complex.exp_add] at hmul; simpa using hmul.symm
  have hφ_an : AnalyticOnNhd ℝ φ₂ Set.univ := fun κ₀ _ ↦ by
    let q : ℝ → ℂ := fun t ↦ (z κ₀)⁻¹ * z t
    have hq_an : AnalyticAt ℝ q κ₀ := analyticAt_const.mul (hz_an κ₀ trivial)
    have hq0 : q κ₀ = 1 := inv_mul_cancel₀ (hz_ne κ₀)
    let h : ℝ → ℝ := fun t ↦ φ₂ κ₀ + (Complex.log (q t)).im
    have hh_an : AnalyticAt ℝ h κ₀ := analyticAt_const.add ((Complex.imCLM.analyticAt _).comp
      (((analyticAt_clog (hq0 ▸ one_mem_slitPlane)).restrictScalars (𝕜 := ℝ)).comp_of_eq
        hq_an rfl))
    obtain ⟨δ, hδ_pos, hδ_slit⟩ := Metric.isOpen_iff.mp
      (isOpen_slitPlane.preimage (continuous_const.mul hz_an.continuous)) κ₀
      (by change q κ₀ ∈ Complex.slitPlane; rw [hq0]; exact Complex.one_mem_slitPlane)
    have hh_deriv : ∀ t ∈ Metric.ball κ₀ δ, HasDerivAt h (g_int t) t := fun t ht ↦ by
      have him_d := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (((hz_diff t).hasDerivAt.const_mul (z κ₀)⁻¹).clog_real (hδ_slit ht))).const_add (φ₂ κ₀)
      have hrew : (((z κ₀)⁻¹ * deriv z t) / q t).im = g_int t := by
        have hdiv : ((z κ₀)⁻¹ * deriv z t) / q t = deriv z t / z t := by
          dsimp only [q]; field_simp [hz_ne κ₀, hz_ne t]
        have hI : deriv z t / (Complex.I * z t) = (deriv z t / z t) * (-Complex.I) := by
          field_simp [Complex.I_ne_zero, hz_ne t]; rw [Complex.I_sq]; ring
        dsimp only [g_int]; rw [hdiv, hI]; simp
      exact hrew ▸ him_d
    have hdiff_const : ∀ t ∈ Metric.ball κ₀ δ, φ₂ t - h t = φ₂ κ₀ - h κ₀ := fun t ht ↦
      (convex_ball κ₀ δ).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ ((hφ_deriv s).sub (hh_deriv s hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd := (hφ_deriv s).sub (hh_deriv s hs); rw [sub_self] at hd
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hs)
            hd.differentiableAt]
          ext; simp [hd.deriv])
        ht (Metric.mem_ball_self hδ_pos)
    refine hh_an.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
    linarith [hdiff_const t ht, show h κ₀ = φ₂ κ₀ by simp [h, hq0]]
  exact ⟨hφ_an, hφ_deriv, hder_c, hexp_eq, fun κ₁ ↦ by
    change deriv z κ₁ = Complex.I * ((deriv φ₂ κ₁ : ℝ) : ℂ) * z κ₁
    rw [hder_c κ₁]; field_simp [Complex.I_ne_zero, hz_ne κ₁]⟩

/-- Stage 2 winding-number formula and integrality of the first Chern number (`eq:adiff`,
`eq:reschern`, `eq:chernt`). -/
theorem chernNumber12_eq_windingIntegral {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    (∀ k : EuclideanSpace ℝ (Fin 2), berryConnection2 L (stage2Raw M v₀) k = 0) ∧
      (∀ κ₁ : ℝ, berryConnection1 L (stage2Raw M v₀) (L.kEquiv ![κ₁, 1 / 2]) =
        (Complex.I * (deriv (stage2Factor M v₀) κ₁ / stage2Factor M v₀ κ₁)).re +
          berryConnection1 L (stage2Raw M v₀) (L.kEquiv ![κ₁, -1 / 2])) ∧
      (∀ κ₁ : ℝ, berryConnection1 L (stage2Raw M v₀) (L.kEquiv ![κ₁, -1 / 2]) -
        berryConnection1 L (stage2Raw M v₀) (L.kEquiv ![κ₁, 1 / 2]) =
          deriv (stage2PhaseLift M v₀) κ₁) ∧
      (2 * Real.pi * firstChernNumber12 M =
        stage2PhaseLift M v₀ (1 / 2) - stage2PhaseLift M v₀ (-1 / 2)) ∧
      ((1 / (2 * Real.pi * Complex.I)) *
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
          deriv (stage2Factor M v₀) κ₁ / stage2Factor M v₀ κ₁ =
        (firstChernNumber12 M : ℂ)) ∧
      (∃ k : ℤ, firstChernNumber12 M = (k : ℝ)) ∧
      (∃ k : ℤ, firstChernNumberReal M = (k : ℝ)) ∧
      firstChernNumberReal M = (firstChernNumber M : ℝ) := by
  obtain ⟨_, _, hu_an, _, hu_frame, hu_der₂, _, _⟩ := stage2Raw_spec M hv₀_eig hv₀_norm
  obtain ⟨hz_an, hz_per, hz_unit, hz_diff⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  obtain ⟨hφ_an, hφ_der, _, hφ_exp, hφ_dz⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  let u_raw := stage2Raw M v₀; let z := stage2Factor M v₀; let φ₂ := stage2PhaseLift M v₀
  have hframe := (isBlochFrame_iff _ _ _).mp hu_frame
  have hA2_zero : ∀ k : EuclideanSpace ℝ (Fin 2), berryConnection2 L u_raw k = 0 := fun k ↦ by
    let κ₁ := L.kEquiv.symm k 0; let κ₂ := L.kEquiv.symm k 1
    have hk_eq : L.kEquiv ![κ₁, κ₂] = k := kEquiv_symm_pair L k
    have hd1 : HasDerivAt (fun τ ↦ stage2RawKappa M v₀ (κ₁, τ)) (kappaDeriv2 L u_raw k) κ₂ := by
      have h := hasDerivAt_comp_kEquiv_snd L (κ₁ := κ₁) (κ₂ := κ₂)
        (hu_an (L.kEquiv ![κ₁, κ₂]) trivial).differentiableAt
      rw [hk_eq] at h
      exact h.congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (stage2Raw_kEquiv M v₀ κ₁ τ).symm)
    have hkd : kappaDeriv2 L u_raw k = kappaDeriv2 L M.projector k *ᵥ u_raw k := by
      have h := hd1.unique (hu_der₂ κ₁ κ₂)
      have hu_eq : stage2RawKappa M v₀ (κ₁, κ₂) = u_raw k := by
        dsimp only [u_raw]; rw [← hk_eq, stage2Raw_kEquiv]
      rwa [hu_eq, hk_eq] at h
    have hu_proj := (M.mulVec_eq_smul_iff_projector_mulVec_eq k (u_raw k)).mp (hframe k trivial).1
    rw [berryConnection2_def, hkd, dotProduct_star_kappaDeriv2_projector_eq_zero M k hu_proj]
    simp
  have hadiff : ∀ κ₁ : ℝ, berryConnection1 L u_raw (L.kEquiv ![κ₁, 1 / 2]) =
      (Complex.I * (deriv z κ₁ / z κ₁)).re +
        berryConnection1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) := fun κ₁ ↦ by
    let uPos : ℝ → n → ℂ := fun t ↦ stage2RawKappa M v₀ (t, 1 / 2)
    let uNeg : ℝ → n → ℂ := fun t ↦ stage2RawKappa M v₀ (t, -1 / 2)
    have hp_d : HasDerivAt uPos (kappaDeriv1 L u_raw (L.kEquiv ![κ₁, 1 / 2])) κ₁ := by
      simpa only [uPos, stage2Raw_kEquiv] using
        hasDerivAt_comp_kEquiv_fst L (κ₁ := κ₁) (κ₂ := 1 / 2) (hu_an _ trivial).differentiableAt
    have hm_d : HasDerivAt uNeg (kappaDeriv1 L u_raw (L.kEquiv ![κ₁, -1 / 2])) κ₁ := by
      simpa only [uNeg, stage2Raw_kEquiv] using
        hasDerivAt_comp_kEquiv_fst L (κ₁ := κ₁) (κ₂ := -1 / 2) (hu_an _ trivial).differentiableAt
    have hz_d : HasDerivAt z (deriv z κ₁) κ₁ := (hz_an κ₁ trivial).differentiableAt.hasDerivAt
    have hkd_eq : kappaDeriv1 L u_raw (L.kEquiv ![κ₁, 1 / 2]) =
        deriv z κ₁ • uNeg κ₁ + z κ₁ • kappaDeriv1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) :=
      hp_d.unique (((hz_d.smul hm_d).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ hz_diff t)).congr_deriv (add_comm _ _))
    have hm_norm : star (uNeg κ₁) ⬝ᵥ uNeg κ₁ = 1 := by
      simpa only [u_raw, uNeg, stage2Raw_kEquiv] using
        (hframe (L.kEquiv ![κ₁, -1 / 2]) trivial).2
    have hz_star : star (z κ₁) * z κ₁ = 1 := (hz_unit κ₁).1
    have hup : u_raw (L.kEquiv ![κ₁, 1 / 2]) = z κ₁ • uNeg κ₁ := by
      simpa only [u_raw, uNeg, stage2Raw_kEquiv] using hz_diff κ₁
    have hdot : star (u_raw (L.kEquiv ![κ₁, 1 / 2])) ⬝ᵥ
          kappaDeriv1 L u_raw (L.kEquiv ![κ₁, 1 / 2]) =
        deriv z κ₁ / z κ₁ + star (u_raw (L.kEquiv ![κ₁, -1 / 2])) ⬝ᵥ
          kappaDeriv1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) := by
      have hur : u_raw (L.kEquiv ![κ₁, -1 / 2]) = uNeg κ₁ := stage2Raw_kEquiv M v₀ κ₁ (-1 / 2)
      rw [hkd_eq, hup, hur, dotProduct_add, star_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hm_norm, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_one, ← mul_assoc, hz_star, one_mul,
        eq_inv_of_mul_eq_one_left hz_star, inv_mul_eq_div]
    rw [berryConnection1_def, berryConnection1_def, hdot, mul_add, Complex.add_re]
  have hsub_deriv : ∀ κ₁ : ℝ, berryConnection1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) -
      berryConnection1 L u_raw (L.kEquiv ![κ₁, 1 / 2]) = deriv φ₂ κ₁ := fun κ₁ ↦ by
    have hz_ne : stage2Factor M v₀ κ₁ ≠ 0 := fun h0 ↦ by
      have h := (hz_unit κ₁).1; rw [h0] at h; simp at h
    have hdz_eq : Complex.I * (deriv z κ₁ / z κ₁) = -((deriv φ₂ κ₁ : ℝ) : ℂ) := by
      dsimp only [z, φ₂]; rw [hφ_dz κ₁]; field_simp [hz_ne]; rw [Complex.I_sq]; ring
    rw [hadiff κ₁, hdz_eq, Complex.neg_re, Complex.ofReal_re]; ring
  have hline : 2 * Real.pi * firstChernNumber12 M =
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) -
          berryConnection1 L u_raw (L.kEquiv ![κ₁, 1 / 2])) +
      (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection2 L u_raw (L.kEquiv ![1 / 2, κ₂]) -
          berryConnection2 L u_raw (L.kEquiv ![-1 / 2, κ₂])) :=
    two_pi_mul_firstChernNumber12_eq_lineIntegral M isOpen_univ (Set.subset_univ _)
      ((analyticOnNhd_berryConnection1 hu_an).contDiff (n := 1)).contDiffOn
      ((analyticOnNhd_berryConnection2 hu_an).contDiff (n := 1)).contDiffOn
      fun k _ ↦ berryCurvature12_eq_curl_kappa M isOpen_univ
        (hu_an.contDiff (n := 2)).contDiffOn hu_frame trivial
  simp_rw [hA2_zero, sub_self, intervalIntegral.integral_zero, add_zero, hsub_deriv] at hline
  have hint_φ : ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), deriv φ₂ κ₁ = φ₂ (1 / 2) - φ₂ (-1 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hφ_der t).congr_deriv (hφ_der t).deriv.symm)
      ((continuous_deriv_of_analyticOnNhd_real hφ_an).intervalIntegrable _ _)
  rw [hint_φ] at hline
  have hwinding : (1 / (2 * Real.pi * Complex.I)) *
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), deriv z κ₁ / z κ₁ = (firstChernNumber12 M : ℂ) := by
    have hfun : (fun κ₁ ↦ deriv z κ₁ / z κ₁) =
        fun κ₁ ↦ Complex.I * ((deriv φ₂ κ₁ : ℝ) : ℂ) := funext fun κ₁ ↦ by
      have hz_ne : stage2Factor M v₀ κ₁ ≠ 0 := fun h0 ↦ by
        have h := (hz_unit κ₁).1; rw [h0] at h; simp at h
      dsimp only [z, φ₂]; rw [hφ_dz κ₁]; field_simp [hz_ne]
    have hcomp : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ((deriv φ₂ κ₁ : ℝ) : ℂ)) =
        ((∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), deriv φ₂ κ₁ : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm
        ((continuous_deriv_of_analyticOnNhd_real hφ_an).intervalIntegrable (-1 / 2) (1 / 2))
    rw [hfun, intervalIntegral.integral_const_mul, hcomp, hint_φ, ← hline]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    push_cast; field_simp [Complex.I_ne_zero, h2pi]
  have hexp_per : Complex.exp (Complex.I * ((φ₂ (1 / 2) - φ₂ (-1 / 2) : ℝ) : ℂ)) = 1 := by
    have hz_eq : z (1 / 2) = z (-1 / 2) := by
      rw [show (1 / 2 : ℝ) = -1 / 2 + ((1 : ℤ) : ℝ) by norm_num]; exact hz_per (-1 / 2) 1
    dsimp only [z] at hz_eq; rw [← hφ_exp (1 / 2), ← hφ_exp (-1 / 2)] at hz_eq
    rw [show Complex.I * ((φ₂ (1 / 2) - φ₂ (-1 / 2) : ℝ) : ℂ) =
      Complex.I * (φ₂ (1 / 2) : ℂ) - Complex.I * (φ₂ (-1 / 2) : ℂ) by push_cast; ring,
      Complex.exp_sub, show Complex.exp (Complex.I * (φ₂ (1 / 2) : ℂ)) =
        Complex.exp (Complex.I * (φ₂ (-1 / 2) : ℂ)) from hz_eq,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_per
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hc12_int : firstChernNumber12 M = (k : ℝ) := by
    have h1 : Complex.I * ((φ₂ (1 / 2) - φ₂ (-1 / 2) : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
    have h2 : φ₂ (1 / 2) - φ₂ (-1 / 2) = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
    exact mul_left_cancel₀ h2pi (by linarith [hline, h2])
  have hsgn := firstChernNumber12_eq_signed_firstChernNumberReal M
  let k_re : ℤ := if 0 < L.det then k else -k
  have hcre_int : firstChernNumberReal M = (k_re : ℝ) := by
    rw [hc12_int] at hsgn
    dsimp only [k_re]
    split_ifs at hsgn ⊢ <;> [linarith; (push_cast; linarith)]
  have hcre_eq : firstChernNumberReal M = (firstChernNumber M : ℝ) := by
    rw [firstChernNumber_def, hcre_int, round_intCast]
  exact ⟨hA2_zero, hadiff, hsub_deriv, hline, hwinding, ⟨k, hc12_int⟩, ⟨k_re, hcre_int⟩, hcre_eq⟩

/-- Equivalence of vanishing for `firstChernNumber12 M`, `firstChernNumberReal M`,
`firstChernNumber M`, and the boundary phase jump `φ₂(1/2) - φ₂(-1/2)`. -/
theorem firstChernNumber_eq_zero_iff {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    (firstChernNumber12 M = 0 ↔ firstChernNumber M = 0) ∧
      (firstChernNumberReal M = 0 ↔ firstChernNumber M = 0) ∧
      (stage2PhaseLift M v₀ (1 / 2) = stage2PhaseLift M v₀ (-1 / 2) ↔
        firstChernNumber M = 0) := by
  obtain ⟨_, _, _, hline, _, _, _, hcre_eq⟩ :=
    chernNumber12_eq_windingIntegral M hv₀_eig hv₀_norm
  have h1 : firstChernNumber12 M = 0 ↔ firstChernNumber M = 0 := by
    rw [firstChernNumber12_eq_signed_firstChernNumberReal M, hcre_eq]
    refine ⟨fun h ↦ Int.cast_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_left (by split_ifs <;> norm_num)),
      fun h ↦ by simp [h]⟩
  have h2 : firstChernNumberReal M = 0 ↔ firstChernNumber M = 0 := by
    rw [hcre_eq]; exact Int.cast_eq_zero
  have h3 : stage2PhaseLift M v₀ (1 / 2) = stage2PhaseLift M v₀ (-1 / 2) ↔
      firstChernNumber M = 0 := by
    rw [← h1]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine ⟨fun h ↦ (mul_eq_zero.mp (by rw [hline, h, sub_self])).resolve_left h2pi,
      fun h ↦ sub_eq_zero.mp (by rw [← hline, h, mul_zero])⟩
  exact ⟨h1, h2, h3⟩

private lemma continuous_exp_I_eq_iff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x : ℝ, Complex.exp (Complex.I * (f x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ))) :
    ∃ m : ℤ, ∀ x : ℝ, f x - g x = (m : ℝ) * (2 * Real.pi) := by
  let h : ℝ → ℝ := fun x ↦ (f x - g x) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hh_int : ∀ x : ℝ, ∃ k : ℤ, h x = (k : ℝ) := fun x ↦ by
    have hexp1 : Complex.exp (Complex.I * ((f x - g x : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((f x - g x : ℝ) : ℂ) =
        Complex.I * (f x : ℂ) - Complex.I * (g x : ℂ) by push_cast; ring,
        Complex.exp_sub, heq x, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h1 : Complex.I * ((f x - g x : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
    have him := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
    exact ⟨k, by dsimp only [h]; rw [him]; field_simp⟩
  let S : Set ℝ := {x : ℝ | h x = h 0}
  have hh_cont : Continuous h := (hf.sub hg).div_const _
  have hS_open : IsOpen S := by
    have heq_ball : S = h ⁻¹' Metric.ball (h 0) (1 / 2) := by
      ext x; refine ⟨fun hx ↦ by change h x = h 0 at hx; simp [hx], fun hx ↦ ?_⟩
      obtain ⟨k, hk⟩ := hh_int x; obtain ⟨k₀, hk₀⟩ := hh_int 0
      have hlt : |(k : ℝ) - (k₀ : ℝ)| < 1 / 2 := by
        simpa [Real.dist_eq, hk, hk₀] using Metric.mem_ball.mp hx
      have hdiff : |(k - k₀ : ℤ)| < 1 := Int.cast_lt.mp (by
        change ((|k - k₀| : ℤ) : ℝ) < ((1 : ℤ) : ℝ); push_cast [Int.cast_abs]; linarith)
      change h x = h 0; rw [hk, hk₀, sub_eq_zero.mp (Int.abs_lt_one_iff.mp hdiff)]
    rw [heq_ball]; exact Metric.isOpen_ball.preimage hh_cont
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hh_cont continuous_const, hS_open⟩ ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := hh_int 0
  refine ⟨m, fun x ↦ ?_⟩
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  change (f x - g x) / (2 * Real.pi) = h 0 at hx
  rw [hm] at hx; exact (div_eq_iff h2pi).mp hx

/-- `stage2PhaseLift M v₀` is `1`-periodic if and only if `firstChernNumber M = 0`
(`lem:topo`). -/
theorem stage2PhaseLift_periodic_iff_chern_eq_zero {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    Function.Periodic (stage2PhaseLift M v₀) 1 ↔ firstChernNumber M = 0 := by
  obtain ⟨hz_an, hz_per, _, _⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  obtain ⟨hφ_an, hφ_der, _, _, _⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  have hzero := (firstChernNumber_eq_zero_iff M hv₀_eig hv₀_norm).2.2
  constructor
  · intro hper; rw [← hzero]
    have h1 := hper (-1 / 2); rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
  · intro hC
    have hmatch : stage2PhaseLift M v₀ (1 / 2) = stage2PhaseLift M v₀ (-1 / 2) := hzero.mpr hC
    have hd_per : ∀ κ₁ : ℝ,
        deriv (stage2PhaseLift M v₀) (κ₁ + 1) = deriv (stage2PhaseLift M v₀) κ₁ := fun κ₁ ↦ by
      have hz_fn : (fun t ↦ stage2Factor M v₀ (t + 1)) = stage2Factor M v₀ :=
        funext fun t ↦ by simpa using hz_per t 1
      have hdz : deriv (stage2Factor M v₀) (κ₁ + 1) = deriv (stage2Factor M v₀) κ₁ := by
        have h1 : HasDerivAt (fun t ↦ stage2Factor M v₀ (t + 1))
            (deriv (stage2Factor M v₀) (κ₁ + 1)) κ₁ := by
          have h0 := ((hz_an (κ₁ + 1) trivial).differentiableAt.hasDerivAt).scomp κ₁
            ((hasDerivAt_id' κ₁).add_const (1 : ℝ))
          simpa only [Function.comp_def, one_smul] using h0
        rw [hz_fn] at h1; exact h1.deriv.symm
      rw [(hφ_der (κ₁ + 1)).deriv, (hφ_der κ₁).deriv, hdz,
        show stage2Factor M v₀ (κ₁ + 1) = stage2Factor M v₀ κ₁ from by simpa using hz_per κ₁ 1]
    have hconst : ∀ κ₁ : ℝ,
        stage2PhaseLift M v₀ (κ₁ + 1) - stage2PhaseLift M v₀ κ₁ =
          stage2PhaseLift M v₀ (-1 / 2 + 1) - stage2PhaseLift M v₀ (-1 / 2) := fun κ₁ ↦
      is_const_of_deriv_eq_zero
        (fun t ↦ ((hφ_an (t + 1) trivial).differentiableAt.comp t
          ((hasDerivAt_id' t).add_const (1 : ℝ)).differentiableAt).sub
            (hφ_an t trivial).differentiableAt)
        (fun t ↦ by
          have hd1 : HasDerivAt (fun s ↦ stage2PhaseLift M v₀ (s + 1))
              (deriv (stage2PhaseLift M v₀) (t + 1)) t := by
            have h0 := ((hφ_der (t + 1)).congr_deriv (hφ_der (t + 1)).deriv.symm).scomp t
              ((hasDerivAt_id' t).add_const (1 : ℝ))
            simpa only [Function.comp_def, one_smul] using h0
          have hsub := hd1.sub ((hφ_der t).congr_deriv (hφ_der t).deriv.symm)
          rw [hd_per t, sub_self] at hsub; exact hsub.deriv)
        κ₁ (-1 / 2)
    intro κ₁
    exact sub_eq_zero.mp ((hconst κ₁).trans
      (by rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hmatch, sub_self]))

/-- Topological obstruction lemma (`lem:topo`): `stage2Factor M v₀` admits a continuous
`1`-periodic real phase `φ` iff `firstChernNumber M = 0`, and any `1`-periodic phase is
necessarily discontinuous when `firstChernNumber M ≠ 0`. -/
theorem stage2Phase_periodic_iff_chern_eq_zero {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    ((∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ 1 ∧
        ∀ κ₁ : ℝ, Complex.exp (Complex.I * (φ κ₁ : ℂ)) = stage2Factor M v₀ κ₁) ↔
      firstChernNumber M = 0) ∧
      (firstChernNumber M ≠ 0 → ∀ ψ : ℝ → ℝ, Function.Periodic ψ 1 →
        (∀ κ₁ : ℝ, Complex.exp (Complex.I * (ψ κ₁ : ℂ)) = stage2Factor M v₀ κ₁) →
          ¬ Continuous ψ) := by
  obtain ⟨hφ_an, _, _, hφ_exp, _⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  have hper_iff := stage2PhaseLift_periodic_iff_chern_eq_zero M hv₀_eig hv₀_norm
  have hzero := (firstChernNumber_eq_zero_iff M hv₀_eig hv₀_norm).2.2
  have hequiv : (∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ 1 ∧
      ∀ κ₁ : ℝ, Complex.exp (Complex.I * (φ κ₁ : ℂ)) = stage2Factor M v₀ κ₁) ↔
      firstChernNumber M = 0 := by
    constructor
    · rintro ⟨φ, hφ_cont, hφ_per, hφ_exp'⟩
      obtain ⟨m, hm⟩ := continuous_exp_I_eq_iff hφ_cont hφ_an.continuous
        fun κ₁ ↦ (hφ_exp' κ₁).trans (hφ_exp κ₁).symm
      rw [← hzero]
      have h1 := hm (1 / 2); have h2 := hm (-1 / 2)
      have hφ_match : φ (1 / 2) = φ (-1 / 2) := by
        have h := hφ_per (-1 / 2); rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
      linarith
    · intro hC; exact ⟨stage2PhaseLift M v₀, hφ_an.continuous, hper_iff.mpr hC, hφ_exp⟩
  refine ⟨hequiv, fun hne ψ hψ_per hψ_exp hψ_cont ↦ hne (hequiv.mp ⟨ψ, hψ_cont, hψ_per, hψ_exp⟩)⟩

end Stage2PhaseAndChern

/-! ### 5. Stage 2 Frame Assignment and Chern Obstruction Theorem (`thm:stage2`, `thm:chern`,
`rmk:hwann`) -/

section Stage2Frame

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Stage 2 gauge-corrected eigenvector assignment on `ℝ²` (`eq:stage2gt`):
`\tilde{u}(k(κ₁, κ₂)) = exp(-i φ₂(κ₁)(κ₂ + 1/2)) u(k(κ₁, κ₂))`. -/
def stage2Assignment (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : n → ℂ :=
  Complex.exp (-Complex.I *
      ((stage2PhaseLift M v₀ (L.kEquiv.symm k 0) * (L.kEquiv.symm k 1 + 1 / 2) : ℝ) : ℂ)) •
    stage2Raw M v₀ k

theorem stage2Assignment_def (v₀ : n → ℂ) :
    stage2Assignment M v₀ = fun k ↦
      Complex.exp (-Complex.I *
          ((stage2PhaseLift M v₀ (L.kEquiv.symm k 0) * (L.kEquiv.symm k 1 + 1 / 2) : ℝ) : ℂ)) •
        stage2Raw M v₀ k := by
  ext k i; rw [stage2Assignment]

@[simp]
theorem stage2Assignment_apply (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    stage2Assignment M v₀ k =
      Complex.exp (-Complex.I *
          ((stage2PhaseLift M v₀ (L.kEquiv.symm k 0) * (L.kEquiv.symm k 1 + 1 / 2) : ℝ) : ℂ)) •
        stage2Raw M v₀ k := by
  rw [stage2Assignment]

theorem stage2Assignment_kEquiv (v₀ : n → ℂ) (κ₁ κ₂ : ℝ) :
    stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) =
      Complex.exp (-Complex.I * ((stage2PhaseLift M v₀ κ₁ * (κ₂ + 1 / 2) : ℝ) : ℂ)) •
        stage2RawKappa M v₀ (κ₁, κ₂) := by
  rw [stage2Assignment_apply, stage2Raw_kEquiv, L.kEquiv.symm_apply_apply]; rfl

theorem stage2Assignment_init (v₀ : n → ℂ) (κ₁ : ℝ) :
    stage2Assignment M v₀ (L.kEquiv ![κ₁, -1 / 2]) = stage1LineAssignment M v₀ κ₁ := by
  rw [stage2Assignment_kEquiv, stage2RawKappa_init,
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]; simp

theorem stage2Assignment_hasDerivAt_snd (v₀ : n → ℂ) (κ₁ κ₂ : ℝ) :
    HasDerivAt (fun τ ↦ stage2Assignment M v₀ (L.kEquiv ![κ₁, τ]))
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ
        stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) -
        (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) •
          stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂])) κ₂ := by
  let φ₂ := stage2PhaseLift M v₀ κ₁
  have harg : HasDerivAt (fun τ : ℝ ↦ -Complex.I * ((φ₂ * (τ + 1 / 2) : ℝ) : ℂ))
      (-Complex.I * (φ₂ : ℂ)) κ₂ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ₂
      (((hasDerivAt_id κ₂).add_const (1 / 2 : ℝ)).const_mul φ₂)).const_mul (-Complex.I)
  have hexp' : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((φ₂ * (τ + 1 / 2) : ℝ) : ℂ)))
      ((-Complex.I * (φ₂ : ℂ)) *
        Complex.exp (-Complex.I * ((φ₂ * (κ₂ + 1 / 2) : ℝ) : ℂ))) κ₂ :=
    harg.cexp.congr_deriv (mul_comm _ _)
  refine (hexp'.smul (stage2RawKappa_hasDerivAt M v₀ κ₁ κ₂)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ stage2Assignment_kEquiv M v₀ κ₁ τ) |>.congr_deriv ?_
  ext i
  simp only [stage2Assignment_kEquiv, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, φ₂]
  ring

theorem stage2Assignment_kappa2_unique (v₀ : n → ℂ) (κ₁ : ℝ) {w : ℝ → n → ℂ}
    (hw0 : w (-1 / 2) = stage1LineAssignment M v₀ κ₁)
    (hwd : ∀ κ₂ : ℝ, HasDerivAt w
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ w κ₂ -
        (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) • w κ₂) κ₂) :
    ∀ κ₂ : ℝ, w κ₂ = stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) := by
  classical
  let Q : ℝ → Matrix n n ℂ := fun τ ↦
    kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) -
      (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) • (1 : Matrix n n ℂ)
  have hQ_an : AnalyticOnNhd ℝ Q Set.univ := fun τ _ ↦
    ((analyticOnNhd_kappaDeriv2 M.projector_analyticOnNhd _ trivial).comp
      (analyticOnNhd_line_snd L κ₁ τ trivial)).sub analyticAt_const
  have hQ_mul : ∀ (τ : ℝ) (z : n → ℂ),
      Q τ *ᵥ z = kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ z -
        (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) • z := fun τ z ↦ by
    simp [Q, Matrix.sub_mulVec, Matrix.smul_mulVec]
  intro κ₂
  exact ODE.eqOn_of_hasDerivAt_linearODE convex_univ (Set.mem_univ (-1 / 2 : ℝ))
    hQ_an.continuousOn (hw0.trans (stage2Assignment_init M v₀ κ₁).symm)
    (fun τ _ ↦ by rw [hQ_mul]; exact hwd τ)
    (fun τ _ ↦ by rw [hQ_mul]; exact stage2Assignment_hasDerivAt_snd M v₀ κ₁ τ)
    (Set.mem_univ κ₂)

/-- Stage 2 specification (`thm:stage2`, `eq:dvk2new`): global real-analyticity on `ℝ²`,
Bloch-frame property, `κ₂`-transport ODE with connection `A₂ = φ₂(κ₁)`, `κ₂`-periodicity, and
full `Λ*`-periodicity + exponential Fourier decay when `firstChernNumber M = 0`. -/
theorem stage2Assignment_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) :
    AnalyticOnNhd ℝ (stage2Assignment M v₀) Set.univ ∧
      IsBlochFrame M (stage2Assignment M v₀) Set.univ ∧
      (∀ κ₁ : ℝ, stage2Assignment M v₀ (L.kEquiv ![κ₁, -1 / 2]) = stage1LineAssignment M v₀ κ₁) ∧
      (∀ κ₁ κ₂ : ℝ, HasDerivAt (fun τ ↦ stage2Assignment M v₀ (L.kEquiv ![κ₁, τ]))
        (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, κ₂]) *ᵥ
          stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) -
          (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) •
            stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂])) κ₂) ∧
      (∀ κ₁ κ₂ : ℝ, berryConnection2 L (stage2Assignment M v₀) (L.kEquiv ![κ₁, κ₂]) =
        stage2PhaseLift M v₀ κ₁) ∧
      (∀ (κ₁ κ₂ : ℝ) (m : ℤ), stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂ + (m : ℝ)]) =
        stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂])) ∧
      (firstChernNumber M = 0 →
        IsPeriodicAnalyticBlochFrame M (stage2Assignment M v₀) ∧
          ∀ i : n, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
            ‖uCoeff L (stage2Assignment M v₀) i m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) := by
  obtain ⟨_, _, hu_raw_an, _, hu_raw_frame, _, hs2_per, _⟩ := stage2Raw_spec M hv₀_eig hv₀_norm
  obtain ⟨_, _, _, hz_diff⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  obtain ⟨hφ_an, _, _, hφ_exp, _⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  have hper_iff := stage2PhaseLift_periodic_iff_chern_eq_zero M hv₀_eig hv₀_norm
  have hk_an : AnalyticOnNhd ℝ (stage2Assignment M v₀) Set.univ := fun k _ ↦ by
    have hcoord : ∀ j : Fin 2,
        AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.kEquiv.symm x j) k := fun j ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).analyticAt _).comp_of_eq
        (L.kEquiv.symm.analyticAt k) rfl
    have hexp : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * ((stage2PhaseLift M v₀ (L.kEquiv.symm x 0) *
          (L.kEquiv.symm x 1 + 1 / 2) : ℝ) : ℂ))) k :=
      ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
          (((hφ_an (L.kEquiv.symm k 0) trivial).comp_of_eq (hcoord 0) rfl).mul
            ((hcoord 1).add analyticAt_const))))
    rw [stage2Assignment_def]; exact hexp.smul (hu_raw_an k trivial)
  have hraw_frame := (isBlochFrame_iff _ _ _).mp hu_raw_frame
  have hframe : IsBlochFrame M (stage2Assignment M v₀) Set.univ :=
    (isBlochFrame_iff _ _ _).mpr fun k _ ↦ by
      obtain ⟨heig, hnorm⟩ := hraw_frame k trivial; rw [stage2Assignment_apply]
      exact ⟨by rw [Matrix.mulVec_smul, heig, smul_comm],
        dotProduct_smul_unit _ (star_exp_neg_I_mul_self _) _ hnorm⟩
  have hframe' := (isBlochFrame_iff _ _ _).mp hframe
  have hA2 : ∀ κ₁ κ₂ : ℝ, berryConnection2 L (stage2Assignment M v₀) (L.kEquiv ![κ₁, κ₂]) =
      stage2PhaseLift M v₀ κ₁ := fun κ₁ κ₂ ↦ by
    have hkd := (hasDerivAt_comp_kEquiv_snd L (κ₁ := κ₁) (κ₂ := κ₂)
      (hk_an (L.kEquiv ![κ₁, κ₂]) trivial).differentiableAt).unique
      (stage2Assignment_hasDerivAt_snd M v₀ κ₁ κ₂)
    obtain ⟨hu_eig, hu_norm⟩ := hframe' (L.kEquiv ![κ₁, κ₂]) trivial
    have hP0 := dotProduct_star_kappaDeriv2_projector_eq_zero M _
      ((M.mulVec_eq_smul_iff_projector_mulVec_eq _ _).mp hu_eig)
    rw [berryConnection2_def, hkd, dotProduct_sub, dotProduct_smul, hP0, hu_norm, smul_eq_mul,
      mul_one, zero_sub, mul_neg, ← mul_assoc, Complex.I_mul_I]; simp
  have hper_snd : ∀ (κ₁ κ₂ : ℝ) (m : ℤ),
      stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂ + (m : ℝ)]) =
        stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) := fun κ₁ κ₂ m ↦ by
    have hstep : ∀ τ : ℝ, stage2Assignment M v₀ (L.kEquiv ![κ₁, τ + 1]) =
        stage2Assignment M v₀ (L.kEquiv ![κ₁, τ]) := by
      let w : ℝ → n → ℂ := fun τ ↦ stage2Assignment M v₀ (L.kEquiv ![κ₁, τ + 1])
      have hw0 : w (-1 / 2) = stage1LineAssignment M v₀ κ₁ := by
        dsimp only [w]
        rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, stage2Assignment_kEquiv,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one, hz_diff κ₁, smul_smul,
          ← hφ_exp κ₁, ← Complex.exp_add]; simp [stage2RawKappa_init]
      have hwd : ∀ τ : ℝ, HasDerivAt w
          (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ w τ -
            (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) • w τ) τ := fun τ ↦ by
        have hd := (stage2Assignment_hasDerivAt_snd M v₀ κ₁ (τ + 1)).scomp τ
          ((hasDerivAt_id τ).add_const (1 : ℝ))
        have hP : kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ + 1]) =
            kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) := by
          have h1 : (![κ₁, τ + 1] : Fin 2 → ℝ) = ![κ₁, τ + ((1 : ℤ) : ℝ)] := by
            ext i; fin_cases i <;> norm_num
          rw [h1, kEquiv_shift_snd]
          exact isReciprocalPeriodic_kappaDeriv2 M.projector_periodic _ _
        exact hd.congr_deriv (by dsimp only [w]; rw [hP, one_smul])
      exact stage2Assignment_kappa2_unique M v₀ κ₁ hw0 hwd
    exact periodic_int_of_step (fun τ ↦ stage2Assignment M v₀ (L.kEquiv ![κ₁, τ])) hstep κ₂ m
  refine ⟨hk_an, hframe, stage2Assignment_init M v₀,
    stage2Assignment_hasDerivAt_snd M v₀, hA2, hper_snd, fun hC ↦ ?_⟩
  have hper_all : L.IsReciprocalPeriodic (stage2Assignment M v₀) := fun k m ↦ by
    let κ₁ := L.kEquiv.symm k 0; let κ₂ := L.kEquiv.symm k 1
    have hk_eq : k = L.kEquiv ![κ₁, κ₂] := (kEquiv_symm_pair L k).symm
    have hshift : k + L.recVec m = L.kEquiv ![κ₁ + (m 0 : ℝ), κ₂ + (m 1 : ℝ)] := by
      have hm : ![m 0, m 1] = m := by ext i; fin_cases i <;> rfl
      rw [kEquiv_shift_int, hm, ← hk_eq]
    have hφ_m : stage2PhaseLift M v₀ (κ₁ + (m 0 : ℝ)) = stage2PhaseLift M v₀ κ₁ :=
      periodic_int_of_step (stage2PhaseLift M v₀) (hper_iff.mpr hC) κ₁ (m 0)
    rw [hshift, stage2Assignment_kEquiv, hφ_m, hs2_per κ₁ (κ₂ + (m 1 : ℝ)) (m 0),
      ← stage2Assignment_kEquiv, hper_snd κ₁ κ₂ (m 1), ← hk_eq]
  exact ⟨(isPeriodicAnalyticBlochFrame_iff M _).mpr ⟨hk_an, hper_all, hframe⟩,
    uCoeff_exp_decay hk_an hper_all⟩

/-- Fundamental Chern obstruction theorem (`thm:chern`): a global real-analytic `Λ*`-periodic
Bloch frame exists if and only if `firstChernNumber M = 0`. -/
theorem exists_periodicAnalyticBlochFrame_iff_firstChernNumber_eq_zero :
    (∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M u) ↔
      firstChernNumber M = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hu_an, hu_per, hu_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M u).mp hu
    have hper₁ : ∀ κ₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        berryConnection1 L u (L.kEquiv ![κ₁, 1 / 2]) =
          berryConnection1 L u (L.kEquiv ![κ₁, -1 / 2]) := fun κ₁ _ ↦ by
      rw [show (![κ₁, 1 / 2] : Fin 2 → ℝ) = ![κ₁, -1 / 2 + ((1 : ℤ) : ℝ)] from by
          ext i; fin_cases i <;> norm_num,
        kEquiv_shift_snd]
      exact isReciprocalPeriodic_berryConnection1 hu_per _ _
    have hper₂ : ∀ κ₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        berryConnection2 L u (L.kEquiv ![1 / 2, κ₂]) =
          berryConnection2 L u (L.kEquiv ![-1 / 2, κ₂]) := fun κ₂ _ ↦ by
      rw [show (![1 / 2, κ₂] : Fin 2 → ℝ) = ![-1 / 2 + ((1 : ℤ) : ℝ), κ₂] from by
          ext i; fin_cases i <;> norm_num,
        kEquiv_shift_fst]
      exact isReciprocalPeriodic_berryConnection2 hu_per _ _
    exact (firstChernNumber12_eq_zero_of_periodic_conn M isOpen_univ (Set.subset_univ _)
      ((analyticOnNhd_berryConnection1 hu_an).contDiff (n := 1)).contDiffOn
      ((analyticOnNhd_berryConnection2 hu_an).contDiff (n := 1)).contDiffOn
      (fun k _ ↦ berryCurvature12_eq_curl_kappa M isOpen_univ
        (hu_an.contDiff (n := 2)).contDiffOn hu_frame trivial)
      hper₁ hper₂).2.2
  · intro hC
    obtain ⟨v₀, hv₀_eig, hv₀_norm⟩ := exists_unit_eigenvector M (L.kEquiv ![-1 / 2, -1 / 2])
    exact ⟨stage2Assignment M v₀, ((stage2Assignment_spec M hv₀_eig hv₀_norm).2.2.2.2.2.2 hC).1⟩

private lemma vec_eq_const_of_inner_b_const (L : Lattice2D)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c₁ c₂ : ℝ}
    (h1 : ∀ k, ⟪L.b₁, A k⟫ = c₁) (h2 : ∀ k, ⟪L.b₂, A k⟫ = c₂) (k : EuclideanSpace ℝ (Fin 2)) :
    A k = A 0 := by
  let w := A k - A 0
  have hw_exp : w = (L.kEquiv.symm w 0) • L.b₁ + (L.kEquiv.symm w 1) • L.b₂ := by
    simpa [L.kEquiv_apply] using (L.kEquiv.apply_symm_apply w).symm
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [hw_exp]
    simp only [w, inner_add_left, inner_smul_left, inner_sub_right, h1, h2, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))

/-- Zero Berry curvature optimality (`rmk:hwann`): when `berryCurvatureXY M = 0` everywhere,
`firstChernNumber M = 0`, `stage2PhaseLift M v₀` is constant, `stage2Assignment M v₀` has
constant (hence divergence-free) Berry connection `(A₁, A₂) = (φ₁, φ₂(-1/2))`, and therefore
already achieves the global minimum Wannier variance without Stage 3. -/
theorem zero_berryCurvature_stage2_optimal {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hΩ : ∀ k, berryCurvatureXY M k = 0) :
    (firstChernNumberReal M = 0 ∧ firstChernNumber12 M = 0 ∧ firstChernNumber M = 0) ∧
      IsPeriodicAnalyticBlochFrame M (stage2Assignment M v₀) ∧
      (∀ κ₁ : ℝ, stage2PhaseLift M v₀ κ₁ = stage2PhaseLift M v₀ (-1 / 2)) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2),
        berryConnection1 L (stage2Assignment M v₀) k = stage1Phase M v₀ ∧
          berryConnection2 L (stage2Assignment M v₀) k = stage2PhaseLift M v₀ (-1 / 2)) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2), div2D (berryConnection (stage2Assignment M v₀)) k = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L (stage2Assignment M v₀) ≤ wannierVariance L v ∧
          (wannierVariance L (stage2Assignment M v₀) = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) := by
  have hcre : firstChernNumberReal M = 0 := by rw [firstChernNumberReal_def]; simp [hΩ]
  have hc12 : firstChernNumber12 M = 0 := by
    rw [firstChernNumber12_eq_signed_firstChernNumberReal, hcre, mul_zero]
  have hC : firstChernNumber M = 0 := by rw [firstChernNumber_def, hcre, round_zero]
  obtain ⟨_, _, hs1_eig, hs1_norm, _, _, _⟩ := stage1LineAssignment_spec M hv₀_eig hv₀_norm
  obtain ⟨_, _, hu_raw_an, _, hu_raw_frame, _, _, _⟩ := stage2Raw_spec M hv₀_eig hv₀_norm
  obtain ⟨_, hφ_der, _, _, _⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  obtain ⟨hA2_0, _, hsub_der, _, _, _, _, _⟩ :=
    chernNumber12_eq_windingIntegral M hv₀_eig hv₀_norm
  obtain ⟨hu₂_an, _, _, _, hA2_u₂, _, hu₂_per⟩ := stage2Assignment_spec M hv₀_eig hv₀_norm
  have hpab := (hu₂_per hC).1
  let u_raw := stage2Raw M v₀; let u₂ := stage2Assignment M v₀
  have hcurl0 : ∀ k, kappaDeriv2 L (berryConnection1 L u_raw) k = 0 := fun k ↦ by
    have hcomp := berryCurvature12_eq_curl_kappa M isOpen_univ
      (hu_raw_an.contDiff (n := 2)).contDiffOn hu_raw_frame trivial (k := k)
    rw [berryCurvature12_eq_det_berryCurvatureXY, hΩ k, mul_zero,
      show kappaDeriv1 L (berryConnection2 L u_raw) k = 0 from by
        rw [(funext hA2_0 : berryConnection2 L u_raw = 0), kappaDeriv1_def]; simp] at hcomp
    linarith
  have hA1_raw_const_snd : ∀ κ₁ κ₂ : ℝ, berryConnection1 L u_raw (L.kEquiv ![κ₁, κ₂]) =
      berryConnection1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) := fun κ₁ κ₂ ↦ by
    have hd : ∀ τ, HasDerivAt (fun t ↦ berryConnection1 L u_raw (L.kEquiv ![κ₁, t])) 0 τ :=
      fun τ ↦ by
        have h := hasDerivAt_comp_kEquiv_snd L (κ₁ := κ₁) (κ₂ := τ)
          ((analyticOnNhd_berryConnection1 (L := L) hu_raw_an) _ trivial).differentiableAt
        change HasDerivAt (fun t ↦ berryConnection1 L u_raw (L.kEquiv ![κ₁, t]))
          (kappaDeriv2 L (berryConnection1 L u_raw) (L.kEquiv ![κ₁, τ])) τ at h
        rwa [hcurl0] at h
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
      (fun τ ↦ (hd τ).deriv) κ₂ (-1 / 2)
  have hA1_raw_init : ∀ κ₁ : ℝ,
      berryConnection1 L u_raw (L.kEquiv ![κ₁, -1 / 2]) = stage1Phase M v₀ := fun κ₁ ↦ by
    have hd1 := hasDerivAt_comp_kEquiv_fst L (κ₁ := κ₁) (κ₂ := -1 / 2)
      (hu_raw_an _ trivial).differentiableAt
    have heq_fn : (fun t ↦ stage2Raw M v₀ (L.kEquiv ![t, -1 / 2])) =
        stage1LineAssignment M v₀ := funext fun t ↦ by rw [stage2Raw_kEquiv, stage2RawKappa_init]
    have hkd := (heq_fn ▸ hd1).unique (stage1LineAssignment_hasDerivAt M v₀ κ₁)
    have hP0 := dotProduct_star_kappaDeriv1_projector_eq_zero M _
      ((M.mulVec_eq_smul_iff_projector_mulVec_eq _ _).mp (hs1_eig κ₁))
    dsimp only [u_raw]
    rw [berryConnection1_def, stage2Raw_kEquiv, stage2RawKappa_init, hkd, dotProduct_sub,
      dotProduct_smul, hP0, hs1_norm κ₁, smul_eq_mul, mul_one, zero_sub, mul_neg, ← mul_assoc,
      Complex.I_mul_I]; simp
  have hφ_const : ∀ κ₁ : ℝ, stage2PhaseLift M v₀ κ₁ = stage2PhaseLift M v₀ (-1 / 2) := by
    have hd : ∀ κ₁, HasDerivAt (stage2PhaseLift M v₀) 0 κ₁ := fun κ₁ ↦ by
      have h := hφ_der κ₁
      rw [← (hφ_der κ₁).deriv, show deriv (stage2PhaseLift M v₀) κ₁ = 0 by
        rw [← hsub_der κ₁, hA1_raw_const_snd κ₁ (1 / 2), sub_self]] at h; exact h
    exact fun κ₁ ↦ is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) κ₁ (-1 / 2)
  have hA12_u₂ : ∀ k : EuclideanSpace ℝ (Fin 2),
      berryConnection1 L u₂ k = stage1Phase M v₀ ∧
        berryConnection2 L u₂ k = stage2PhaseLift M v₀ (-1 / 2) := fun k ↦ by
    let κ₁ := L.kEquiv.symm k 0; let κ₂ := L.kEquiv.symm k 1
    have hk_eq : k = L.kEquiv ![κ₁, κ₂] := (kEquiv_symm_pair L k).symm
    let c : ℂ := Complex.exp
      (-Complex.I * ((stage2PhaseLift M v₀ (-1 / 2) * (κ₂ + 1 / 2) : ℝ) : ℂ))
    have heq_line : (fun t ↦ stage2Assignment M v₀ (L.kEquiv ![t, κ₂])) =
        fun t ↦ c • stage2Raw M v₀ (L.kEquiv ![t, κ₂]) := funext fun t ↦ by
      dsimp only [c]; rw [stage2Assignment_kEquiv, stage2Raw_kEquiv, hφ_const t]
    have hkd_eq : kappaDeriv1 L u₂ (L.kEquiv ![κ₁, κ₂]) =
        c • kappaDeriv1 L u_raw (L.kEquiv ![κ₁, κ₂]) :=
      (heq_line ▸ (hasDerivAt_comp_kEquiv_fst L (κ₁ := κ₁) (κ₂ := κ₂)
        (hu₂_an _ trivial).differentiableAt)).unique
        ((hasDerivAt_comp_kEquiv_fst L (κ₁ := κ₁) (κ₂ := κ₂)
          (hu_raw_an _ trivial).differentiableAt).const_smul c)
    refine ⟨?_, by rw [hk_eq, hA2_u₂ κ₁ κ₂, hφ_const κ₁]⟩
    rw [hk_eq, berryConnection1_def, hkd_eq]
    have hu₂_c : u₂ (L.kEquiv ![κ₁, κ₂]) = c • u_raw (L.kEquiv ![κ₁, κ₂]) := by
      dsimp only [u₂, u_raw, c]; rw [stage2Assignment_kEquiv, stage2Raw_kEquiv, hφ_const κ₁]
    rw [hu₂_c, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc (star c), star_exp_neg_I_mul_self _, one_mul, ← berryConnection1_def,
      hA1_raw_const_snd, hA1_raw_init]
  have hdiv0 : ∀ k : EuclideanSpace ℝ (Fin 2), div2D (berryConnection u₂) k = 0 := fun k ↦ by
    have hbc : ∀ x, berryConnection u₂ x = berryConnection u₂ 0 := vec_eq_const_of_inner_b_const L
      (fun x ↦ by rw [← berryConnection1_eq_inner_b₁, (hA12_u₂ x).1])
      (fun x ↦ by rw [← berryConnection2_eq_inner_b₂, (hA12_u₂ x).2])
    rw [div2D_def, show berryConnection u₂ = fun _ ↦ berryConnection u₂ 0 from funext hbc]
    simp [kDerivX_def, kDerivY_def]
  have hopt := (optimalWannierGauge_spec M hpab).2.2.2.2.2
  refine ⟨⟨hcre, hc12, hC⟩, hpab, hφ_const, hA12_u₂, hdiv0, fun v hv ↦ ?_⟩
  have hopt_u₂ := (hopt u₂ hpab).2.mpr hdiv0
  exact ⟨hopt_u₂ ▸ (hopt v hv).1, by rw [← hopt_u₂]; exact (hopt v hv).2⟩

end Stage2Frame

end Papers.arxiv_2502_08641
