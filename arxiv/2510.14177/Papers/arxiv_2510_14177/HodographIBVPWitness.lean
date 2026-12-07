module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14177.HodographIBVP
import Papers.arxiv_2510_14177.HodographSystem

/-!
# Corner Compatibility, Counterexample, and Causal Boundary Witnesses for the Forward Hodograph IBVP

This module proves the necessary corner compatibility condition $\psi_{\mathrm{b}}''(0) = 0$ for
any classical $C^2$ solution of the forward Carrier–Greenspan hodograph wave IBVP across the
corner $(\sigma_L, 0)$, exhibits the explicit counterexample
$\psi_{\mathrm{b}}(\tau) = \tau^2$ showing that no classical $C^2$ solution exists near
$(\sigma_L, 0)$ without $\psi_{\mathrm{b}}''(0) = 0$, and constructs explicit non-constant boundary
potentials (`witnessBuoyPsiC4` with $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$, and the causal
$C^5(\mathbb{R})$ potential `witnessBuoyPsiC5`) certifying joint intended-domain non-vacuity of both
the second-order forward hodograph wave IBVP and the first-order linearized
hodograph system for `arXiv:2510.14177v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14177.ibvp_corner_compatibility_second_deriv_zero`: necessity of
  $\psi_{\mathrm{b}}''(0) = 0$ for classical $C^2$ solutions across $(\sigma_L, 0)$.
* `Papers.arxiv_2510_14177.not_exists_classical_ibvp_solution_sq`: counterexample
  $\psi_{\mathrm{b}}(\tau) = \tau^2$ refuting existence of a classical $C^2$ IBVP solution across
  $(\sigma_L, 0)$ without the second-derivative corner compatibility condition.
* `Papers.arxiv_2510_14177.witnessBuoyPsiC4`,
  `Papers.arxiv_2510_14177.contDiff_witnessBuoyPsiC4`,
  `Papers.arxiv_2510_14177.witnessBuoyPsiC4_solves_forward_IBVP`: smooth boundary witness with
  $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$ certifying `hodographPsi_solves_forward_IBVP` and
  `solvesHodographSystemOn_hodograph`.
* `Papers.arxiv_2510_14177.witnessBuoyPsiC5`,
  `Papers.arxiv_2510_14177.contDiff_witnessBuoyPsiC5`,
  `Papers.arxiv_2510_14177.witnessBuoyPsiC5_solves_forward_IBVP`: causal $C^5(\mathbb{R})$
  boundary witness for `hodographPsi_solves_forward_IBVP` and `solvesHodographSystemOn_hodograph`.

## Source correspondence

* `arXiv:2510.14177v2`, Section 2 (`\label{linearsys-pre}`,
  `main.tex:188-267`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Papers.arxiv_2510_14177

/-- Smooth causal non-constant buoy potential $\psi_{\mathrm{b}}(\tau) = \tau^6 e^{-\tau}$ for
$\tau > 0$ and $0$ for $\tau \le 0$, simultaneously witnessing $C^5(\mathbb{R})$ regularity,
vanishing derivatives up to order $4$ at $\tau = 0$, the first-order hodograph system, and the
second-order forward hodograph wave IBVP. -/
def witnessBuoyPsiC5 (τ : ℝ) : ℝ :=
  if 0 < τ then τ ^ 6 * Real.exp (-τ) else 0

/-- Unfolding formula for `witnessBuoyPsiC5`. -/
theorem witnessBuoyPsiC5_def (τ : ℝ) :
    witnessBuoyPsiC5 τ = if 0 < τ then τ ^ 6 * Real.exp (-τ) else 0 := by rfl

@[simp, grind =]
theorem witnessBuoyPsiC5_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : witnessBuoyPsiC5 τ = 0 := by
  rw [witnessBuoyPsiC5_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

@[simp, grind =]
theorem witnessBuoyPsiC5_of_pos {τ : ℝ} (hτ : 0 < τ) :
    witnessBuoyPsiC5 τ = τ ^ 6 * Real.exp (-τ) := by
  rw [witnessBuoyPsiC5_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

private def witnessC5Deriv1 (τ : ℝ) : ℝ :=
  if 0 < τ then (6 * τ ^ 5 - τ ^ 6) * Real.exp (-τ) else 0

private def witnessC5Deriv2 (τ : ℝ) : ℝ :=
  if 0 < τ then (30 * τ ^ 4 - 12 * τ ^ 5 + τ ^ 6) * Real.exp (-τ) else 0

private def witnessC5Deriv3 (τ : ℝ) : ℝ :=
  if 0 < τ then (120 * τ ^ 3 - 90 * τ ^ 4 + 18 * τ ^ 5 - τ ^ 6) * Real.exp (-τ) else 0

private def witnessC5Deriv4 (τ : ℝ) : ℝ :=
  if 0 < τ then
    (360 * τ ^ 2 - 480 * τ ^ 3 + 180 * τ ^ 4 - 24 * τ ^ 5 + τ ^ 6) * Real.exp (-τ)
  else 0

private def witnessC5Deriv5 (τ : ℝ) : ℝ :=
  if 0 < τ then
    (720 * τ - 1800 * τ ^ 2 + 1200 * τ ^ 3 - 300 * τ ^ 4 + 30 * τ ^ 5 - τ ^ 6) * Real.exp (-τ)
  else 0

private lemma hasDerivAt_causal_piecewise_ibvp {p q : ℝ → ℝ}
    (hpq : ∀ τ : ℝ, HasDerivAt p (q τ) τ) (hp0 : p 0 = 0) (hq0 : q 0 = 0) :
    ∀ τ : ℝ, HasDerivAt (fun t ↦ if 0 < t then p t else 0) (if 0 < τ then q τ else 0) τ := by
  intro τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), hasDerivAt_iff_tendsto_slope_zero]
    have h0_val : (if (0 : ℝ) < 0 then p 0 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
    have hp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * p t) (𝓝[≠] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hpq 0)
      simpa only [zero_add, hp0, sub_zero, hq0, smul_eq_mul] using h
    rw [tendsto_zero_iff_norm_tendsto_zero] at hp_lim ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hp_lim
    refine Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, h0_val, sub_zero, smul_eq_mul]
    by_cases ht : 0 < t
    · simp [ht]
    · simp only [ht, ↓reduceIte, mul_zero, norm_zero]; exact norm_nonneg _
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact (hpq τ).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)

private lemma hasDerivAt_witnessBuoyPsiC5 (τ : ℝ) :
    HasDerivAt witnessBuoyPsiC5 (witnessC5Deriv1 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ x ^ 6 * Real.exp (-x))
      ((6 * t ^ 5 - t ^ 6) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * t ^ 5) t := by
      simpa using hasDerivAt_pow 6 t
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise_ibvp hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessC5Deriv1 (τ : ℝ) :
    HasDerivAt witnessC5Deriv1 (witnessC5Deriv2 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ (6 * x ^ 5 - x ^ 6) * Real.exp (-x))
      ((30 * t ^ 4 - 12 * t ^ 5 + t ^ 6) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 5 - x ^ 6) (30 * t ^ 4 - 6 * t ^ 5) t := by
      have ha := (hasDerivAt_pow 5 t).const_mul 6
      have hb := hasDerivAt_pow 6 t
      exact (ha.sub hb).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise_ibvp hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessC5Deriv2 (τ : ℝ) :
    HasDerivAt witnessC5Deriv2 (witnessC5Deriv3 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ (30 * x ^ 4 - 12 * x ^ 5 + x ^ 6) * Real.exp (-x))
      ((120 * t ^ 3 - 90 * t ^ 4 + 18 * t ^ 5 - t ^ 6) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 30 * x ^ 4 - 12 * x ^ 5 + x ^ 6)
        (120 * t ^ 3 - 60 * t ^ 4 + 6 * t ^ 5) t := by
      have ha := (hasDerivAt_pow 4 t).const_mul 30
      have hb := (hasDerivAt_pow 5 t).const_mul 12
      have hc := hasDerivAt_pow 6 t
      exact ((ha.sub hb).add hc).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise_ibvp hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessC5Deriv3 (τ : ℝ) :
    HasDerivAt witnessC5Deriv3 (witnessC5Deriv4 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt
      (fun x ↦ (120 * x ^ 3 - 90 * x ^ 4 + 18 * x ^ 5 - x ^ 6) * Real.exp (-x))
      ((360 * t ^ 2 - 480 * t ^ 3 + 180 * t ^ 4 - 24 * t ^ 5 + t ^ 6) * Real.exp (-t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 120 * x ^ 3 - 90 * x ^ 4 + 18 * x ^ 5 - x ^ 6)
          (360 * t ^ 2 - 360 * t ^ 3 + 90 * t ^ 4 - 6 * t ^ 5) t := by
        have ha := (hasDerivAt_pow 3 t).const_mul 120
        have hb := (hasDerivAt_pow 4 t).const_mul 90
        have hc := (hasDerivAt_pow 5 t).const_mul 18
        have hd := hasDerivAt_pow 6 t
        exact (((ha.sub hb).add hc).sub hd).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise_ibvp hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessC5Deriv4 (τ : ℝ) :
    HasDerivAt witnessC5Deriv4 (witnessC5Deriv5 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt
      (fun x ↦ (360 * x ^ 2 - 480 * x ^ 3 + 180 * x ^ 4 - 24 * x ^ 5 + x ^ 6) * Real.exp (-x))
      ((720 * t - 1800 * t ^ 2 + 1200 * t ^ 3 - 300 * t ^ 4 + 30 * t ^ 5 - t ^ 6) *
        Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 360 * x ^ 2 - 480 * x ^ 3 + 180 * x ^ 4 - 24 * x ^ 5 + x ^ 6)
        (720 * t - 1440 * t ^ 2 + 720 * t ^ 3 - 120 * t ^ 4 + 6 * t ^ 5) t := by
      have ha := (hasDerivAt_pow 2 t).const_mul 360
      have hb := (hasDerivAt_pow 3 t).const_mul 480
      have hc := (hasDerivAt_pow 4 t).const_mul 180
      have hd := (hasDerivAt_pow 5 t).const_mul 24
      have he := hasDerivAt_pow 6 t
      exact ((((ha.sub hb).add hc).sub hd).add he).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise_ibvp hpq (by simp) (by simp) τ

private lemma continuous_witnessC5Deriv5 : Continuous witnessC5Deriv5 := by
  rw [continuous_iff_continuousAt]
  intro τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)).symm)
  · have hq_cont : Continuous fun t : ℝ ↦
        (720 * t - 1800 * t ^ 2 + 1200 * t ^ 3 - 300 * t ^ 4 + 30 * t ^ 5 - t ^ 6) *
          Real.exp (-t) := by fun_prop
    have hq_lim : Tendsto
        (fun t : ℝ ↦ (720 * t - 1800 * t ^ 2 + 1200 * t ^ 3 - 300 * t ^ 4 + 30 * t ^ 5 - t ^ 6) *
          Real.exp (-t)) (𝓝 0) (𝓝 0) := by
      simpa using (hq_cont.continuousAt (x := 0)).tendsto
    rw [ContinuousAt, show witnessC5Deriv5 0 = 0 by simp [witnessC5Deriv5],
      tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hq_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hq_lim
    dsimp only [witnessC5Deriv5]
    by_cases ht : 0 < t
    · simp [ht]
    · simp only [ht, ↓reduceIte, norm_zero]; exact norm_nonneg _
  · exact (by fun_prop : Continuous fun t : ℝ ↦
        (720 * t - 1800 * t ^ 2 + 1200 * t ^ 3 - 300 * t ^ 4 + 30 * t ^ 5 - t ^ 6) *
          Real.exp (-t)).continuousAt.congr
      (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)

private lemma deriv_witnessBuoyPsiC5_eq : deriv witnessBuoyPsiC5 = witnessC5Deriv1 :=
  funext fun τ ↦ (hasDerivAt_witnessBuoyPsiC5 τ).deriv

private lemma iteratedDeriv_two_witnessBuoyPsiC5_eq :
    iteratedDeriv 2 witnessBuoyPsiC5 = witnessC5Deriv2 := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_witnessBuoyPsiC5_eq]
  exact (hasDerivAt_witnessC5Deriv1 τ).deriv

private lemma iteratedDeriv_three_witnessBuoyPsiC5_eq :
    iteratedDeriv 3 witnessBuoyPsiC5 = witnessC5Deriv3 := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_two_witnessBuoyPsiC5_eq]
  exact (hasDerivAt_witnessC5Deriv2 τ).deriv

private lemma iteratedDeriv_four_witnessBuoyPsiC5_eq :
    iteratedDeriv 4 witnessBuoyPsiC5 = witnessC5Deriv4 := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_three_witnessBuoyPsiC5_eq]
  exact (hasDerivAt_witnessC5Deriv3 τ).deriv

/-- `witnessBuoyPsiC5` is globally $C^5(\mathbb{R})$. -/
theorem contDiff_witnessBuoyPsiC5 : ContDiff ℝ 5 witnessBuoyPsiC5 := by
  have hc4 : ContDiff ℝ 1 witnessC5Deriv4 := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessC5Deriv4 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessC5Deriv4 = witnessC5Deriv5 from
      funext fun τ ↦ (hasDerivAt_witnessC5Deriv4 τ).deriv]
    exact contDiff_zero.mpr continuous_witnessC5Deriv5
  have hc3 : ContDiff ℝ 2 witnessC5Deriv3 := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessC5Deriv3 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessC5Deriv3 = witnessC5Deriv4 from
      funext fun τ ↦ (hasDerivAt_witnessC5Deriv3 τ).deriv]
    exact hc4
  have hc2 : ContDiff ℝ 3 witnessC5Deriv2 := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessC5Deriv2 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessC5Deriv2 = witnessC5Deriv3 from
      funext fun τ ↦ (hasDerivAt_witnessC5Deriv2 τ).deriv]
    exact hc3
  have hc1 : ContDiff ℝ 4 witnessC5Deriv1 := by
    rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessC5Deriv1 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessC5Deriv1 = witnessC5Deriv2 from
      funext fun τ ↦ (hasDerivAt_witnessC5Deriv1 τ).deriv]
    exact hc2
  rw [show (5 : WithTop ℕ∞) = (4 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun τ ↦ (hasDerivAt_witnessBuoyPsiC5 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [deriv_witnessBuoyPsiC5_eq]
  exact hc1

/-- Joint intended-domain non-vacuity witness for the forward hodograph IBVP and first-order
linearized hodograph system (`arXiv:2510.14177v2`, Section 2): for every $\sigma_L > 0$,
`witnessBuoyPsiC5` is non-constant ($\psi_{\mathrm{b}}(1) = e^{-1} \neq 0$), belongs to
$C^5(\mathbb{R})$, vanishes together with its first four derivatives at $\tau = 0$, and generates
a classical $C^2$ solution of both the second-order hodograph wave IBVP
and the first-order hodograph system. -/
theorem witnessBuoyPsiC5_solves_forward_IBVP {σ_L : ℝ} (hσL : 0 < σ_L) :
    witnessBuoyPsiC5 1 = Real.exp (-1) ∧
      witnessBuoyPsiC5 1 ≠ 0 ∧
      witnessBuoyPsiC5 0 = 0 ∧
      deriv witnessBuoyPsiC5 0 = 0 ∧
      iteratedDeriv 2 witnessBuoyPsiC5 0 = 0 ∧
      iteratedDeriv 3 witnessBuoyPsiC5 0 = 0 ∧
      iteratedDeriv 4 witnessBuoyPsiC5 0 = 0 ∧
      (SolvesHodographWaveEqOn (hodographPsi σ_L witnessBuoyPsiC5) (Ioo 0 σ_L ×ˢ univ) ∧
        (∀ σ ∈ Icc 0 σ_L, hodographPsi σ_L witnessBuoyPsiC5 σ 0 = 0) ∧
        (∀ σ ∈ Icc 0 σ_L,
          HasDerivAt (fun τ ↦ hodographPsi σ_L witnessBuoyPsiC5 σ τ) 0 0 ∧
            deriv (fun τ ↦ hodographPsi σ_L witnessBuoyPsiC5 σ τ) 0 = 0) ∧
        (∀ τ : ℝ, hodographPsi σ_L witnessBuoyPsiC5 σ_L τ = witnessBuoyPsiC5 τ) ∧
        (∀ τ : ℝ, hodographPsi σ_L witnessBuoyPsiC5 0 τ = shorelinePsi σ_L witnessBuoyPsiC5 τ)) ∧
      SolvesHodographSystemOn (hodographPhi σ_L witnessBuoyPsiC5)
        (hodographPsi σ_L witnessBuoyPsiC5) (Ioo 0 σ_L ×ˢ univ) := by
  have h1 : witnessBuoyPsiC5 1 = Real.exp (-1) := by simp
  have h0 : witnessBuoyPsiC5 0 = 0 := witnessBuoyPsiC5_of_nonpos le_rfl
  have hd1 : deriv witnessBuoyPsiC5 0 = 0 := by
    rw [deriv_witnessBuoyPsiC5_eq]; simp [witnessC5Deriv1]
  have hd2 : iteratedDeriv 2 witnessBuoyPsiC5 0 = 0 := by
    rw [iteratedDeriv_two_witnessBuoyPsiC5_eq]; simp [witnessC5Deriv2]
  have hd3 : iteratedDeriv 3 witnessBuoyPsiC5 0 = 0 := by
    rw [iteratedDeriv_three_witnessBuoyPsiC5_eq]; simp [witnessC5Deriv3]
  have hd4 : iteratedDeriv 4 witnessBuoyPsiC5 0 = 0 := by
    rw [iteratedDeriv_four_witnessBuoyPsiC5_eq]; simp [witnessC5Deriv4]
  exact ⟨h1, by rw [h1]; exact (Real.exp_pos (-1)).ne', h0, hd1, hd2, hd3, hd4,
    hodographPsi_solves_forward_IBVP hσL (ContDiff.of_le contDiff_witnessBuoyPsiC5 (by norm_num))
      h0 hd1 hd2,
    solvesHodographSystemOn_hodograph hσL (ContDiff.of_le contDiff_witnessBuoyPsiC5 (by norm_num))
      hd1 hd2⟩

/-! ### 2. Corner Compatibility Necessity & Counterexample to Un-repaired IBVP -/

private lemma deriv_and_iteratedDeriv_two_eq_zero_of_vanish_Icc_right
    {g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : IsOpen s) (hb : b ∈ s)
    (hg : ContDiffOn ℝ 2 g s) (h0 : ∀ t ∈ Icc a b, g t = 0) :
    deriv g b = 0 ∧ iteratedDeriv 2 g b = 0 := by
  have hd1 : DifferentiableAt ℝ g b :=
    (hg.differentiableOn two_ne_zero).differentiableAt (hs.mem_nhds hb)
  have hg_ev : g =ᶠ[𝓝[≤] b] 0 := by
    filter_upwards [Ioc_mem_nhdsLE hab] with t ht
    exact h0 t ⟨ht.1.le, ht.2⟩
  have hhas1 : HasDerivWithinAt g 0 (Iic b) b :=
    (hasDerivWithinAt_const b (Iic b) (0 : ℝ)).congr_of_eventuallyEq hg_ev (h0 b ⟨hab.le, le_rfl⟩)
  have hdg_b : deriv g b = 0 :=
    (hd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic b)).symm.trans
      (hhas1.derivWithin (uniqueDiffWithinAt_Iic b))
  have hdg_on : ∀ t ∈ Ioc a b, deriv g t = 0 := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hev : g =ᶠ[𝓝 t] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩] with u hu
        exact h0 u ⟨hu.1.le, hu.2.le⟩
      simpa using hev.deriv_eq
    · exact hdg_b
  have hd2 : DifferentiableAt ℝ (deriv g) b :=
    ((hg.deriv_of_isOpen hs (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hs.mem_nhds hb)
  have hdg_ev : deriv g =ᶠ[𝓝[≤] b] 0 := by
    filter_upwards [Ioc_mem_nhdsLE hab] with t ht
    exact hdg_on t ht
  have hhas2 : HasDerivWithinAt (deriv g) 0 (Iic b) b :=
    (hasDerivWithinAt_const b (Iic b) (0 : ℝ)).congr_of_eventuallyEq hdg_ev hdg_b
  have hd2g_b : deriv (deriv g) b = 0 :=
    (hd2.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic b)).symm.trans
      (hhas2.derivWithin (uniqueDiffWithinAt_Iic b))
  refine ⟨hdg_b, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hd2g_b

private lemma deriv_and_iteratedDeriv_two_eq_zero_of_vanish_Ici
    {g : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hs : IsOpen s) (ha : a ∈ s)
    (hg : ContDiffOn ℝ 2 g s) (h0 : ∀ t ∈ Ici a, g t = 0) :
    deriv g a = 0 ∧ iteratedDeriv 2 g a = 0 := by
  have hd1 : DifferentiableAt ℝ g a :=
    (hg.differentiableOn two_ne_zero).differentiableAt (hs.mem_nhds ha)
  have hg_ev : g =ᶠ[𝓝[≥] a] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h0 t ht
  have hhas1 : HasDerivWithinAt g 0 (Ici a) a :=
    (hasDerivWithinAt_const a (Ici a) (0 : ℝ)).congr_of_eventuallyEq hg_ev (h0 a le_rfl)
  have hdg_a : deriv g a = 0 :=
    (hd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
      (hhas1.derivWithin (uniqueDiffWithinAt_Ici a))
  have hdg_on : ∀ t ∈ Ici a, deriv g t = 0 := fun t ht ↦ by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have hev : g =ᶠ[𝓝 t] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with u hu
        exact h0 u hu.le
      simpa using hev.deriv_eq
    · exact hdg_a
  have hd2 : DifferentiableAt ℝ (deriv g) a :=
    ((hg.deriv_of_isOpen hs (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hs.mem_nhds ha)
  have hdg_ev : deriv g =ᶠ[𝓝[≥] a] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hdg_on t ht
  have hhas2 : HasDerivWithinAt (deriv g) 0 (Ici a) a :=
    (hasDerivWithinAt_const a (Ici a) (0 : ℝ)).congr_of_eventuallyEq hdg_ev hdg_a
  have hd2g_a : deriv (deriv g) a = 0 :=
    (hd2.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
      (hhas2.derivWithin (uniqueDiffWithinAt_Ici a))
  refine ⟨hdg_a, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hd2g_a

/-- Necessary second-derivative corner compatibility condition for the forward hodograph wave IBVP
(`arXiv:2510.14177v2`): any classical $C^2$ solution $\psi$ of
$\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on an open
neighborhood $U$ of the corner $(\sigma_L, 0)$ with $\psi(\sigma, 0) = 0$ on $[0, \sigma_L]$ and
$\psi(\sigma_L, \tau) = \psi_{\mathrm{b}}(\tau)$ on $[0, \infty)$ must satisfy
$\psi_{\mathrm{b}}''(0) = 0$. -/
theorem ibvp_corner_compatibility_second_deriv_zero {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψb : ContDiff ℝ 2 ψ_b)
    {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hcorner : (σ_L, 0) ∈ U)
    (hC2 : ContDiffOn ℝ 2 (Function.uncurry ψ) U)
    (hpde : SolvesHodographWaveEqOn ψ U)
    (hinit : ∀ σ ∈ Icc 0 σ_L, ψ σ 0 = 0)
    (hbdry : ∀ τ ∈ Ici 0, ψ σ_L τ = ψ_b τ) :
    iteratedDeriv 2 ψ_b 0 = 0 := by
  let s : Set ℝ := {σ : ℝ | (σ, (0 : ℝ)) ∈ U}
  have hs : IsOpen s := hU.preimage (continuous_id.prodMk continuous_const)
  have hfσ_c2 : ContDiffOn ℝ 2 (fun σ : ℝ ↦ ψ σ 0) s :=
    hC2.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hσ ↦ hσ)
  obtain ⟨hdσ1, hdσ2⟩ :=
    deriv_and_iteratedDeriv_two_eq_zero_of_vanish_Icc_right hσL hs hcorner hfσ_c2 hinit
  let t : Set ℝ := {τ : ℝ | (σ_L, τ) ∈ U}
  have ht : IsOpen t := hU.preimage (continuous_const.prodMk continuous_id)
  have hfτ_c2 : ContDiffOn ℝ 2 (fun τ : ℝ ↦ ψ σ_L τ) t :=
    hC2.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hτ ↦ hτ)
  have hg_c2 : ContDiffOn ℝ 2 (fun τ : ℝ ↦ ψ σ_L τ - ψ_b τ) t :=
    hfτ_c2.sub hψb.contDiffOn
  have hg0 : ∀ τ ∈ Ici (0 : ℝ), ψ σ_L τ - ψ_b τ = 0 := fun τ hτ ↦ sub_eq_zero.mpr (hbdry τ hτ)
  have hd2g0 : iteratedDeriv 2 (fun τ : ℝ ↦ ψ σ_L τ - ψ_b τ) 0 = 0 :=
    (deriv_and_iteratedDeriv_two_eq_zero_of_vanish_Ici ht hcorner hg_c2 hg0).2
  have hderiv_sub_ev : deriv (fun τ : ℝ ↦ ψ σ_L τ - ψ_b τ) =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ deriv (fun τ' ↦ ψ σ_L τ') τ - deriv ψ_b τ := by
    filter_upwards [ht.mem_nhds hcorner] with τ hτ
    have hfτ_d : DifferentiableAt ℝ (fun τ' ↦ ψ σ_L τ') τ :=
      (hfτ_c2.differentiableOn two_ne_zero).differentiableAt (ht.mem_nhds hτ)
    have hψb_d : DifferentiableAt ℝ ψ_b τ := (ContDiff.differentiable hψb (by norm_num)) τ
    exact (hfτ_d.hasDerivAt.sub hψb_d.hasDerivAt).deriv
  have hd_fτ_d : DifferentiableAt ℝ (deriv fun τ' ↦ ψ σ_L τ') 0 :=
    ((hfτ_c2.deriv_of_isOpen ht (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (ht.mem_nhds hcorner)
  have hd_ψb_d : DifferentiableAt ℝ (deriv ψ_b) 0 := by
    simpa [iteratedDeriv_one] using ContDiff.differentiable_iteratedDeriv 1 hψb (by norm_num) 0
  have hd2_eq : iteratedDeriv 2 (fun τ' ↦ ψ σ_L τ') 0 = iteratedDeriv 2 ψ_b 0 := by
    have hsub : iteratedDeriv 2 (fun τ : ℝ ↦ ψ σ_L τ - ψ_b τ) 0 =
        iteratedDeriv 2 (fun τ' ↦ ψ σ_L τ') 0 - iteratedDeriv 2 ψ_b 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one, hderiv_sub_ev.deriv_eq]
      exact (hd_fτ_d.hasDerivAt.fun_sub hd_ψb_d.hasDerivAt).deriv
    linarith
  rw [solvesHodographWaveEqOn_def] at hpde
  have hpde0 := hpde.2 (σ_L, 0) hcorner
  dsimp only at hpde0
  rw [hdσ1, hdσ2, hd2_eq] at hpde0
  linarith

/-- Explicit counterexample showing that the smoothness and first-order initial conditions
$\psi_{\mathrm{b}} \in C^\infty(\mathbb{R})$, $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = 0$
(even with globally bounded $\psi_{\mathrm{b}}''$) do not suffice for a classical $C^2$ solution of
the forward hodograph wave IBVP across the corner $(\sigma_L, 0)$: for
$\psi_{\mathrm{b}}(\tau) = \tau^2$, $\psi_{\mathrm{b}}''(0) = 2 \neq 0$ obstructs existence of any
such classical $C^2$ solution. -/
theorem not_exists_classical_ibvp_solution_sq {σ_L : ℝ} (hσL : 0 < σ_L) :
    let ψ_b : ℝ → ℝ := fun τ ↦ τ ^ 2
    ContDiff ℝ ∞ ψ_b ∧ ψ_b 0 = 0 ∧ deriv ψ_b 0 = 0 ∧
      (∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ 2) ∧
      ¬ ∃ (ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
        IsOpen U ∧ (σ_L, 0) ∈ U ∧
        ContDiffOn ℝ 2 (Function.uncurry ψ) U ∧
        SolvesHodographWaveEqOn ψ U ∧
        (∀ σ ∈ Icc 0 σ_L, ψ σ 0 = 0) ∧
        (∀ τ ∈ Ici 0, ψ σ_L τ = ψ_b τ) := by
  intro ψ_b
  have hsmooth : ContDiff ℝ ∞ ψ_b := contDiff_id.pow 2
  have hd1_fn : deriv ψ_b = fun τ : ℝ ↦ 2 * τ := by
    ext τ; simp [ψ_b]
  have hd2_fn : iteratedDeriv 2 ψ_b = fun _ : ℝ ↦ (2 : ℝ) := by
    ext τ
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
    simp
  refine ⟨hsmooth, by simp [ψ_b], by rw [hd1_fn]; norm_num, fun τ _ ↦ by rw [hd2_fn]; norm_num, ?_⟩
  rintro ⟨ψ, U, hU, hcorner, hC2, hpde, hinit, hbdry⟩
  have hzero := ibvp_corner_compatibility_second_deriv_zero hσL
    (ContDiff.of_le hsmooth (by norm_num)) hU hcorner hC2 hpde hinit hbdry
  rw [hd2_fn] at hzero
  norm_num at hzero

/-! ### 3. Smooth $C^4$ Witness with Non-Vanishing Third Derivative at $\tau = 0$ -/

/-- Smooth non-constant buoy potential $\psi_{\mathrm{b}}(\tau) = \tau^3 e^{-\tau^2}$,
satisfying $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$ with
non-vanishing third derivative $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$. -/
def witnessBuoyPsiC4 (τ : ℝ) : ℝ :=
  τ ^ 3 * Real.exp (-(τ ^ 2))

/-- Unapplied unfolding identity for `witnessBuoyPsiC4`. -/
theorem witnessBuoyPsiC4_def :
    witnessBuoyPsiC4 = fun τ : ℝ ↦ τ ^ 3 * Real.exp (-(τ ^ 2)) := by rfl

@[simp, grind =]
theorem witnessBuoyPsiC4_apply (τ : ℝ) :
    witnessBuoyPsiC4 τ = τ ^ 3 * Real.exp (-(τ ^ 2)) := by rfl

/-- `witnessBuoyPsiC4` is globally $C^\infty(\mathbb{R})$ (in particular $C^4(\mathbb{R})$). -/
theorem contDiff_witnessBuoyPsiC4 : ContDiff ℝ ∞ witnessBuoyPsiC4 := by
  rw [witnessBuoyPsiC4_def]
  exact (contDiff_id.pow 3).mul (contDiff_id.pow 2).neg.exp

private lemma hasDerivAt_witnessBuoyPsiC4_exp (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2))) (-2 * τ * Real.exp (-(τ ^ 2))) τ := by
  have h : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * τ)) τ := by
    simpa using (hasDerivAt_pow 2 τ).fun_neg
  exact (h.exp).congr_deriv (by ring)

private lemma deriv_witnessBuoyPsiC4_eq :
    deriv witnessBuoyPsiC4 = fun τ : ℝ ↦ (3 * τ ^ 2 - 2 * τ ^ 4) * Real.exp (-(τ ^ 2)) := by
  ext τ
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * τ ^ 2) τ := by
    simpa using hasDerivAt_pow 3 τ
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 3 * Real.exp (-(x ^ 2)))
      ((3 * τ ^ 2 - 2 * τ ^ 4) * Real.exp (-(τ ^ 2))) τ :=
    (h1.mul (hasDerivAt_witnessBuoyPsiC4_exp τ)).congr_deriv (by ring)
  rw [witnessBuoyPsiC4_def]
  exact h.deriv

private lemma iteratedDeriv_two_witnessBuoyPsiC4_eq :
    iteratedDeriv 2 witnessBuoyPsiC4 =
      fun τ : ℝ ↦ (6 * τ - 14 * τ ^ 3 + 4 * τ ^ 5) * Real.exp (-(τ ^ 2)) := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_witnessBuoyPsiC4_eq]
  have hp : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 4) (6 * τ - 8 * τ ^ 3) τ := by
    have ha := (hasDerivAt_pow 2 τ).const_mul (3 : ℝ)
    have hb := (hasDerivAt_pow 4 τ).const_mul (2 : ℝ)
    exact (ha.sub hb).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  exact ((hp.mul (hasDerivAt_witnessBuoyPsiC4_exp τ)).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_three_witnessBuoyPsiC4_eq :
    iteratedDeriv 3 witnessBuoyPsiC4 =
      fun τ : ℝ ↦ (6 - 54 * τ ^ 2 + 48 * τ ^ 4 - 8 * τ ^ 6) * Real.exp (-(τ ^ 2)) := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_two_witnessBuoyPsiC4_eq]
  have hp : HasDerivAt (fun x : ℝ ↦ 6 * x - 14 * x ^ 3 + 4 * x ^ 5)
      (6 - 42 * τ ^ 2 + 20 * τ ^ 4) τ := by
    have ha := (hasDerivAt_id' τ).const_mul (6 : ℝ)
    have hb := (hasDerivAt_pow 3 τ).const_mul (14 : ℝ)
    have hc := (hasDerivAt_pow 5 τ).const_mul (4 : ℝ)
    exact ((ha.sub hb).add hc).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  exact ((hp.mul (hasDerivAt_witnessBuoyPsiC4_exp τ)).congr_deriv (by ring)).deriv

/-- Joint intended-domain non-vacuity and sharpness witness for `hodographPsi_solves_forward_IBVP`
and `solvesHodographSystemOn_hodograph`: `witnessBuoyPsiC4` satisfies
$\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$ with strictly
non-vanishing third derivative $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$, demonstrating that higher
corner vanishing conditions beyond $\psi_{\mathrm{b}}''(0) = 0$ are unnecessary. -/
theorem witnessBuoyPsiC4_solves_forward_IBVP {σ_L : ℝ} (hσL : 0 < σ_L) :
    witnessBuoyPsiC4 1 = Real.exp (-1) ∧
      witnessBuoyPsiC4 1 ≠ 0 ∧
      witnessBuoyPsiC4 0 = 0 ∧
      deriv witnessBuoyPsiC4 0 = 0 ∧
      iteratedDeriv 2 witnessBuoyPsiC4 0 = 0 ∧
      iteratedDeriv 3 witnessBuoyPsiC4 0 = 6 ∧
      iteratedDeriv 3 witnessBuoyPsiC4 0 ≠ 0 ∧
      (SolvesHodographWaveEqOn (hodographPsi σ_L witnessBuoyPsiC4) (Ioo 0 σ_L ×ˢ univ) ∧
        (∀ σ ∈ Icc 0 σ_L, hodographPsi σ_L witnessBuoyPsiC4 σ 0 = 0) ∧
        (∀ σ ∈ Icc 0 σ_L,
          HasDerivAt (fun τ ↦ hodographPsi σ_L witnessBuoyPsiC4 σ τ) 0 0 ∧
            deriv (fun τ ↦ hodographPsi σ_L witnessBuoyPsiC4 σ τ) 0 = 0) ∧
        (∀ τ : ℝ, hodographPsi σ_L witnessBuoyPsiC4 σ_L τ = witnessBuoyPsiC4 τ) ∧
        (∀ τ : ℝ, hodographPsi σ_L witnessBuoyPsiC4 0 τ = shorelinePsi σ_L witnessBuoyPsiC4 τ)) ∧
      SolvesHodographSystemOn (hodographPhi σ_L witnessBuoyPsiC4)
        (hodographPsi σ_L witnessBuoyPsiC4) (Ioo 0 σ_L ×ˢ univ) := by
  have h1 : witnessBuoyPsiC4 1 = Real.exp (-1) := by simp
  have h0 : witnessBuoyPsiC4 0 = 0 := by simp
  have hd1 : deriv witnessBuoyPsiC4 0 = 0 := by
    rw [deriv_witnessBuoyPsiC4_eq]; norm_num
  have hd2 : iteratedDeriv 2 witnessBuoyPsiC4 0 = 0 := by
    rw [iteratedDeriv_two_witnessBuoyPsiC4_eq]; norm_num
  have hd3 : iteratedDeriv 3 witnessBuoyPsiC4 0 = 6 := by
    rw [iteratedDeriv_three_witnessBuoyPsiC4_eq]; norm_num
  exact ⟨h1, by rw [h1]; exact (Real.exp_pos (-1)).ne', h0, hd1, hd2, hd3,
    by rw [hd3]; norm_num,
    hodographPsi_solves_forward_IBVP hσL (ContDiff.of_le contDiff_witnessBuoyPsiC4 (by norm_num))
      h0 hd1 hd2,
    solvesHodographSystemOn_hodograph hσL (ContDiff.of_le contDiff_witnessBuoyPsiC4 (by norm_num))
      hd1 hd2⟩

end Papers.arxiv_2510_14177

end
