module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2507_22609.SimplexAndPade

/-!
# Continuous-Time Replicator Dynamics on the Probability Simplex

Structural theory for the continuous-time replicator ODE system
`dx_i/dt = x_i * (f_i(x) - ∑ j, x_j * f_j(x))` on `EuclideanSpace ℝ (Fin N)`:

1. **Vector field, excess fitness, and equilibria**:
   pairwise fitness differences `Papers.arxiv_2507_22609.fitnessDiff`, excess fitness
   `Papers.arxiv_2507_22609.replicatorExcess`, the Hadamard vector field
   `Papers.arxiv_2507_22609.replicatorField`, total-mass conservation on unit-sum states, and
   the equilibrium characterizations for corner vertices `Papers.arxiv_2507_22609.cornerVec` and
   internal equilibria `Papers.arxiv_2507_22609.IsInternalEquilibrium`.
2. **Continuous-time invariance and quotient rule via integrating factors**:
   under only continuity along a trajectory solving `x'(t) = replicatorField f (x t)` on an open
   interval, exact exponential-integral coordinate representations yield nonnegativity, strict
   positivity, mass conservation, invariance of `ODE.massSimplex (Fin N) 1` and every face
   `Papers.arxiv_2507_22609.faceSimplex`, invariance of corner equilibria without smoothness or
   uniqueness, and both the differential and integral forms of the quotient rule.
3. **`C^m` open-neighborhood extensions, Lipschitz regularity, and global well-posedness**:
   extending `ContDiffAt ℝ m` on `ODE.massSimplex (Fin N) 1` to an open neighborhood `U`,
   extracting Lipschitz constants for `f`, `replicatorExcess`, and `replicatorField` on
   `ODE.massSimplex (Fin N) 1`, and proving global forward existence and uniqueness on `[0, ∞)`
   and `[0, T]` via `ODE.existsUnique_globalForward_of_compactTrapping` and compartmental
   stability, including uniqueness of constant internal-equilibrium trajectories.

## Main declarations

- `Papers.arxiv_2507_22609.fitnessDiff`, `Papers.arxiv_2507_22609.replicatorExcess`,
  `Papers.arxiv_2507_22609.replicatorField`, `Papers.arxiv_2507_22609.IsInternalEquilibrium`:
  core continuous-time replicator definitions and equilibrium API.
- `Papers.arxiv_2507_22609.coord_eq_mul_exp_integral_on_Icc`,
  `Papers.arxiv_2507_22609.sum_sub_one_eq_mul_exp_on_Icc`: exact exponential-integral trajectory
  identities.
- `Papers.arxiv_2507_22609.mem_massSimplex_of_continuousOn_replicator`,
  `Papers.arxiv_2507_22609.mem_massSimplex_of_replicator_Ici`,
  `Papers.arxiv_2507_22609.mem_faceSimplex_of_replicator_Ici`,
  `Papers.arxiv_2507_22609.eq_cornerVec_of_replicator_Ici`: simplex, face, and corner
  invariance.
- `Papers.arxiv_2507_22609.hasDerivAt_div_replicator`,
  `Papers.arxiv_2507_22609.div_eq_mul_exp_integral_quotient_on_Icc`: differential and integral
  quotient rules.
- `Papers.arxiv_2507_22609.exists_open_contDiffOn_of_contDiffAt_massSimplex`,
  `Papers.arxiv_2507_22609.exists_lipschitzOnWith_of_contDiffAt_massSimplex`,
  `Papers.arxiv_2507_22609.existsUnique_replicatorSol_on_Ici`,
  `Papers.arxiv_2507_22609.eq_of_isInternalEquilibrium_of_replicator_Ici`,
  `Papers.arxiv_2507_22609.existsUnique_replicatorSol_on_Icc`: smoothness extensions, global
  existence/uniqueness, and internal-equilibrium invariance.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 1, Section 2, and Section 4.1).
- Replicator system `\label{eq:replicator}`, and excess fitness
  `\label{eq:F_defn}` (note: the compiled formula at `\label{eq:F_defn}` writes
  `\sum_{j=1}^N x_j f_j(\xi)` where `\xi` is intended; formalized here as
  `\sum_j \xi_j f_j(\xi)`): `Papers.arxiv_2507_22609.replicatorExcess`,
  `Papers.arxiv_2507_22609.replicatorField`,
  `Papers.arxiv_2507_22609.replicatorField_eq_hadamard`.
- Simplex and face invariance `\label{eq:Simplex_Invariant}`, `\label{eq:Faces_simplices}`:
  `Papers.arxiv_2507_22609.mem_massSimplex_of_replicator_Ici`,
  `Papers.arxiv_2507_22609.mem_faceSimplex_of_replicator_Ici`.
- Corner and internal equilibria `\label{eq:equilibria_properties}`,
  `\label{eq:inter_equilibria_properties}`:
  `Papers.arxiv_2507_22609.eq_cornerVec_of_replicator_Ici`,
  `Papers.arxiv_2507_22609.IsInternalEquilibrium`,
  `Papers.arxiv_2507_22609.hasDerivAt_const_isInternalEquilibrium`,
  `Papers.arxiv_2507_22609.eq_of_isInternalEquilibrium_of_replicator_Ici`.
- Quotient rules `\label{eq:quotient_rule}` and `\label{eq:quotient_rule_INTEGRAL}`:
  `Papers.arxiv_2507_22609.hasDerivAt_div_replicator`,
  `Papers.arxiv_2507_22609.div_eq_mul_exp_integral_quotient_on_Icc`.

## Formalization Notes

At `arXiv:2507.22609v1` (`main.tex` line 380), `F_i(\xi)` contains a
typographical `x_j` for `\xi_j` inside the sum; `Papers.arxiv_2507_22609.replicatorExcess` uses
`\xi_j`.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff NNReal RealInnerProductSpace Topology

/-! ## 1. Fitness Differences, Excess Fitness, Vector Field, and Equilibria -/

section VectorField

/-- Pairwise fitness difference `f_i(x) - f_j(x)` from `(eq:quotient_rule)` and Section 4.1. -/
def fitnessDiff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) : ℝ :=
  f x i - f x j

/-- Defining equality for `Papers.arxiv_2507_22609.fitnessDiff`. -/
theorem fitnessDiff_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    fitnessDiff f x i j = f x i - f x j := rfl

/-- Vanishing of `Papers.arxiv_2507_22609.fitnessDiff` on equal indices. -/
@[simp, grind =]
theorem fitnessDiff_self {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : fitnessDiff f x i i = 0 :=
  sub_self _

/-- Antisymmetry of `Papers.arxiv_2507_22609.fitnessDiff`. -/
theorem fitnessDiff_antisymm {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    fitnessDiff f x i j = -fitnessDiff f x j i := by
  simp only [fitnessDiff_def, neg_sub]

/-- Replicator excess fitness `F_i(x) = f_i(x) - ∑ j, x_j * f_j(x)` from `(eq:replicator)`. -/
def replicatorExcess {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  f x i - ∑ j : Fin N, x j * f x j

/-- Defining equality for `Papers.arxiv_2507_22609.replicatorExcess`. -/
theorem replicatorExcess_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    replicatorExcess f x i = f x i - ∑ j : Fin N, x j * f x j := rfl

/-- Inner-product form `F_i(x) = f_i(x) - ⟪f x, x⟫` matching `(eq:replicator_Compact)`. -/
theorem replicatorExcess_eq_sub_inner {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    replicatorExcess f x i = f x i - ⟪f x, x⟫ := by
  rw [replicatorExcess_def, PiLp.inner_apply]
  rfl

/-- Difference of excess fitnesses equals `Papers.arxiv_2507_22609.fitnessDiff`. -/
theorem replicatorExcess_sub {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    replicatorExcess f x i - replicatorExcess f x j = fitnessDiff f x i j := by
  simp only [replicatorExcess_def, fitnessDiff_def, sub_sub_sub_cancel_right]

/-- At any canonical corner `Papers.arxiv_2507_22609.cornerVec k`, excess fitness equals
`f (cornerVec k) i - f (cornerVec k) k`. -/
theorem replicatorExcess_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k i : Fin N) :
    replicatorExcess f (cornerVec k) i = f (cornerVec k) i - f (cornerVec k) k := by
  rw [replicatorExcess_def]
  congr 1
  calc ∑ j : Fin N, cornerVec k j * f (cornerVec k) j
      = ∑ j : Fin N, (if j = k then f (cornerVec k) j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [cornerVec_apply]
          split_ifs <;> ring
    _ = f (cornerVec k) k := by simp

/-- On states with unit coordinate sum `∑ j, x j = 1`, `∑ i, x i * replicatorExcess f x i = 0`. -/
theorem sum_mul_replicatorExcess_eq_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∑ j : Fin N, x j = 1) :
    ∑ i : Fin N, x i * replicatorExcess f x i = 0 := by
  simp only [replicatorExcess_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, one_mul,
    sub_self]

/-- Continuous-time replicator vector field `x ↦ x ⊙ (f(x) - (f(x)^T x) e)` from
`(eq:replicator)` and `(eq:replicator_Compact)`. -/
def replicatorField {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ x i * replicatorExcess f x i)

/-- Defining equality for `Papers.arxiv_2507_22609.replicatorField`. -/
theorem replicatorField_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    replicatorField f x = WithLp.toLp 2 (fun i ↦ x i * replicatorExcess f x i) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2507_22609.replicatorField`. -/
@[simp, grind =]
theorem replicatorField_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    replicatorField f x i = x i * replicatorExcess f x i := rfl

/-- Compact Hadamard reformulation `(eq:replicator_Compact)` of
`Papers.arxiv_2507_22609.replicatorField`. -/
theorem replicatorField_eq_hadamard {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    replicatorField f x = WithLp.toLp 2 (fun i ↦ x i * (f x i - ⟪f x, x⟫)) := by
  ext i
  exact congrArg (x i * ·) (replicatorExcess_eq_sub_inner f x i)

/-- Total-mass conservation of the replicator vector field along the unit-sum hyperplane. -/
theorem sum_replicatorField_eq_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∑ j : Fin N, x j = 1) :
    ∑ i : Fin N, replicatorField f x i = 0 :=
  sum_mul_replicatorExcess_eq_zero f hx

/-- Every canonical corner `Papers.arxiv_2507_22609.cornerVec k` is a zero of
`replicatorField f`. -/
@[simp]
theorem replicatorField_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    replicatorField f (cornerVec k) = 0 := by
  ext i
  rw [replicatorField_apply, PiLp.zero_apply]
  rcases eq_or_ne i k with rfl | hik
  · simp [replicatorExcess_cornerVec]
  · simp [hik]

/-- Any corner `Papers.arxiv_2507_22609.cornerVec k` yields a constant solution of the
replicator ODE on all of `ℝ`. -/
theorem hasDerivAt_const_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ cornerVec k) (replicatorField f (cornerVec k)) t := by
  rw [replicatorField_cornerVec]
  exact hasDerivAt_const t _

/-- Predicate characterizing an internal equilibrium `x* ∈ Δ^{N-1}` satisfying
`(eq:inter_equilibria_properties)`: `∑ j, x* j = 1` (and `0 ≤ x* j`) together with equal fitness
`∃ f*, ∀ j, f x* j = f*`. -/
def IsInternalEquilibrium {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xStar : EuclideanSpace ℝ (Fin N)) : Prop :=
  xStar ∈ ODE.massSimplex (Fin N) 1 ∧ ∃ fStar : ℝ, ∀ j : Fin N, f xStar j = fStar

/-- Defining equality for `Papers.arxiv_2507_22609.IsInternalEquilibrium`. -/
theorem isInternalEquilibrium_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xStar : EuclideanSpace ℝ (Fin N)) :
    IsInternalEquilibrium f xStar ↔
      xStar ∈ ODE.massSimplex (Fin N) 1 ∧ ∃ fStar : ℝ, ∀ j : Fin N, f xStar j = fStar := Iff.rfl

/-- Characterization of `Papers.arxiv_2507_22609.IsInternalEquilibrium` in terms of vanishing
excess fitness on `ODE.massSimplex (Fin N) 1`. -/
theorem isInternalEquilibrium_iff_replicatorExcess_eq_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} :
    IsInternalEquilibrium f xStar ↔
      xStar ∈ ODE.massSimplex (Fin N) 1 ∧ ∀ i : Fin N, replicatorExcess f xStar i = 0 := by
  constructor
  · rintro ⟨hx, fStar, hfStar⟩
    refine ⟨hx, fun i ↦ ?_⟩
    rw [replicatorExcess_def, hfStar i]
    simp_rw [hfStar]
    rw [← Finset.sum_mul, hx.2, one_mul, sub_self]
  · rintro ⟨hx, hzero⟩
    refine ⟨hx, ∑ j : Fin N, xStar j * f xStar j, fun j ↦ ?_⟩
    exact sub_eq_zero.mp (hzero j)

/-- Excess fitness vanishes identically at an internal equilibrium. -/
theorem replicatorExcess_eq_zero_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) (i : Fin N) :
    replicatorExcess f xStar i = 0 :=
  (isInternalEquilibrium_iff_replicatorExcess_eq_zero.mp hx).2 i

/-- Every internal equilibrium is a zero of `Papers.arxiv_2507_22609.replicatorField`. -/
theorem replicatorField_eq_zero_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) :
    replicatorField f xStar = 0 := by
  ext i
  rw [replicatorField_apply, replicatorExcess_eq_zero_of_isInternalEquilibrium hx i, mul_zero,
    PiLp.zero_apply]

/-- Constant trajectory through an internal equilibrium solves the replicator ODE everywhere. -/
theorem hasDerivAt_const_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ xStar) (replicatorField f xStar) t := by
  rw [replicatorField_eq_zero_of_isInternalEquilibrium hx]
  exact hasDerivAt_const t xStar

end VectorField

/-! ## 2. Continuous-Time Invariance, Equilibria, and Quotient Rule -/

section ContinuousInvariance

private lemma continuousOn_const_of_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b)) :
    ContinuousOn (fun t ↦ ∑ j : Fin N, x t j * f (x t) j) (Icc a b) := by
  have hx_c : ∀ j : Fin N, ContinuousOn (fun t ↦ x t j) (Icc a b) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hx_cont
  have hf_c : ∀ j : Fin N, ContinuousOn (fun t ↦ f (x t) j) (Icc a b) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hf_cont
  fun_prop

private lemma continuousOn_replicatorExcess {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b)) (i : Fin N) :
    ContinuousOn (fun t ↦ replicatorExcess f (x t) i) (Icc a b) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf_cont).sub
    (continuousOn_const_of_replicator hx_cont hf_cont)

private lemma is_const_on_Icc_of_hasDerivAt_zero {F : ℝ → ℝ} {a b : ℝ}
    (hF_cont : ContinuousOn F (Icc a b)) (hF_deriv : ∀ u ∈ Ioo a b, HasDerivAt F 0 u) :
    ∀ t ∈ Icc a b, F t = F a := by
  have hderiv : ∀ u ∈ interior (Icc a b), HasDerivWithinAt F 0 (interior (Icc a b)) u := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hF_deriv u hu).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hF_cont hderiv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hF_cont hderiv
    (fun _ _ ↦ le_rfl)
  intro t ht
  exact le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- **Exact exponential-integral coordinate formula** along any continuous solution of the
replicator ODE on `[a, b]` (requiring no smoothness on `f` beyond continuity along `x`):
`x_i(t) = x_i(a) * exp(∫ τ in a..t, F_i(x(τ)))`. -/
theorem coord_eq_mul_exp_integral_on_Icc {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t) :
    ∀ t ∈ Icc a b, ∀ i : Fin N,
      x t i = x a i * Real.exp (∫ τ in a..t, replicatorExcess f (x τ) i) := by
  intro t ht i
  let g : ℝ → ℝ := fun τ ↦ replicatorExcess f (x τ) i
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_replicatorExcess hx_cont hf_cont i
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc ha_le
  let I : ℝ → ℝ := fun u ↦ ∫ τ in a..u, g τ
  have hI_cont : ContinuousOn I (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    rwa [uIcc_of_le ha_le] at hprim
  let Φ : ℝ → ℝ := fun u ↦ x u i * Real.exp (-I u)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont).mul
      ((Real.continuous_exp.comp continuous_neg).comp_continuousOn hI_cont)
  have hΦ_deriv : ∀ u ∈ Ioo a b, HasDerivAt Φ 0 u := by
    intro u hu
    have hxi : HasDerivAt (fun r ↦ x r i) (x u i * g u) u := by
      change HasDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
        (EuclideanSpace.proj (𝕜 := ℝ) i (replicatorField f (x u))) u
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u (hx_deriv u hu)
    have hI_u : HasDerivAt I (g u) u := by
      refine intervalIntegral.integral_hasDerivAt_right (hg_int.mono_set ?_) ?_ ?_
      · rw [uIcc_of_le ha_le, uIcc_of_le hu.1.le]
        exact Icc_subset_Icc le_rfl hu.2.le
      · rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hu.1 hu.2)]
        exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
      · exact (hg_cont u (Ioo_subset_Icc_self hu)).continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hexp_u : HasDerivAt (fun r ↦ Real.exp (-I r)) (Real.exp (-I u) * -g u) u :=
      hI_u.neg.exp
    refine (hxi.mul hexp_u).congr_deriv ?_
    ring
  have hconst := is_const_on_Icc_of_hasDerivAt_zero hΦ_cont hΦ_deriv t ht
  have hΦa : Φ a = x a i := by simp [Φ, I]
  rw [hΦa] at hconst
  calc x t i
      = Φ t * Real.exp (I t) := by
          dsimp [Φ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x a i * Real.exp (I t) := by rw [hconst]

/-- **Exact exponential-integral total-mass discrepancy formula** along any continuous solution
of the replicator ODE on `[a, b]`:
`∑ i, x_i(t) - 1 = (∑ i, x_i(a) - 1) * exp(-∫ τ in a..t, ∑ j, x_j(τ) * f_j(x(τ)))`. -/
theorem sum_sub_one_eq_mul_exp_on_Icc {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t) :
    ∀ t ∈ Icc a b,
      ∑ i : Fin N, x t i - 1 =
        (∑ i : Fin N, x a i - 1) * Real.exp (-∫ τ in a..t, ∑ j : Fin N, x τ j * f (x τ) j) := by
  intro t ht
  let m : ℝ → ℝ := fun τ ↦ ∑ j : Fin N, x τ j * f (x τ) j
  have hm_cont : ContinuousOn m (Icc a b) := continuousOn_const_of_replicator hx_cont hf_cont
  have hm_int : IntervalIntegrable m volume a b := hm_cont.intervalIntegrable_of_Icc ha_le
  let I : ℝ → ℝ := fun u ↦ ∫ τ in a..u, m τ
  have hI_cont : ContinuousOn I (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hm_int left_mem_uIcc
    rwa [uIcc_of_le ha_le] at hprim
  let S : ℝ → ℝ := fun u ↦ ∑ i : Fin N, x u i - 1
  have hS_cont : ContinuousOn S (Icc a b) := by
    have hx_c : ∀ i : Fin N, ContinuousOn (fun u ↦ x u i) (Icc a b) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
    have hsum : ContinuousOn (fun u ↦ ∑ i : Fin N, x u i) (Icc a b) := by fun_prop
    exact hsum.sub continuousOn_const
  let Φ : ℝ → ℝ := fun u ↦ S u * Real.exp (I u)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    hS_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont)
  have hΦ_deriv : ∀ u ∈ Ioo a b, HasDerivAt Φ 0 u := by
    intro u hu
    have hS_u : HasDerivAt S (-S u * m u) u := by
      have hsum : HasDerivAt (fun r ↦ ∑ i : Fin N, x r i)
          (∑ i : Fin N, x u i * replicatorExcess f (x u) i) u :=
        HasDerivAt.fun_sum fun i _ ↦ by
          change HasDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
            (EuclideanSpace.proj (𝕜 := ℝ) i (replicatorField f (x u))) u
          exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u (hx_deriv u hu)
      refine (hsum.sub_const 1).congr_deriv ?_
      simp only [S, m, replicatorExcess_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hI_u : HasDerivAt I (m u) u := by
      refine intervalIntegral.integral_hasDerivAt_right (hm_int.mono_set ?_) ?_ ?_
      · rw [uIcc_of_le ha_le, uIcc_of_le hu.1.le]
        exact Icc_subset_Icc le_rfl hu.2.le
      · rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hu.1 hu.2)]
        exact hm_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
      · exact (hm_cont u (Ioo_subset_Icc_self hu)).continuousAt (Icc_mem_nhds hu.1 hu.2)
    refine (hS_u.mul hI_u.exp).congr_deriv ?_
    ring
  have hconst := is_const_on_Icc_of_hasDerivAt_zero hΦ_cont hΦ_deriv t ht
  have hΦa : Φ a = S a := by simp [Φ, I]
  rw [hΦa] at hconst
  calc S t
      = Φ t * Real.exp (-I t) := by
          dsimp [Φ]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S a * Real.exp (-I t) := by rw [hconst]

/-- Coordinate nonnegativity along a continuous replicator solution on `[a, b]`. -/
theorem nonneg_of_continuousOn_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    {i : Fin N} (hxi : 0 ≤ x a i) :
    ∀ t ∈ Icc a b, 0 ≤ x t i := by
  intro t ht
  rw [coord_eq_mul_exp_integral_on_Icc ha_le hx_cont hf_cont hx_deriv t ht i]
  exact mul_nonneg hxi (Real.exp_pos _).le

/-- Strict coordinate positivity along a continuous replicator solution on `[a, b]`. -/
theorem pos_of_continuousOn_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    {i : Fin N} (hxi : 0 < x a i) :
    ∀ t ∈ Icc a b, 0 < x t i := by
  intro t ht
  rw [coord_eq_mul_exp_integral_on_Icc ha_le hx_cont hf_cont hx_deriv t ht i]
  exact mul_pos hxi (Real.exp_pos _)

/-- Zero coordinates remain zero along a continuous replicator solution on `[a, b]`. -/
theorem eq_zero_of_continuousOn_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    {i : Fin N} (hxi : x a i = 0) :
    ∀ t ∈ Icc a b, x t i = 0 := by
  intro t ht
  rw [coord_eq_mul_exp_integral_on_Icc ha_le hx_cont hf_cont hx_deriv t ht i, hxi, zero_mul]

/-- Unit coordinate sum preservation along a continuous replicator solution on `[a, b]`. -/
theorem sum_eq_one_of_continuousOn_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    (hsum : ∑ i : Fin N, x a i = 1) :
    ∀ t ∈ Icc a b, ∑ i : Fin N, x t i = 1 := by
  intro t ht
  have hsub := sum_sub_one_eq_mul_exp_on_Icc ha_le hx_cont hf_cont hx_deriv t ht
  rw [hsum, sub_self, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- **Positive simplex invariance on `[a, b]`** (`(eq:Simplex_Invariant)` and
`(eq:Simplex_Invariant_COMPONENT)`): any continuous solution on `[a, b]` starting in
`ODE.massSimplex (Fin N) 1` remains in `ODE.massSimplex (Fin N) 1`. -/
theorem mem_massSimplex_of_continuousOn_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    (hxa : x a ∈ ODE.massSimplex (Fin N) 1) :
    ∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin N) 1 := fun t ht ↦
  ⟨fun i ↦ nonneg_of_continuousOn_replicator ha_le hx_cont hf_cont hx_deriv (hxa.1 i) t ht,
    sum_eq_one_of_continuousOn_replicator ha_le hx_cont hf_cont hx_deriv hxa.2 t ht⟩

/-- **Global positive invariance of `ODE.massSimplex (Fin N) 1` on `[0, ∞)`**
(`(eq:Simplex_Invariant)` and `(eq:Simplex_Invariant_COMPONENT)`). -/
theorem mem_massSimplex_of_replicator_Ici {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (replicatorField f (x t)) t)
    (hx0 : x 0 ∈ ODE.massSimplex (Fin N) 1) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.massSimplex (Fin N) 1 := fun t ht ↦
  mem_massSimplex_of_continuousOn_replicator ht (hx_cont.mono Icc_subset_Ici_self)
    (hf_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1) hx0 t ⟨ht, le_rfl⟩

/-- **Positive invariance of every simplex face `Papers.arxiv_2507_22609.faceSimplex I` on
`[a, b]`** (`(eq:Faces_simplices)`). -/
theorem mem_faceSimplex_of_continuousOn_replicator {N : ℕ} {I : Set (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    (hxa : x a ∈ faceSimplex I) :
    ∀ t ∈ Icc a b, x t ∈ faceSimplex I := fun t ht ↦
  ⟨mem_massSimplex_of_continuousOn_replicator ha_le hx_cont hf_cont hx_deriv hxa.1 t ht,
    fun i hi ↦ eq_zero_of_continuousOn_replicator ha_le hx_cont hf_cont hx_deriv (hxa.2 i hi) t ht⟩

/-- **Global positive invariance of `Papers.arxiv_2507_22609.faceSimplex I` on `[0, ∞)`**
(`(eq:Faces_simplices)`). -/
theorem mem_faceSimplex_of_replicator_Ici {N : ℕ} {I : Set (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (replicatorField f (x t)) t)
    (hx0 : x 0 ∈ faceSimplex I) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ faceSimplex I := fun t ht ↦
  mem_faceSimplex_of_continuousOn_replicator ht (hx_cont.mono Icc_subset_Ici_self)
    (hf_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1) hx0 t ⟨ht, le_rfl⟩

/-- **Corner equilibrium invariance on `[0, ∞)`** (`(eq:equilibria_properties)`): any continuous
solution on `[0, ∞)` starting at `cornerVec k` remains identically equal to `cornerVec k` without
requiring smoothness or general uniqueness. -/
theorem eq_cornerVec_of_replicator_Ici {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {k : Fin N}
    (hx_cont : ContinuousOn x (Ici 0))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (replicatorField f (x t)) t)
    (hx0 : x 0 = cornerVec k) :
    ∀ t ∈ Ici (0 : ℝ), x t = cornerVec k := by
  intro t ht
  have hface := mem_faceSimplex_of_replicator_Ici (I := ({k}ᶜ : Set (Fin N))) hx_cont hf_cont
    hx_deriv ⟨hx0 ▸ cornerVec_mem_massSimplex k, fun i hi ↦ by
      rw [hx0]; exact cornerVec_apply_ne hi⟩ t ht
  ext i
  rcases eq_or_ne i k with rfl | hik
  · have hsum := hface.1.2
    rw [← Finset.add_sum_erase Finset.univ (x t) (Finset.mem_univ i)] at hsum
    have hrest : ∑ j ∈ Finset.univ.erase i, x t j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hface.2 j (Finset.ne_of_mem_erase hj)
    rw [hrest, add_zero] at hsum
    rw [hsum, cornerVec_apply_self]
  · rw [hface.2 i hik, cornerVec_apply_ne hik]

/-- **Continuous-time differential quotient rule** (`(eq:quotient_rule)`): whenever `x` solves
`x'(t) = replicatorField f (x t)` at `t` and `x t j ≠ 0`, the ratio `x_i / x_j` satisfies
`(d/dt)(x_i(t) / x_j(t)) = (x_i(t) / x_j(t)) * (f_i(x(t)) - f_j(x(t)))`. -/
theorem hasDerivAt_div_replicator {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : HasDerivAt x (replicatorField f (x t)) t) {i j : Fin N} (hxj : x t j ≠ 0) :
    HasDerivAt (fun s ↦ x s i / x s j)
      ((x t i / x t j) * fitnessDiff f (x t) i j) t := by
  have hxi : HasDerivAt (fun s ↦ x s i) (x t i * replicatorExcess f (x t) i) t := by
    change HasDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
      (EuclideanSpace.proj (𝕜 := ℝ) i (replicatorField f (x t))) t
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  have hxjd : HasDerivAt (fun s ↦ x s j) (x t j * replicatorExcess f (x t) j) t := by
    change HasDerivAt (EuclideanSpace.proj (𝕜 := ℝ) j ∘ x)
      (EuclideanSpace.proj (𝕜 := ℝ) j (replicatorField f (x t))) t
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hx
  refine (hxi.fun_div hxjd hxj).congr_deriv ?_
  rw [← replicatorExcess_sub f (x t) i j]
  field_simp [hxj]

/-- **Integral quotient rule on `[a, b]`** (`(eq:quotient_rule_INTEGRAL)`): along any continuous
solution on `[a, b]` with `x a j ≠ 0`, every `t ∈ [a, b]` satisfies `x t j ≠ 0` and
`x_i(t) / x_j(t) = (x_i(a) / x_j(a)) * exp(∫ τ in a..t, (f_i(x(τ)) - f_j(x(τ))))`. -/
theorem div_eq_mul_exp_integral_quotient_on_Icc {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (ha_le : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hf_cont : ContinuousOn (fun t ↦ f (x t)) (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (replicatorField f (x t)) t)
    {i j : Fin N} (hxj : x a j ≠ 0) :
    ∀ t ∈ Icc a b,
      x t j ≠ 0 ∧
        x t i / x t j =
          (x a i / x a j) * Real.exp (∫ τ in a..t, fitnessDiff f (x τ) i j) := by
  intro t ht
  have hxi := coord_eq_mul_exp_integral_on_Icc ha_le hx_cont hf_cont hx_deriv t ht i
  have hxj_eq := coord_eq_mul_exp_integral_on_Icc ha_le hx_cont hf_cont hx_deriv t ht j
  refine ⟨?_, ?_⟩
  · rw [hxj_eq]
    exact mul_ne_zero hxj (Real.exp_ne_zero _)
  · rw [hxi, hxj_eq]
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hi_int : IntervalIntegrable (fun τ ↦ replicatorExcess f (x τ) i) volume a t :=
      ((continuousOn_replicatorExcess hx_cont hf_cont i).mono hsub).intervalIntegrable_of_Icc ht.1
    have hj_int : IntervalIntegrable (fun τ ↦ replicatorExcess f (x τ) j) volume a t :=
      ((continuousOn_replicatorExcess hx_cont hf_cont j).mono hsub).intervalIntegrable_of_Icc ht.1
    have hexp_sub :
        Real.exp (∫ τ in a..t, replicatorExcess f (x τ) i) /
            Real.exp (∫ τ in a..t, replicatorExcess f (x τ) j) =
          Real.exp (∫ τ in a..t, fitnessDiff f (x τ) i j) := by
      rw [← Real.exp_sub, ← intervalIntegral.integral_sub hi_int hj_int]
      refine congrArg Real.exp (intervalIntegral.integral_congr fun τ _ ↦ ?_)
      exact replicatorExcess_sub f (x τ) i j
    rw [← hexp_sub]
    field_simp [hxj, Real.exp_ne_zero _]

end ContinuousInvariance

/-! ## 3. Open-Neighborhood `C^m` Regularity, Lipschitz Bounds, and Global Well-Posedness -/

section GlobalWellPosedness

/-- Local `ContDiffWithinAt` regularity is preserved by
`Papers.arxiv_2507_22609.replicatorField`. -/
theorem contDiffWithinAt_replicatorField {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffWithinAt ℝ m f s x) :
    ContDiffWithinAt ℝ m (replicatorField f) s x := by
  have hproj : ∀ i : Fin N,
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) s x := fun i ↦ by
    change ContDiffWithinAt ℝ m (EuclideanSpace.proj (𝕜 := ℝ) i) s x
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffWithinAt
  have hfi : ∀ i : Fin N,
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ f y i) s x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffWithinAt.comp x hf (mapsTo_univ _ _)
  have hmean :
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, y j * f y j) s x :=
    ContDiffWithinAt.sum fun j _ ↦ (hproj j).mul (hfi j)
  have hcoord :
      ContDiffWithinAt ℝ m
        (fun y : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ y i * replicatorExcess f y i) s x :=
    contDiffWithinAt_pi.mpr fun i ↦ (hproj i).mul ((hfi i).sub hmean)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.contDiff.contDiffWithinAt.comp
    x hcoord (mapsTo_univ _ _)

/-- Setwise `ContDiffOn` regularity is preserved by `Papers.arxiv_2507_22609.replicatorField`. -/
theorem contDiffOn_replicatorField {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hf : ContDiffOn ℝ m f s) :
    ContDiffOn ℝ m (replicatorField f) s := fun x hx ↦
  contDiffWithinAt_replicatorField (hf x hx)

/-- Pointwise `ContDiffAt` regularity is preserved by
`Papers.arxiv_2507_22609.replicatorField`. -/
theorem contDiffAt_replicatorField {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (replicatorField f) x := by
  rw [← contDiffWithinAt_univ] at hf ⊢
  exact contDiffWithinAt_replicatorField hf

/-- Extending pointwise `C^m` regularity (`m : ℕ`) on `ODE.massSimplex (Fin N) 1` to an open
neighborhood `U ⊇ ODE.massSimplex (Fin N) 1`. -/
theorem exists_open_contDiffOn_of_contDiffAt_massSimplex {N : ℕ} {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin N) → E}
    (hg : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ (m : ℕ∞ω) g ξ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ ODE.massSimplex (Fin N) 1 ⊆ U ∧ ContDiffOn ℝ (m : ℕ∞ω) g U := by
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | ∃ u, IsOpen u ∧ y ∈ u ∧ ContDiffOn ℝ (m : ℕ∞ω) g u}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro y ⟨u, hu_open, hyu, hgu⟩
    exact ⟨u, fun z hz ↦ ⟨u, hu_open, hz, hgu⟩, hu_open, hyu⟩
  have hΔ_sub : ODE.massSimplex (Fin N) 1 ⊆ U := by
    intro ξ hξ
    obtain ⟨v, hv_nhds, hgv⟩ := (hg ξ hξ).contDiffOn le_rfl (by simp)
    obtain ⟨u, huv, hu_open, hξu⟩ := _root_.mem_nhds_iff.mp hv_nhds
    exact ⟨u, hu_open, hξu, hgv.mono huv⟩
  have hgU : ContDiffOn ℝ (m : ℕ∞ω) g U := by
    refine contDiffOn_of_locally_contDiffOn fun y ⟨u, hu_open, hyu, hgu⟩ ↦ ?_
    exact ⟨u, hu_open, hyu, hgu.mono inter_subset_right⟩
  exact ⟨U, hU_open, hΔ_sub, hgU⟩

/-- Extracting a global `LipschitzOnWith` constant on the compact convex simplex
`ODE.massSimplex (Fin N) 1` from pointwise `C¹` regularity. -/
theorem exists_lipschitzOnWith_of_contDiffAt_massSimplex {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin N) → E}
    (hg : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 g ξ) :
    ∃ L : ℝ≥0, LipschitzOnWith L g (ODE.massSimplex (Fin N) 1) := by
  have hgOn : ContDiffOn ℝ 1 g (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hg ξ hξ).contDiffWithinAt
  exact hgOn.exists_lipschitzOnWith one_ne_zero (ODE.convex_massSimplex (Fin N) 1)
    (ODE.isCompact_massSimplex (Fin N) 1)

private lemma mem_massSimplex_on_Ico_of_contDiffOn {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hfU : ContinuousOn f U)
    {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ0 : γ 0 ∈ ODE.massSimplex (Fin N) 1)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (replicatorField f (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, γ t ∈ ODE.massSimplex (Fin N) 1 := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    ((hγ s (hsub hs)).2.continuousWithinAt).mono (Icc_subset_Ici_self.trans fun _ ↦ id)
  have hf_cont : ContinuousOn (fun s ↦ f (γ s)) (Icc 0 t) :=
    hfU.comp hγ_cont fun s hs ↦ (hγ s (hsub hs)).1
  have hγ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (replicatorField f (γ s)) s := fun s hs ↦
    (hγ s (hsub (Ioo_subset_Icc_self hs))).2.hasDerivAt (Ici_mem_nhds hs.1)
  exact mem_massSimplex_of_continuousOn_replicator ht.1 hγ_cont hf_cont hγ_deriv hγ0 t
    ⟨ht.1, le_rfl⟩

private lemma mem_massSimplex_of_replicator_nhds {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hΔU : ODE.massSimplex (Fin N) 1 ⊆ U)
    (hfU : ContinuousOn f U)
    {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy0 : y 0 ∈ ODE.massSimplex (Fin N) 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (replicatorField f (y t)) t) :
    ∀ t ∈ Ici (0 : ℝ), y t ∈ ODE.massSimplex (Fin N) 1 := by
  let B : Set ℝ := {t ∈ Ici (0 : ℝ) | y t ∉ ODE.massSimplex (Fin N) 1}
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_mem, ht₁_out⟩ := hnot
  have hB_ne : B.Nonempty := ⟨t₁, ht₁_mem, ht₁_out⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1⟩
  let tstar : ℝ := sInf B
  have htstar_nonneg : 0 ≤ tstar := le_csInf hB_ne fun _ h ↦ h.1
  have h_before : ∀ s ∈ Ico 0 tstar, y s ∈ ODE.massSimplex (Fin N) 1 := fun s hs ↦ by
    by_contra hnot_s
    exact (not_le_of_gt hs.2) (csInf_le hB_bdd ⟨hs.1, hnot_s⟩)
  have htstar_mem : y tstar ∈ ODE.massSimplex (Fin N) 1 := by
    rcases eq_or_lt_of_le htstar_nonneg with h0 | hpos
    · rwa [← h0]
    · have hcont_seq : Tendsto y (𝓝[<] tstar) (𝓝 (y tstar)) :=
        (hy_cont tstar htstar_nonneg).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hpos) fun _ hr ↦ hr.1.le))
      have hev : ∀ᶠ s in 𝓝[<] tstar, y s ∈ ODE.massSimplex (Fin N) 1 :=
        mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs ↦ h_before s ⟨hs.1.le, hs.2⟩
      exact (ODE.isClosed_massSimplex (Fin N) 1).mem_of_tendsto hcont_seq hev
  have hnhds : y ⁻¹' U ∈ 𝓝[Ici (0 : ℝ)] tstar :=
    (hy_cont tstar htstar_nonneg).preimage_mem_nhdsWithin (hU_open.mem_nhds (hΔU htstar_mem))
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  have hy_in_U : ∀ s ∈ Icc 0 (tstar + δ / 2), y s ∈ U := fun s hs ↦ by
    rcases lt_or_ge s tstar with hlt | hge
    · exact hΔU (h_before s ⟨hs.1, hlt⟩)
    · refine hδU ⟨Metric.mem_ball.mpr ?_, hs.1⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith [hs.2]
  have hy_cont_sub : ContinuousOn y (Icc 0 (tstar + δ / 2)) :=
    hy_cont.mono Icc_subset_Ici_self
  have hf_cont_sub : ContinuousOn (fun s ↦ f (y s)) (Icc 0 (tstar + δ / 2)) :=
    hfU.comp hy_cont_sub hy_in_U
  have hstay : ∀ s ∈ Icc 0 (tstar + δ / 2), y s ∈ ODE.massSimplex (Fin N) 1 :=
    mem_massSimplex_of_continuousOn_replicator (by linarith) hy_cont_sub hf_cont_sub
      (fun s hs ↦ hy_deriv s hs.1) hy0
  have hle_sInf : tstar + δ / 2 ≤ sInf B := le_csInf hB_ne fun r hr ↦ by
    by_contra hlt
    exact hr.2 (hstay r ⟨hr.1, (not_le.mp hlt).le⟩)
  linarith

/-- **Global forward existence and uniqueness on `[0, ∞)`** for the `C¹` replicator dynamics on
`ODE.massSimplex (Fin N) 1`: given `∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ` and
`x₀ ∈ ODE.massSimplex (Fin N) 1`, there exists a unique global forward solution `x : ℝ → E`
with `x 0 = x₀`, remaining in `ODE.massSimplex (Fin N) 1` and solving
`HasDerivAt x (replicatorField f (x t)) t` for all `t ≥ 0`. -/
theorem existsUnique_replicatorSol_on_Ici {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.massSimplex (Fin N) 1 ∧
        HasDerivAt x (replicatorField f (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin N), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (replicatorField f (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  obtain ⟨U, hU_open, hΔU, hfU⟩ := exists_open_contDiffOn_of_contDiffAt_massSimplex hf
  have hvU : ContDiffOn ℝ 1 (replicatorField f) U := contDiffOn_replicatorField hfU
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin N)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (replicatorField f (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ ODE.massSimplex (Fin N) 1 := fun _ _ _ hγ0 hγ t ht ↦
    mem_massSimplex_on_Ico_of_contDiffOn hfU.continuousOn (hγ0 ▸ hx₀) hγ t ht
  obtain ⟨x, hx0, hx_sol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    hU_open hvU (hΔU hx₀) (ODE.isCompact_massSimplex (Fin N) 1) hΔU htrap
  refine ⟨x, hx0, fun t ht ↦ ⟨(hx_sol t ht).2.1, (hx_sol t ht).2.2⟩, fun y hy0 hy_deriv ↦ ?_⟩
  have hy_cont : ContinuousOn y (Ici 0) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hy_simplex : ∀ t ∈ Ici (0 : ℝ), y t ∈ ODE.massSimplex (Fin N) 1 :=
    mem_massSimplex_of_replicator_nhds hU_open hΔU hfU.continuousOn (hy0 ▸ hx₀) hy_cont
      fun t ht ↦ (hy_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)
  exact huniq y hy0 fun t ht ↦ ⟨hΔU (hy_simplex t ht), hy_deriv t ht⟩

/-- **Global existence and uniqueness on `[0, T]`** for the `C¹` replicator dynamics on
`ODE.massSimplex (Fin N) 1` (used in finite-horizon error and convergence analysis). -/
theorem existsUnique_replicatorSol_on_Icc {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    {T : ℝ} :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.massSimplex (Fin N) 1 ∧
        HasDerivAt x (replicatorField f (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin N), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (replicatorField f (y t)) t) →
        EqOn y x (Icc 0 T) := by
  obtain ⟨U, hU_open, hΔU, hfU⟩ := exists_open_contDiffOn_of_contDiffAt_massSimplex hf
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    (fun ξ hξ ↦ contDiffAt_replicatorField (hf ξ hξ))
  obtain ⟨x, hx0, hx_sol, _⟩ := existsUnique_replicatorSol_on_Ici hf hx₀
  refine ⟨x, hx0, hx_sol, fun y hy_cont hy0 hy_deriv ↦ ?_⟩
  let B : Set ℝ := {t ∈ Icc 0 T | y t ∉ ODE.massSimplex (Fin N) 1}
  have hy_simplex : ∀ t ∈ Icc 0 T, y t ∈ ODE.massSimplex (Fin N) 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_mem, ht₁_out⟩ := hnot
    have hB_ne : B.Nonempty := ⟨t₁, ht₁_mem, ht₁_out⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1.1⟩
    let tstar : ℝ := sInf B
    have htstar_Icc : tstar ∈ Icc 0 T :=
      ⟨le_csInf hB_ne fun _ h ↦ h.1.1, (csInf_le hB_bdd ⟨ht₁_mem, ht₁_out⟩).trans ht₁_mem.2⟩
    have h_before : ∀ s ∈ Ico 0 tstar, y s ∈ ODE.massSimplex (Fin N) 1 := fun s hs ↦ by
      by_contra hnot_s
      exact (not_le_of_gt hs.2)
        (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, hnot_s⟩)
    have htstar_mem : y tstar ∈ ODE.massSimplex (Fin N) 1 := by
      rcases eq_or_lt_of_le htstar_Icc.1 with h0 | hpos
      · rwa [← h0, hy0]
      · have hcont_seq : Tendsto y (𝓝[<] tstar) (𝓝 (y tstar)) :=
          (hy_cont tstar htstar_Icc).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hpos)
              fun _ hr ↦ ⟨hr.1.le, hr.2.le.trans htstar_Icc.2⟩))
        have hev : ∀ᶠ s in 𝓝[<] tstar, y s ∈ ODE.massSimplex (Fin N) 1 :=
          mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs ↦ h_before s ⟨hs.1.le, hs.2⟩
        exact (ODE.isClosed_massSimplex (Fin N) 1).mem_of_tendsto hcont_seq hev
    rcases eq_or_lt_of_le htstar_Icc.2 with htT | ht_lt_T
    · have hnot_T : t₁ = T := le_antisymm ht₁_mem.2 (htT ▸ csInf_le hB_bdd ⟨ht₁_mem, ht₁_out⟩)
      exact ht₁_out (hnot_T ▸ htT ▸ htstar_mem)
    · have hnhds : y ⁻¹' U ∈ 𝓝[Icc 0 T] tstar :=
        (hy_cont tstar htstar_Icc).preimage_mem_nhdsWithin (hU_open.mem_nhds (hΔU htstar_mem))
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      let t_hi : ℝ := min T (tstar + δ / 2)
      have ht_lt_hi : tstar < t_hi := lt_min ht_lt_T (by linarith)
      have hy_in_U : ∀ s ∈ Icc 0 t_hi, y s ∈ U := fun s hs ↦ by
        rcases lt_or_ge s tstar with hlt | hge
        · exact hΔU (h_before s ⟨hs.1, hlt⟩)
        · refine hδU ⟨Metric.mem_ball.mpr ?_, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
          have : s ≤ tstar + δ / 2 := hs.2.trans (min_le_right _ _)
          linarith
      have hsub_T : Icc 0 t_hi ⊆ Icc 0 T := Icc_subset_Icc le_rfl (min_le_left _ _)
      have hy_cont_sub : ContinuousOn y (Icc 0 t_hi) := hy_cont.mono hsub_T
      have hf_cont_sub : ContinuousOn (fun s ↦ f (y s)) (Icc 0 t_hi) :=
        hfU.continuousOn.comp hy_cont_sub hy_in_U
      have hstay : ∀ s ∈ Icc 0 t_hi, y s ∈ ODE.massSimplex (Fin N) 1 :=
        mem_massSimplex_of_continuousOn_replicator (htstar_Icc.1.trans ht_lt_hi.le)
          hy_cont_sub hf_cont_sub
          (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩) (hy0 ▸ hx₀)
      have hle_sInf : t_hi ≤ tstar := le_csInf hB_ne fun r hr ↦ by
        by_contra hlt
        exact hr.2 (hstay r ⟨hr.1.1, (not_le.mp hlt).le⟩)
      linarith
  intro t ht
  have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦
    (hx_sol s hs.1).2.continuousAt.continuousWithinAt
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ ↦ replicatorField f)
    (v₂ := fun _ ↦ replicatorField f) (s := fun _ ↦ ODE.massSimplex (Fin N) 1) (L := L)
    (δ := 0) hy_cont (fun s hs ↦ hy_deriv s hs) (fun s hs ↦ hy_simplex s (Ioo_subset_Icc_self hs))
    hx_cont (fun s hs ↦ (hx_sol s hs.1.le).2)
    (fun s hs ↦ (hx_sol s hs.1.le).1)
    (fun _ _ u hu w hw ↦ by
      simpa only [NNReal.coe_mul, ← dist_eq_norm] using hL.dist_le_mul u hu w hw)
    (fun _ _ ↦ by simp) t ht
  rw [hy0, hx0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Internal equilibrium invariance on `[0, ∞)`** (`(eq:inter_equilibria_properties)`): for a
`C¹` fitness map on `ODE.massSimplex (Fin N) 1`, any forward solution on `[0, ∞)` starting at an
internal equilibrium `xStar` remains identically equal to `xStar`. -/
theorem eq_of_isInternalEquilibrium_of_replicator_Ici {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {xStar : EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    (hxStar : IsInternalEquilibrium f xStar) (hx0 : x 0 = xStar)
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (replicatorField f (x t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), x t = xStar := by
  obtain ⟨y, _, _, huniq⟩ := existsUnique_replicatorSol_on_Ici hf hxStar.1
  have hxy : EqOn x y (Ici 0) := huniq x hx0 hx_deriv
  have hconst : EqOn (fun _ : ℝ ↦ xStar) y (Ici 0) :=
    huniq (fun _ ↦ xStar) rfl fun t _ ↦
      (hasDerivAt_const_isInternalEquilibrium hxStar t).hasDerivWithinAt
  intro t ht
  exact (hxy ht).trans (hconst ht).symm

end GlobalWellPosedness

end Papers.arxiv_2507_22609
