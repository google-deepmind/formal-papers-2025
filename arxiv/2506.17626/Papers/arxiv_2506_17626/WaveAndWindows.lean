module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Willem van Beek, Victorita Dolean, Ben
   Moseley, "Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
   Feature Methods", arXiv:2506.17626 (v2), https://arxiv.org/abs/2506.17626. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17626.ProblemSetup
public import Papers.arxiv_2506_17626.RandomConditioning

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# (2+1)D Acoustic Wave Benchmark, Hard-Constraint Ansatz Analysis, and Raised-Cosine Windows

Formalization of §4.1.3 (`sec:wave_equation_problem`, `eq:wave_equation_problem`, and the hard
boundary ansatz at lines 801–805) and §4.2 (`eq:used_window_function_nd`, lines 828–832) of
van Beek, Dolean, and Moseley (`arXiv:2506.17626v2`) under standard Lean axioms:

1. **(2+1)D time-varying acoustic wave IBVP (`§4.1.3`)**: spatial domain `[-1, 1]²` and boundary
   `∂([-1, 1]²)`, Gaussian initial profile, acoustic wave PDE residual `∇²u - c⁻² ∂_tt u`, literal
   `[0, 1]²` vs. shifted `[-1, 1]²` `tanh` hard-constraint multipliers, affine decomposition in `a`
   via `elmFeatureCombination`, zero initial velocity `∂_t ũ(x, 0, a) = 0`, long-time point-source
   decay as `t → ∞`, and machine-checked counterexamples for the literal line 801–805 boundary and
   initial-value claims (documented in `README.md#formalization-notes` §3).
2. **Locally supported `d`-dimensional raised-cosine windows (`§4.2`)**:
   1D and `d`-D truncated squared-cosine windows `∏_i [1 + cos(π (x_i - μ_{j_i}) / σ_{j_i})]²`,
   alignment with `subdomainBox` (`eq:dd`), vanishing on `∂Ω_j` and outside `subdomainBox`, strict
   positivity on the open subdomain interior, and unconditional partition-of-unity positivity and
   normalization `∑_j ω_j(x) = 1` across `Ω = ∏_i [a_i, b_i]` whenever overlap ratio `1 < δ`.
-/

public section

namespace Papers.arxiv_2506_17626

/-! ### 1. Section 4.1.3: Time-Varying Acoustic Wave Equation in (2+1)D and Hard Constraints -/

section WaveEquation2Plus1D

/-- Spatial square domain `Ω_x = [-1, 1]²` for the (2+1)D acoustic wave problem (`L790`). -/
def waveSpatialDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

theorem mem_waveSpatialDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ waveSpatialDomain ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Spatial boundary `∂Ω_x = ∂([-1, 1]²)` (`L791`). -/
def waveSpatialBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ((x 0 = -1 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1) ∨
    (x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ (x 1 = -1 ∨ x 1 = 1))}

theorem mem_waveSpatialBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ waveSpatialBoundary ↔ ((x 0 = -1 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1) ∨
      (x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ (x 1 = -1 ∨ x 1 = 1)) := Iff.rfl

/-- Stationary Gaussian initial wavefield `u(x, 0) = exp(-(1/2) (‖x - μ‖ / λ)²)` (`L792`). -/
noncomputable def waveInitialProfile (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (‖x - μ‖ / lam) ^ 2)

@[simp, grind =] theorem waveInitialProfile_self (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    waveInitialProfile μ lam μ = 1 := by
  simp [waveInitialProfile]

/-- Acoustic wave operator residual `∇²u(x, t) - (1 / c²) ∂²u/∂t²(x, t)` (`L790`). -/
noncomputable def wavePdeResidual (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u (WithLp.toLp 2 ![r, x 1]) t) s) (x 0) +
    deriv (fun s ↦ deriv (fun r ↦ u (WithLp.toLp 2 ![x 0, r]) t) s) (x 1) -
    (1 / c ^ 2) * deriv (deriv (fun s ↦ u x s)) t

/-- Full initial-boundary-value specification of `eq:wave_equation_problem` (`L788–795`). -/
def SatisfiesWaveIBVP (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x ∈ waveSpatialDomain, ∀ t ∈ Set.Icc (0 : ℝ) 1, wavePdeResidual c u x t = 0) ∧
  (∀ x ∈ waveSpatialBoundary, ∀ t ∈ Set.Icc (0 : ℝ) 1, u x t = 0) ∧
  (∀ x ∈ waveSpatialDomain, u x 0 = waveInitialProfile μ lam x) ∧
  (∀ x ∈ waveSpatialDomain, deriv (fun t ↦ u x t) 0 = 0)

/-- Spatial boundary transition width `d = λ / 2.5` (`L805`). -/
noncomputable def waveScaleD (lam : ℝ) : ℝ := lam / (5 / 2 : ℝ)

/-- Temporal transition scale `τ = λ / (2.5 c)` (`L805`). -/
noncomputable def waveScaleTau (lam c : ℝ) : ℝ := lam / ((5 / 2 : ℝ) * c)

/-- Literal `[0, 1]²` `tanh` spatial multiplier written in `L802`. -/
noncomputable def waveLiteralMultiplier (d_scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh (x 0 / d_scale) * Real.tanh ((1 - x 0) / d_scale) *
    Real.tanh (x 1 / d_scale) * Real.tanh ((1 - x 1) / d_scale)

/-- Domain-matched `[-1, 1]²` `tanh` spatial multiplier vanishing on `∂([-1, 1]²)`. -/
noncomputable def waveShiftedMultiplier (d_scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh ((1 + x 0) / d_scale) * Real.tanh ((1 - x 0) / d_scale) *
    Real.tanh ((1 + x 1) / d_scale) * Real.tanh ((1 - x 1) / d_scale)

/-- Decaying Gaussian source term `exp(-(1/2) ((0.6 t / τ)² + ‖x - μ‖ / λ)²)` in `L803`. -/
noncomputable def waveSourceDecayTerm (μ : EuclideanSpace ℝ (Fin 2)) (lam τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) ^ 2)

/-- Hard-constrained (2+1)D wave ansatz parameterized by spatial multiplier `mult` (`L802–804`). -/
noncomputable def waveHardAnsatzWith (mult : EuclideanSpace ℝ (Fin 2) → ℝ) {J K : ℕ}
    (μ : EuclideanSpace ℝ (Fin 2)) (lam τ : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin J → Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  mult x * (waveSourceDecayTerm μ lam τ x t +
    Real.tanh (t / τ) ^ 2 * elmAnsatz ω φ a (WithLp.toLp 2 ![x 0, x 1, t]))

/-- Literal hard-constraint wave ansatz exactly as written at `L801–805`. -/
noncomputable def waveLiteralAnsatz {J K : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
    (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (a : Fin J → Fin K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  waveHardAnsatzWith (waveLiteralMultiplier (waveScaleD lam)) μ lam (waveScaleTau lam c) ω φ a x t

/-- Domain-shifted `[-1, 1]²` hard-constraint wave ansatz. -/
noncomputable def waveShiftedAnsatz {J K : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
    (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (a : Fin J → Fin K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  waveHardAnsatzWith (waveShiftedMultiplier (waveScaleD lam)) μ lam (waveScaleTau lam c) ω φ a x t

/-- Affine decomposition in `a`: `waveHardAnsatzWith` splits into an `a`-independent source term
plus an exact `elmFeatureCombination`, preserving quadratic least-squares structure in `a`. -/
theorem waveHardAnsatzWith_eq_source_add_elmFeatureCombination
    (mult : EuclideanSpace ℝ (Fin 2) → ℝ) {J K : ℕ} (μ : EuclideanSpace ℝ (Fin 2)) (lam τ : ℝ)
    (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (a : Fin J → Fin K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let xt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x 0, x 1, t]
    waveHardAnsatzWith mult μ lam τ ω φ a x t = mult x * waveSourceDecayTerm μ lam τ x t +
      elmFeatureCombination (fun j k (z : EuclideanSpace ℝ (Fin 3)) ↦
        mult (WithLp.toLp 2 ![z 0, z 1]) * Real.tanh (z 2 / τ) ^ 2 * (ω j z * φ j k z)) a xt := by
  intro xt
  simp only [waveHardAnsatzWith, mul_add, elmAnsatz_eq_elmFeatureCombination,
    elmFeatureCombination_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    have hxy : (WithLp.toLp 2 ![xt 0, xt 1] : EuclideanSpace ℝ (Fin 2)) = x := by
      ext i; fin_cases i <;> rfl
    have h2 : xt 2 = t := rfl
    rw [hxy, h2]; ring

/-- The shifted `[-1, 1]²` multiplier vanishes on `∂([-1, 1]²)`. -/
theorem waveShiftedMultiplier_eq_zero_on_boundary (d_scale : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ waveSpatialBoundary) :
    waveShiftedMultiplier d_scale x = 0 := by
  rcases hx with ⟨h | h, _⟩ | ⟨_, h | h⟩ <;>
    simp [waveShiftedMultiplier, h, add_neg_cancel, sub_self]

/-- The shifted wave ansatz satisfies the homogeneous Dirichlet boundary condition on
`∂([-1, 1]²) × ℝ`. -/
theorem waveShiftedAnsatz_eq_zero_on_boundary {J K : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    (lam : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin J → Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ waveSpatialBoundary) (t : ℝ) :
    waveShiftedAnsatz c μ lam ω φ a x t = 0 := by
  simp [waveShiftedAnsatz, waveHardAnsatzWith,
    waveShiftedMultiplier_eq_zero_on_boundary _ hx]

private lemma hasDerivAt_tanh_div_sq_zero (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.tanh (t / τ) ^ 2) 0 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / τ) τ⁻¹ 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const τ⁻¹
  have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t / τ)) τ⁻¹ 0 := by
    simpa using hlin.exp
  have he2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t / τ))) (-τ⁻¹) 0 := by
    simpa using hlin.neg.exp
  have hd : HasDerivAt (fun t : ℝ ↦ Real.tanh (t / τ)) τ⁻¹ 0 := by
    have hfn : (fun t : ℝ ↦ Real.tanh (t / τ)) =
        fun t ↦ (Real.exp (t / τ) - Real.exp (-(t / τ))) /
          (Real.exp (t / τ) + Real.exp (-(t / τ))) := by
      funext t; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp
    rw [hfn]
    convert (he1.fun_sub he2).div (he1.fun_add he2) (by norm_num) using 1
    simp [Real.exp_zero]; ring
  simpa [sq] using hd.fun_mul hd

/-- Both literal and shifted wave ansätze satisfy the zero initial velocity condition
`∂_t ũ(x, 0, a) = 0` (`L793`) when the ELM feature combination is differentiable in `t` at `0`. -/
theorem deriv_waveHardAnsatzWith_zero (mult : EuclideanSpace ℝ (Fin 2) → ℝ) {J K : ℕ}
    (μ : EuclideanSpace ℝ (Fin 2)) (lam τ : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin J → Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hDiff : DifferentiableAt ℝ (fun t ↦ elmAnsatz ω φ a (WithLp.toLp 2 ![x 0, x 1, t])) 0) :
    deriv (fun t ↦ waveHardAnsatzWith mult μ lam τ ω φ a x t) 0 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 5 : ℝ) * t / τ) ((3 / 5 : ℝ) / τ) 0 := by
    have hmul := (hasDerivAt_id (0 : ℝ)).const_mul (3 / 5 : ℝ)
    simpa [div_eq_mul_inv, mul_assoc] using hmul.mul_const τ⁻¹
  have h1sq : HasDerivAt (fun t : ℝ ↦ ((3 / 5 : ℝ) * t / τ) ^ 2) 0 0 := by
    simpa [sq] using h1.fun_mul h1
  have hq : HasDerivAt (fun t : ℝ ↦ ((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) 0 0 :=
    h1sq.add_const (‖x - μ‖ / lam)
  have hqsq : HasDerivAt (fun t : ℝ ↦ (((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) ^ 2) 0 0 := by
    simpa [sq] using hq.fun_mul hq
  have hsrc : HasDerivAt (waveSourceDecayTerm μ lam τ x) 0 0 := by
    unfold waveSourceDecayTerm
    simpa using (hqsq.const_mul (-(1 / 2 : ℝ))).exp
  have hprod : HasDerivAt (fun t ↦ Real.tanh (t / τ) ^ 2 *
      elmAnsatz ω φ a (WithLp.toLp 2 ![x 0, x 1, t])) 0 0 := by
    simpa using (hasDerivAt_tanh_div_sq_zero τ).fun_mul hDiff.hasDerivAt
  have hall : HasDerivAt (fun t ↦ waveHardAnsatzWith mult μ lam τ ω φ a x t) 0 0 := by
    unfold waveHardAnsatzWith
    simpa using (hsrc.fun_add hprod).const_mul (mult x)
  exact hall.deriv

/-- Long-time decay (`L805`): for `0 < τ`, the Gaussian source term in `L803` decays to `0` as
`t → +∞`. -/
theorem tendsto_waveSourceDecayTerm_atTop (μ : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun t ↦ waveSourceDecayTerm μ lam τ x t) Filter.atTop (nhds 0) := by
  have hc : 0 < (3 / 5 : ℝ) / τ := div_pos (by norm_num) hτ
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (3 / 5 : ℝ) * t / τ) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.atTop_mul_const hc Filter.tendsto_id).congr fun t ↦ by dsimp; ring
  have h2 : Filter.Tendsto (fun t : ℝ ↦ (((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) ^ 2)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Filter.Tendsto.atTop_add (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp h1)
        tendsto_const_nhds)
  have hhalf : Filter.Tendsto
      (fun t : ℝ ↦ (((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) ^ 2 * (1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) h2
  have h3 : Filter.Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) *
      (((3 / 5 : ℝ) * t / τ) ^ 2 + ‖x - μ‖ / lam) ^ 2) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp hhalf).congr fun t ↦ by dsimp; ring
  exact Real.tendsto_exp_atBot.comp h3

private lemma tanh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh y := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact div_pos hsinh (Real.cosh_pos y)

private lemma tanh_lt_one (y : ℝ) : Real.tanh y < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos y)]
  have h : Real.cosh y - Real.sinh y = Real.exp (-y) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-y)]

/-- **Errata Counterexample 3a (Spatial Dirichlet BC failure of literal `L801–805`)**: on
`Ω = [-1, 1]² × [0, 1]` with `λ > 0` (for any wave speed `c`, including `c = 1, μ = 0`), the point
`x = (-1, 1/2)` lies on `∂([-1, 1]²)`, yet `waveLiteralAnsatz` evaluates to `< 0` at `t = 0` for
every choice of `ω, φ, a`, so `SatisfiesWaveIBVP` fails. -/
theorem waveLiteralAnsatz_boundary_ne_zero_counterexample {J K : ℕ} (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (μ : EuclideanSpace ℝ (Fin 2))
    (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin J → Fin K → ℝ) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (1 / 2 : ℝ)]
    x ∈ waveSpatialBoundary ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      waveLiteralAnsatz c μ lam ω φ a x 0 < 0 ∧
      ¬ SatisfiesWaveIBVP c μ lam (waveLiteralAnsatz c μ lam ω φ a) := by
  intro x
  have hxB : x ∈ waveSpatialBoundary := Or.inl ⟨Or.inl rfl, by norm_num [x]⟩
  have hd : 0 < waveScaleD lam := div_pos hlam (by norm_num)
  have ht1 : Real.tanh ((-1 : ℝ) / waveScaleD lam) < 0 := by
    rw [neg_div, Real.tanh_neg]; exact neg_lt_zero.mpr (tanh_pos_of_pos (div_pos one_pos hd))
  have ht2 : 0 < Real.tanh ((1 - (-1 : ℝ)) / waveScaleD lam) :=
    tanh_pos_of_pos (div_pos (by norm_num) hd)
  have ht3 : 0 < Real.tanh ((1 / 2 : ℝ) / waveScaleD lam) :=
    tanh_pos_of_pos (div_pos (by norm_num) hd)
  have ht4 : 0 < Real.tanh ((1 - (1 / 2 : ℝ)) / waveScaleD lam) :=
    tanh_pos_of_pos (div_pos (by norm_num) hd)
  have hmult_neg : waveLiteralMultiplier (waveScaleD lam) x < 0 := by
    have hx0 : x 0 = -1 := rfl
    have hx1 : x 1 = 1 / 2 := rfl
    unfold waveLiteralMultiplier; rw [hx0, hx1]
    have hp12 : Real.tanh ((-1 : ℝ) / waveScaleD lam) *
        Real.tanh ((1 - (-1 : ℝ)) / waveScaleD lam) < 0 := mul_neg_of_neg_of_pos ht1 ht2
    have hp123 : Real.tanh ((-1 : ℝ) / waveScaleD lam) *
        Real.tanh ((1 - (-1 : ℝ)) / waveScaleD lam) *
        Real.tanh ((1 / 2 : ℝ) / waveScaleD lam) < 0 := mul_neg_of_neg_of_pos hp12 ht3
    exact mul_neg_of_neg_of_pos hp123 ht4
  have hval_neg : waveLiteralAnsatz c μ lam ω φ a x 0 < 0 := by
    simp only [waveLiteralAnsatz, waveHardAnsatzWith, zero_div, Real.tanh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos hmult_neg (Real.exp_pos _)
  refine ⟨hxB, ⟨le_rfl, zero_le_one⟩, hval_neg, fun hIBVP ↦ hval_neg.ne ?_⟩
  exact hIBVP.2.1 x hxB 0 ⟨le_rfl, zero_le_one⟩

/-- **Errata Counterexample 3b (Initial-condition mismatch at `x = μ = 0, t = 0`)**: at the
source center `x = 0 ∈ [-1, 1]²` with `μ = 0` and `λ > 0`, the exact initial condition is
`waveInitialProfile 0 lam 0 = 1`, whereas `waveLiteralAnsatz` evaluates to `0 ≠ 1` and
`waveShiftedAnsatz` evaluates to `tanh(1 / d)^4 < 1`. -/
theorem waveAnsatz_initial_center_counterexample {J K : ℕ} (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ω : Fin J → EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin J → Fin K → ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ waveSpatialDomain ∧
      waveInitialProfile 0 lam 0 = 1 ∧
      waveLiteralAnsatz c 0 lam ω φ a 0 0 = 0 ∧
      waveLiteralAnsatz c 0 lam ω φ a 0 0 ≠ waveInitialProfile 0 lam 0 ∧
      waveShiftedAnsatz c 0 lam ω φ a 0 0 = Real.tanh (1 / waveScaleD lam) ^ 4 ∧
      waveShiftedAnsatz c 0 lam ω φ a 0 0 < waveInitialProfile 0 lam 0 := by
  have hd : 0 < waveScaleD lam := div_pos hlam (by norm_num)
  have h0dom : (0 : EuclideanSpace ℝ (Fin 2)) ∈ waveSpatialDomain := by
    simp [waveSpatialDomain]
  have hlit : waveLiteralAnsatz c 0 lam ω φ a 0 0 = 0 := by
    simp [waveLiteralAnsatz, waveHardAnsatzWith, waveLiteralMultiplier]
  have hshift : waveShiftedAnsatz c 0 lam ω φ a 0 0 = Real.tanh (1 / waveScaleD lam) ^ 4 := by
    simp only [waveShiftedAnsatz, waveHardAnsatzWith, waveShiftedMultiplier, waveSourceDecayTerm,
      PiLp.zero_apply, add_zero, sub_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, norm_zero, mul_zero, Real.exp_zero, Real.tanh_zero, zero_mul]
    ring
  have ht_pos : 0 ≤ Real.tanh (1 / waveScaleD lam) :=
    (tanh_pos_of_pos (div_pos one_pos hd)).le
  have ht_lt : Real.tanh (1 / waveScaleD lam) ^ 4 < 1 := by
    simpa using pow_lt_pow_left₀ (tanh_lt_one (1 / waveScaleD lam)) ht_pos (by decide : 4 ≠ 0)
  exact ⟨h0dom, waveInitialProfile_self 0 lam, hlit, by simp [hlit], hshift,
    by rw [hshift, waveInitialProfile_self]; exact ht_lt⟩

end WaveEquation2Plus1D

/-! ### 2. Section 4.2: Truncated Raised-Cosine Windows (`eq:used_window_function_nd`) -/

section CosineWindowPartitionOfUnity

/-- 1D locally supported squared-cosine window `[1 + cos(π (x - μ) / σ)]²` on `[μ - σ, μ + σ]`
and `0` outside (`eq:used_window_function_nd`, `L829–832`). -/
noncomputable def cosineWindow1D (μ σ x : ℝ) : ℝ :=
  if |x - μ| ≤ σ then (1 + Real.cos (Real.pi * (x - μ) / σ)) ^ 2 else 0

/-- `d`-dimensional tensor-product locally supported squared-cosine window
`ω̂_j(x) = ∏_{i=1}^d [1 + cos(π (x_i - μ_{j_i}) / σ_{j_i})]²` on `∏_i [μ_i - σ_i, μ_i + σ_i]`
(`eq:used_window_function_nd`, `L829–832`). -/
noncomputable def cosineWindowND {d : ℕ} (μ σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, cosineWindow1D (μ i) (σ i) (x i)

theorem cosineWindow1D_nonneg (μ σ x : ℝ) : 0 ≤ cosineWindow1D μ σ x := by
  unfold cosineWindow1D
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem cosineWindowND_nonneg {d : ℕ} (μ σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cosineWindowND μ σ x :=
  Finset.prod_nonneg fun i _ ↦ cosineWindow1D_nonneg (μ i) (σ i) (x i)

/-- `cosineWindow1D` vanishes both on the subdomain boundary `|x - μ| = σ` and in the exterior
`σ < |x - μ|` (`σ > 0`), ensuring continuous cutoff at `μ ± σ`. -/
theorem cosineWindow1D_eq_zero_of_le_abs {μ σ x : ℝ} (hσ : 0 < σ) (hx : σ ≤ |x - μ|) :
    cosineWindow1D μ σ x = 0 := by
  unfold cosineWindow1D
  split_ifs with hle
  · have habs : |x - μ| = σ := le_antisymm hle hx
    rcases abs_eq hσ.le |>.mp habs with hpos | hneg
    · rw [hpos, mul_div_cancel_right₀ _ hσ.ne', Real.cos_pi]; norm_num
    · rw [hneg, mul_neg, neg_div, mul_div_cancel_right₀ _ hσ.ne', Real.cos_neg, Real.cos_pi]
      norm_num
  · rfl

/-- `cosineWindow1D` is strictly positive on the open interval `|x - μ| < σ` (`σ > 0`). -/
theorem cosineWindow1D_pos_of_abs_lt {μ σ x : ℝ} (hσ : 0 < σ) (hx : |x - μ| < σ) :
    0 < cosineWindow1D μ σ x := by
  unfold cosineWindow1D
  simp only [hx.le, ↓reduceIte]
  have hlt_pi : |Real.pi * (x - μ) / σ| < Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hσ, mul_div_assoc]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hσ).mpr hx)
  have hcos_gt : -1 < Real.cos (Real.pi * (x - μ) / σ) := by
    rw [← Real.cos_abs, ← Real.cos_pi]
    exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, hlt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt_pi
  exact sq_pos_of_pos (by linarith)

/-- `cosineWindowND` is strictly positive on the open box `∀ i, |x_i - μ_i| < σ_i`. -/
theorem cosineWindowND_pos_of_abs_lt {d : ℕ} {μ σ : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i : Fin d, 0 < σ i) (hx : ∀ i : Fin d, |x i - μ i| < σ i) :
    0 < cosineWindowND μ σ x :=
  Finset.prod_pos fun i _ ↦ cosineWindow1D_pos_of_abs_lt (hσ i) (hx i)

/-- Center `μ_{j_i} = a_i + (b_i - a_i) j_i / (S - 1)` of `subdomainInterval` (`eq:dd`, `L820`). -/
noncomputable def subdomainCenter (a_i b_i : ℝ) (S : ℕ) (j_i : Fin S) : ℝ :=
  a_i + (b_i - a_i) * (j_i.1 : ℝ) / ((S : ℝ) - 1)

/-- Half-width `σ_{j_i} = (b_i - a_i) (δ / 2) / (S - 1)` of `subdomainInterval` (`eq:dd`). -/
noncomputable def subdomainHalfWidth (a_i b_i δ : ℝ) (S : ℕ) : ℝ :=
  (b_i - a_i) * (δ / 2) / ((S : ℝ) - 1)

/-- `subdomainBox a b δ S j` coincides with `{x | ∀ i, |x_i - μ_{j_i}| ≤ σ_{j_i}}`. -/
theorem mem_subdomainBox_iff_abs_sub_le {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (S : ℕ)
    (j : Fin d → Fin S) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ subdomainBox a b δ S j ↔
      ∀ i : Fin d, |x i - subdomainCenter (a i) (b i) S (j i)| ≤
        subdomainHalfWidth (a i) (b i) δ S := by
  rw [subdomainBox_def, Set.mem_ofPred]
  refine forall_congr' fun i ↦ ?_
  rw [mem_subdomainInterval_iff, subdomainCenter, subdomainHalfWidth, abs_le]
  have hlo : a i + (b i - a i) * ((j i : ℝ) - δ / 2) / ((S : ℝ) - 1) =
      a i + (b i - a i) * (j i : ℝ) / ((S : ℝ) - 1) -
        (b i - a i) * (δ / 2) / ((S : ℝ) - 1) := by ring
  have hhi : a i + (b i - a i) * ((j i : ℝ) + δ / 2) / ((S : ℝ) - 1) =
      a i + (b i - a i) * (j i : ℝ) / ((S : ℝ) - 1) +
        (b i - a i) * (δ / 2) / ((S : ℝ) - 1) := by ring
  rw [hlo, hhi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Local support on `subdomainBox`: `cosineWindowND` vanishes identically outside
`subdomainBox a b δ S j`. -/
theorem cosineWindowND_eq_zero_of_notMem_subdomainBox {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (S : ℕ)
    (j : Fin d → Fin S) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ subdomainBox a b δ S j) :
    cosineWindowND (fun i ↦ subdomainCenter (a i) (b i) S (j i))
      (fun i ↦ subdomainHalfWidth (a i) (b i) δ S) x = 0 := by
  rw [mem_subdomainBox_iff_abs_sub_le] at hx; push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [cosineWindow1D, not_le.mpr hi₀])

/-- For overlap ratio `1 < δ` (`2 ≤ S`, `a_i < b_i`), every point `x` in `∏_i [a_i, b_i]` lies
strictly inside at least one subdomain box `j : Fin d → Fin S`, so the unnormalized cosine window
sum is strictly positive and `normalizeWindowFunctions` forms a valid `[0, 1]`-valued partition of
unity (`eq:used_window_function_nd`, `L828–832`). -/
theorem subdomain_cosineWindow_partition_of_unity {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} {S : ℕ}
    (hab : ∀ i : Fin d, a i < b i) (hS : 2 ≤ S) (hδ : 1 < δ)
    (e : (Fin d → Fin S) ≃ Fin (S ^ d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)) :
    let ωHat : Fin (S ^ d) → EuclideanSpace ℝ (Fin d) → ℝ := fun k y ↦
      let j := e.symm k
      cosineWindowND (fun i ↦ subdomainCenter (a i) (b i) S (j i))
        (fun i ↦ subdomainHalfWidth (a i) (b i) δ S) y
    0 < ∑ k : Fin (S ^ d), ωHat k x ∧
      ∑ k : Fin (S ^ d), normalizeWindowFunctions ωHat k x = 1 ∧
      ∀ k : Fin (S ^ d), 0 ≤ normalizeWindowFunctions ωHat k x ∧
        normalizeWindowFunctions ωHat k x ≤ 1 := by
  intro ωHat
  have hS_pos : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS; linarith
  have hex_coord (i : Fin d) : ∃ j_i : Fin S,
      |x i - subdomainCenter (a i) (b i) S j_i| < subdomainHalfWidth (a i) (b i) δ S := by
    have hbi : 0 < b i - a i := sub_pos.mpr (hab i)
    let t : ℝ := (x i - a i) / (b i - a i) * ((S : ℝ) - 1)
    have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr (hx i).1) hbi.le) hS_pos.le
    have htS : t ≤ (S : ℝ) - 1 := by
      have hdiv : (x i - a i) / (b i - a i) ≤ 1 :=
        (div_le_one hbi).mpr (by linarith [(hx i).2])
      nlinarith
    let m : ℕ := ⌊t + 1 / 2⌋₊
    have hm_le : (m : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
    have hlt_m1 : t + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
    have hm_lt_S : m < S := by
      by_contra hge
      have hScast : (S : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge)
      linarith
    refine ⟨⟨m, hm_lt_S⟩, ?_⟩
    have habs_t : |t - (m : ℝ)| < δ / 2 := by
      rw [abs_lt]; constructor <;> linarith
    have hscale : 0 < (b i - a i) / ((S : ℝ) - 1) := div_pos hbi hS_pos
    have hdiff : x i - subdomainCenter (a i) (b i) S ⟨m, hm_lt_S⟩ =
        ((b i - a i) / ((S : ℝ) - 1)) * (t - (m : ℝ)) := by
      simp only [subdomainCenter, t]; field_simp [hbi.ne', hS_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hscale, subdomainHalfWidth,
      show (b i - a i) * (δ / 2) / ((S : ℝ) - 1) =
        ((b i - a i) / ((S : ℝ) - 1)) * (δ / 2) by ring]
    exact mul_lt_mul_of_pos_left habs_t hscale
  choose j₀ hj₀ using hex_coord
  have hpos_j₀ : 0 < ωHat (e j₀) x := by
    dsimp only [ωHat]; rw [e.symm_apply_apply]
    refine cosineWindowND_pos_of_abs_lt (fun i ↦ ?_) hj₀
    exact div_pos (mul_pos (sub_pos.mpr (hab i)) (by linarith)) hS_pos
  have hnonneg : ∀ k : Fin (S ^ d), 0 ≤ ωHat k x := fun _ ↦ cosineWindowND_nonneg _ _ x
  have hsum_pos : 0 < ∑ k : Fin (S ^ d), ωHat k x :=
    lt_of_lt_of_le hpos_j₀ (Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ (e j₀)))
  exact ⟨hsum_pos, sum_normalizeWindowFunctions ωHat hsum_pos.ne',
    normalizeWindowFunctions_mem_Icc ωHat hnonneg hsum_pos⟩

end CosineWindowPartitionOfUnity

end Papers.arxiv_2506_17626
