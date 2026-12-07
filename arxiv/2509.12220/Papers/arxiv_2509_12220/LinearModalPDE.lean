module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Linear Modal PDE Dynamics, Leap-Frog Energy Conservation, and Fourier Projectors

Formalizes linear periodic heat/wave modal evolution, forced heat integrating-factor dynamics,
pointwise 2D wave PDE and 5-point periodic leap-frog energy conservation and CFL stability, and
orthogonal Fourier low/high-mode projectors for `arXiv:2509.12220` under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section IV (`main.tex:517--535`), Appendix A
  (`main.tex:2787--2842`), and Appendix C (`main.tex:3087--3109`).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators

/-! ## Linear Modal Evolution for Periodic Heat and Wave Equations -/

/-- Modal eigenvalue $-\nu (k_0^2 + k_1^2)$ of the periodic two-dimensional heat generator. -/
@[expose] def heatModalEigenvalue (ν : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  -ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)

/-- Definitional unfolding of `heatModalEigenvalue`. -/
theorem heatModalEigenvalue_def (ν : ℝ) (k : Fin 2 → ℤ) :
    heatModalEigenvalue ν k = -ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) := by rfl

/-- Characteristic diffusive relaxation time scale $(\nu (k_0^2 + k_1^2))^{-1}$ of mode $k$. -/
@[expose] noncomputable def heatModalTimeScale (ν : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  (ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹

/-- Definitional unfolding of `heatModalTimeScale`. -/
theorem heatModalTimeScale_def (ν : ℝ) (k : Fin 2 → ℤ) :
    heatModalTimeScale ν k = (ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹ := by rfl

/-- Cutoff diffusive relaxation time scale $(\nu k_c^2)^{-1}$ at radial wavenumber $k_c$. -/
@[expose] noncomputable def heatCutoffTimeScale (ν k_c : ℝ) : ℝ := (ν * k_c ^ 2)⁻¹

/-- Definitional unfolding of `heatCutoffTimeScale`. -/
theorem heatCutoffTimeScale_def (ν k_c : ℝ) :
    heatCutoffTimeScale ν k_c = (ν * k_c ^ 2)⁻¹ := by rfl

/-- Exact amplitude evolution of an unforced heat Fourier mode under $e^{\lambda_k t}$. -/
theorem heatModalEvolution_norm (ν t : ℝ) (k : Fin 2 → ℤ) (u₀ : ℂ) :
    ‖Complex.exp ((heatModalEigenvalue ν k * t : ℝ) : ℂ) * u₀‖ =
      Real.exp (-ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * t) * ‖u₀‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal, heatModalEigenvalue]

/-- Unforced heat modal evolution is non-expansive for nonnegative viscosity and time. -/
theorem heatModalEvolution_nonexpansive {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (k : Fin 2 → ℤ) (u₀ : ℂ) :
    ‖Complex.exp ((heatModalEigenvalue ν k * t : ℝ) : ℂ) * u₀‖ ≤ ‖u₀‖ := by
  rw [heatModalEvolution_norm]
  have hprod : 0 ≤ ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * t := by positivity
  exact mul_le_of_le_one_left (norm_nonneg u₀) (Real.exp_le_one_iff.mpr (by linarith))

/-- High-frequency heat modes above a cutoff $k_c$ decay at least as fast as $e^{-\nu k_c^2 t}$. -/
theorem heatModalEvolution_highMode_decay {ν t k_c : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {k : Fin 2 → ℤ} (hk : k_c ^ 2 ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) (u₀ : ℂ) :
    ‖Complex.exp ((heatModalEigenvalue ν k * t : ℝ) : ℂ) * u₀‖ ≤
      Real.exp (-ν * k_c ^ 2 * t) * ‖u₀‖ := by
  rw [heatModalEvolution_norm]
  have hle : -ν * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * t ≤ -ν * k_c ^ 2 * t := by
    nlinarith [mul_nonneg hν ht]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (norm_nonneg u₀)

private theorem normSq_fin2_pos {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  by_contra hle
  have h0 : (k 0 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have h1 : (k 1 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  refine hk (funext fun i ↦ ?_); fin_cases i <;> exact Int.cast_eq_zero.mp ‹_›

/-- Strict positivity of the diffusive relaxation time scale on every nonzero wavenumber. -/
theorem heatModalTimeScale_pos {ν : ℝ} (hν : 0 < ν) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < heatModalTimeScale ν k := by
  have hk_pos : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := normSq_fin2_pos hk
  rw [heatModalTimeScale]; positivity

/-- Wavenumbers strictly above the cutoff $k_c$ relax strictly faster than $(\nu k_c^2)^{-1}$. -/
theorem heatModalTimeScale_lt_of_cutoff (ν k_c : ℝ) (hν : 0 < ν) (hk_c : 0 < k_c)
    {k : Fin 2 → ℤ} (hk : k_c ^ 2 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) :
    heatModalTimeScale ν k < heatCutoffTimeScale ν k_c := by
  rw [heatModalTimeScale_def, heatCutoffTimeScale_def]
  exact inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_left hk hν)

/-- Modes with strictly larger squared Euclidean norm relax strictly faster than $k_c$. -/
theorem heatModalTimeScale_lt_of_normSq_lt {ν : ℝ} (hν : 0 < ν) {k_c k : Fin 2 → ℤ}
    (hkc : k_c ≠ 0) (hk : (k_c 0 : ℝ) ^ 2 + (k_c 1 : ℝ) ^ 2 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) :
    heatModalTimeScale ν k < heatModalTimeScale ν k_c := by
  have hkc_pos : 0 < (k_c 0 : ℝ) ^ 2 + (k_c 1 : ℝ) ^ 2 := normSq_fin2_pos hkc
  rw [heatModalTimeScale_def, heatModalTimeScale_def]
  exact inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_left hk hν)

/-- Dispersion eigenvalue $\pm i c |k|$ of the periodic two-dimensional wave equation. -/
@[expose] noncomputable def waveModalEigenvalue (c : ℝ) (sgn : Bool) (k : Fin 2 → ℤ) : ℂ :=
  (if sgn then (1 : ℂ) else -1) * Complex.I * (c : ℂ) *
    (Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) : ℂ)

/-- Definitional unfolding of `waveModalEigenvalue`. -/
theorem waveModalEigenvalue_def (c : ℝ) (sgn : Bool) (k : Fin 2 → ℤ) :
    waveModalEigenvalue c sgn k =
      (if sgn then (1 : ℂ) else -1) * Complex.I * (c : ℂ) *
        (Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) : ℂ) := by rfl

/-- Exact amplitude conservation for each dispersive mode of the two-dimensional wave equation. -/
theorem waveModalEvolution_norm (c t : ℝ) (sgn : Bool) (k : Fin 2 → ℤ) (u₀ : ℂ) :
    ‖Complex.exp (waveModalEigenvalue c sgn k * (t : ℂ)) * u₀‖ = ‖u₀‖ := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (waveModalEigenvalue c sgn k * (t : ℂ)).re = 0 := by
    cases sgn <;> simp [waveModalEigenvalue]
  rw [hre, Real.exp_zero, one_mul]

/-! ## Forced Heat Integrating-Factor Dynamics -/

/-- Exponential integrator basis function $\varphi_1(z) = (e^z - 1)/z$ with $\varphi_1(0) = 1$. -/
@[expose] noncomputable def heatPhi1 (z : ℂ) : ℂ := if z = 0 then 1 else (Complex.exp z - 1) / z

/-- Definitional unfolding of `heatPhi1`. -/
theorem heatPhi1_def (z : ℂ) :
    heatPhi1 z = if z = 0 then 1 else (Complex.exp z - 1) / z := by rfl

/-- Exact integrating-factor update
$\widehat{u}(\Delta t) = e^{\lambda_k \Delta t} \widehat{u}_0 +
\alpha \Delta t\,\varphi_1(\lambda_k \Delta t)\,\widehat{f}$
for a forced periodic heat mode $\partial_t \widehat{u}_k = \lambda_k \widehat{u}_k +
\alpha \widehat{f}_k$. -/
@[expose] noncomputable def heatIntegratingFactorStep (lam α : ℝ) (f_hat u_hat : ℂ)
    (dt : ℝ) : ℂ :=
  Complex.exp ((lam * dt : ℝ) : ℂ) * u_hat +
    (α * dt : ℂ) * heatPhi1 ((lam * dt : ℝ) : ℂ) * f_hat

/-- Definitional unfolding of `heatIntegratingFactorStep`. -/
theorem heatIntegratingFactorStep_def (lam α : ℝ) (f_hat u_hat : ℂ) (dt : ℝ) :
    heatIntegratingFactorStep lam α f_hat u_hat dt =
      Complex.exp ((lam * dt : ℝ) : ℂ) * u_hat +
        (α * dt : ℂ) * heatPhi1 ((lam * dt : ℝ) : ℂ) * f_hat := by rfl

private theorem heatIntegratingFactorStep_zero (α : ℝ) (f_hat u_hat : ℂ) (dt : ℝ) :
    heatIntegratingFactorStep 0 α f_hat u_hat dt = u_hat + (α * dt : ℂ) * f_hat := by
  simp [heatIntegratingFactorStep, heatPhi1]

/-- Closed-form integrating-factor formula for $\lambda_k \ne 0$. -/
theorem heatIntegratingFactorStep_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ)
    (f_hat u_hat : ℂ) (dt : ℝ) :
    heatIntegratingFactorStep lam α f_hat u_hat dt =
      Complex.exp ((lam * dt : ℝ) : ℂ) * u_hat +
        (α / lam : ℂ) * (Complex.exp ((lam * dt : ℝ) : ℂ) - 1) * f_hat := by
  rw [heatIntegratingFactorStep]
  by_cases hdt : dt = 0
  · subst hdt; simp [heatPhi1]
  · have hz : ((lam * dt : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hlam hdt)
    rw [heatPhi1, ite_eq_right_iff.mpr fun h ↦ absurd h hz]; push_cast; field_simp [hlam, hdt]

/-- Exact modal ODE $\frac{d}{dt}\widehat{u}_k(t) = \lambda_k \widehat{u}_k(t) +
\alpha \widehat{f}_k$ satisfied by `heatIntegratingFactorStep` for all
$\lambda_k \in \mathbb{R}$. -/
theorem hasDerivAt_heatForcedMode (lam α : ℝ) (f_hat u₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ heatIntegratingFactorStep lam α f_hat u₀ s)
      ((lam : ℂ) * heatIntegratingFactorStep lam α f_hat u₀ t + (α : ℂ) * f_hat) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : (fun s : ℝ ↦ heatIntegratingFactorStep 0 α f_hat u₀ s) =
        fun s : ℝ ↦ u₀ + (α : ℂ) * (s : ℂ) * f_hat := by
      ext s; rw [heatIntegratingFactorStep_zero]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ u₀ + (α : ℂ) * (s : ℂ) * f_hat)
        (0 + (α : ℂ) * 1 * f_hat) t :=
      (hasDerivAt_const t u₀).add (((hasDerivAt_id t).ofReal_comp.const_mul (α : ℂ)).mul_const _)
    convert hd using 1; simp
  · have hfun : (fun s : ℝ ↦ heatIntegratingFactorStep lam α f_hat u₀ s) =
        fun s : ℝ ↦ Complex.exp ((lam : ℂ) * (s : ℂ)) * u₀ +
          (α / lam : ℂ) * (Complex.exp ((lam : ℂ) * (s : ℂ)) - 1) * f_hat := by
      ext s; rw [heatIntegratingFactorStep_eq_of_ne_zero hlam]; push_cast; rfl
    rw [hfun, heatIntegratingFactorStep_eq_of_ne_zero hlam]
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((lam : ℂ) * (s : ℂ)))
        (Complex.exp ((lam : ℂ) * (t : ℂ)) * ((lam : ℂ) * 1)) t :=
      ((hasDerivAt_id t).ofReal_comp.const_mul (lam : ℂ)).cexp
    convert (hexp.mul_const u₀).add
      (((hexp.sub_const 1).const_mul (α / lam : ℂ)).mul_const f_hat) using 1
    have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    push_cast; field_simp [hlamc]; ring

/-- Exact semigroup composition property of `heatIntegratingFactorStep` under $t_1 + t_2$. -/
theorem heatIntegratingFactorStep_add (lam α : ℝ) (f_hat u₀ : ℂ) (t₁ t₂ : ℝ) :
    heatIntegratingFactorStep lam α f_hat u₀ (t₁ + t₂) =
      heatIntegratingFactorStep lam α f_hat
        (heatIntegratingFactorStep lam α f_hat u₀ t₂) t₁ := by
  by_cases hlam : lam = 0
  · subst hlam; simp only [heatIntegratingFactorStep_zero]; push_cast; ring
  · simp only [heatIntegratingFactorStep_eq_of_ne_zero hlam]
    have hexp : Complex.exp ((lam * (t₁ + t₂) : ℝ) : ℂ) =
        Complex.exp ((lam * t₁ : ℝ) : ℂ) * Complex.exp ((lam * t₂ : ℝ) : ℂ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring

/-! ## Two-Dimensional Periodic Wave PDE and Explicit Leap-Frog Scheme -/

/-- Standing real periodic wave mode
$u(t, x, y) = \cos(2\pi (k_0 x + k_1 y)) \cos(2\pi c |k| t)$ on $[0, 1]^2$. -/
@[expose] noncomputable def evalWaveMode2D (c : ℝ) (k : Fin 2 → ℤ) (t x y : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ((k 0 : ℝ) * x + (k 1 : ℝ) * y)) *
    Real.cos (2 * Real.pi * c * Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * t)

/-- Definitional unfolding of `evalWaveMode2D`. -/
theorem evalWaveMode2D_def (c : ℝ) (k : Fin 2 → ℤ) (t x y : ℝ) :
    evalWaveMode2D c k t x y =
      Real.cos (2 * Real.pi * ((k 0 : ℝ) * x + (k 1 : ℝ) * y)) *
        Real.cos (2 * Real.pi * c * Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * t) := by rfl

private theorem deriv2_const_mul_cos_linear (A ω φ z : ℝ) :
    deriv (fun z' ↦ deriv (fun s ↦ A * Real.cos (ω * s + φ)) z') z =
      -A * ω ^ 2 * Real.cos (ω * z + φ) := by
  have h1 : ∀ z' : ℝ,
      deriv (fun s ↦ A * Real.cos (ω * s + φ)) z' = -A * ω * Real.sin (ω * z' + φ) := fun z' ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + φ) (ω * 1) z' :=
      ((hasDerivAt_id z').const_mul ω).add_const φ
    have hd : HasDerivAt (fun s ↦ A * Real.cos (ω * s + φ))
        (-A * ω * Real.sin (ω * z' + φ)) z' := by
      convert (hlin.cos).const_mul A using 1; ring
    exact hd.deriv
  simp_rw [h1]
  have hlin : HasDerivAt (fun z' : ℝ ↦ ω * z' + φ) (ω * 1) z :=
    ((hasDerivAt_id z).const_mul ω).add_const φ
  have hd : HasDerivAt (fun z' ↦ -A * ω * Real.sin (ω * z' + φ))
      (-A * ω ^ 2 * Real.cos (ω * z + φ)) z := by
    convert (hlin.sin).const_mul (-A * ω) using 1; ring
  exact hd.deriv

/-- Pointwise satisfaction of the 2D linear wave PDE
$\partial_{tt} u = c^2 (\partial_{xx} u + \partial_{yy} u)$ by `evalWaveMode2D` on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem waveMode2D_pde_eq (c : ℝ) (k : Fin 2 → ℤ) (t x y : ℝ) :
    deriv (fun t' ↦ deriv (fun s ↦ evalWaveMode2D c k s x y) t') t =
      c ^ 2 * (deriv (fun x' ↦ deriv (fun u ↦ evalWaveMode2D c k t u y) x') x +
        deriv (fun y' ↦ deriv (fun v ↦ evalWaveMode2D c k t x v) y') y) := by
  set θ : ℝ := 2 * Real.pi * ((k 0 : ℝ) * x + (k 1 : ℝ) * y)
  set ω : ℝ := 2 * Real.pi * c * Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)
  have ht_eq : (fun s ↦ evalWaveMode2D c k s x y) =
      fun s ↦ Real.cos θ * Real.cos (ω * s + 0) := by ext s; simp [evalWaveMode2D, θ, ω]
  have hx_eq : (fun u ↦ evalWaveMode2D c k t u y) = fun u ↦ Real.cos (ω * t) *
      Real.cos ((2 * Real.pi * (k 0 : ℝ)) * u + 2 * Real.pi * (k 1 : ℝ) * y) := by
    ext u; simp only [evalWaveMode2D, ω]; ring_nf
  have hy_eq : (fun v ↦ evalWaveMode2D c k t x v) = fun v ↦ Real.cos (ω * t) *
      Real.cos ((2 * Real.pi * (k 1 : ℝ)) * v + 2 * Real.pi * (k 0 : ℝ) * x) := by
    ext v; simp only [evalWaveMode2D, ω]; ring_nf
  rw [ht_eq, deriv2_const_mul_cos_linear, hx_eq, deriv2_const_mul_cos_linear,
    hy_eq, deriv2_const_mul_cos_linear]
  have hωsq : ω ^ 2 = 4 * Real.pi ^ 2 * c ^ 2 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) := by
    dsimp [ω]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hθx : 2 * Real.pi * (k 0 : ℝ) * x + 2 * Real.pi * (k 1 : ℝ) * y = θ := by dsimp [θ]; ring
  have hθy : 2 * Real.pi * (k 1 : ℝ) * y + 2 * Real.pi * (k 0 : ℝ) * x = θ := by dsimp [θ]; ring
  rw [add_zero, hθx, hθy, hωsq]; ring

private def finSuccMod {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩
private def finPredMod {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ i.pos⟩

private theorem sum_finSuccMod {N : ℕ} (g : Fin N → ℝ) :
    (∑ i : Fin N, g (finSuccMod i)) = ∑ i : Fin N, g i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have h : ∀ i : Fin N, finSuccMod i = i + 1 := fun i ↦ by
      ext; simp [finSuccMod, Fin.val_add, Nat.add_mod_mod]
    simp_rw [h]; exact Equiv.sum_comp (Equiv.addRight (1 : Fin N)) g

private theorem finPredMod_finSuccMod {N : ℕ} (i : Fin N) : finPredMod (finSuccMod i) = i := by
  have hN : 0 < N := i.pos
  rcases Nat.eq_or_lt_of_le hN with h1 | h2
  · subst h1; fin_cases i; rfl
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hs : finSuccMod i = i + 1 := by ext; simp [finSuccMod, Fin.val_add, Nat.add_mod_mod]
    have hp : ∀ k : Fin N, finPredMod k = k - 1 := fun k ↦ by
      ext; simp only [finPredMod, Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt h2]; congr 1; omega
    rw [hp, hs, add_sub_cancel_right]

private theorem sum_by_parts_1d {N : ℕ} (v u : Fin N → ℝ) :
    (∑ i : Fin N, v i * (u (finSuccMod i) - 2 * u i + u (finPredMod i))) =
      - ∑ i : Fin N, (v (finSuccMod i) - v i) * (u (finSuccMod i) - u i) := by
  have h1 : (∑ i : Fin N, v i * u (finPredMod i)) = ∑ i : Fin N, v (finSuccMod i) * u i := by
    rw [← sum_finSuccMod (fun i ↦ v i * u (finPredMod i))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [finPredMod_finSuccMod]
  have h2 : (∑ i : Fin N, v (finSuccMod i) * u (finSuccMod i)) = ∑ i : Fin N, v i * u i :=
    sum_finSuccMod fun i ↦ v i * u i
  have hexpL : ∀ i : Fin N, v i * (u (finSuccMod i) - 2 * u i + u (finPredMod i)) =
      v i * u (finSuccMod i) - 2 * (v i * u i) + v i * u (finPredMod i) := fun _ ↦ by ring
  have hexpR : ∀ i : Fin N, (v (finSuccMod i) - v i) * (u (finSuccMod i) - u i) =
      v (finSuccMod i) * u (finSuccMod i) - v (finSuccMod i) * u i -
        v i * u (finSuccMod i) + v i * u i := fun _ ↦ by ring
  simp_rw [hexpL, hexpR, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

private theorem sum_diff_sq_le_1d {N : ℕ} (w : Fin N → ℝ) :
    (∑ i : Fin N, (w (finSuccMod i) - w i) ^ 2) ≤ 4 * ∑ i : Fin N, w i ^ 2 := by
  calc
    (∑ i : Fin N, (w (finSuccMod i) - w i) ^ 2)
        ≤ ∑ i : Fin N, (2 * w (finSuccMod i) ^ 2 + 2 * w i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (w (finSuccMod i) + w i)]
    _ = 4 * ∑ i : Fin N, w i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_finSuccMod fun i ↦ w i ^ 2]; ring

/-- Two-dimensional periodic 5-point finite-difference Laplacian
$(\Delta_h u)_{i,j} = (u_{i+1,j} + u_{i-1,j} + u_{i,j+1} + u_{i,j-1} - 4 u_{i,j}) / h^2$
on `Fin N_x → Fin N_y → ℝ`. -/
@[expose] noncomputable def discreteLaplacian2D {N_x N_y : ℕ} (h : ℝ)
    (u : Fin N_x → Fin N_y → ℝ) (i : Fin N_x) (j : Fin N_y) : ℝ :=
  (u ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j +
    u ⟨(i.val + N_x - 1) % N_x, Nat.mod_lt _ i.pos⟩ j +
    u i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ +
    u i ⟨(j.val + N_y - 1) % N_y, Nat.mod_lt _ j.pos⟩ - 4 * u i j) / h ^ 2

/-- Definitional unfolding of `discreteLaplacian2D`. -/
theorem discreteLaplacian2D_def {N_x N_y : ℕ} (h : ℝ)
    (u : Fin N_x → Fin N_y → ℝ) (i : Fin N_x) (j : Fin N_y) :
    discreteLaplacian2D h u i j =
      (u ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j +
        u ⟨(i.val + N_x - 1) % N_x, Nat.mod_lt _ i.pos⟩ j +
        u i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ +
        u i ⟨(j.val + N_y - 1) % N_y, Nat.mod_lt _ j.pos⟩ - 4 * u i j) / h ^ 2 := by rfl

private theorem sum_mul_discreteLaplacian2D {N_x N_y : ℕ} (h : ℝ)
    (v u : Fin N_x → Fin N_y → ℝ) :
    (∑ i : Fin N_x, ∑ j : Fin N_y, v i j * discreteLaplacian2D h u i j) =
      -(1 / h ^ 2) * ∑ i : Fin N_x, ∑ j : Fin N_y,
        ((v (finSuccMod i) j - v i j) * (u (finSuccMod i) j - u i j) +
          (v i (finSuccMod j) - v i j) * (u i (finSuccMod j) - u i j)) := by
  have hpt : ∀ i j, v i j * discreteLaplacian2D h u i j =
      (1 / h ^ 2) * (v i j * (u (finSuccMod i) j - 2 * u i j + u (finPredMod i) j) +
        v i j * (u i (finSuccMod j) - 2 * u i j + u i (finPredMod j))) := fun i j ↦ by
    change v i j * ((u (finSuccMod i) j + u (finPredMod i) j +
      u i (finSuccMod j) + u i (finPredMod j) - 4 * u i j) / h ^ 2) = _; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hx : (∑ i : Fin N_x, ∑ j : Fin N_y,
      v i j * (u (finSuccMod i) j - 2 * u i j + u (finPredMod i) j)) =
      - ∑ i : Fin N_x, ∑ j : Fin N_y,
        (v (finSuccMod i) j - v i j) * (u (finSuccMod i) j - u i j) := by
    rw [Finset.sum_comm]
    have hinner : (∑ j : Fin N_y, ∑ i : Fin N_x,
        v i j * (u (finSuccMod i) j - 2 * u i j + u (finPredMod i) j)) =
        ∑ j : Fin N_y, - ∑ i : Fin N_x,
          (v (finSuccMod i) j - v i j) * (u (finSuccMod i) j - u i j) :=
      Finset.sum_congr rfl fun j _ ↦ sum_by_parts_1d (fun i ↦ v i j) (fun i ↦ u i j)
    rw [hinner, Finset.sum_neg_distrib, Finset.sum_comm]
  have hy : (∑ i : Fin N_x, ∑ j : Fin N_y,
      v i j * (u i (finSuccMod j) - 2 * u i j + u i (finPredMod j))) =
      - ∑ i : Fin N_x, ∑ j : Fin N_y,
        (v i (finSuccMod j) - v i j) * (u i (finSuccMod j) - u i j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_by_parts_1d (v i) (u i)
  rw [hx, hy]; ring

/-- Explicit second-order leap-frog update
$u^{n+1}_{i,j} = 2 u^n_{i,j} - u^{n-1}_{i,j} + (c \, \Delta t)^2 (\Delta_h u^n)_{i,j}$
for the 2D periodic wave equation $\partial_{tt} u = c^2 \Delta u$. -/
@[expose] noncomputable def waveLeapfrogStep2D {N_x N_y : ℕ} (c dt h : ℝ)
    (u_curr u_prev : Fin N_x → Fin N_y → ℝ) (i : Fin N_x) (j : Fin N_y) : ℝ :=
  2 * u_curr i j - u_prev i j + (c * dt) ^ 2 * discreteLaplacian2D h u_curr i j

/-- Definitional unfolding of `waveLeapfrogStep2D`. -/
theorem waveLeapfrogStep2D_def {N_x N_y : ℕ} (c dt h : ℝ) (u_curr u_prev : Fin N_x → Fin N_y → ℝ)
    (i : Fin N_x) (j : Fin N_y) : waveLeapfrogStep2D c dt h u_curr u_prev i j =
      2 * u_curr i j - u_prev i j + (c * dt) ^ 2 * discreteLaplacian2D h u_curr i j := by rfl

/-- Symplectic discrete two-level leap-frog energy
$\mathcal{E}(u^{n+1}, u^n) = \frac{1}{2} \sum_{i,j} (u^{n+1}_{i,j} - u^n_{i,j})^2 +
\frac{1}{2} \left(\frac{c\,\Delta t}{h}\right)^2 \sum_{i,j} \big(
(u^{n+1}_{i+1,j} - u^{n+1}_{i,j})(u^n_{i+1,j} - u^n_{i,j}) +
(u^{n+1}_{i,j+1} - u^{n+1}_{i,j})(u^n_{i,j+1} - u^n_{i,j}) \big)$. -/
@[expose] noncomputable def waveLeapfrogEnergy2D {N_x N_y : ℕ} (c dt h : ℝ)
    (u_next u_curr : Fin N_x → Fin N_y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin N_x, ∑ j : Fin N_y, (u_next i j - u_curr i j) ^ 2) +
    (c * dt / h) ^ 2 * ∑ i : Fin N_x, ∑ j : Fin N_y,
      ((u_next ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_next i j) *
          (u_curr ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_curr i j) +
        (u_next i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_next i j) *
          (u_curr i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_curr i j)))

/-- Definitional unfolding of `waveLeapfrogEnergy2D`. -/
theorem waveLeapfrogEnergy2D_def {N_x N_y : ℕ} (c dt h : ℝ)
    (u_next u_curr : Fin N_x → Fin N_y → ℝ) : waveLeapfrogEnergy2D c dt h u_next u_curr =
      (1 / 2 : ℝ) * ((∑ i : Fin N_x, ∑ j : Fin N_y, (u_next i j - u_curr i j) ^ 2) +
        (c * dt / h) ^ 2 * ∑ i : Fin N_x, ∑ j : Fin N_y,
          ((u_next ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_next i j) *
              (u_curr ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_curr i j) +
            (u_next i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_next i j) *
              (u_curr i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_curr i j))) := by rfl

/-- Exact discrete energy conservation
$\mathcal{E}(u^{n+1}, u^n) = \mathcal{E}(u^n, u^{n-1})$ along `waveLeapfrogStep2D` for $h \ne 0$. -/
theorem waveLeapfrogEnergy2D_conserved {N_x N_y : ℕ} (c dt h : ℝ) (hh : h ≠ 0)
    (u_curr u_prev : Fin N_x → Fin N_y → ℝ) :
    waveLeapfrogEnergy2D c dt h (waveLeapfrogStep2D c dt h u_curr u_prev) u_curr =
      waveLeapfrogEnergy2D c dt h u_curr u_prev := by
  set u_next := waveLeapfrogStep2D c dt h u_curr u_prev
  let dx : (Fin N_x → Fin N_y → ℝ) → Fin N_x → Fin N_y → ℝ := fun u i j ↦ u (finSuccMod i) j - u i j
  let dy : (Fin N_x → Fin N_y → ℝ) → Fin N_x → Fin N_y → ℝ := fun u i j ↦ u i (finSuccMod j) - u i j
  have hdiff : ∀ i j, (u_next i j - u_curr i j) ^ 2 - (u_curr i j - u_prev i j) ^ 2 =
      (c * dt) ^ 2 * ((u_next i j - u_prev i j) * discreteLaplacian2D h u_curr i j) := by
    intro i j
    have hstep : u_next i j - u_curr i j - (u_curr i j - u_prev i j) =
        (c * dt) ^ 2 * discreteLaplacian2D h u_curr i j := by
      dsimp [u_next, waveLeapfrogStep2D]; ring
    calc
      (u_next i j - u_curr i j) ^ 2 - (u_curr i j - u_prev i j) ^ 2
          = ((u_next i j - u_curr i j) - (u_curr i j - u_prev i j)) *
              ((u_next i j - u_curr i j) + (u_curr i j - u_prev i j)) := by ring
      _ = (c * dt) ^ 2 * ((u_next i j - u_prev i j) * discreteLaplacian2D h u_curr i j) := by
            rw [hstep]; ring
  have hkin : (∑ i, ∑ j, (u_next i j - u_curr i j) ^ 2) -
      (∑ i, ∑ j, (u_curr i j - u_prev i j) ^ 2) =
      -(c * dt / h) ^ 2 * ∑ i, ∑ j, ((dx u_next i j - dx u_prev i j) * dx u_curr i j +
        (dy u_next i j - dy u_prev i j) * dy u_curr i j) := by
    simp_rw [← Finset.sum_sub_distrib, hdiff, ← Finset.mul_sum,
      sum_mul_discreteLaplacian2D h (fun i j ↦ u_next i j - u_prev i j) u_curr]
    have hexp : ∀ i j, ((u_next (finSuccMod i) j - u_prev (finSuccMod i) j -
          (u_next i j - u_prev i j)) * (u_curr (finSuccMod i) j - u_curr i j) +
        (u_next i (finSuccMod j) - u_prev i (finSuccMod j) -
          (u_next i j - u_prev i j)) * (u_curr i (finSuccMod j) - u_curr i j)) =
        ((dx u_next i j - dx u_prev i j) * dx u_curr i j +
          (dy u_next i j - dy u_prev i j) * dy u_curr i j) := fun _ _ ↦ by dsimp [dx, dy]; ring
    simp_rw [hexp]; field_simp [hh]
  have hpot : (∑ i, ∑ j, (dx u_next i j * dx u_curr i j + dy u_next i j * dy u_curr i j)) -
      (∑ i, ∑ j, (dx u_curr i j * dx u_prev i j + dy u_curr i j * dy u_prev i j)) =
      ∑ i, ∑ j, ((dx u_next i j - dx u_prev i j) * dx u_curr i j +
        (dy u_next i j - dy u_prev i j) * dy u_curr i j) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change (1 / 2 : ℝ) * ((∑ i, ∑ j, (u_next i j - u_curr i j) ^ 2) + (c * dt / h) ^ 2 *
    ∑ i, ∑ j, (dx u_next i j * dx u_curr i j + dy u_next i j * dy u_curr i j)) =
    (1 / 2 : ℝ) * ((∑ i, ∑ j, (u_curr i j - u_prev i j) ^ 2) + (c * dt / h) ^ 2 *
      ∑ i, ∑ j, (dx u_curr i j * dx u_prev i j + dy u_curr i j * dy u_prev i j))
  rw [sub_eq_iff_eq_add.mp hkin, sub_eq_iff_eq_add.mp hpot]; ring

private theorem sum_grad_sq_le_2d {N_x N_y : ℕ} (w : Fin N_x → Fin N_y → ℝ) :
    (∑ i : Fin N_x, ∑ j : Fin N_y,
      ((w (finSuccMod i) j - w i j) ^ 2 + (w i (finSuccMod j) - w i j) ^ 2)) ≤
      8 * ∑ i : Fin N_x, ∑ j : Fin N_y, w i j ^ 2 := by
  have hsplit : (∑ i : Fin N_x, ∑ j : Fin N_y,
      ((w (finSuccMod i) j - w i j) ^ 2 + (w i (finSuccMod j) - w i j) ^ 2)) =
      (∑ i : Fin N_x, ∑ j : Fin N_y, (w (finSuccMod i) j - w i j) ^ 2) +
        (∑ i : Fin N_x, ∑ j : Fin N_y, (w i (finSuccMod j) - w i j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
  have hx : (∑ i : Fin N_x, ∑ j : Fin N_y, (w (finSuccMod i) j - w i j) ^ 2) ≤
      4 * ∑ i : Fin N_x, ∑ j : Fin N_y, w i j ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ w i j ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ sum_diff_sq_le_1d fun i ↦ w i j
  have hy : (∑ i : Fin N_x, ∑ j : Fin N_y, (w i (finSuccMod j) - w i j) ^ 2) ≤
      4 * ∑ i : Fin N_x, ∑ j : Fin N_y, w i j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ sum_diff_sq_le_1d (w i)
  linarith [hsplit, hx, hy]

/-- Nonnegativity of `waveLeapfrogEnergy2D` under the two-dimensional CFL condition
$\frac{c\,\Delta t}{h} \sqrt{2} \le 1$ ($c, \Delta t \ge 0$, $h > 0$). -/
theorem waveLeapfrogEnergy2D_nonneg_of_cfl {N_x N_y : ℕ} (c dt h : ℝ)
    (hc : 0 ≤ c) (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : c * dt / h * Real.sqrt 2 ≤ 1)
    (u_next u_curr : Fin N_x → Fin N_y → ℝ) :
    0 ≤ waveLeapfrogEnergy2D c dt h u_next u_curr := by
  have hnonneg : 0 ≤ c * dt / h * Real.sqrt 2 := by positivity
  have hpow := pow_le_pow_left₀ hnonneg hcfl 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), one_pow] at hpow
  let w : Fin N_x → Fin N_y → ℝ := fun i j ↦ u_next i j - u_curr i j
  let s : Fin N_x → Fin N_y → ℝ := fun i j ↦ u_next i j + u_curr i j
  have hprod : ∀ i j,
      ((u_next ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_next i j) *
          (u_curr ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_curr i j) +
        (u_next i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_next i j) *
          (u_curr i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_curr i j)) =
        (1 / 4 : ℝ) * ((s (finSuccMod i) j - s i j) ^ 2 + (s i (finSuccMod j) - s i j) ^ 2) -
          (1 / 4 : ℝ) * ((w (finSuccMod i) j - w i j) ^ 2 + (w i (finSuccMod j) - w i j) ^ 2) :=
    fun _ _ ↦ by dsimp [w, s, finSuccMod]; ring
  set W : ℝ := ∑ i : Fin N_x, ∑ j : Fin N_y, w i j ^ 2
  set GS : ℝ := ∑ i : Fin N_x, ∑ j : Fin N_y,
    ((s (finSuccMod i) j - s i j) ^ 2 + (s i (finSuccMod j) - s i j) ^ 2)
  set GW : ℝ := ∑ i : Fin N_x, ∑ j : Fin N_y,
    ((w (finSuccMod i) j - w i j) ^ 2 + (w i (finSuccMod j) - w i j) ^ 2)
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hGS_nonneg : 0 ≤ GS := by positivity
  have hGW_le : GW ≤ 8 * W := sum_grad_sq_le_2d w
  have hlam_nonneg : 0 ≤ (c * dt / h) ^ 2 := sq_nonneg _
  have hsum : (∑ i : Fin N_x, ∑ j : Fin N_y,
      ((u_next ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_next i j) *
          (u_curr ⟨(i.val + 1) % N_x, Nat.mod_lt _ i.pos⟩ j - u_curr i j) +
        (u_next i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_next i j) *
          (u_curr i ⟨(j.val + 1) % N_y, Nat.mod_lt _ j.pos⟩ - u_curr i j))) =
      (1 / 4 : ℝ) * GS - (1 / 4 : ℝ) * GW := by
    simp_rw [hprod, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hE : waveLeapfrogEnergy2D c dt h u_next u_curr =
      (1 / 2 : ℝ) * (W + (c * dt / h) ^ 2 / 4 * GS - (c * dt / h) ^ 2 / 4 * GW) := by
    rw [waveLeapfrogEnergy2D, hsum]; dsimp [W]; ring
  rw [hE]; nlinarith

/-- Fine-grid CFL condition from Appendix C ($c = 0.5$, $\Delta t = 0.01$, $h = 1/128$):
$0.5 \times 0.01 \times 128 \sqrt{2} < 1$. -/
theorem waveLeapfrog_cfl_fine_grid : (0.5 : ℝ) * 0.01 * 128 * Real.sqrt 2 < 1 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Counterexample showing that the $h$-omitted CFL inequality $c\,\Delta t \sqrt{2} < 1$ in
Appendix C (`main.tex:3108`) does not guarantee energy nonnegativity when $h$ is small: at
$c = 0.5$, $\Delta t = 0.01$, and $h = 1 / 256$, $0.5 \times 0.01 \sqrt{2} < 1$ holds whereas the
$2 \times 2$ periodic checkerboard state has negative `waveLeapfrogEnergy2D`. -/
theorem waveLeapfrogEnergy2D_cfl_counterexample :
    (0.5 : ℝ) * 0.01 * Real.sqrt 2 < 1 ∧
      ∃ u_next u_curr : Fin 2 → Fin 2 → ℝ,
        waveLeapfrogEnergy2D 0.5 0.01 (1 / 256) u_next u_curr < 0 := by
  refine ⟨?_, fun i j ↦ if (i.1 + j.1) % 2 = 0 then -1 else 1,
      fun i j ↦ if (i.1 + j.1) % 2 = 0 then 1 else -1, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_num [waveLeapfrogEnergy2D, Fin.sum_univ_two]

/-- Exact checkerboard energy formula on an even $(2k) \times (2k)$ periodic grid. -/
theorem waveLeapfrogEnergy2D_checkerboard_eq (k : ℕ) (c dt h : ℝ) :
    let N := 2 * k
    let u_next : Fin N → Fin N → ℝ := fun i j ↦ if (i.1 + j.1) % 2 = 0 then -1 else 1
    let u_curr : Fin N → Fin N → ℝ := fun i j ↦ if (i.1 + j.1) % 2 = 0 then 1 else -1
    waveLeapfrogEnergy2D c dt h u_next u_curr =
      2 * ((N : ℝ) ^ 2) * (1 - 2 * (c * dt / h) ^ 2) := by
  intro N u_next u_curr
  have hmod : ∀ a : ℕ, (a % N) % 2 = a % 2 := fun a ↦ by
    have h2 : 2 ∣ N := ⟨k, rfl⟩
    exact Nat.mod_mod_of_dvd a h2
  have hkin_pt : ∀ (i j : Fin N), (u_next i j - u_curr i j) ^ 2 = 4 := fun i j ↦ by
    dsimp [u_next, u_curr]; split_ifs <;> norm_num
  have hpot_pt : ∀ (i j : Fin N),
      ((u_next ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩ j - u_next i j) *
          (u_curr ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩ j - u_curr i j) +
        (u_next i ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩ - u_next i j) *
          (u_curr i ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩ - u_curr i j)) = -8 := by
    intro i j
    have hi : ((i.1 + 1) % N + j.1) % 2 = (i.1 + j.1 + 1) % 2 := by
      rw [Nat.add_mod ((i.1 + 1) % N), hmod, ← Nat.add_mod]; ring_nf
    have hj : (i.1 + (j.1 + 1) % N) % 2 = (i.1 + j.1 + 1) % 2 := by
      rw [Nat.add_mod i.1 ((j.1 + 1) % N), hmod, ← Nat.add_mod]; ring_nf
    dsimp [u_next, u_curr]
    rw [hi, hj]
    rcases Nat.mod_two_eq_zero_or_one (i.1 + j.1) with h0 | h1
    · have hsucc : (i.1 + j.1 + 1) % 2 = 1 := by omega
      simp [h0, hsucc]; norm_num
    · have hsucc : (i.1 + j.1 + 1) % 2 = 0 := by omega
      simp [h1, hsucc]; norm_num
  rw [waveLeapfrogEnergy2D]
  simp_rw [hkin_pt, hpot_pt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Unit-square periodic counterexample on a $256 \times 256$ grid with $h = 1 / 256$:
$c\,\Delta t\sqrt{2} < 1$ holds at $c = 0.5$, $\Delta t = 0.01$, while the checkerboard mode
exhibits negative discrete energy `waveLeapfrogEnergy2D`. -/
theorem waveLeapfrogEnergy2D_cfl_counterexample_unitSquare :
    (0.5 : ℝ) * 0.01 * Real.sqrt 2 < 1 ∧
      ∃ u_next u_curr : Fin 256 → Fin 256 → ℝ,
        waveLeapfrogEnergy2D 0.5 0.01 (1 / 256) u_next u_curr < 0 := by
  refine ⟨waveLeapfrogEnergy2D_cfl_counterexample.1,
    fun i j ↦ if (i.1 + j.1) % 2 = 0 then -1 else 1,
    fun i j ↦ if (i.1 + j.1) % 2 = 0 then 1 else -1, ?_⟩
  have hformula := waveLeapfrogEnergy2D_checkerboard_eq 128 0.5 0.01 (1 / 256)
  norm_num at hformula
  linarith

/-! ## Orthogonal Fourier Low/High-Mode Projectors -/

/-- Squared Euclidean wavenumber norm $k_1^2 + k_2^2$ for $k = (k_1, k_2) \in \mathbb{Z}^2$. -/
@[expose] def modeNormSq (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

/-- Definitional unfolding of `modeNormSq`. -/
theorem modeNormSq_def (k : ℤ × ℤ) : modeNormSq k = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by rfl

/-- Evaluation of `modeNormSq`. -/
@[simp] theorem modeNormSq_apply (k : ℤ × ℤ) :
    modeNormSq k = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by rfl

/-- Nonnegativity of `modeNormSq`. -/
theorem modeNormSq_nonneg (k : ℤ × ℤ) : 0 ≤ modeNormSq k := by rw [modeNormSq]; positivity

/-- `modeNormSq k = 0` holds if and only if $k = (0, 0)$. -/
theorem modeNormSq_eq_zero_iff {k : ℤ × ℤ} : modeNormSq k = 0 ↔ k = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [modeNormSq]⟩
  rw [modeNormSq] at h
  have h1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have h2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  exact Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2)

/-- Radial cutoff $|k| \le k_c$ is equivalent to $k_1^2 + k_2^2 \le k_c^2$ for $k_c \ge 0$. -/
theorem sqrt_modeNormSq_le_iff {k_c : ℝ} (hk_c : 0 ≤ k_c) (k : ℤ × ℤ) :
    Real.sqrt (modeNormSq k) ≤ k_c ↔ modeNormSq k ≤ k_c ^ 2 :=
  Real.sqrt_le_iff.trans ⟨And.right, fun h ↦ ⟨hk_c, h⟩⟩

/-- Ideal low-mode Fourier truncation projector $\Pi_<$ retaining modes with $|k| \le k_c$. -/
@[expose] noncomputable def lowModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) : S → ℂ := by
  classical exact fun k ↦ if Real.sqrt (modeNormSq k.1) ≤ k_c then f k else 0

/-- Definitional unfolding of `lowModeProj`. -/
theorem lowModeProj_def {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    lowModeProj k_c f =
      (by classical exact fun k ↦ if Real.sqrt (modeNormSq k.1) ≤ k_c then f k else 0) := by rfl

/-- Pointwise evaluation of `lowModeProj`. -/
theorem lowModeProj_apply {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) (k : S) :
    lowModeProj k_c f k =
      (by classical exact if Real.sqrt (modeNormSq k.1) ≤ k_c then f k else 0) := by rfl

/-- Complementary high-mode Fourier truncation projector $\Pi_> := I - \Pi_<$. -/
@[expose] noncomputable def highModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) : S → ℂ :=
  f - lowModeProj k_c f

/-- Definitional unfolding of `highModeProj`. -/
theorem highModeProj_def {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    highModeProj k_c f = f - lowModeProj k_c f := by rfl

/-- Pointwise evaluation of `highModeProj`. -/
theorem highModeProj_apply {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) (k : S) :
    highModeProj k_c f k = f k - lowModeProj k_c f k := by rfl

/-- `lowModeProj` preserves Fourier modes within the radial cutoff $|k| \le k_c$. -/
theorem lowModeProj_apply_of_le {S : Finset (ℤ × ℤ)} {k_c : ℝ} (f : S → ℂ) {k : S}
    (hk : Real.sqrt (modeNormSq k.1) ≤ k_c) : lowModeProj k_c f k = f k := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- `lowModeProj` annihilates Fourier modes strictly above the radial cutoff $|k| > k_c$. -/
theorem lowModeProj_apply_of_gt {S : Finset (ℤ × ℤ)} {k_c : ℝ} (f : S → ℂ) {k : S}
    (hk : k_c < Real.sqrt (modeNormSq k.1)) : lowModeProj k_c f k = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hk)

/-- Exact low/high spectral decomposition $\Pi_< f + \Pi_> f = f$. -/
@[simp] theorem lowModeProj_add_highModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    lowModeProj k_c f + highModeProj k_c f = f := add_sub_cancel _ _

/-- Idempotence $\Pi_<^2 = \Pi_<$ of the low-mode Fourier projector. -/
@[simp] theorem lowModeProj_idem {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    lowModeProj k_c (lowModeProj k_c f) = lowModeProj k_c f := by
  classical ext k; dsimp [lowModeProj]; split_ifs <;> rfl

/-- Idempotence $\Pi_>^2 = \Pi_>$ of the high-mode Fourier projector. -/
@[simp] theorem highModeProj_idem {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    highModeProj k_c (highModeProj k_c f) = highModeProj k_c f := by
  classical ext k; simp only [highModeProj, Pi.sub_apply, lowModeProj]; split_ifs <;> simp

/-- Mutual annihilation $\Pi_< \Pi_> = 0$. -/
@[simp] theorem lowModeProj_highModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    lowModeProj k_c (highModeProj k_c f) = 0 := by
  classical ext k; simp only [lowModeProj_apply, highModeProj_apply]; split_ifs <;> simp

/-- Mutual annihilation $\Pi_> \Pi_< = 0$. -/
@[simp] theorem highModeProj_lowModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    highModeProj k_c (lowModeProj k_c f) = 0 := by
  classical ext k; simp only [highModeProj_apply, lowModeProj_apply]; split_ifs <;> simp

/-- Modewise Fourier multiplier $(M_m f)_k = m(k) f_k$ on a finite wavenumber lattice. -/
@[expose] def modeMultiplier {S : Finset (ℤ × ℤ)} (m : ℤ × ℤ → ℂ) (f : S → ℂ) : S → ℂ :=
  fun k ↦ m k.1 * f k

/-- Definitional unfolding of `modeMultiplier`. -/
theorem modeMultiplier_def {S : Finset (ℤ × ℤ)} (m : ℤ × ℤ → ℂ) (f : S → ℂ) :
    modeMultiplier m f = fun k ↦ m k.1 * f k := by rfl

/-- Evaluation of `modeMultiplier`. -/
@[simp] theorem modeMultiplier_apply {S : Finset (ℤ × ℤ)} (m : ℤ × ℤ → ℂ) (f : S → ℂ) (k : S) :
    modeMultiplier m f k = m k.1 * f k := by rfl

/-- Low-mode Fourier truncation commutes with every modewise multiplier. -/
theorem lowModeProj_modeMultiplier_comm {S : Finset (ℤ × ℤ)} (k_c : ℝ)
    (m : ℤ × ℤ → ℂ) (f : S → ℂ) :
    lowModeProj k_c (modeMultiplier m f) = modeMultiplier m (lowModeProj k_c f) := by
  classical ext k; dsimp [lowModeProj, modeMultiplier]; split_ifs <;> simp

/-- High-mode Fourier truncation commutes with every modewise multiplier. -/
theorem highModeProj_modeMultiplier_comm {S : Finset (ℤ × ℤ)} (k_c : ℝ)
    (m : ℤ × ℤ → ℂ) (f : S → ℂ) :
    highModeProj k_c (modeMultiplier m f) = modeMultiplier m (highModeProj k_c f) := by
  classical ext k; simp only [highModeProj_apply, modeMultiplier_apply, lowModeProj_apply]
  split_ifs <;> simp

/-- Exact $\ell^2$-orthogonality between low-mode and high-mode Fourier projections. -/
theorem lowModeProj_orthogonal_highModeProj {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f g : S → ℂ) :
    ∑ k : S, starRingEnd ℂ (lowModeProj k_c f k) * highModeProj k_c g k = 0 := by
  classical refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [lowModeProj, highModeProj, Pi.sub_apply]; split_ifs <;> simp

/-- Pythagorean Parseval energy identity across low-mode and high-mode subspaces. -/
theorem lowModeProj_pythagorean_norm_sq {S : Finset (ℤ × ℤ)} (k_c : ℝ) (f : S → ℂ) :
    ∑ k : S, ‖f k‖ ^ 2 =
      ∑ k : S, ‖lowModeProj k_c f k‖ ^ 2 + ∑ k : S, ‖highModeProj k_c f k‖ ^ 2 := by
  classical rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lowModeProj, highModeProj, Pi.sub_apply]; split_ifs <;> simp

end Papers.arxiv_2509_12220
