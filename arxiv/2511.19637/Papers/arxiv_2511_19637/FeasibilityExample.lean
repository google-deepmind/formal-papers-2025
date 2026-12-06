module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.ConicComposition
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Two-Dimensional Feasibility Example and Non-Averaged Convergence

Formalization under standard Lean axioms of the two-dimensional convex feasibility problem
$0 \in \partial \iota_{C_1}(x) + \partial \iota_{C_2}(x)$ on $\mathbb{R}^2$ from Section 7 of
the `v1` preprint (commented out in `v2` of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization", `arXiv:2511.19637v2`), including:
- explicit iteration matrix $T(\alpha, \beta, \theta)$ and its restriction at $c = 1/2$,
- strict positivity of $\det(T)$ (invertibility), unique fixed point $(0, 0)$, and convergence of
  $T^k z_0 \to 0$ across the unconditional convergence region,
- optimality of the Friedrichs-angle rate $2/\sqrt{5}$ in the Douglas–Rachford regime
  ($\alpha = \beta$, $\theta \in (0, 2)$),
- the two-family parameterization $(\alpha, \beta, \theta) = (1, (1-\varepsilon)/\sigma, 2\sigma)$
  and $(1, \sigma/(1-\varepsilon), 2(1-\varepsilon))$ with $\sigma = 9 - 4\sqrt{5}$,
- unitary similarity via the $90^\circ$ rotation matrix $P$,
- asymptotic spectral radius $\sqrt{(3 + 2\sigma)/5} < 2/\sqrt{5}$ and largest singular value
  $\sqrt{1 + 2(1-\sigma)(\sqrt{\sigma^2 + 4} - \sigma)/5} > 1$,
- proof that the resulting convergent operator
  $T_{\partial\iota_{C_1}, \partial\iota_{C_2}}^{\alpha, \beta, \theta}$ is neither nonexpansive
  nor averaged for sufficiently small $\varepsilon > 0$.

## Main declarations

- `feasLine₁`, `feasLine₂`, `feasIterMatrixGeneral`, `feasIterMatrix`,
  `extendedDROp_feasLines_eq_toEuclideanLin`, `extendedDROp_feasLines_half_eq_toEuclideanLin`.
- `det_feasIterMatrix_pos`, `fixedPoints_extendedDROp_feasLines_half`,
  `tendsto_iterate_extendedDROp_feasLines_half_zero`.
- `dr_feasIterMatrix_optimal_rate`.
- `sigmaOpt`, `optParams₁`, `optParams₂`, `feasPermMatrix`,
  `feasPermMatrix_conj_feasIterMatrix`.
- `spectralRadius2x2`, `tendsto_spectralRadius2x2_optParams₁`.
- `opNorm_toEuclideanCLM_eq_singularValues_zero`, `singularValues_zero_sq_2x2`,
  `tendsto_singularValues_zero_optParams₁`, `exists_eps_optParams_not_isAveraged`,
  `exists_subdifferential_not_isAveraged_extendedDROp`.

## Source correspondence

Anchored to Section 7 of the `v1` preprint (commented out in `v2`, two-dimensional feasibility
problem and example figure):
- Feasibility lines and matrix representation: `feasLine₁`, `feasLine₂`, `feasIterMatrixGeneral`,
  `feasIterMatrix`, `extendedDROp_feasLines_eq_toEuclideanLin`,
  `extendedDROp_feasLines_half_eq_toEuclideanLin`.
- Invertibility and convergence on the feasibility problem: `det_feasIterMatrix_pos`,
  `fixedPoints_extendedDROp_feasLines_half`,
  `tendsto_iterate_extendedDROp_feasLines_half_zero`.
- Douglas–Rachford optimal rate $2/\sqrt{5}$: `dr_feasIterMatrix_optimal_rate`.
- Optimal non-averaged parameter families, unitary similarity, limiting spectral radius and
  largest singular value: `sigmaOpt`, `optParams₁`, `optParams₂`, `feasPermMatrix`,
  `feasPermMatrix_conj_feasIterMatrix`, `spectralRadius2x2`,
  `tendsto_spectralRadius2x2_optParams₁`, `opNorm_toEuclideanCLM_eq_singularValues_zero`,
  `singularValues_zero_sq_2x2`, `tendsto_singularValues_zero_optParams₁`,
  `exists_eps_optParams_not_isAveraged`, `exists_subdifferential_not_isAveraged_extendedDROp`.

## Formalization Notes

None (see `ConicComposition.lean` for Fact 7.1(iii)).
-/

public section

open Filter Matrix MonotoneOperator Set Topology VariationalAnalysis WithLp
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### 2D Feasibility Subspaces and Iteration Matrices -/

section FeasibilitySubspaces

/-- The line $C_1(c) := \{(c t, t) \mid t \in \mathbb{R}\} \subseteq \mathbb{R}^2$. -/
@[expose] def feasLine₁ (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = c * x 1}

/-- The vertical line $C_2 := \{(0, t) \mid t \in \mathbb{R}\} \subseteq \mathbb{R}^2$. -/
@[expose] def feasLine₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0}

/-- `feasLine₁ c` is nonempty, closed, and convex. -/
theorem feasLine₁_nonempty_closed_convex (c : ℝ) :
    (feasLine₁ c).Nonempty ∧ IsClosed (feasLine₁ c) ∧ Convex ℝ (feasLine₁ c) := by
  refine ⟨⟨0, by simp [feasLine₁]⟩, ?_, ?_⟩
  · have hcont₀ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    have hcont₁ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 1) :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
    exact isClosed_eq hcont₀ hcont₁
  · intro x hx y hy a b _ _ _
    simp only [feasLine₁, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
    ring

/-- `feasLine₂` is nonempty, closed, and convex. -/
theorem feasLine₂_nonempty_closed_convex :
    feasLine₂.Nonempty ∧ IsClosed feasLine₂ ∧ Convex ℝ feasLine₂ := by
  refine ⟨⟨0, by simp [feasLine₂]⟩, ?_, ?_⟩
  · exact isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const
  · intro x hx y hy a b _ _ _
    simp only [feasLine₂, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
    ring

/-- Intersection of `feasLine₁ c` and `feasLine₂` is `{0}` when $c \ne 0$. -/
theorem feasLine₁_inter_feasLine₂_eq_singleton_zero {c : ℝ} (hc : c ≠ 0) :
    feasLine₁ c ∩ feasLine₂ = {0} := by
  ext x
  simp only [Set.mem_inter_iff, feasLine₁, feasLine₂, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i
    · exact h2
    · rw [h2] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hc
  · rintro rfl; simp

/-- Nearest-point projection onto `feasLine₁ c` in $\mathbb{R}^2$. -/
theorem nearestPointProj_feasLine₁ (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (feasLine₁ c) z =
      toLp 2 ![c * (c * z 0 + z 1) / (c ^ 2 + 1), (c * z 0 + z 1) / (c ^ 2 + 1)] := by
  obtain ⟨hne, hcl, hconv⟩ := feasLine₁_nonempty_closed_convex c
  let p : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 ![c * (c * z 0 + z 1) / (c ^ 2 + 1), (c * z 0 + z 1) / (c ^ 2 + 1)]
  have hp_mem : p ∈ feasLine₁ c := by
    simp [feasLine₁, p, mul_div_assoc]
  have hnorm : z - p ∈ VariationalAnalysis.convexNormalCone (feasLine₁ c) p := by
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    simp only [feasLine₁, Set.mem_ofPred_eq] at hy
    have hinner : ⟪z - p, y - p⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply, p,
        Matrix.cons_val_zero, Matrix.cons_val_one, hy]
      have hden : c ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hden]; ring
    exact hinner.le
  have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hne hcl hconv hp_mem).mp hnorm
  simpa [p, add_sub_cancel] using hproj

/-- Nearest-point projection onto `feasLine₂` in $\mathbb{R}^2$. -/
theorem nearestPointProj_feasLine₂ (z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj feasLine₂ z = toLp 2 ![0, z 1] := by
  obtain ⟨hne, hcl, hconv⟩ := feasLine₂_nonempty_closed_convex
  let p : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, z 1]
  have hp_mem : p ∈ feasLine₂ := by simp [feasLine₂, p]
  have hnorm : z - p ∈ VariationalAnalysis.convexNormalCone feasLine₂ p := by
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    simp only [feasLine₂, Set.mem_ofPred_eq] at hy
    have hinner : ⟪z - p, y - p⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply, p,
        Matrix.cons_val_zero, Matrix.cons_val_one, hy]
      ring
    exact hinner.le
  have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hne hcl hconv hp_mem).mp hnorm
  simpa [p, add_sub_cancel] using hproj

/-- Iteration matrix for general slope $c \in \mathbb{R}$ and $(\alpha, \beta, \theta)$:
$$T(c; \alpha, \beta, \theta) = \begin{bmatrix}
  1 - \frac{\theta c^2}{c^2 + 1} & -\frac{\theta c}{c^2 + 1} \\
  \frac{\theta \beta c}{\alpha (c^2 + 1)} & 1 - \frac{\theta \beta c^2}{\alpha (c^2 + 1)}
\end{bmatrix}.$$ -/
@[expose] noncomputable def feasIterMatrixGeneral (c α β θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - θ * c ^ 2 / (c ^ 2 + 1), -(θ * c / (c ^ 2 + 1));
    θ * β * c / (α * (c ^ 2 + 1)), 1 - θ * β * c ^ 2 / (α * (c ^ 2 + 1))]

/-- Iteration matrix at $c = 1/2$:
$$T(\alpha, \beta, \theta) = \begin{bmatrix}
  1 - \frac{\theta}{5} & -\frac{2\theta}{5} \\
  \frac{2\theta\beta}{5\alpha} & 1 - \frac{\theta\beta}{5\alpha}
\end{bmatrix}.$$ -/
@[expose] noncomputable def feasIterMatrix (α β θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - θ / 5, -(2 * θ / 5);
    2 * θ * β / (5 * α), 1 - θ * β / (5 * α)]

/-- For $c = 1/2$, `feasIterMatrixGeneral (1/2) α β θ = feasIterMatrix α β θ`. -/
theorem feasIterMatrixGeneral_half (α β θ : ℝ) :
    feasIterMatrixGeneral (1 / 2) α β θ = feasIterMatrix α β θ := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [feasIterMatrixGeneral, feasIterMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk]
    ring

/-- On $\mathbb{R}^2$, `extendedDROp` for the subdifferentials $\partial \iota_{C_1(c)}$ and
$\partial \iota_{C_2}$ acts as the linear map `feasIterMatrixGeneral c α β θ`. -/
theorem extendedDROp_feasLines_eq_toEuclideanLin (c : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : ℝ) :
    extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ c)))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      α β θ =
      (Matrix.toEuclideanLin (feasIterMatrixGeneral c α β θ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  have h1 := feasLine₁_nonempty_closed_convex c
  have h2 := feasLine₂_nonempty_closed_convex
  have hres1 : MonotoneOperator.resolvent
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ c))) α =
      Metric.nearestPointProj (feasLine₁ c) := by
    funext z
    rw [subdifferential_indicatorEReal_eq_convexNormalCone,
      resolvent_convexNormalCone_eq_nearestPointProj h1.1 h1.2.1 h1.2.2 hα]
  have hres2 : MonotoneOperator.resolvent
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂)) β =
      Metric.nearestPointProj feasLine₂ := by
    funext z
    rw [subdifferential_indicatorEReal_eq_convexNormalCone,
      resolvent_convexNormalCone_eq_nearestPointProj h2.1 h2.2.1 h2.2.2 hβ]
  funext z
  rw [extendedDROp_apply, hres1, hres2, nearestPointProj_feasLine₁, nearestPointProj_feasLine₂]
  have hden : c ^ 2 + 1 ≠ 0 := by positivity
  have hαne : α ≠ 0 := hα.ne'
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, feasIterMatrixGeneral, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, feasIterMatrixGeneral, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden, hαne]; ring

/-- At $c = 1/2$, `extendedDROp` for $\partial \iota_{C_1(1/2)}$ and $\partial \iota_{C_2}$
is represented by `feasIterMatrix α β θ`. -/
theorem extendedDROp_feasLines_half_eq_toEuclideanLin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : ℝ) :
    extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      α β θ =
      (Matrix.toEuclideanLin (feasIterMatrix α β θ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  rw [extendedDROp_feasLines_eq_toEuclideanLin (1 / 2) hα hβ θ, feasIterMatrixGeneral_half]

end FeasibilitySubspaces

/-! ### Invertibility, Spectral Radius, and Convergence of `feasIterMatrix` -/

section FeasibilityRateAndInvertibility

/-- Trace of `feasIterMatrix α β θ`: $2 - \frac{\theta}{5}\left(1 + \frac{\beta}{\alpha}\right)$.
-/
theorem trace_feasIterMatrix (α β θ : ℝ) :
    Matrix.trace (feasIterMatrix α β θ) = (1 - θ / 5) + (1 - θ * β / (5 * α)) := by
  simp [Matrix.trace, Fin.sum_univ_two, feasIterMatrix]

/-- Determinant of `feasIterMatrix α β θ`:
$\det(T) = 1 - \frac{\theta}{5}\left(1 + \frac{\beta}{\alpha}\right) +
\frac{\theta^2 \beta}{5\alpha}$. -/
theorem det_feasIterMatrix {α : ℝ} (hα : α ≠ 0) (β θ : ℝ) :
    (feasIterMatrix α β θ).det = 1 - θ / 5 - θ * β / (5 * α) + θ ^ 2 * β / (5 * α) := by
  rw [Matrix.det_fin_two]
  simp only [feasIterMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  field_simp [hα]; ring

/-- The iteration matrix `feasIterMatrix α β θ` has strictly positive determinant (hence is
invertible) for every parameter triple $(\alpha, \beta, \theta)$ satisfying $\alpha > 0$,
$\beta > 0$, $0 < \theta < \min(2, 2\alpha/\beta)$. -/
theorem det_feasIterMatrix_pos {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ0 : 0 < θ)
    (hθ_top : θ < min 2 (2 * α / β)) :
    0 < (feasIterMatrix α β θ).det := by
  rw [det_feasIterMatrix hα.ne']
  have hθ2 : θ < 2 := lt_of_lt_of_le hθ_top (min_le_left _ _)
  have hθr : θ < 2 * α / β := lt_of_lt_of_le hθ_top (min_le_right _ _)
  have hr : θ * β / α < 2 := by
    rw [div_lt_iff₀ hα]
    calc θ * β < (2 * α / β) * β := mul_lt_mul_of_pos_right hθr hβ
      _ = 2 * α := div_mul_cancel₀ _ hβ.ne'
  have h5 : 1 - θ / 5 - θ * β / (5 * α) + θ ^ 2 * β / (5 * α) =
      (4 + (1 - θ) * (1 - θ * β / α)) / 5 := by
    field_simp [hα.ne']; ring
  rw [h5]
  have hr_pos : 0 < θ * β / α := div_pos (mul_pos hθ0 hβ) hα
  have hprod : -1 < (1 - θ) * (1 - θ * β / α) := by
    nlinarith [abs_lt.mpr (show -1 < 1 - θ ∧ 1 - θ < 1 by constructor <;> linarith),
      abs_lt.mpr (show -1 < 1 - θ * β / α ∧ 1 - θ * β / α < 1 by constructor <;> linarith),
      sq_nonneg (1 - θ), sq_nonneg (1 - θ * β / α)]
  linarith

/-- Spectral radius of a real $2 \times 2$ matrix `M`, computed explicitly from `M.trace` and
`M.det`. -/
@[expose] noncomputable def spectralRadius2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let tr := M.trace
  let d := M.det
  if tr ^ 2 - 4 * d ≤ 0 then √d
  else (|tr| + √(tr ^ 2 - 4 * d)) / 2

/-- Every complex eigenvalue $z \in \mathbb{C}$ of a $2 \times 2$ real matrix `M` satisfies
$\|z\| \le \mathrm{spectralRadius2x2}(M)$. -/
theorem mem_spectrum_matrix_two_iff_norm (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ)
    (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ spectralRadius2x2 M := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hz
  have hchar : (M.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M.trace : ℂ) * Polynomial.X + Polynomial.C (M.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.map_apply,
      Complex.coe_algebraMap, map_add, map_sub, map_mul]
    simp
  rw [hchar] at hz
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hz
  set tr : ℝ := M.trace
  set d : ℝ := M.det
  have hz_eq : z ^ 2 - (tr : ℂ) * z + (d : ℂ) = 0 := by simpa using hz
  dsimp only [spectralRadius2x2]
  split_ifs with hdisc
  · have hd_nn : 0 ≤ d := by nlinarith [sq_nonneg tr]
    have hconj : (z - (tr : ℂ) / 2) ^ 2 = -((4 * d - tr ^ 2) / 4 : ℝ) := by
      have : (z - (tr : ℂ) / 2) ^ 2 = z ^ 2 - (tr : ℂ) * z + ((tr : ℂ) ^ 2 / 4) := by ring
      rw [this]
      have h1 : z ^ 2 - (tr : ℂ) * z = -(d : ℂ) := eq_neg_of_add_eq_zero_left hz_eq
      rw [h1]
      push_cast; ring
    have hre_sq : (z.re - tr / 2) ^ 2 - z.im ^ 2 = -((4 * d - tr ^ 2) / 4) ∧
        2 * (z.re - tr / 2) * z.im = 0 := by
      have hc := congrArg (fun w : ℂ ↦ (w.re, w.im)) hconj
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.neg_re, Complex.neg_im, neg_zero, Prod.mk.injEq] at hc
      constructor <;> linarith [hc.1, hc.2]
    have hnorm_sq : ‖z‖ ^ 2 = d := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases mul_eq_zero.mp hre_sq.2 with h2re | him
      · have hre : z.re = tr / 2 := by linarith
        have him_sq : z.im ^ 2 = (4 * d - tr ^ 2) / 4 := by
          rw [hre, sub_self, zero_pow two_ne_zero, zero_sub] at hre_sq
          linarith [hre_sq.1]
        rw [hre, ← sq z.im, him_sq]; ring
      · have h0 : (z.re - tr / 2) ^ 2 = -((4 * d - tr ^ 2) / 4) := by
          simpa [him] using hre_sq.1
        have hdisc0 : 4 * d - tr ^ 2 = 0 := by
          nlinarith [sq_nonneg (z.re - tr / 2)]
        have hre : z.re = tr / 2 := by
          have : (z.re - tr / 2) ^ 2 = 0 := by linarith
          linarith [sq_eq_zero_iff.mp this]
        rw [him, hre]; linarith
    have hnorm_eq : ‖z‖ = √d := by
      rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq]
    exact hnorm_eq.le
  · have hdisc_pos : 0 < tr ^ 2 - 4 * d := lt_of_not_ge hdisc
    let r : ℝ := √(tr ^ 2 - 4 * d)
    have hr_sq : r ^ 2 = tr ^ 2 - 4 * d := Real.sq_sqrt hdisc_pos.le
    have hfac : z ^ 2 - (tr : ℂ) * z + (d : ℂ) =
        (z - (((tr + r) / 2 : ℝ) : ℂ)) * (z - (((tr - r) / 2 : ℝ) : ℂ)) := by
      have hrc : (r : ℂ) ^ 2 = (tr : ℂ) ^ 2 - 4 * (d : ℂ) := by exact_mod_cast hr_sq
      have hprod_id : (((tr + r) / 2 : ℝ) : ℂ) * (((tr - r) / 2 : ℝ) : ℂ) = (d : ℂ) := by
        push_cast; linear_combination -hrc / 4
      have hsum_id : (((tr + r) / 2 : ℝ) : ℂ) + (((tr - r) / 2 : ℝ) : ℂ) = (tr : ℂ) := by
        push_cast; ring
      linear_combination -hprod_id + z * hsum_id
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz_eq
    rcases hz_eq with rfl | rfl <;>
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have htri1 : |tr + r| ≤ |tr| + r := (abs_add_le tr r).trans_eq (by rw [abs_of_nonneg hr_nn])
      have htri2 : |tr - r| ≤ |tr| + r :=
        (abs_sub tr r).trans_eq (by rw [abs_of_nonneg hr_nn])
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      first | exact div_le_div_of_nonneg_right htri1 (by norm_num) |
        exact div_le_div_of_nonneg_right htri2 (by norm_num)

/-- Existence of a complex eigenvalue achieving `spectralRadius2x2 M`. -/
theorem exists_mem_spectrum_norm_eq_spectralRadius2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ z : ℂ, z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧ ‖z‖ = spectralRadius2x2 M := by
  have hchar : (M.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M.trace : ℂ) * Polynomial.X + Polynomial.C (M.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.map_apply,
      Complex.coe_algebraMap, map_add, map_sub, map_mul]
    simp
  set tr : ℝ := M.trace
  set d : ℝ := M.det
  dsimp only [spectralRadius2x2]
  split_ifs with hdisc
  · have hd_nn : 0 ≤ d := by nlinarith [sq_nonneg tr]
    let im : ℝ := √((4 * d - tr ^ 2) / 4)
    let z : ℂ := ⟨tr / 2, im⟩
    have him_sq : im ^ 2 = (4 * d - tr ^ 2) / 4 := Real.sq_sqrt (by linarith)
    have hroot : z ^ 2 - (tr : ℂ) * z + (d : ℂ) = 0 := by
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re, z]
        linarith [him_sq]
      · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, z]
        ring
    have hz_mem : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
      simpa using hroot
    have hnorm : ‖z‖ = √d := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
      simp only [z, ← sq]; rw [him_sq]; ring_nf
    exact ⟨z, hz_mem, hnorm⟩
  · have hdisc_pos : 0 < tr ^ 2 - 4 * d := lt_of_not_ge hdisc
    let r : ℝ := √(tr ^ 2 - 4 * d)
    have hr_sq : r ^ 2 = tr ^ 2 - 4 * d := Real.sq_sqrt hdisc_pos.le
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    let s : ℝ := if 0 ≤ tr then (tr + r) / 2 else (tr - r) / 2
    let z : ℂ := (s : ℂ)
    have hroot : z ^ 2 - (tr : ℂ) * z + (d : ℂ) = 0 := by
      have hreal : s ^ 2 - tr * s + d = 0 := by
        dsimp only [s]; split_ifs <;> nlinarith [hr_sq]
      have hc := congrArg (algebraMap ℝ ℂ) hreal
      simpa [z] using hc
    have hz_mem : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
      simpa using hroot
    have hnorm : ‖z‖ = (|tr| + r) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [s]; split_ifs with htr
      · rw [abs_of_nonneg htr, abs_of_nonneg (by positivity)]
      · have htr' : tr ≤ 0 := le_of_not_ge htr
        rw [abs_of_nonpos htr', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonpos (by linarith)]
        ring
    exact ⟨z, hz_mem, hnorm⟩

/-- Explicit Cayley–Hamilton recurrence for powers of a $2 \times 2$ real matrix `M`:
$M^2 = \mathrm{tr}(M) M - \det(M) I$. -/
theorem sq_eq_trace_smul_sub_det_smul_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.det_fin_two, Fin.isValue]
    simp; ring

private lemma tendsto_complex_scalar_rec_zero {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ < 1) (hc₂ : ‖c₂‖ < 1)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hquad : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hsum : c₁ + c₂ = (M.trace : ℂ)) (hprod : c₁ * c₂ = (M.det : ℂ)) :
    ∀ i j : Fin 2, Tendsto (fun k : ℕ ↦ (M ^ k) i j) atTop (𝓝 0) := by
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℝ ℂ)
  have hquad_c : Mc ^ 2 = (M.trace : ℂ) • Mc - (M.det : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hij := congrFun (congrFun hquad i) j
    have hmap := congrArg (algebraMap ℝ ℂ) hij
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_sub, map_add, map_mul] at hmap
    simpa [Mc, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using hmap
  let D : Matrix (Fin 2) (Fin 2) ℂ := Mc - c₂ • 1
  have hD_step : ∀ k : ℕ, (Mc ^ (k + 1) - c₂ • Mc ^ k) = c₁ ^ k • D := by
    intro k
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have hmul : Mc * (Mc ^ (k + 1) - c₂ • Mc ^ k) = Mc * (c₁ ^ k • D) := by rw [ih]
      have hlhs : Mc * (Mc ^ (k + 1) - c₂ • Mc ^ k) = Mc ^ (k + 2) - c₂ • Mc ^ (k + 1) := by
        rw [mul_sub, mul_smul_comm, ← pow_succ', ← pow_succ']
      have hMcD : Mc * D = c₁ • D := by
        dsimp only [D]
        rw [mul_sub, mul_smul_comm, mul_one, ← pow_two, hquad_c]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have h1 : (M.trace : ℂ) = c₁ + c₂ := hsum.symm
        have h2 : (M.det : ℂ) = c₁ * c₂ := hprod.symm
        rw [h1, h2]
        split_ifs <;> ring
      rw [hlhs, mul_smul_comm, hMcD, smul_smul, ← pow_succ] at hmul
      exact hmul
  have hpow_expr : ∀ k : ℕ,
      Mc ^ k = c₂ ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (∑ m ∈ Finset.range k, c₂ ^ (k - 1 - m) * c₁ ^ m) • D := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hD_step k
      have hsplit : Mc ^ (k + 1) = c₂ • Mc ^ k + c₁ ^ k • D := eq_add_of_sub_eq' hstep
      rw [hsplit, ih, smul_add, smul_smul, ← pow_succ', smul_smul, add_assoc]
      congr 2
      rw [Finset.sum_range_succ, ← add_smul]
      congr 1
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [Finset.mul_sum]
      have hsum_eq : ∑ x ∈ Finset.range k, c₂ ^ (k - x) * c₁ ^ x =
          ∑ x ∈ Finset.range k, c₂ * (c₂ ^ (k - 1 - x) * c₁ ^ x) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < k := Finset.mem_range.mp hm
        have hidx : k - m = (k - 1 - m) + 1 := by omega
        rw [hidx, pow_succ', mul_assoc]
      rw [hsum_eq, add_comm]
  have hsum_tendsto :
      Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range k, c₂ ^ (k - 1 - m) * c₁ ^ m) atTop (𝓝 0) := by
    let r : ℝ := max ‖c₁‖ ‖c₂‖
    have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
    have hr1 : r < 1 := max_lt hc₁ hc₂
    refine squeeze_zero_norm (a := fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1)) (fun k ↦ ?_) ?_
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range k, ‖c₂ ^ (k - 1 - m) * c₁ ^ m‖
          ≤ ∑ m ∈ Finset.range k, r ^ (k - 1 - m) * r ^ m := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_pow, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
              (by positivity) (by positivity)
        _ = ∑ m ∈ Finset.range k, r ^ (k - 1) := by
            rcases k with _ | k
            · simp
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [← pow_add, show k + 1 - 1 - m + m = k + 1 - 1 by omega]
        _ = (k : ℝ) * r ^ (k - 1) := by simp
    · have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) :=
          tendsto_self_mul_const_pow_of_lt_one hr0 hr1
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        have hsum := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr fun n ↦ ?_
        push_cast; ring
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hshift.congr fun n ↦ by simp
  intro i j
  have hc_lim : Tendsto (fun k : ℕ ↦ (Mc ^ k) i j) atTop (𝓝 0) := by
    have hc2_pow : Tendsto (fun k : ℕ ↦ c₂ ^ k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c₂) hc₂
    have h2 : Tendsto (fun k : ℕ ↦ c₂ ^ k * (if i = j then (1 : ℂ) else 0)) atTop (𝓝 0) := by
      simpa using hc2_pow.mul_const (if i = j then (1 : ℂ) else 0)
    have h3 : Tendsto (fun k : ℕ ↦
        (∑ m ∈ Finset.range k, c₂ ^ (k - 1 - m) * c₁ ^ m) * D i j) atTop (𝓝 0) := by
      simpa using hsum_tendsto.mul_const (D i j)
    have htot := h2.add h3
    rw [zero_add] at htot
    refine htot.congr fun k ↦ ?_
    have hij := congrFun (congrFun (hpow_expr k) i) j
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hij.symm
  have hreal_lim : Tendsto (fun k : ℕ ↦ ((Mc ^ k) i j).re) atTop (𝓝 (0 : ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc_lim
  refine hreal_lim.congr fun k ↦ ?_
  have hmap : Mc ^ k = (M ^ k).map (algebraMap ℝ ℂ) := by
    induction k with
    | zero => ext a b; simp [Mc, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.map_mul]
  rw [hmap, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_re]

/-- If `spectralRadius2x2 M < 1`, then the operator iterates `((Matrix.toEuclideanLin M) ^ k) z`
converge to `0` as $k \to \infty$ for every $z \in \mathbb{R}^2$. -/
theorem tendsto_pow_toEuclideanCLM_zero_of_spectralRadius2x2_lt_one
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hrho : spectralRadius2x2 M < 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ ((Matrix.toEuclideanLin M) ^ k) z) atTop (𝓝 0) := by
  have hquad := sq_eq_trace_smul_sub_det_smul_one M
  set tr : ℝ := M.trace
  set d : ℝ := M.det
  have hroots : ∃ c₁ c₂ : ℂ, ‖c₁‖ < 1 ∧ ‖c₂‖ < 1 ∧ c₁ + c₂ = (tr : ℂ) ∧ c₁ * c₂ = (d : ℂ) := by
    dsimp only [spectralRadius2x2] at hrho
    split_ifs at hrho with hdisc
    · have hd_nn : 0 ≤ d := by nlinarith [sq_nonneg tr]
      let im : ℝ := √((4 * d - tr ^ 2) / 4)
      have him_sq : im ^ 2 = (4 * d - tr ^ 2) / 4 := Real.sq_sqrt (by linarith)
      let c₁ : ℂ := ⟨tr / 2, im⟩
      let c₂ : ℂ := ⟨tr / 2, -im⟩
      have hnorm : ‖c₁‖ = √d := by
        rw [← Real.sqrt_sq (norm_nonneg c₁), Complex.sq_norm, Complex.normSq_apply]
        simp only [c₁, ← sq]; rw [him_sq]; ring_nf
      have hnorm2 : ‖c₂‖ = √d := by
        rw [← Real.sqrt_sq (norm_nonneg c₂), Complex.sq_norm, Complex.normSq_apply]
        simp only [c₂, ← sq, neg_sq]; rw [him_sq]; ring_nf
      refine ⟨c₁, c₂, hnorm ▸ hrho, hnorm2 ▸ hrho, ?_, ?_⟩
      · apply Complex.ext <;> simp [c₁, c₂]
      · apply Complex.ext
        · simp only [c₁, c₂, Complex.mul_re, Complex.ofReal_re]
          nlinarith [him_sq]
        · simp [c₁, c₂]; ring
    · have hdisc_pos : 0 < tr ^ 2 - 4 * d := lt_of_not_ge hdisc
      let r : ℝ := √(tr ^ 2 - 4 * d)
      have hr_sq : r ^ 2 = tr ^ 2 - 4 * d := Real.sq_sqrt hdisc_pos.le
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      let s₁ : ℝ := (tr + r) / 2
      let s₂ : ℝ := (tr - r) / 2
      have hs1 : |s₁| < 1 := by
        have htri : |tr + r| ≤ |tr| + r := (abs_add_le tr r).trans_eq (by rw [abs_of_nonneg hr_nn])
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hs2 : |s₂| < 1 := by
        have htri : |tr - r| ≤ |tr| + r := (abs_sub tr r).trans_eq (by rw [abs_of_nonneg hr_nn])
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine ⟨(s₁ : ℂ), (s₂ : ℂ), by simpa using hs1, by simpa using hs2, ?_, ?_⟩
      · norm_cast; dsimp only [s₁, s₂]; ring
      · exact_mod_cast show s₁ * s₂ = d by dsimp only [s₁, s₂]; nlinarith [hr_sq]
  obtain ⟨c₁, c₂, hc₁, hc₂, hsum, hprod⟩ := hroots
  have hcomp := tendsto_complex_scalar_rec_zero hc₁ hc₂ hquad hsum hprod
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hnorm_bound : ∀ k : ℕ, ‖((Matrix.toEuclideanLin M) ^ k) z‖ ^ 2 =
      (((M ^ k) 0 0 * z 0 + (M ^ k) 0 1 * z 1) ^ 2 +
        ((M ^ k) 1 0 * z 0 + (M ^ k) 1 1 * z 1) ^ 2) := fun k ↦ by
    have hpow : (Matrix.toEuclideanLin M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) ^ k = Matrix.toEuclideanLin (M ^ k) :=
      (Matrix.toLpLin_pow 2 M k).symm
    rw [hpow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc0 : Matrix.toEuclideanLin (M ^ k) z 0 = (M ^ k) 0 0 * z 0 + (M ^ k) 0 1 * z 1 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
    have hc1 : Matrix.toEuclideanLin (M ^ k) z 1 = (M ^ k) 1 0 * z 0 + (M ^ k) 1 1 * z 1 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two]
    rw [hc0, hc1]
  have hsq_lim : Tendsto (fun k : ℕ ↦ ‖((Matrix.toEuclideanLin M) ^ k) z‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_bound]
    have h00 := (hcomp 0 0).mul_const (z 0)
    have h01 := (hcomp 0 1).mul_const (z 1)
    have h10 := (hcomp 1 0).mul_const (z 0)
    have h11 := (hcomp 1 1).mul_const (z 1)
    have h0 := (h00.add h01).pow 2
    have h1 := (h10.add h11).pow 2
    simpa using h0.add h1
  have hsqrt : Tendsto (fun k : ℕ ↦ √(‖((Matrix.toEuclideanLin M) ^ k) z‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Continuous.sqrt continuous_id).continuousAt.tendsto.comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Spectral radius strictly less than $1$ for `feasIterMatrix α β θ` whenever $\alpha, \beta > 0$
and $0 < \theta < \min(2, 2\alpha/\beta)$. -/
theorem spectralRadius2x2_feasIterMatrix_lt_one {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ0 : 0 < θ) (hθ_top : θ < min 2 (2 * α / β)) :
    spectralRadius2x2 (feasIterMatrix α β θ) < 1 := by
  have hθ2 : θ < 2 := lt_of_lt_of_le hθ_top (min_le_left _ _)
  have hθr : θ < 2 * α / β := lt_of_lt_of_le hθ_top (min_le_right _ _)
  have hr : θ * β / α < 2 := by
    rw [div_lt_iff₀ hα]
    calc θ * β < (2 * α / β) * β := mul_lt_mul_of_pos_right hθr hβ
      _ = 2 * α := div_mul_cancel₀ _ hβ.ne'
  let x : ℝ := θ
  let y : ℝ := θ * β / α
  have hx0 : 0 < x := hθ0
  have hy0 : 0 < y := div_pos (mul_pos hθ0 hβ) hα
  have hx2 : x < 2 := hθ2
  have hy2 : y < 2 := hr
  have htr : (feasIterMatrix α β θ).trace = 2 - (x + y) / 5 := by
    rw [trace_feasIterMatrix]; dsimp only [x, y]; ring
  have hd : (feasIterMatrix α β θ).det = 1 - (x + y) / 5 + x * y / 5 := by
    rw [det_feasIterMatrix hα.ne']; dsimp only [x, y]; field_simp [hα.ne']; ring
  dsimp only [spectralRadius2x2]
  rw [htr, hd]
  have hd_lt1 : 1 - (x + y) / 5 + x * y / 5 < 1 := by
    have h4 : 0 < x + y - x * y := by
      have : x + y - x * y = (x * (2 - y) + y * (2 - x)) / 2 := by ring
      rw [this]; positivity
    linarith
  have hd_pos : 0 < 1 - (x + y) / 5 + x * y / 5 := by
    have := det_feasIterMatrix_pos hα hβ hθ0 hθ_top
    rw [det_feasIterMatrix hα.ne'] at this
    convert this using 1; dsimp only [x, y]; ring
  split_ifs with hdisc
  · exact Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  · have htr_pos : 0 < 2 - (x + y) / 5 := by linarith
    rw [abs_of_pos htr_pos]
    have hlt_sq : √((2 - (x + y) / 5) ^ 2 - 4 * (1 - (x + y) / 5 + x * y / 5)) <
        2 - (2 - (x + y) / 5) := by
      refine Real.sqrt_lt' (by linarith) |>.mpr ?_
      have hdiff : (2 - (2 - (x + y) / 5)) ^ 2 -
          ((2 - (x + y) / 5) ^ 2 - 4 * (1 - (x + y) / 5 + x * y / 5)) =
          (4 / 5 : ℝ) * x * y := by ring
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hx0) hy0]
    linarith

/-- Unique fixed point of `extendedDROp` on the two lines `feasLine₁ (1/2)` and `feasLine₂`
is `0` whenever $\alpha, \beta > 0$ and $\theta \ne 0$. -/
theorem fixedPoints_extendedDROp_feasLines_half {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ0 : θ ≠ 0) :
    Function.fixedPoints (extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      α β θ) = {0} := by
  ext z
  rw [Function.mem_fixedPoints_iff, Set.mem_singleton_iff,
    extendedDROp_feasLines_half_eq_toEuclideanLin hα hβ θ]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; simp⟩
  have h1 : (Matrix.toEuclideanLin (feasIterMatrix α β θ) z) 0 = z 0 := congrArg (fun v ↦ v 0) hz
  have h2 : (Matrix.toEuclideanLin (feasIterMatrix α β θ) z) 1 = z 1 := congrArg (fun v ↦ v 1) hz
  have h1' : (1 - θ / 5) * z 0 + -(2 * θ / 5) * z 1 = z 0 := by
    calc (1 - θ / 5) * z 0 + -(2 * θ / 5) * z 1
        = Matrix.toEuclideanLin (feasIterMatrix α β θ) z 0 := by
          change _ = (feasIterMatrix α β θ *ᵥ z.ofLp) 0
          rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
          simp [feasIterMatrix]
      _ = z 0 := h1
  have h2' : 2 * θ * β / (5 * α) * z 0 + (1 - θ * β / (5 * α)) * z 1 = z 1 := by
    calc 2 * θ * β / (5 * α) * z 0 + (1 - θ * β / (5 * α)) * z 1
        = Matrix.toEuclideanLin (feasIterMatrix α β θ) z 1 := by
          change _ = (feasIterMatrix α β θ *ᵥ z.ofLp) 1
          rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
          simp [feasIterMatrix]
      _ = z 1 := h2
  have hmul : θ * (z 0 + 2 * z 1) = 0 := by linarith
  have hmul2 : θ * β / α * (2 * z 0 - z 1) = 0 := by
    have h5 : (2 * θ * β / (5 * α)) * z 0 - (θ * β / (5 * α)) * z 1 = 0 := by linarith
    have : θ * β / α * (2 * z 0 - z 1) = 5 * ((2 * θ * β / (5 * α)) * z 0 -
      (θ * β / (5 * α)) * z 1) := by field_simp [hα.ne']
    rw [this, h5, mul_zero]
  have h10 := (mul_eq_zero.mp hmul).resolve_left hθ0
  have h20 := (mul_eq_zero.mp hmul2).resolve_left (div_ne_zero (mul_ne_zero hθ0 hβ.ne') hα.ne')
  have hz0 : z 0 = 0 := by linarith
  have hz1 : z 1 = 0 := by linarith
  ext i; fin_cases i <;> [exact hz0; exact hz1]

/-- For every $\alpha, \beta > 0$, $0 < \theta < \min(2, 2\alpha/\beta)$, and any starting vector
$z_0 \in \mathbb{R}^2$, the extended Douglas–Rachford iterates converge to the unique fixed point
$0$. -/
theorem tendsto_iterate_extendedDROp_feasLines_half_zero {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ0 : 0 < θ) (hθ_top : θ < min 2 (2 * α / β)) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ (extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      α β θ)^[k] z₀) atTop (𝓝 0) := by
  rw [extendedDROp_feasLines_half_eq_toEuclideanLin hα hβ θ]
  have hiter : ∀ k : ℕ, ((Matrix.toEuclideanLin (feasIterMatrix α β θ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k] z₀) =
      (((Matrix.toEuclideanLin (feasIterMatrix α β θ)) ^ k) z₀) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
  simp_rw [hiter]
  exact tendsto_pow_toEuclideanCLM_zero_of_spectralRadius2x2_lt_one
    (spectralRadius2x2_feasIterMatrix_lt_one hα hβ hθ0 hθ_top) z₀

/-- In the standard Douglas–Rachford regime ($\alpha = \beta > 0$, $\theta \in (0, 2)$),
`spectralRadius2x2 (feasIterMatrix α α θ)` is bounded below by the Friedrichs-angle rate
$2 / \sqrt{5}$, with equality attained uniquely at $\theta = 1$. -/
theorem dr_feasIterMatrix_optimal_rate {α θ : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    (0 < (feasIterMatrix α α θ).det ∧ spectralRadius2x2 (feasIterMatrix α α θ) < 1) ∧
      2 / √5 ≤ spectralRadius2x2 (feasIterMatrix α α θ) ∧
      (spectralRadius2x2 (feasIterMatrix α α θ) = 2 / √5 ↔ θ = 1) := by
  have hθ_top : θ < min 2 (2 * α / α) := by
    rw [mul_div_cancel_right₀ _ hα.ne', min_self]; exact hθ2
  have hdet := det_feasIterMatrix_pos hα hα hθ0 hθ_top
  have hlt1 := spectralRadius2x2_feasIterMatrix_lt_one hα hα hθ0 hθ_top
  have htr : ∀ t : ℝ, (feasIterMatrix α α t).trace = 2 - 2 * t / 5 := fun t ↦ by
    rw [trace_feasIterMatrix]; field_simp [hα.ne']; ring
  have hd : ∀ t : ℝ, (feasIterMatrix α α t).det = 1 - 2 * t / 5 + t ^ 2 / 5 := fun t ↦ by
    rw [det_feasIterMatrix hα.ne']; field_simp [hα.ne']; ring
  have hdisc : ∀ t : ℝ,
      (feasIterMatrix α α t).trace ^ 2 - 4 * (feasIterMatrix α α t).det = -(16 * t ^ 2 / 25) :=
    fun t ↦ by rw [htr t, hd t]; ring
  have hrad : ∀ t : ℝ, spectralRadius2x2 (feasIterMatrix α α t) = √(1 - 2 * t / 5 + t ^ 2 / 5) :=
    fun t ↦ by
      dsimp only [spectralRadius2x2]
      rw [hdisc t, hd t, ite_eq_left_iff]
      intro hlt; exact absurd (by nlinarith [sq_nonneg t] : -(16 * t ^ 2 / 25) ≤ 0) hlt
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (2 / √5 : ℝ) ^ 2 = 4 / 5 := by rw [div_pow, hsq5]; norm_num
  have hopt : (2 / √5) ^ 2 ≤ 1 - 2 * θ / 5 + θ ^ 2 / 5 := by
    rw [h2]; nlinarith [sq_nonneg (θ - 1)]
  refine ⟨⟨hdet, hlt1⟩, ?_, ?_⟩
  · rw [hrad θ]
    exact Real.le_sqrt_of_sq_le hopt
  · rw [hrad θ]
    constructor
    · intro heq
      have hsq : 1 - 2 * θ / 5 + θ ^ 2 / 5 = 4 / 5 := by
        have hnn : 0 ≤ 1 - 2 * θ / 5 + θ ^ 2 / 5 := by linarith
        calc 1 - 2 * θ / 5 + θ ^ 2 / 5 = (√(1 - 2 * θ / 5 + θ ^ 2 / 5)) ^ 2 :=
              (Real.sq_sqrt hnn).symm
          _ = (2 / √5) ^ 2 := by rw [heq]
          _ = 4 / 5 := h2
      have hsq0 : (θ - 1) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl
      have hval : 1 - 2 * (1 : ℝ) / 5 + (1 : ℝ) ^ 2 / 5 = 4 / 5 := by norm_num
      rw [hval, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- Optimal asymmetry parameter $\sigma := 9 - 4\sqrt{5} \in (0, 1)$. -/
@[expose] noncomputable def sigmaOpt : ℝ := 9 - 4 * √5

/-- Bounds $0 < \sigma < 1/10 < 1$ and algebraic identity $\sigma^2 - 18\sigma + 1 = 0$. -/
theorem sigmaOpt_bounds :
    0 < sigmaOpt ∧ sigmaOpt < 1 / 10 ∧ sigmaOpt ^ 2 - 18 * sigmaOpt + 1 = 0 := by
  have h5_lo : (2.23 : ℝ) < √5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5_hi : √5 < (2.25 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [sigmaOpt]; linarith
  · dsimp only [sigmaOpt]; linarith
  · dsimp only [sigmaOpt]
    linear_combination 16 * hsq5

/-- First optimal parameter choice:
$(\alpha, \beta, \theta) = (1, (1 - \varepsilon)/\sigma, 2\sigma)$. -/
@[expose] noncomputable def optParams₁ (ε : ℝ) : ℝ × ℝ × ℝ :=
  (1, (1 - ε) / sigmaOpt, 2 * sigmaOpt)

/-- Second optimal parameter choice:
$(\alpha, \beta, \theta) = (1, \sigma/(1 - \varepsilon), 2(1 - \varepsilon))$. -/
@[expose] noncomputable def optParams₂ (ε : ℝ) : ℝ × ℝ × ℝ :=
  (1, sigmaOpt / (1 - ε), 2 * (1 - ε))

/-- Both optimal parameter families belong to the unconditional convergence region
$\alpha > 0, \beta > 0, 0 < \theta < \min(2, 2\alpha/\beta)$ for all $\varepsilon \in (0, 1)$. -/
theorem optParams_feasible {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let (α₁, β₁, θ₁) := optParams₁ ε
    let (α₂, β₂, θ₂) := optParams₂ ε
    (0 < α₁ ∧ 0 < β₁ ∧ 0 < θ₁ ∧ θ₁ < min 2 (2 * α₁ / β₁)) ∧
      (0 < α₂ ∧ 0 < β₂ ∧ 0 < θ₂ ∧ θ₂ < min 2 (2 * α₂ / β₂)) := by
  obtain ⟨hσ0, hσ_lt, _⟩ := sigmaOpt_bounds
  have hσ1 : sigmaOpt < 1 := by linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨⟨zero_lt_one, div_pos h1ε hσ0, by linarith, lt_min (by linarith) ?_⟩,
    ⟨zero_lt_one, div_pos hσ0 h1ε, by linarith, lt_min (by linarith) ?_⟩⟩
  · rw [mul_one, div_div_eq_mul_div, lt_div_iff₀ h1ε]
    nlinarith
  · rw [mul_one, div_div_eq_mul_div, lt_div_iff₀ hσ0]
    nlinarith

/-- The skew-orthogonal permutation matrix $P = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
@[expose] def feasPermMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `feasPermMatrix` belongs to the unitary group `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem feasPermMatrix_mem_unitaryGroup :
    feasPermMatrix ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [feasPermMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unitary similarity between the two optimal parameter matrices:
$P \, T(1, (1-\varepsilon)/\sigma, 2\sigma) \, P^* = T(1, \sigma/(1-\varepsilon), 2(1-\varepsilon))$
for every $\varepsilon \ne 1$. -/
theorem feasPermMatrix_conj_feasIterMatrix {ε : ℝ} (hε1 : ε ≠ 1) :
    feasPermMatrix *
        feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2 *
        feasPermMatrixᴴ =
      feasIterMatrix (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2 := by
  have hσne : sigmaOpt ≠ 0 := sigmaOpt_bounds.1.ne'
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [feasPermMatrix, optParams₁, optParams₂, feasIterMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk]
    field_simp [hσne, h1ε]; ring

/-- Trace and determinant formulas along `optParams₁ ε`. -/
theorem trace_det_feasIterMatrix_optParams₁ (ε : ℝ) :
    (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).trace =
      (8 - 2 * sigmaOpt + 2 * ε) / 5 ∧
    (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).det =
      (3 + 2 * sigmaOpt + 2 * ε - 4 * sigmaOpt * ε) / 5 := by
  have hσne : sigmaOpt ≠ 0 := sigmaOpt_bounds.1.ne'
  refine ⟨?_, ?_⟩
  · rw [trace_feasIterMatrix]; dsimp only [optParams₁]; field_simp [hσne]; ring
  · dsimp only [optParams₁]
    rw [det_feasIterMatrix one_ne_zero]
    have hdet_eq : 1 - 2 * sigmaOpt / 5 - 2 * sigmaOpt * ((1 - ε) / sigmaOpt) / (5 * 1) +
        (2 * sigmaOpt) ^ 2 * ((1 - ε) / sigmaOpt) / (5 * 1) =
        (3 + 2 * sigmaOpt + 2 * ε - 4 * sigmaOpt * ε) / 5 := by
      field_simp [hσne]; ring
    exact hdet_eq

/-- **Limiting spectral radius along `optParams₁ ε`**: as $\varepsilon \to 0^+$, the spectral radius
of `feasIterMatrix` converges to $\sqrt{(3 + 2\sigma)/5} < 2/\sqrt{5}$. -/
theorem tendsto_spectralRadius2x2_optParams₁ :
    Tendsto (fun ε : ℝ ↦
        spectralRadius2x2 (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2))
      (𝓝[>] 0) (𝓝 √((3 + 2 * sigmaOpt) / 5)) := by
  obtain ⟨hσ0, hσ_lt, hσ_eq⟩ := sigmaOpt_bounds
  have hdisc_formula : ∀ ε : ℝ,
      (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).trace ^ 2 -
        4 * (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).det =
      4 * ε * (ε + 18 * sigmaOpt - 2) / 25 := fun ε ↦ by
    obtain ⟨htr, hd⟩ := trace_det_feasIterMatrix_optParams₁ ε
    rw [htr, hd]
    linear_combination (4 / 25 : ℝ) * hσ_eq
  have hev_neg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).trace ^ 2 -
        4 * (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2).det ≤ 0 := by
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 2 - 18 * sigmaOpt :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with ε h0 hhi
    have hε0 : 0 < ε := h0
    rw [hdisc_formula ε]
    have hnum : 4 * ε * (ε + 18 * sigmaOpt - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hε0.le) (by linarith)
    linarith
  have hlim_val : Tendsto (fun ε : ℝ ↦ √((3 + 2 * sigmaOpt + 2 * ε - 4 * sigmaOpt * ε) / 5))
      (𝓝[>] 0) (𝓝 √((3 + 2 * sigmaOpt) / 5)) := by
    have hcont : Continuous (fun ε : ℝ ↦ √((3 + 2 * sigmaOpt + 2 * ε - 4 * sigmaOpt * ε) / 5)) :=
      by fun_prop
    have hval0 : √((3 + 2 * sigmaOpt + 2 * (0 : ℝ) - 4 * sigmaOpt * 0) / 5) =
        √((3 + 2 * sigmaOpt) / 5) := by ring_nf
    rw [← hval0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim_val.congr' (hev_neg.mono fun ε hdisc_le ↦ ?_)
  dsimp only [spectralRadius2x2]
  split_ifs with hgt
  · rw [(trace_det_feasIterMatrix_optParams₁ ε).2]
  · exact absurd hdisc_le hgt

/-- Compare limiting spectral radius $\sqrt{(3 + 2\sigma)/5}$ strictly against the Douglas–Rachford
Friedrichs-angle bound $2 / \sqrt{5}$. -/
theorem limiting_spectralRadius_lt_dr_optimal_rate :
    √((3 + 2 * sigmaOpt) / 5) < 2 / √5 := by
  have hσ_hi : sigmaOpt < 1 / 10 := sigmaOpt_bounds.2.1
  have h5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_sq : (2 / √5 : ℝ) ^ 2 = 4 / 5 := by rw [div_pow, h5_sq]; norm_num
  have hlim_lt : (3 + 2 * sigmaOpt) / 5 < (2 / √5) ^ 2 := by rw [h2_sq]; linarith
  exact (Real.sqrt_lt' (by positivity)).mpr hlim_lt

/-- Operator norm of `Matrix.toEuclideanCLM A` equals the largest singular value
`(Matrix.toEuclideanLin A).singularValues 0` for any $A \in \mathbb{R}^{n \times n}$ with
$n > 0$. -/
theorem opNorm_toEuclideanCLM_eq_singularValues_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ =
      (Matrix.toEuclideanLin (n := Fin n) (m := Fin n) (𝕜 := ℝ) A).singularValues 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  let S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hS : S = Matrix.toEuclideanLin A := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.adjoint S ∘ₗ S
  have hB_symm : B.IsSymmetric := S.isSymmetric_adjoint_comp_self
  have hB_pos : B.IsPositive := S.isPositive_adjoint_comp_self
  have hnorm_sq : ‖T‖ ^ 2 = ‖ContinuousLinearMap.adjoint T ∘L T‖ := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  let b := hB_symm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let lam := hB_symm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hspec_eq : ‖ContinuousLinearMap.adjoint T ∘L T‖ = lam ⟨0, hn⟩ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (hB_pos.nonneg_eigenvalues _ ⟨0, hn⟩)
        fun x ↦ ?_
      have hrep : ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ ^ 2 =
          ∑ i : Fin n, (lam i * b.repr x i) ^ 2 := by
        rw [← b.repr.norm_map ((ContinuousLinearMap.adjoint T ∘L T) x),
          EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have happ : b.repr ((ContinuousLinearMap.adjoint T ∘L T) x) i = b.repr (B x) i := rfl
        rw [happ]
        have heig := hB_symm.eigenvectorBasis_apply_self_apply
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) x i
        change ((hB_symm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).repr
          (B x) i) ^ 2 = (lam i * b.repr x i) ^ 2
        rw [heig]; rfl
      have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (b.repr x i) ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
      have hbd : ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ ^ 2 ≤ (lam ⟨0, hn⟩ * ‖x‖) ^ 2 := by
        rw [hrep, mul_pow, hx_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hli_nn : 0 ≤ lam i := hB_pos.nonneg_eigenvalues _ i
        have hli_le : lam i ≤ lam ⟨0, hn⟩ :=
          hB_symm.eigenvalues_antitone _ (Fin.zero_le i)
        have hsq_le : lam i ^ 2 ≤ lam ⟨0, hn⟩ ^ 2 := pow_le_pow_left₀ hli_nn hli_le 2
        calc (lam i * b.repr x i) ^ 2 = lam i ^ 2 * (b.repr x i) ^ 2 := by ring
          _ ≤ lam ⟨0, hn⟩ ^ 2 * (b.repr x i) ^ 2 := by gcongr
      exact le_of_sq_le_sq hbd (mul_nonneg (hB_pos.nonneg_eigenvalues _ ⟨0, hn⟩) (norm_nonneg x))
    · let e₀ := b ⟨0, hn⟩
      have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 ⟨0, hn⟩
      have he₀_app : (ContinuousLinearMap.adjoint T ∘L T) e₀ = lam ⟨0, hn⟩ • e₀ := by
        change B (hB_symm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨0, hn⟩) =
          (hB_symm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨0, hn⟩ : ℝ) •
            (hB_symm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨0, hn⟩)
        simp [RCLike.ofReal_real_eq_id]
      have hle : lam ⟨0, hn⟩ ≤ ‖ContinuousLinearMap.adjoint T ∘L T‖ := by
        have hle' := (ContinuousLinearMap.adjoint T ∘L T).le_opNorm e₀
        rw [he₀_app, norm_smul, Real.norm_of_nonneg (hB_pos.nonneg_eigenvalues _ ⟨0, hn⟩),
          he₀_norm, mul_one] at hle'
        exact le_trans hle' (le_of_eq (mul_one _))
      exact hle
  have hsing0 : S.singularValues 0 = √(lam ⟨0, hn⟩) :=
    S.singularValues_of_lt (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) hn
  rw [← hS, hsing0, ← Real.sqrt_sq (norm_nonneg T), hnorm_sq, hspec_eq]

/-- Largest singular value squared of a $2 \times 2$ real matrix `M`:
$\sigma_1(M)^2 = \frac{\|M\|_F^2 + \sqrt{(\|M\|_F^2)^2 - 4 \det(M)^2}}{2}$. -/
theorem singularValues_zero_sq_2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanLin (n := Fin 2) (m := Fin 2) (𝕜 := ℝ) M).singularValues 0 ^ 2 =
      ((M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) +
        √((M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) ^ 2 - 4 * M.det ^ 2)) / 2 := by
  let S := Matrix.toEuclideanLin (n := Fin 2) (m := Fin 2) (𝕜 := ℝ) M
  let B := LinearMap.adjoint S ∘ₗ S
  have hB_symm : B.IsSymmetric := S.isSymmetric_adjoint_comp_self
  have hsq : S.singularValues 0 ^ 2 =
      hB_symm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) ⟨0, by norm_num⟩ :=
    S.sq_singularValues_of_lt (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (by norm_num)
  have hG_eq : B = Matrix.toEuclideanLin (Mᵀ * M) := by
    have hadj : LinearMap.adjoint S = Matrix.toEuclideanLin (Mᵀ) := by
      have h1 := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (m := Fin 2) (n := Fin 2)
        (𝕜 := ℝ) M)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, S] using h1.symm
    change LinearMap.adjoint S ∘ₗ S = Matrix.toEuclideanLin (Mᵀ * M)
    rw [hadj]
    exact (Matrix.toLpLin_mul 2 2 2 Mᵀ M).symm
  have htr : (Mᵀ * M).trace = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdet : (Mᵀ * M).det = M.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hchar : B.charpoly = (Mᵀ * M).charpoly := by
    rw [hG_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.charpoly_toLin (Mᵀ * M) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let l0 : ℝ :=
    hB_symm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) ⟨0, by norm_num⟩
  let l1 : ℝ :=
    hB_symm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) ⟨1, by norm_num⟩
  have hl_ge : l1 ≤ l0 := hB_symm.eigenvalues_antitone _ (by decide)
  have hchar_fac : B.charpoly =
      (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) := by
    rw [hB_symm.charpoly_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)), Fin.prod_univ_two]
    rfl
  have hcoeff : l0 + l1 = (Mᵀ * M).trace ∧ l0 * l1 = (Mᵀ * M).det := by
    have heq : (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) =
        Polynomial.X ^ 2 - Polynomial.C (Mᵀ * M).trace * Polynomial.X +
          Polynomial.C (Mᵀ * M).det := by
      rw [← hchar_fac, hchar, Matrix.charpoly_fin_two]
    have hx : ∀ r : ℝ, (r - l0) * (r - l1) = r ^ 2 - (Mᵀ * M).trace * r + (Mᵀ * M).det :=
      fun r ↦ by
        have h := congrArg (fun p : Polynomial ℝ ↦ p.eval r) heq
        simpa using h
    have hx0 := hx 0
    have hx1 := hx 1
    exact ⟨by linarith, by linarith⟩
  have hdisc : (Mᵀ * M).trace ^ 2 - 4 * (Mᵀ * M).det = (l0 - l1) ^ 2 := by
    rw [← hcoeff.1, ← hcoeff.2]; ring
  rw [hsq, show hB_symm.eigenvalues _ ⟨0, by norm_num⟩ = l0 from rfl, ← htr, ← hdet, hdisc,
    Real.sqrt_sq (sub_nonneg.mpr hl_ge), ← hcoeff.1]
  ring

/-- **Limiting largest singular value along `optParams₁ ε`**: as $\varepsilon \to 0^+$, the
largest singular value of `feasIterMatrix` converges to
$\sqrt{1 + 2(1 - \sigma)(\sqrt{\sigma^2 + 4} - \sigma)/5} > 1$. -/
theorem tendsto_singularValues_zero_optParams₁ :
    Tendsto (fun ε : ℝ ↦
        (Matrix.toEuclideanLin
          (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)).singularValues 0)
      (𝓝[>] 0) (𝓝 √(1 + 2 * (1 - sigmaOpt) * (√(sigmaOpt ^ 2 + 4) - sigmaOpt) / 5)) := by
  have hσne : sigmaOpt ≠ 0 := sigmaOpt_bounds.1.ne'
  have hσ_eq : sigmaOpt ^ 2 - 18 * sigmaOpt + 1 = 0 := sigmaOpt_bounds.2.2
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦
    feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2
  let F : ℝ → ℝ := fun ε ↦ (M ε 0 0 ^ 2 + M ε 0 1 ^ 2 + M ε 1 0 ^ 2 + M ε 1 1 ^ 2)
  let G : ℝ → ℝ := fun ε ↦ ((F ε + √(F ε ^ 2 - 4 * (M ε).det ^ 2)) / 2)
  have hsing_eq : ∀ ε : ℝ, (Matrix.toEuclideanLin (M ε)).singularValues 0 = √(G ε) := fun ε ↦ by
    rw [← Real.sqrt_sq (LinearMap.singularValues_nonneg _ 0), singularValues_zero_sq_2x2]
  have hF_cont : Continuous F := by
    dsimp only [F, M, feasIterMatrix, optParams₁]
    fun_prop
  have hdet_cont : Continuous (fun ε ↦ (M ε).det) := by
    dsimp only [M, feasIterMatrix, optParams₁]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    fun_prop
  have hG_cont : Continuous G := by
    dsimp only [G]
    fun_prop
  have hF0 : F 0 = (10 + 4 * sigmaOpt * (sigmaOpt - 1)) / 5 := by
    have hM00 : M 0 0 0 = 1 - 2 * sigmaOpt / 5 := by
      simp [M, feasIterMatrix, optParams₁]
    have hM01 : M 0 0 1 = -(4 * sigmaOpt / 5) := by
      simp [M, feasIterMatrix, optParams₁]; ring
    have hM10 : M 0 1 0 = 4 / 5 := by
      simp [M, feasIterMatrix, optParams₁]; field_simp [hσne]; ring
    have hM11 : M 0 1 1 = 3 / 5 := by
      simp [M, feasIterMatrix, optParams₁]; field_simp [hσne]; ring
    dsimp only [F]
    rw [hM00, hM01, hM10, hM11]
    ring
  have hdet0 : (M 0).det = (3 + 2 * sigmaOpt) / 5 := by
    have := (trace_det_feasIterMatrix_optParams₁ 0).2
    simpa [M] using this
  have hdisc0 : F 0 ^ 2 - 4 * (M 0).det ^ 2 =
      (4 * (1 - sigmaOpt) / 5) ^ 2 * (sigmaOpt ^ 2 + 4) := by
    rw [hF0, hdet0]
    have hσ2 : sigmaOpt ^ 2 = 18 * sigmaOpt - 1 := by linarith
    have hσ3 : sigmaOpt ^ 3 = 323 * sigmaOpt - 18 := by
      calc sigmaOpt ^ 3 = sigmaOpt * sigmaOpt ^ 2 := by ring
        _ = sigmaOpt * (18 * sigmaOpt - 1) := by rw [hσ2]
        _ = 18 * sigmaOpt ^ 2 - sigmaOpt := by ring
        _ = 18 * (18 * sigmaOpt - 1) - sigmaOpt := by rw [hσ2]
        _ = 323 * sigmaOpt - 18 := by ring
    have hσ4 : sigmaOpt ^ 4 = 5796 * sigmaOpt - 323 := by
      calc sigmaOpt ^ 4 = sigmaOpt * sigmaOpt ^ 3 := by ring
        _ = sigmaOpt * (323 * sigmaOpt - 18) := by rw [hσ3]
        _ = 323 * sigmaOpt ^ 2 - 18 * sigmaOpt := by ring
        _ = 323 * (18 * sigmaOpt - 1) - 18 * sigmaOpt := by rw [hσ2]
        _ = 5796 * sigmaOpt - 323 := by ring
    have hlhs : ((10 + 4 * sigmaOpt * (sigmaOpt - 1)) / 5) ^ 2 - 4 * ((3 + 2 * sigmaOpt) / 5) ^ 2 =
        (83712 * sigmaOpt - 4608) / 25 := by
      calc ((10 + 4 * sigmaOpt * (sigmaOpt - 1)) / 5) ^ 2 - 4 * ((3 + 2 * sigmaOpt) / 5) ^ 2
          = (16 * sigmaOpt ^ 4 - 32 * sigmaOpt ^ 3 + 80 * sigmaOpt ^ 2 - 128 * sigmaOpt + 64) /
              25 := by ring
        _ = (16 * (5796 * sigmaOpt - 323) - 32 * (323 * sigmaOpt - 18) +
              80 * (18 * sigmaOpt - 1) - 128 * sigmaOpt + 64) / 25 := by rw [hσ4, hσ3, hσ2]
        _ = (83712 * sigmaOpt - 4608) / 25 := by ring
    have hrhs : (4 * (1 - sigmaOpt) / 5) ^ 2 * (sigmaOpt ^ 2 + 4) =
        (83712 * sigmaOpt - 4608) / 25 := by
      calc (4 * (1 - sigmaOpt) / 5) ^ 2 * (sigmaOpt ^ 2 + 4)
          = (16 * sigmaOpt ^ 4 - 32 * sigmaOpt ^ 3 + 80 * sigmaOpt ^ 2 - 128 * sigmaOpt + 64) /
              25 := by ring
        _ = (16 * (5796 * sigmaOpt - 323) - 32 * (323 * sigmaOpt - 18) +
              80 * (18 * sigmaOpt - 1) - 128 * sigmaOpt + 64) / 25 := by rw [hσ4, hσ3, hσ2]
        _ = (83712 * sigmaOpt - 4608) / 25 := by ring
    exact hlhs.trans hrhs.symm
  have hG0 : G 0 = 1 + 2 * (1 - sigmaOpt) * (√(sigmaOpt ^ 2 + 4) - sigmaOpt) / 5 := by
    dsimp only [G]
    rw [hdisc0, hF0, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (by linarith [sigmaOpt_bounds.2.1]))
        (by norm_num))]
    ring
  have hsing_eq' : (fun ε : ℝ ↦ (Matrix.toEuclideanLin (M ε)).singularValues 0) =
      fun ε ↦ √(G ε) := funext hsing_eq
  rw [hsing_eq', ← hG0]
  exact (Continuous.sqrt hG_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Strict lower bound $\sqrt{1 + 2(1 - \sigma)(\sqrt{\sigma^2 + 4} - \sigma)/5} > 1$. -/
theorem one_lt_limiting_singularValue :
    1 < √(1 + 2 * (1 - sigmaOpt) * (√(sigmaOpt ^ 2 + 4) - sigmaOpt) / 5) := by
  obtain ⟨hσ0, hσ_lt, _⟩ := sigmaOpt_bounds
  have h4 : sigmaOpt < √(sigmaOpt ^ 2 + 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_; linarith
  have hpos : 0 < 2 * (1 - sigmaOpt) * (√(sigmaOpt ^ 2 + 4) - sigmaOpt) / 5 := by
    have : 0 < 1 - sigmaOpt := by linarith
    have : 0 < √(sigmaOpt ^ 2 + 4) - sigmaOpt := sub_pos.mpr h4
    positivity
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- For sufficiently small $\varepsilon \in (0, 1)$, both optimal parameter choices produce
convergent iteration operators on the 2D feasibility problem whose operator norm exceeds $1$,
hence are neither nonexpansive nor averaged. -/
theorem exists_eps_optParams_not_isAveraged :
    ∃ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ z₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k : ℕ ↦ (extendedDROp
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal (feasLine₁ (1 / 2))))
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal feasLine₂))
          (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)^[k] z₀) atTop (𝓝 0)) ∧
      (¬ LipschitzWith 1 (extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal (feasLine₁ (1 / 2))))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal feasLine₂))
        (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)) ∧
      (∀ μ : ℝ, ¬ IsAveraged μ (extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal (feasLine₁ (1 / 2))))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal feasLine₂))
        (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)) := by
  have hev_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 < (Matrix.toEuclideanLin
        (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)).singularValues 0 :=
    tendsto_singularValues_zero_optParams₁.eventually (lt_mem_nhds one_lt_limiting_singularValue)
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε h0 h1
    exact ⟨h0, h1⟩
  obtain ⟨ε, hε_sing, hε_Ioo⟩ := (hev_norm.and hev_Ioo).exists
  have hfeas := (optParams_feasible hε_Ioo.1 hε_Ioo.2).1
  have hlip_not : ¬ LipschitzWith 1 (extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2) := by
    have hlin : extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal (feasLine₁ (1 / 2))))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal feasLine₂))
        (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2 =
      (Matrix.toEuclideanLin
        (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      extendedDROp_feasLines_half_eq_toEuclideanLin hfeas.1 hfeas.2.1 (optParams₁ ε).2.2
    rw [hlin]
    intro hlip
    have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hd := hlip.dist_le_mul x 0
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero, map_zero] at hd
      have happ : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2) x =
          Matrix.toEuclideanLin
            (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2) x :=
        DFunLike.congr_fun
          (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin
            (feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)) x
      rw [happ, one_mul]
      exact hd
    rw [opNorm_toEuclideanCLM_eq_singularValues_zero (by norm_num)] at hnorm_le
    linarith
  refine ⟨ε, hε_Ioo, fun z₀ ↦ tendsto_iterate_extendedDROp_feasLines_half_zero
    hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2 z₀, hlip_not, fun μ hμ ↦
    hlip_not hμ.lipschitzWith_one⟩

/-- Both optimal parameter families `optParams₁ ε` and `optParams₂ ε` satisfy the convergence,
non-nonexpansiveness, and non-averagedness conclusions for sufficiently small
$\varepsilon \in (0, 1)$, matching via the unitary similarity `feasPermMatrix`. -/
theorem exists_eps_both_optParams_not_isAveraged :
    ∃ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ z₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k : ℕ ↦ (extendedDROp
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal (feasLine₁ (1 / 2))))
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal feasLine₂))
          (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)^[k] z₀) atTop (𝓝 0)) ∧
      (∀ μ : ℝ, ¬ IsAveraged μ (extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal (feasLine₁ (1 / 2))))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal feasLine₂))
        (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2)) ∧
      (∀ z₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k : ℕ ↦ (extendedDROp
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal (feasLine₁ (1 / 2))))
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (indicatorEReal feasLine₂))
          (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2)^[k] z₀) atTop (𝓝 0)) ∧
      (∀ μ : ℝ, ¬ IsAveraged μ (extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal (feasLine₁ (1 / 2))))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (indicatorEReal feasLine₂))
        (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2)) := by
  obtain ⟨ε, hε_Ioo, hconv1, hlip1, hnot1⟩ := exists_eps_optParams_not_isAveraged
  have hfeas2 := (optParams_feasible hε_Ioo.1 hε_Ioo.2).2
  have hfeas1 := (optParams_feasible hε_Ioo.1 hε_Ioo.2).1
  let M₁ := feasIterMatrix (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2
  let M₂ := feasIterMatrix (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2
  have hsim : feasPermMatrix * M₁ * feasPermMatrixᴴ = M₂ :=
    feasPermMatrix_conj_feasIterMatrix hε_Ioo.2.ne
  have hlin1 : extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      (optParams₁ ε).1 (optParams₁ ε).2.1 (optParams₁ ε).2.2 =
      (Matrix.toEuclideanLin M₁ :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    extendedDROp_feasLines_half_eq_toEuclideanLin hfeas1.1 hfeas1.2.1 (optParams₁ ε).2.2
  have hlin2 : extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2 =
      (Matrix.toEuclideanLin M₂ :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    extendedDROp_feasLines_half_eq_toEuclideanLin hfeas2.1 hfeas2.2.1 (optParams₂ ε).2.2
  have hnot2 : ∀ μ : ℝ, ¬ IsAveraged μ (extendedDROp
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal (feasLine₁ (1 / 2))))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (indicatorEReal feasLine₂))
      (optParams₂ ε).1 (optParams₂ ε).2.1 (optParams₂ ε).2.2) := by
    intro μ hμ
    have hlip2 : LipschitzWith 1 (Matrix.toEuclideanLin M₂ :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      rw [← hlin2]; exact hμ.lipschitzWith_one
    have hP_unit := feasPermMatrix_mem_unitaryGroup
    have hM1_eq : M₁ = feasPermMatrixᴴ * M₂ * feasPermMatrix := by
      have hP1 : feasPermMatrixᴴ * feasPermMatrix = 1 :=
        Unitary.star_mul_self_of_mem hP_unit
      calc M₁ = 1 * M₁ * 1 := by simp
        _ = (feasPermMatrixᴴ * feasPermMatrix) * M₁ * (feasPermMatrixᴴ * feasPermMatrix) := by
            rw [hP1]
        _ = feasPermMatrixᴴ * (feasPermMatrix * M₁ * feasPermMatrixᴴ) * feasPermMatrix := by
            simp only [Matrix.mul_assoc]
        _ = feasPermMatrixᴴ * M₂ * feasPermMatrix := by rw [hsim]
    have hnorm_P : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖Matrix.toEuclideanLin feasPermMatrix v‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖Matrix.toEuclideanLin feasPermMatrix v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have h0 : Matrix.toEuclideanLin feasPermMatrix v 0 = v 1 := by
          change (feasPermMatrix *ᵥ v.ofLp) 0 = v.ofLp 1
          simp [feasPermMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        have h1 : Matrix.toEuclideanLin feasPermMatrix v 1 = -v 0 := by
          change (feasPermMatrix *ᵥ v.ofLp) 1 = -v.ofLp 0
          simp [feasPermMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        rw [h0, h1]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hnorm_Ph : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖Matrix.toEuclideanLin feasPermMatrixᴴ v‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖Matrix.toEuclideanLin feasPermMatrixᴴ v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have h0 : Matrix.toEuclideanLin feasPermMatrixᴴ v 0 = -v 1 := by
          change (feasPermMatrixᴴ *ᵥ v.ofLp) 0 = -v.ofLp 1
          simp [feasPermMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        have h1 : Matrix.toEuclideanLin feasPermMatrixᴴ v 1 = v 0 := by
          change (feasPermMatrixᴴ *ᵥ v.ofLp) 1 = v.ofLp 0
          simp [feasPermMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        rw [h0, h1]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hlip1' : LipschitzWith 1 (Matrix.toEuclideanLin M₁ :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
      have hcomp : Matrix.toEuclideanLin M₁ (x - y) =
          Matrix.toEuclideanLin feasPermMatrixᴴ
            (Matrix.toEuclideanLin M₂ (Matrix.toEuclideanLin feasPermMatrix (x - y))) := by
        rw [hM1_eq]
        change Matrix.toLpLin 2 2 (feasPermMatrixᴴ * M₂ * feasPermMatrix) (x - y) =
          Matrix.toLpLin 2 2 feasPermMatrixᴴ
            (Matrix.toLpLin 2 2 M₂ (Matrix.toLpLin 2 2 feasPermMatrix (x - y)))
        rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul]
        rfl
      rw [hcomp, hnorm_Ph]
      have hd := hlip2.dist_le_mul (Matrix.toEuclideanLin feasPermMatrix (x - y)) 0
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero, map_zero] at hd
      exact hd.trans_eq (hnorm_P (x - y))
    exact hlip1 (hlin1 ▸ hlip1')
  exact ⟨ε, hε_Ioo, hconv1, hnot1, fun z₀ ↦ tendsto_iterate_extendedDROp_feasLines_half_zero
    hfeas2.1 hfeas2.2.1 hfeas2.2.2.1 hfeas2.2.2.2 z₀, hnot2⟩

/-- Concrete subdifferential witness on $\mathbb{R}^2$: there exist $f, g \in
\Gamma_0(\mathbb{R}^2)$ and feasible parameters $(\alpha, \beta, \theta)$ satisfying
$0 < \theta < \min(2, 2\alpha/\beta)$ such that `extendedDROp` converges on every initial point
yet is not $\mu$-averaged for any $\mu \in \mathbb{R}$. -/
theorem exists_subdifferential_not_isAveraged_extendedDROp :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (α β θ : ℝ),
      VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      0 < α ∧ 0 < β ∧ 0 < θ ∧ θ < min 2 (2 * α / β) ∧
      (∀ z₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k : ℕ ↦ (extendedDROp
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          α β θ)^[k] z₀) atTop (𝓝 0)) ∧
      (∀ μ : ℝ, ¬ IsAveraged μ (extendedDROp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
        α β θ)) := by
  obtain ⟨ε, hε, hconv, _, hnot⟩ := exists_eps_optParams_not_isAveraged
  have hfeas := (optParams_feasible hε.1 hε.2).1
  have h1 := feasLine₁_nonempty_closed_convex (1 / 2)
  have h2 := feasLine₂_nonempty_closed_convex
  have hind1 : indicatorEReal (feasLine₁ (1 / 2)) = charIndicator (feasLine₁ (1 / 2)) := by
    ext z
    by_cases hz : z ∈ feasLine₁ (1 / 2)
    · rw [indicatorEReal_of_mem hz, charIndicator_of_mem hz]
    · rw [indicatorEReal_of_notMem hz, charIndicator_of_notMem hz]
  have hind2 : indicatorEReal feasLine₂ = charIndicator feasLine₂ := by
    ext z
    by_cases hz : z ∈ feasLine₂
    · rw [indicatorEReal_of_mem hz, charIndicator_of_mem hz]
    · rw [indicatorEReal_of_notMem hz, charIndicator_of_notMem hz]
  refine ⟨indicatorEReal (feasLine₁ (1 / 2)), indicatorEReal feasLine₂,
    (optParams₁ ε).1, (optParams₁ ε).2.1, (optParams₁ ε).2.2, ?_, ?_,
    hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, hconv, hnot⟩
  · rw [hind1]; exact inGamma0_charIndicator_iff.mpr h1
  · rw [hind2]; exact inGamma0_charIndicator_iff.mpr h2

end FeasibilityRateAndInvertibility

end Papers.arxiv_2511_19637


