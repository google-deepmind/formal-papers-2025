module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phan Quoc Khanh, Le Ba Khiet, "On the
   Equilibria Computation of Set-Valued Lur'e Dynamical Systems", arXiv:2505.15006,
   https://arxiv.org/abs/2505.15006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Papers.arxiv_2505_15006.QuasiVariationalInequalities

import Mathlib.Analysis.Convex.Continuous

/-!
# Applications to Nash Games and Numerical Example (Sections 5 and 6)

This module formalizes Sections 5 and 6 of Phan Quoc Khanh and Le Ba Khiet, *On the Equilibria
Computation of Set-Valued Lur'e Dynamical Systems* (`arXiv:2505.15006`):

1. **Nash quasi-equilibria and QVI / composite inclusion reductions (Section 5)**:
   - Definition 2: $m$-player Nash quasi-equilibrium $x = (x^1, \dots, x^m)$
     where each player $i$ minimizes $g_i(\cdot, x^{-i})$ subject to $x^i \in C^i(x^{-i})$
     (`IsNashQuasiEquilibrium`).
   - Example 1: separable bilinear-type costs
     $g_i(x^i, x^{-i}) = \langle g_{i1}(x^{-i}), x^i \rangle + g_{i2}(x^{-i})$ with moving sets
     $C^i(x^{-i}) = K_i - c_i g_{i1}(x^{-i})$ ($c_i \ge 0$, $K_i$ convex) reduce equivalently to
     the quasi-variational inequality $0 \in f(x) + N_\Omega(x + D f(x))$ with
     $D = \mathrm{diag}(c_1, \dots, c_m) \ge 0$ (`example1_separable_nashQuasiEquilibrium_iff_qvi`).
   - Example 2: composite costs $g_i(x^i, x^{-i}) = f_i(x^i, x^{-i}) + h_i(x^i + u_i(x^{-i}))$
     with convex differentiable $f_i(\cdot, x^{-i})$ and convex $h_i$ reduce equivalently to
     $0 \in f(x) + F(x + u(x))$ for maximal monotone
     $F(x) = (\partial h_1(x^1), \dots, \partial h_m(x^m))$
     (`example2_isMaximalMonotone_subdifferentialProd`,
     `example2_composite_nashQuasiEquilibrium_iff_inclusion`), and when $f_i$ is linear in $x^i$
     and $u_i(x^{-i}) = d_i f_{i1}(x^{-i})$ ($d_i \ge 0$), to $0 \in f(x) + F(x + D f(x))$
     (`example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion`).
2. **Concrete two-dimensional Lur'e system and convergence of Algorithm 1 (Section 6)**:
   - Explicit system on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with
     $f = \begin{pmatrix} 9 & -1 \\ 1 & 8 \end{pmatrix}$, $B = C = I$,
     $D = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$, and componentwise set-valued sign
     $\mathcal{F}(x) = (\mathrm{Sign}(x_1), \mathrm{Sign}(x_2))^\top$ (`ex6f`, `ex6D`, `ex6Sign`,
     `ex6F`).
   - Verification of maximal monotonicity (`ex6_isMaximalMonotone_F`), standing Assumptions 1–3
     with $P = I$ and $L_f = 10$ (`ex6_assumptions_1_2_3`), uniqueness of the equilibrium
     $x^* = (0, 0)$ (`ex6_zero_is_unique_equilibrium`), strong convergence of Algorithm 1 to
     $(0, 0)$ for $0 < \gamma < 0.1$ (`ex6_alg1_converges_to_zero`,
     `ex6_alg1_converges_to_zero_at_one_twentieth`), and divergence at the printed value
     $\gamma = 0.5$ from $x_0 = (1, 2)^\top$ (`ex6_alg1_diverges_at_half`).

## Main declarations

- `IsNashQuasiEquilibrium`, `blockDiagOp`, `isPosSemidef_blockDiagOp`,
  `example1_separable_nashQuasiEquilibrium_iff_qvi`.
- `subdifferentialProd`, `example2_isMaximalMonotone_subdifferentialProd`,
  `example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional`,
  `example2_composite_nashQuasiEquilibrium_iff_inclusion`,
  `example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion`.
- `ex6f`, `ex6D`, `ex6Sign`, `ex6F`, `ex6_isMaximalMonotone_F`, `ex6_assumptions_1_2_3`,
  `ex6_zero_is_unique_equilibrium`, `ex6_alg1_converges_to_zero`,
  `ex6_alg1_converges_to_zero_at_one_twentieth`, `ex6_alg1_diverges_at_half`.

## Source correspondence

Anchored to `Khanh_Khiet_2025.tex`
(`arXiv:2505.15006v1`, Sections 5–6):
- Definition 2: `IsNashQuasiEquilibrium`.
- Example 1 (Section 5): `blockDiagOp`, `isPosSemidef_blockDiagOp`,
  `example1_separable_nashQuasiEquilibrium_iff_qvi`.
- Example 2 (Section 5, `Khanh_Khiet_2025.tex:738-773`): `subdifferentialProd`,
  `example2_isMaximalMonotone_subdifferentialProd`,
  `example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional`,
  `example2_composite_nashQuasiEquilibrium_iff_inclusion`,
  `example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion`.
- Section 6 Numerical Example (`Khanh_Khiet_2025.tex:775-822`): `ex6f`, `ex6D`, `ex6Sign`,
  `ex6F`, `ex6_isMaximalMonotone_F`, `ex6_assumptions_1_2_3`, `ex6_zero_is_unique_equilibrium`,
  `ex6_alg1_converges_to_zero`, `ex6_alg1_converges_to_zero_at_one_twentieth`,
  `ex6_alg1_diverges_at_half`.

## Formalization Notes

- `example2_isMaximalMonotone_subdifferentialProd` generalizes Example 2 from $\mathbb{R}^n$ to
  general real Hilbert spaces $H_i$, where `Continuous (h i)` is mathematically required; on
  finite-dimensional spaces, `example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional`
  derives continuity automatically from convexity on `Set.univ`.
- In Section 6 (`Khanh_Khiet_2025.tex:808`), the manuscript prints $\gamma = 0.5$ with
  $x_0 = (1, 2)^\top$, which violates the Theorem 1 bound $\gamma < (\|P\| L_f)^{-1}$ and fails to
  converge (`ex6_alg1_diverges_at_half`), while `ex6_alg1_converges_to_zero` establishes
  convergence for all $0 < \gamma < 0.1$ (e.g. $\gamma = 0.05$).
-/

public section

open Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace Matrix NNReal Pointwise

namespace Papers.arxiv_2505_15006

/-! ### Section 5: Nash Quasi-Equilibria -/

section NashGames

/-- **Definition 2**: a strategy profile $x = (x^i)_{i \in \iota}$ is a
*Nash quasi-equilibrium* if for every player $i$, $x^i \in C^i(x^{-i})$ and $x^i$ minimizes
$g_i(\cdot, x^{-i})$ over $C^i(x^{-i})$. -/
@[nolint defsWithUnderscore]
def IsNashQuasiEquilibrium {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    (g : ι → (∀ j : ι, H j) → ℝ) (C : ∀ i : ι, (∀ j : ι, H j) → Set (H i))
    (x : ∀ j : ι, H j) : Prop :=
  ∀ i : ι, x i ∈ C i x ∧ IsMinOn (fun xi ↦ g i (Function.update x i xi)) (C i x) (x i)

/-- Product constraint set $\prod_{i \in \iota} K_i$ in `PiLp 2 H`. -/
@[nolint defsWithUnderscore]
def prodConstraintSet {ι : Type*} {H : ι → Type*} (K : ∀ i : ι, Set (H i)) : Set (PiLp 2 H) :=
  {z : PiLp 2 H | ∀ i : ι, z.ofLp i ∈ K i}

/-- Product operator $z \mapsto (\mathrm{op}_i(z))_{i \in \iota}$ on `PiLp 2 H`. -/
@[nolint defsWithUnderscore]
def prodPlayerOp {ι : Type*} {H : ι → Type*} (op : ∀ i : ι, (∀ j : ι, H j) → H i)
    (z : PiLp 2 H) : PiLp 2 H :=
  WithLp.toLp 2 (fun i ↦ op i z.ofLp)

section ProductHilbert

variable {ι : Type*} [Fintype ι]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Diagonal block scaling operator $D = \mathrm{diag}(c_i)_{i \in \iota}$ on $\ell^2$-product
Hilbert space `PiLp 2 H`. -/
@[nolint defsWithUnderscore]
noncomputable def blockDiagOp (c : ι → ℝ) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ c i • x.ofLp i)
      map_add' := fun x y ↦ by
        ext i
        simp [smul_add]
      map_smul' := fun a x ↦ by
        ext i
        simp [smul_smul, mul_comm] }
    (∑ i : ι, ‖c i‖)
    fun x ↦ by
      have hnonneg : 0 ≤ ∑ i : ι, ‖c i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnonneg (norm_nonneg _)),
        PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      calc ∑ i : ι, ‖c i • x.ofLp i‖ ^ 2
          = ∑ i : ι, ‖c i‖ ^ 2 * ‖x.ofLp i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [norm_smul, mul_pow]
        _ ≤ ∑ i : ι, (∑ j : ι, ‖c j‖) ^ 2 * ‖x.ofLp i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle : ‖c i‖ ≤ ∑ j : ι, ‖c j‖ :=
              Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ i)
            nlinarith [norm_nonneg (c i)]
        _ = (∑ j : ι, ‖c j‖) ^ 2 * ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
            rw [← Finset.mul_sum]

@[simp, grind =]
theorem blockDiagOp_apply (c : ι → ℝ) (x : PiLp 2 H) (i : ι) :
    (blockDiagOp c x).ofLp i = c i • x.ofLp i := by
  simp [blockDiagOp]

/-- When $c_i \ge 0$ for all $i$, $D = \mathrm{diag}(c_i)$ is positive semidefinite. -/
theorem isPosSemidef_blockDiagOp {c : ι → ℝ} (hc : ∀ i : ι, 0 ≤ c i) :
    @IsPosSemidef (PiLp 2 H) inferInstance inferInstance (blockDiagOp c) := by
  rw [@isPosSemidef_iff (PiLp 2 H) inferInstance inferInstance]
  intro x
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [blockDiagOp_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_nonneg (hc i) (sq_nonneg _)

/-- Separable player cost $g_i(x^i, x^{-i}) = \langle g_{i1}(x^{-i}), x^i \rangle + g_{i2}(x^{-i})$
of Example 1 (Section 5). -/
@[nolint defsWithUnderscore]
def separableNashCost (g₁ : ∀ i : ι, (∀ j : ι, H j) → H i) (g₂ : ι → (∀ j : ι, H j) → ℝ)
    (i : ι) (z : ∀ j : ι, H j) : ℝ :=
  ⟪g₁ i z, z i⟫_ℝ + g₂ i z

/-- Moving strategy set $C^i(x^{-i}) = K_i - c_i g_{i1}(x^{-i})$ of Example 1 (Section 5). -/
@[nolint defsWithUnderscore]
def separableNashStrategySet (g₁ : ∀ i : ι, (∀ j : ι, H j) → H i)
    (K : ∀ i : ι, Set (H i)) (c : ι → ℝ) (i : ι) (z : ∀ j : ι, H j) : Set (H i) :=
  {xi : H i | xi + c i • g₁ i z ∈ K i}

/-- **Example 1 (Section 5)**: if each player's cost has the separable form
$g_i(x^i, x^{-i}) = \langle g_{i1}(x^{-i}), x^i \rangle + g_{i2}(x^{-i})$ and strategy set
$C^i(x^{-i}) = K_i - c_i g_{i1}(x^{-i})$ with $c_i \ge 0$, then $x$ is a Nash quasi-equilibrium
if and only if $x$ solves the QVI $0 \in f(x) + N_\Omega(x + D f(x))$ where
$\Omega = \prod_i K_i$, $f(x)_i = g_{i1}(x^{-i})$, and $D = \mathrm{diag}(c_i)$. -/
theorem example1_separable_nashQuasiEquilibrium_iff_qvi [DecidableEq ι]
    (g₁ : ∀ i : ι, (∀ j : ι, H j) → H i)
    (hg₁_indep : ∀ (i : ι) (x y : ∀ j : ι, H j), (∀ j ≠ i, x j = y j) → g₁ i x = g₁ i y)
    (g₂ : ι → (∀ j : ι, H j) → ℝ)
    (hg₂_indep : ∀ (i : ι) (x y : ∀ j : ι, H j), (∀ j ≠ i, x j = y j) → g₂ i x = g₂ i y)
    (K : ∀ i : ι, Set (H i)) (c : ι → ℝ) (x : ∀ j : ι, H j) :
    IsNashQuasiEquilibrium (separableNashCost g₁ g₂) (separableNashStrategySet g₁ K c) x ↔
      @IsQVISol (PiLp 2 H) inferInstance inferInstance
        (prodConstraintSet K) (blockDiagOp c) (prodPlayerOp g₁) (WithLp.toLp 2 x) := by
  let g := separableNashCost g₁ g₂
  let C := separableNashStrategySet g₁ K c
  let Ω := prodConstraintSet K
  let f := prodPlayerOp g₁
  change IsNashQuasiEquilibrium g C x ↔
    @IsQVISol (PiLp 2 H) inferInstance inferInstance Ω (blockDiagOp c) f (WithLp.toLp 2 x)
  rw [IsNashQuasiEquilibrium, @isQVISol_iff (PiLp 2 H) inferInstance inferInstance]
  have hg₁_upd : ∀ (i : ι) (xi : H i), g₁ i (Function.update x i xi) = g₁ i x :=
    fun i xi ↦ hg₁_indep i _ x fun j hj ↦ Function.update_of_ne hj xi x
  have hg₂_upd : ∀ (i : ι) (xi : H i), g₂ i (Function.update x i xi) = g₂ i x :=
    fun i xi ↦ hg₂_indep i _ x fun j hj ↦ Function.update_of_ne hj xi x
  have hmemΩ : (∀ i : ι, x i ∈ C i x) ↔ WithLp.toLp 2 x + blockDiagOp c (f (WithLp.toLp 2 x)) ∈ Ω :=
    Iff.rfl
  constructor
  · intro h
    refine ⟨hmemΩ.mp fun i ↦ (h i).1, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hmin := (h i).2
    rw [isMinOn_iff] at hmin
    have hyi_mem : y.ofLp i - c i • g₁ i x ∈ C i x := by
      change (y.ofLp i - c i • g₁ i x) + c i • g₁ i x ∈ K i
      rw [sub_add_cancel]
      exact hy i
    have hineq := hmin (y.ofLp i - c i • g₁ i x) hyi_mem
    simp only [g, separableNashCost, hg₁_upd, hg₂_upd, Function.update_self] at hineq
    have hlin : ⟪g₁ i x, (y.ofLp i - c i • g₁ i x) - x i⟫_ℝ ≥ 0 := by
      rw [inner_sub_right]
      linarith
    have hdiff : (y.ofLp i - c i • g₁ i x) - x i = y.ofLp i - (x i + c i • g₁ i x) := by abel
    rw [hdiff] at hlin
    change ⟪-g₁ i x, y.ofLp i - (x i + c i • g₁ i x)⟫_ℝ ≤ 0
    rw [inner_neg_left]
    linarith
  · rintro ⟨hxΩ, hvi⟩ i
    refine ⟨hmemΩ.mpr hxΩ i, ?_⟩
    rw [isMinOn_iff]
    intro xi hxi
    change xi + c i • g₁ i x ∈ K i at hxi
    simp only [g, separableNashCost, hg₁_upd, hg₂_upd, Function.update_self]
    let y : PiLp 2 H := WithLp.toLp 2
      (Function.update (fun j ↦ x j + c j • g₁ j x) i (xi + c i • g₁ i x))
    have hyΩ : y ∈ Ω := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [y] using hxi
      · simpa [y, f, prodPlayerOp, hji] using hxΩ j
    have hineq := hvi y hyΩ
    rw [PiLp.inner_apply] at hineq
    have hsum_single :
        ∑ j : ι, ⟪(-f (WithLp.toLp 2 x)).ofLp j,
          (y - (WithLp.toLp 2 x + blockDiagOp c (f (WithLp.toLp 2 x)))).ofLp j⟫_ℝ =
        ⟪-g₁ i x, xi - x i⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · dsimp only [f, prodPlayerOp]
        simp [y]
      · intro j _ hji
        dsimp only [f, prodPlayerOp]
        simp [y, hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum_single, inner_neg_left, inner_sub_right] at hineq
    linarith

/-- Product subdifferential operator $F(x) = \prod_{i \in \iota} \partial h_i(x^i)$ on
`PiLp 2 H`. -/
@[nolint defsWithUnderscore]
def subdifferentialProd (h : ∀ i : ι, H i → EReal) (x : PiLp 2 H) : Set (PiLp 2 H) :=
  {v : PiLp 2 H | ∀ i : ι, v.ofLp i ∈ TauCeti.subdifferential (innerₗ (H i)) (h i) (x.ofLp i)}

/-- **Example 2 (Section 5, maximal monotonicity of $F$)**: when each $h_i : H_i \to \mathbb{R}$ is
convex and continuous on a Hilbert space $H_i$, the product subdifferential operator
$F(x) = (\partial h_1(x^1), \dots, \partial h_m(x^m))$ is maximal monotone. -/
theorem example2_isMaximalMonotone_subdifferentialProd [∀ i, CompleteSpace (H i)]
    (h : ∀ i : ι, H i → ℝ) (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h i))
    (hh_cont : ∀ i : ι, Continuous (h i)) :
    IsMaximalMonotone (subdifferentialProd (fun i xi ↦ (h i xi : EReal))) := by
  have hmax_i : ∀ i : ι,
      IsMaximalMonotone (TauCeti.subdifferential (innerₗ (H i)) (fun xi ↦ (h i xi : EReal))) :=
    fun i ↦ isMaximalMonotone_subdifferential
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      (fun p hp q hq a b ha hb hab ↦ by
        change (h i p.1 : EReal) ≤ p.2 at hp
        change (h i q.1 : EReal) ≤ q.2 at hq
        change (h i (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff] at hp hq ⊢
        calc h i (a • p.1 + b • q.1) ≤ a * h i p.1 + b * h i q.1 :=
              (hh_conv i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
          _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
              (mul_le_mul_of_nonneg_left hq hb))
      (continuous_coe_real_ereal.comp (hh_cont i)).lowerSemicontinuous
  have hmono : IsSetMonotone (subdifferentialProd (fun i xi ↦ (h i xi : EReal))) := by
    intro x₁ x₂ v₁ v₂ hv₁ hv₂
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact (hmax_i i).isSetMonotone (hv₁ i) (hv₂ i)
  rw [isMaximalMonotone_iff_exists_range_add_smul_eq_univ hmono]
  refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
  choose x_i hx_i using fun i : ι ↦ (hmax_i i).surjective_id_add (y.ofLp i)
  refine ⟨WithLp.toLp 2 x_i, fun i ↦ ?_⟩
  simpa using hx_i i

/-- **Example 2 (Section 5, finite-dimensional specialization matching $\mathbb{R}^n$)**:
on finite-dimensional Hilbert spaces (such as $\mathbb{R}^n$), convexity of $h_i$ on `Set.univ`
automatically implies continuity, so $F(x) = (\partial h_1(x^1), \dots, \partial h_m(x^m))$ is
maximal monotone without an explicit continuity hypothesis. -/
theorem example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional
    [∀ i, FiniteDimensional ℝ (H i)]
    (h : ∀ i : ι, H i → ℝ) (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h i)) :
    IsMaximalMonotone (subdifferentialProd (fun i xi ↦ (h i xi : EReal))) :=
  example2_isMaximalMonotone_subdifferentialProd h hh_conv fun i ↦
    continuousOn_univ.mp ((hh_conv i).continuousOn isOpen_univ)

end ProductHilbert

private lemma convexOn_hasGradientAt_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x g : E} (hgrad : HasGradientAt φ g x) (y : E) :
    φ x + ⟪g, y - x⟫_ℝ ≤ φ y := by
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hderiv : HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) ⟪g, y - x⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have h0 : x + (0 : ℝ) • (y - x) = x := by simp
      have hcomp := (h0 ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hline
      exact hcomp
    have hslope := hderiv.tendsto_slope_zero_right
    simp only [zero_smul, add_zero, zero_add, smul_eq_mul] at hslope
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (x + t • (y - x)) - φ x) ≤ φ y - φ x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      have hconv_t := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith [ht.2]) ht.1.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv_t
      rw [← hcomb, ← div_eq_inv_mul, div_le_iff₀ ht.1] at *
      nlinarith
    have hlim_le : ⟪g, y - x⟫_ℝ ≤ φ y - φ x := le_of_tendsto hslope hev
    linarith

/-- Composite player cost $g_i(x^i, x^{-i}) = f_i(x^i, x^{-i}) + h_i(x^i + u_i(x^{-i}))$
of Example 2 (Section 5). -/
@[nolint defsWithUnderscore]
def compositeNashCost {ι : Type*} {H : ι → Type*} [∀ i, Add (H i)]
    (f₁ : ι → (∀ j : ι, H j) → ℝ) (u : ∀ i : ι, (∀ j : ι, H j) → H i)
    (h : ∀ i : ι, H i → ℝ) (i : ι) (z : ∀ j : ι, H j) : ℝ :=
  f₁ i z + h i (z i + u i z)

/-- **Example 2 (Section 5, `Khanh_Khiet_2025.tex:766`)**: for composite player costs
$g_i(x^i, x^{-i}) = f_i(x^i, x^{-i}) + h_i(x^i + u_i(x^{-i}))$ with convex differentiable
$f_i(\cdot, x^{-i})$ and convex $h_i$, $x$ is an unconstrained Nash quasi-equilibrium if and only
if $0 \in f(x) + F(x + u(x))$ where $f(x)_i = \nabla_{x^i} f_i(x^i, x^{-i})$ and
$F(z) = (\partial h_1(z^1), \dots, \partial h_m(z^m))$. -/
theorem example2_composite_nashQuasiEquilibrium_iff_inclusion {ι : Type*} [DecidableEq ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    (f₁ : ι → (∀ j : ι, H j) → ℝ)
    (hf₁_conv : ∀ (i : ι) (x : ∀ j : ι, H j),
      ConvexOn ℝ Set.univ (fun xi ↦ f₁ i (Function.update x i xi)))
    (gradF : ∀ i : ι, (∀ j : ι, H j) → H i)
    (hf₁_grad : ∀ (i : ι) (x : ∀ j : ι, H j),
      HasGradientAt (fun xi ↦ f₁ i (Function.update x i xi)) (gradF i x) (x i))
    (u : ∀ i : ι, (∀ j : ι, H j) → H i)
    (hu_indep : ∀ (i : ι) (x y : ∀ j : ι, H j), (∀ j ≠ i, x j = y j) → u i x = u i y)
    (h : ∀ i : ι, H i → ℝ) (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h i))
    (x : ∀ j : ι, H j) :
    IsNashQuasiEquilibrium (compositeNashCost f₁ u h) (fun _ _ ↦ Set.univ) x ↔
      0 ∈ opAdd (ofFun (prodPlayerOp gradF))
        (fun z ↦ subdifferentialProd (fun i xi ↦ (h i xi : EReal)) (z + prodPlayerOp u z))
        (WithLp.toLp 2 x) := by
  let g := compositeNashCost f₁ u h
  let f_op := prodPlayerOp gradF
  let u_op := prodPlayerOp u
  let F_op : PiLp 2 H → Set (PiLp 2 H) :=
    subdifferentialProd (fun i xi ↦ (h i xi : EReal))
  change IsNashQuasiEquilibrium g (fun _ _ ↦ Set.univ) x ↔
    0 ∈ opAdd (ofFun f_op) (fun z ↦ F_op (z + u_op z)) (WithLp.toLp 2 x)
  rw [IsNashQuasiEquilibrium, mem_opAdd_iff]
  have hu_upd : ∀ (i : ι) (xi : H i), u i (Function.update x i xi) = u i x :=
    fun i xi ↦ hu_indep i _ x fun j hj ↦ Function.update_of_ne hj xi x
  have hsub_iff : ∀ i : ι,
      IsMinOn (fun xi ↦ g i (Function.update x i xi)) Set.univ (x i) ↔
        -gradF i x ∈ TauCeti.subdifferential (innerₗ (H i)) (fun xi ↦ (h i xi : EReal))
          (x i + u i x) := by
    intro i
    rw [isMinOn_iff, TauCeti.mem_subdifferential_coe_iff]
    constructor
    · intro hmin yi
      set v : H i := yi - (x i + u i x)
      have hderiv : HasDerivAt
          (fun t : ℝ ↦ f₁ i (Function.update x i (x i + t • v))) ⟪gradF i x, v⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x i + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x i)
        have hf : HasFDerivAt (fun xi ↦ f₁ i (Function.update x i xi))
            (InnerProductSpace.toDual ℝ (H i) (gradF i x)) (x i + (0 : ℝ) • v) := by
          simpa using (hf₁_grad i x).hasFDerivAt
        exact hf.comp_hasDerivAt 0 hline
      have hslope := hderiv.tendsto_slope_zero_right
      simp only [zero_smul, add_zero, zero_add, smul_eq_mul, Function.update_eq_self] at hslope
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          h i (x i + u i x) - h i yi ≤
            t⁻¹ * (f₁ i (Function.update x i (x i + t • v)) - f₁ i x) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hmin_t := hmin (x i + t • v) (Set.mem_univ _)
        simp only [g, compositeNashCost, hu_upd, Function.update_self, Function.update_eq_self]
          at hmin_t
        have hcomb : x i + t • v + u i x = (1 - t) • (x i + u i x) + t • yi := by
          dsimp only [v]
          rw [smul_sub, sub_smul, one_smul]
          abel
        have hconv_t := (hh_conv i).2 (Set.mem_univ (x i + u i x)) (Set.mem_univ yi)
          (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hconv_t
        rw [← hcomb] at hconv_t
        rw [← div_eq_inv_mul, le_div_iff₀ ht.1]
        nlinarith
      have hlim_le : h i (x i + u i x) - h i yi ≤ ⟪gradF i x, v⟫_ℝ := ge_of_tendsto hslope hev
      change h i (x i + u i x) + ⟪v, -gradF i x⟫_ℝ ≤ h i yi
      rw [inner_neg_right, real_inner_comm]
      linarith
    · intro hsub xi _
      have hsub_xi := hsub (xi + u i x)
      change h i (x i + u i x) + ⟪(xi + u i x) - (x i + u i x), -gradF i x⟫_ℝ ≤ h i (xi + u i x)
        at hsub_xi
      rw [inner_neg_right] at hsub_xi
      have hconv_le := convexOn_hasGradientAt_sub_le (hf₁_conv i x) (hf₁_grad i x) xi
      rw [real_inner_comm] at hconv_le
      have hdiff : (xi + u i x) - (x i + u i x) = xi - x i := add_sub_add_right_eq_sub _ _ _
      rw [hdiff] at hsub_xi
      simp only [g, compositeNashCost, hu_upd, Function.update_self]
      linarith
  constructor
  · intro hne
    refine ⟨f_op (WithLp.toLp 2 x), rfl, -f_op (WithLp.toLp 2 x), fun i ↦ ?_, add_neg_cancel _⟩
    exact (hsub_iff i).mp (hne i).2
  · rintro ⟨_, rfl, v, hv, hsum⟩ i
    have hv_eq : v = -f_op (WithLp.toLp 2 x) := eq_neg_of_add_eq_zero_right hsum
    rw [hv_eq] at hv
    exact ⟨Set.mem_univ _, (hsub_iff i).mpr (hv i)⟩

/-- Bilinear-composite player cost
$g_i(x^i, x^{-i}) = (\langle f_{i1}(x^{-i}), x^i \rangle + f_{i2}(x^{-i})) +
h_i(x^i + d_i f_{i1}(x^{-i}))$ of Example 2 (Section 5). -/
@[nolint defsWithUnderscore]
def bilinearNashCost {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] (f₁_lin : ∀ i : ι, (∀ j : ι, H j) → H i)
    (f₂ : ι → (∀ j : ι, H j) → ℝ) (d : ι → ℝ) (h : ∀ i : ι, H i → ℝ)
    (i : ι) (z : ∀ j : ι, H j) : ℝ :=
  (⟪f₁_lin i z, z i⟫_ℝ + f₂ i z) + h i (z i + d i • f₁_lin i z)

/-- **Example 2 specialization (Section 5, `Khanh_Khiet_2025.tex:770`)**: when
$f_i(x^i, x^{-i}) = \langle f_{i1}(x^{-i}), x^i \rangle + f_{i2}(x^{-i})$ and
$u_i(x^{-i}) = d_i f_{i1}(x^{-i})$, the inclusion reduces to $0 \in f(x) + F(x + D f(x))$
with $D = \mathrm{diag}(d_1, \dots, d_m)$. -/
theorem example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    (f₁_lin : ∀ i : ι, (∀ j : ι, H j) → H i)
    (hf₁_indep : ∀ (i : ι) (x y : ∀ j : ι, H j), (∀ j ≠ i, x j = y j) → f₁_lin i x = f₁_lin i y)
    (f₂ : ι → (∀ j : ι, H j) → ℝ)
    (hf₂_indep : ∀ (i : ι) (x y : ∀ j : ι, H j), (∀ j ≠ i, x j = y j) → f₂ i x = f₂ i y)
    (d : ι → ℝ) (h : ∀ i : ι, H i → ℝ) (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h i))
    (x : ∀ j : ι, H j) :
    IsNashQuasiEquilibrium (bilinearNashCost f₁_lin f₂ d h) (fun _ _ ↦ Set.univ) x ↔
      0 ∈ opAdd (ofFun (prodPlayerOp f₁_lin))
        (fun z ↦ subdifferentialProd (fun i xi ↦ (h i xi : EReal))
          (z + blockDiagOp d (prodPlayerOp f₁_lin z)))
        (WithLp.toLp 2 x) := by
  let g := bilinearNashCost f₁_lin f₂ d h
  let f_op := prodPlayerOp f₁_lin
  let F_op : PiLp 2 H → Set (PiLp 2 H) :=
    subdifferentialProd (fun i xi ↦ (h i xi : EReal))
  change IsNashQuasiEquilibrium g (fun _ _ ↦ Set.univ) x ↔
    0 ∈ opAdd (ofFun f_op) (fun z ↦ F_op (z + blockDiagOp d (f_op z))) (WithLp.toLp 2 x)
  have hf₁_conv : ∀ (i : ι) (z : ∀ j : ι, H j),
      ConvexOn ℝ Set.univ (fun xi ↦ ⟪f₁_lin i (Function.update z i xi),
        Function.update z i xi i⟫_ℝ + f₂ i (Function.update z i xi)) := by
    intro i z
    have hfun : (fun xi ↦ ⟪f₁_lin i (Function.update z i xi), Function.update z i xi i⟫_ℝ +
        f₂ i (Function.update z i xi)) = fun xi ↦ ⟪f₁_lin i z, xi⟫_ℝ + f₂ i z := by
      ext xi
      rw [Function.update_self, hf₁_indep i _ z fun j hj ↦ Function.update_of_ne hj xi z,
        hf₂_indep i _ z fun j hj ↦ Function.update_of_ne hj xi z]
    rw [hfun]
    refine ⟨convex_univ, fun a _ b _ α β _ _ hαβ ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hconst : f₂ i z = α * f₂ i z + β * f₂ i z := by
      calc f₂ i z = (α + β) * f₂ i z := by rw [hαβ, one_mul]
        _ = α * f₂ i z + β * f₂ i z := add_mul α β _
    linarith
  have hf₁_grad : ∀ (i : ι) (z : ∀ j : ι, H j),
      HasGradientAt (fun xi ↦ ⟪f₁_lin i (Function.update z i xi),
        Function.update z i xi i⟫_ℝ + f₂ i (Function.update z i xi)) (f₁_lin i z) (z i) := by
    intro i z
    have hfun : (fun xi ↦ ⟪f₁_lin i (Function.update z i xi), Function.update z i xi i⟫_ℝ +
        f₂ i (Function.update z i xi)) = fun xi ↦ ⟪f₁_lin i z, xi⟫_ℝ + f₂ i z := by
      ext xi
      rw [Function.update_self, hf₁_indep i _ z fun j hj ↦ Function.update_of_ne hj xi z,
        hf₂_indep i _ z fun j hj ↦ Function.update_of_ne hj xi z]
    rw [hfun]
    have hlin : HasGradientAt (fun xi ↦ ⟪f₁_lin i z, xi⟫_ℝ) (f₁_lin i z) (z i) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (H i) (f₁_lin i z)).hasFDerivAt
    exact hlin.add_const (f₂ i z)
  have hu_indep : ∀ (i : ι) (z w : ∀ j : ι, H j),
      (∀ j ≠ i, z j = w j) → d i • f₁_lin i z = d i • f₁_lin i w :=
    fun i z w hzw ↦ by rw [hf₁_indep i z w hzw]
  have hmain := example2_composite_nashQuasiEquilibrium_iff_inclusion
    (fun i z ↦ ⟪f₁_lin i z, z i⟫_ℝ + f₂ i z) hf₁_conv f₁_lin hf₁_grad
    (fun i z ↦ d i • f₁_lin i z) hu_indep h hh_conv x
  have hu_eq : prodPlayerOp (fun i z ↦ d i • f₁_lin i z) =
      fun z ↦ blockDiagOp d (f_op z) := by
    ext z i
    simp [f_op, prodPlayerOp]
  change IsNashQuasiEquilibrium g (fun _ _ ↦ Set.univ) x ↔
    0 ∈ opAdd (ofFun f_op) (fun z ↦ F_op (z + prodPlayerOp (fun i z ↦ d i • f₁_lin i z) z))
      (WithLp.toLp 2 x) at hmain
  rw [hu_eq] at hmain
  exact hmain

end NashGames

/-! ### Section 6: Two-Dimensional Numerical Example -/

section NumericalExample

/-- State and output space $\mathbb{R}^2$ for the numerical example in Section 6. -/
@[nolint defsWithUnderscore]
abbrev Ex6Space := EuclideanSpace ℝ (Fin 2)

/-- Linear map $f(x_1, x_2) = (9 x_1 - x_2, x_1 + 8 x_2)^\top$ of Section 6. -/
@[nolint defsWithUnderscore]
noncomputable def ex6f : Ex6Space →L[ℝ] Ex6Space :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![9 * x.ofLp 0 - x.ofLp 1, x.ofLp 0 + 8 * x.ofLp 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
    10
    fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq x,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 0 + x.ofLp 1)]

@[simp, grind =]
theorem ex6f_apply_zero (x : Ex6Space) : (ex6f x).ofLp 0 = 9 * x.ofLp 0 - x.ofLp 1 := by
  simp [ex6f]

@[simp, grind =]
theorem ex6f_apply_one (x : Ex6Space) : (ex6f x).ofLp 1 = x.ofLp 0 + 8 * x.ofLp 1 := by
  simp [ex6f]

/-- Feedthrough matrix $D = \mathrm{diag}(0, 1)$ of Section 6. -/
@[nolint defsWithUnderscore]
noncomputable def ex6D : Ex6Space →L[ℝ] Ex6Space :=
  blockDiagOp ![0, 1]

@[simp, grind =]
theorem ex6D_apply_zero (x : Ex6Space) : (ex6D x).ofLp 0 = 0 := by
  simp [ex6D]

@[simp, grind =]
theorem ex6D_apply_one (x : Ex6Space) : (ex6D x).ofLp 1 = x.ofLp 1 := by
  simp [ex6D]

/-- Scalar set-valued sign operator $\mathrm{Sign}(\alpha)$ of Section 6. -/
@[nolint defsWithUnderscore]
noncomputable def ex6Sign (α : ℝ) : Set ℝ :=
  if 0 < α then {1} else if α < 0 then {-1} else Set.Icc (-1) 1

/-- Componentwise set-valued sign operator
$\mathcal{F}(x) = (\mathrm{Sign}(x_1), \mathrm{Sign}(x_2))^\top$ of Section 6. -/
@[nolint defsWithUnderscore]
def ex6F (x : Ex6Space) : Set Ex6Space :=
  {v : Ex6Space | v.ofLp 0 ∈ ex6Sign (x.ofLp 0) ∧ v.ofLp 1 ∈ ex6Sign (x.ofLp 1)}

private lemma isSetMonotone_ex6Sign : IsSetMonotone ex6Sign := by
  intro x₁ x₂ u₁ u₂ hu₁ hu₂
  simp only [ex6Sign] at hu₁ hu₂
  simp only [RCLike.inner_apply, conj_trivial]
  split_ifs at hu₁ hu₂ <;> simp only [Set.mem_singleton_iff, Set.mem_Icc] at hu₁ hu₂ <;>
    nlinarith

private lemma surjective_id_add_ex6Sign (y : ℝ) :
    ∃ x : ℝ, y - x ∈ ex6Sign x := by
  by_cases hy1 : 1 < y
  · refine ⟨y - 1, ?_⟩
    simp [ex6Sign, show (0 : ℝ) < y - 1 by linarith]
  · by_cases hym1 : y < -1
    · refine ⟨y + 1, ?_⟩
      have hnot : ¬ (0 : ℝ) < y + 1 := by linarith
      simp [ex6Sign, hnot, show y + 1 < 0 by linarith]
    · refine ⟨0, ?_⟩
      simp [ex6Sign, show (-1 : ℝ) ≤ y by linarith, show y ≤ 1 by linarith]

/-- Maximal monotonicity of $\mathcal{F}(x) = (\mathrm{Sign}(x_1), \mathrm{Sign}(x_2))^\top$ in
Section 6. -/
theorem ex6_isMaximalMonotone_F : IsMaximalMonotone ex6F := by
  have hmono : IsSetMonotone ex6F := by
    intro x₁ x₂ v₁ v₂ hv₁ hv₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.sub_apply]
    have h0 := isSetMonotone_ex6Sign hv₁.1 hv₂.1
    have h1 := isSetMonotone_ex6Sign hv₁.2 hv₂.2
    simp only [RCLike.inner_apply, conj_trivial] at h0 h1
    nlinarith
  rw [isMaximalMonotone_iff_exists_range_add_smul_eq_univ hmono]
  refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := surjective_id_add_ex6Sign (y.ofLp 0)
  obtain ⟨a₁, ha₁⟩ := surjective_id_add_ex6Sign (y.ofLp 1)
  refine ⟨WithLp.toLp 2 ![a₀, a₁], ⟨?_, ?_⟩⟩
  · simpa using ha₀
  · simpa using ha₁

/-- Verification that the Section 6 system satisfies Assumptions 1, 2, and 3 with $P = I$ and
$L_f = 10$. -/
theorem ex6_assumptions_1_2_3 :
    Assumption1 (ContinuousLinearMap.id ℝ Ex6Space) 10 ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) (ContinuousLinearMap.id ℝ Ex6Space) ex6D ∧
    Assumption2 ex6F ∧
    Assumption3 (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F := by
  have hD_psd : IsPosSemidef ex6D :=
    @isPosSemidef_blockDiagOp (Fin 2) _ (fun _ ↦ ℝ) _ _ ![0, 1]
      (fun i ↦ by fin_cases i <;> norm_num)
  have h1 : Assumption1 (ContinuousLinearMap.id ℝ Ex6Space) 10 ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) (ContinuousLinearMap.id ℝ Ex6Space) ex6D := by
    rw [assumption1_iff]
    refine ⟨by norm_num, fun u v ↦ ?_, ContinuousLinearMap.adjoint_id, ?_,
      ContinuousLinearMap.adjoint_id.symm, fun u v ↦ ?_, hD_psd⟩
    · rw [← map_sub]
      calc ‖ex6f (u - v)‖ ≤ ‖ex6f‖ * ‖u - v‖ := ex6f.le_opNorm _
        _ ≤ 10 * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg _)
    · rw [isPosDef_iff]
      exact ⟨1, zero_lt_one, fun x ↦ by simp⟩
    · dsimp only [Function.comp_apply, ContinuousLinearMap.id_apply]
      rw [← map_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, ex6f_apply_zero, ex6f_apply_one]
      nlinarith [sq_nonneg ((u - v).ofLp 0), sq_nonneg ((u - v).ofLp 1)]
  refine ⟨h1, ?_, ?_⟩
  · rw [assumption2_iff]
    exact ex6_isMaximalMonotone_F
  · rw [assumption3_iff]
    have hrange :
        Set.range (ContinuousLinearMap.id ℝ Ex6Space) -
          effectiveDomain (opInv (opAdd (opInv ex6F) (ofFun ex6D))) = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true, Set.mem_sub, Set.mem_range, ContinuousLinearMap.id_apply,
        exists_exists_eq_and]
      refine ⟨z, 0, ⟨0, ?_⟩, sub_zero z⟩
      rw [mem_opInv_iff, mem_opAdd_iff]
      refine ⟨0, ?_, ex6D 0, rfl, by simp⟩
      rw [mem_opInv_iff]
      refine ⟨?_, ?_⟩ <;> simp [ex6Sign]
    rw [hrange]
    exact interior_subset_closedRelInterior Set.univ (by simp)

/-- Uniqueness of the equilibrium point $x^* = (0, 0)$ for the Section 6 system. -/
theorem ex6_zero_is_unique_equilibrium (x : Ex6Space) :
    IsLureEquilibrium ex6f (ContinuousLinearMap.id ℝ Ex6Space)
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F x ↔ x = 0 := by
  rw [isLureEquilibrium_iff]
  constructor
  · rintro ⟨u, hu, hsum⟩
    have hsum0 : 9 * x.ofLp 0 - x.ofLp 1 + u.ofLp 0 = 0 := by
      have h0 := congrArg (fun z : Ex6Space ↦ z.ofLp 0) hsum
      simpa using h0
    have hsum1 : x.ofLp 0 + 8 * x.ofLp 1 + u.ofLp 1 = 0 := by
      have h1 := congrArg (fun z : Ex6Space ↦ z.ofLp 1) hsum
      simpa using h1
    have hu0 : 0 ≤ x.ofLp 0 * u.ofLp 0 := by
      have h := hu.1
      simp only [ContinuousLinearMap.id_apply, PiLp.sub_apply, ex6D_apply_zero, sub_zero,
        ex6Sign] at h
      split_ifs at h <;> simp only [Set.mem_singleton_iff, Set.mem_Icc] at h <;>
        nlinarith
    have hu1 : 0 ≤ (x.ofLp 1 - u.ofLp 1) * u.ofLp 1 := by
      have h := hu.2
      simp only [ContinuousLinearMap.id_apply, PiLp.sub_apply, ex6D_apply_one, ex6Sign] at h
      split_ifs at h <;> simp only [Set.mem_singleton_iff, Set.mem_Icc] at h <;>
        nlinarith
    have hlin :
        (9 * x.ofLp 0 - x.ofLp 1 + u.ofLp 0) * x.ofLp 0 +
          (x.ofLp 0 + 8 * x.ofLp 1 + u.ofLp 1) * x.ofLp 1 = 0 := by
      rw [hsum0, hsum1]
      ring
    have hsq : 9 * (x.ofLp 0) ^ 2 + 8 * (x.ofLp 1) ^ 2 + (u.ofLp 1) ^ 2 ≤ 0 := by
      linarith
    have hx0 : x.ofLp 0 = 0 := by
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (u.ofLp 1)]
    have hx1 : x.ofLp 1 = 0 := by
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (u.ofLp 1)]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · simp [ex6Sign]
    · simp [ex6Sign]
    · ext i
      fin_cases i <;> simp

/-- Convergence of Algorithm 1 to $x^* = (0, 0)$ for the Section 6 system from any initial state
(in particular $x_0 = (1, 2)^\top$) for every step size $0 < \gamma < (\|P\| L_f)^{-1}$. -/
theorem ex6_alg1_converges_to_zero {γ : ℝ} (hγ : 0 < γ)
    (hγL : γ * (‖ContinuousLinearMap.id ℝ Ex6Space‖ * 10) < 1) (x₀ : Ex6Space) :
    Tendsto
      (alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
        (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F γ x₀)
      atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := ex6_assumptions_1_2_3
  have hzer : (equilibriumSet ex6f (ContinuousLinearMap.id ℝ Ex6Space)
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F).Nonempty :=
    ⟨0, by
      rw [mem_equilibriumSet_iff]
      exact (ex6_zero_is_unique_equilibrium 0).mpr rfl⟩
  obtain ⟨xStar, ⟨hxStar_eq, hxStar_conv⟩, _⟩ :=
    theorem1_alg1_strong_convergence_of_finiteDimensional h1 h2 h3 hγ hγL hzer x₀
  rwa [(ex6_zero_is_unique_equilibrium xStar).mp hxStar_eq] at hxStar_conv

/-- Concrete specialization of `ex6_alg1_converges_to_zero` at the valid step size $\gamma = 0.05$
starting from $x_0 = (1, 2)^\top$. -/
theorem ex6_alg1_converges_to_zero_at_one_twentieth :
    Tendsto
      (alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
        (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F (1 / 20 : ℝ) (WithLp.toLp 2 ![1, 2]))
      atTop (𝓝 0) := by
  have hγ : (0 : ℝ) < 1 / 20 := by norm_num
  have hnorm_le : ‖ContinuousLinearMap.id ℝ Ex6Space‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hγL : (1 / 20 : ℝ) * (‖ContinuousLinearMap.id ℝ Ex6Space‖ * 10) < 1 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ Ex6Space)]
  exact ex6_alg1_converges_to_zero hγ hγL (WithLp.toLp 2 ![1, 2])

/-- At the step size $\gamma = 0.5$ printed in Section 6 (`Khanh_Khiet_2025.tex:808`),
Algorithm 1 starting from $x_0 = (1, 2)^\top$ violates the Theorem 1 bound
$\gamma < (\|P\| L_f)^{-1}$ and fails to converge to the unique equilibrium $(0, 0)$. -/
theorem ex6_alg1_diverges_at_half :
    (∀ n : ℕ, 2 ≤ ‖alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F (1 / 2 : ℝ) (WithLp.toLp 2 ![1, 2]) n‖) ∧
    ¬ Tendsto (alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F (1 / 2 : ℝ) (WithLp.toLp 2 ![1, 2]))
      atTop (𝓝 0) := by
  let x₀ : Ex6Space := WithLp.toLp 2 ![1, 2]
  change (∀ n : ℕ, 2 ≤ ‖alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F (1 / 2 : ℝ) x₀ n‖) ∧
    ¬ Tendsto (alg1Iter (ContinuousLinearMap.id ℝ Ex6Space) ex6f
      (ContinuousLinearMap.id ℝ Ex6Space) ex6D ex6F (1 / 2 : ℝ) x₀) atTop (𝓝 0)
  set P : Ex6Space →L[ℝ] Ex6Space := ContinuousLinearMap.id ℝ Ex6Space
  set G : Ex6Space → Set Ex6Space :=
    adjointCompOp P (opInv (opAdd (opInv ex6F) (ofFun ex6D)))
  obtain ⟨h1, h2, h3⟩ := ex6_assumptions_1_2_3
  have hD_psd : IsPosSemidef ex6D := (assumption1_iff.mp h1).2.2.2.2.2.2
  have hG_max : IsMaximalMonotone G :=
    isMaximalMonotone_adjointComp_invAdd hD_psd h2 h3
  have hstep_lb : ∀ x : Ex6Space, 2 ≤ ‖x‖ → 2 ≤ ‖alg1Step P ex6f P ex6D ex6F (1 / 2 : ℝ) x‖ := by
    intro x hx
    set y : Ex6Space := fbfMidpoint G (P ∘ ex6f) (1 / 2 : ℝ) x
    have hy_mem : (1 / 2 : ℝ)⁻¹ • ((x - (1 / 2 : ℝ) • ex6f x) - y) ∈ G y :=
      (hG_max.eq_resolvent_iff_mem (by norm_num : (0 : ℝ) < 1 / 2)).mp
        (show y = resolvent G (1 / 2) (x - (1 / 2 : ℝ) • ex6f x) from rfl)
    obtain ⟨u, hu, hu_eq⟩ := hy_mem
    have hu_val : u = (2 : ℝ) • ((x - (1 / 2 : ℝ) • ex6f x) - y) := by
      have h_adj : ContinuousLinearMap.adjoint P u = u := by
        simp [P, ContinuousLinearMap.adjoint_id]
      have hinv : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
      rw [h_adj, hinv] at hu_eq
      exact hu_eq
    have hy_eq : y = x - (1 / 2 : ℝ) • ex6f x - (1 / 2 : ℝ) • u := by
      have hhalf := congrArg (fun z : Ex6Space ↦ (1 / 2 : ℝ) • z) hu_val
      simp only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hhalf
      rw [hhalf]
      abel
    have hu_in_F : u ∈ ex6F (y - ex6D u) := by
      rw [mem_opInv_iff, mem_opAdd_iff] at hu
      obtain ⟨p, hp, q, hq, hpq⟩ := hu
      rw [mem_ofFun_iff] at hq
      subst hq
      rw [mem_opInv_iff] at hp
      exact (eq_sub_of_add_eq hpq) ▸ hp
    have hsign_sq : ∀ {α v : ℝ}, v ∈ ex6Sign α → v ^ 2 ≤ 1 := by
      intro α v hv
      simp only [ex6Sign] at hv
      split_ifs at hv <;> simp only [Set.mem_singleton_iff, Set.mem_Icc] at hv <;> nlinarith
    have hu_sq : ‖u‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 := hsign_sq hu_in_F.1
      have h1 := hsign_sq hu_in_F.2
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    have hu_norm : ‖u‖ ≤ 2 := by
      nlinarith [norm_nonneg u]
    have hstep_eq : alg1Step P ex6f P ex6D ex6F (1 / 2 : ℝ) x =
        (x - (1 / 2 : ℝ) • ex6f x + (1 / 4 : ℝ) • ex6f (ex6f x)) +
          (-(1 / 2 : ℝ) • u + (1 / 4 : ℝ) • ex6f u) := by
      rw [alg1Step_def, fbfStep_apply]
      dsimp only [Function.comp_apply, P, ContinuousLinearMap.id_apply]
      change y - (1 / 2 : ℝ) • (ex6f y - ex6f x) = _
      rw [hy_eq, map_sub, map_sub, map_smul, map_smul]
      simp only [smul_sub, smul_smul]
      norm_num
      abel
    set M : Ex6Space := x - (1 / 2 : ℝ) • ex6f x + (1 / 4 : ℝ) • ex6f (ex6f x)
    set r : Ex6Space := -(1 / 2 : ℝ) • u + (1 / 4 : ℝ) • ex6f u
    have hM_inner : 12 * ‖x‖ ^ 2 ≤ ⟪M, x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [M, star_trivial, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ex6f_apply_zero, ex6f_apply_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hM_lb : 12 * ‖x‖ ≤ ‖M‖ := by
      have hcs : ⟪M, x⟫_ℝ ≤ ‖M‖ * ‖x‖ := real_inner_le_norm M x
      have hx_pos : 0 < ‖x‖ := by linarith
      nlinarith
    have hr_ub : ‖r‖ ≤ 6 := by
      have hf_le : ‖ex6f u‖ ≤ 10 * ‖u‖ := by
        calc ‖ex6f u‖ ≤ ‖ex6f‖ * ‖u‖ := ex6f.le_opNorm u
          _ ≤ 10 * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg u)
      calc ‖r‖ ≤ ‖-(1 / 2 : ℝ) • u‖ + ‖(1 / 4 : ℝ) • ex6f u‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖u‖ + (1 / 4 : ℝ) * ‖ex6f u‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            norm_num
        _ ≤ (1 / 2 : ℝ) * ‖u‖ + (1 / 4 : ℝ) * (10 * ‖u‖) := by linarith
        _ = 3 * ‖u‖ := by ring
        _ ≤ 6 := by linarith
    have htri : ‖M‖ - ‖r‖ ≤ ‖M + r‖ := by
      have h := norm_le_norm_add_norm_sub' M (M + r)
      have hsub : M - (M + r) = -r := by abel
      rw [hsub, norm_neg] at h
      linarith
    rw [hstep_eq]
    linarith
  have hnorm_ge : ∀ n : ℕ, 2 ≤ ‖alg1Iter P ex6f P ex6D ex6F (1 / 2 : ℝ) x₀ n‖ := by
    intro n
    induction n with
    | zero =>
      rw [alg1Iter_zero]
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    | succ k ih =>
      rw [alg1Iter_succ]
      exact hstep_lb _ ih
  refine ⟨hnorm_ge, fun hlim ↦ ?_⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖alg1Iter P ex6f P ex6D ex6F (1 / 2 : ℝ) x₀ n‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa [norm_zero] using hlim.norm
  have hle : (2 : ℝ) ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall hnorm_ge)
  norm_num at hle

end NumericalExample

end Papers.arxiv_2505_15006
