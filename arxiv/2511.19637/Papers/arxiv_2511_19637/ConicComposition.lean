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

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Operator Interpretation and Conic Composition

Formalization under standard Lean axioms of the operator-theoretic interpretation of extended
Douglas–Rachford splitting via conic and averaged operators, composition of relaxed resolvents, the
three-way conic trichotomy, and the averagedness characterization of Douglas–Rachford from Section 7
of the `v1` preprint (commented out in `v2` of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization", `arXiv:2511.19637v2`; see
`FeasibilityExample.lean` for the 2D feasibility rate and non-averagedness analysis).

## Main declarations

- `IsConic`, `isConic_def`, `isConic_iff`, `isConic_iff_isAveraged`, `isConic_iff_norm_sub_sq`,
  `isAveraged_of_averaging_isConic`, `exists_isAveraged_iff_averaging_isConic`.
- `IsConic.comp_of_mul_lt_one`, `lipschitzWith_one_comp_of_max_eq_one`,
  `exists_isConic_comp_not_isConic`, `isConic_two_comp_of_isConic_two_thirds_and_two`,
  `isConic_two_comp_of_isConic_two_and_two_thirds`, `not_fact_conic_composition_dim_one`,
  `not_three_way_conic_trichotomy_dim_one`.
- `relaxedResolvent`, `extendedDROp`, `algCompositionOp`, `extendedDROp_eq_algCompositionOp`,
  `averagingWeight_mem_Ioo`, `conicConst`, `isConic_relaxedResolvent`,
  `setOf_isConic_conicConst_eq`, `three_way_conic_trichotomy`,
  `forall_isMaximalMonotone_exists_isAveraged_extendedDROp_iff`.

## Source correspondence

Anchored to Section 7 of the `v1` preprint (commented out in `v2`):
- Conic composition: `IsConic.comp_of_mul_lt_one`,
  `lipschitzWith_one_comp_of_max_eq_one`, `exists_isConic_comp_not_isConic` (for $\dim \ge 2$),
  `isConic_two_comp_of_isConic_two_thirds_and_two`,
  `isConic_two_comp_of_isConic_two_and_two_thirds`, and `not_fact_conic_composition_dim_one` (1D
  counterexample at $(\lambda_1, \lambda_2) = (2/3, 2)$).
- Composition form, conic constants, and three-way trichotomy (`v1` Proposition 7.1 and
  conic-trichotomy remarks): `relaxedResolvent`, `extendedDROp`, `algCompositionOp`,
  `extendedDROp_eq_algCompositionOp`, `conicConst`, `isConic_relaxedResolvent`,
  `setOf_isConic_conicConst_eq`, `three_way_conic_trichotomy` (for $\dim \ge 2$),
  `not_three_way_conic_trichotomy_dim_one` (1D counterexample at $(\alpha, \beta) \in \{(1, 3),
  (3, 1)\}$), and `forall_isMaximalMonotone_exists_isAveraged_extendedDROp_iff`.
- Two-dimensional feasibility rate optimization and non-averagedness (`v1` Section 7):
  formalized in `Papers/arxiv_2511_19637/FeasibilityExample.lean`.

## Formalization Notes

- Fact 7.1(iii) (`v1` Section 7) and the three-way conic trichotomy (`v1` Section 7): both require
  $\dim \mathcal{H} \ge 2$; on $\mathcal{H} = \mathbb{R}$, for $(\lambda_1, \lambda_2) \in
  \{(2/3, 2), (2, 2/3)\}$ ($\lambda_1 \lambda_2 = 4/3 > 1$, realized by relaxed resolvents at
  $(\alpha, \beta) \in \{(3, 1), (1, 3)\}$), every composition $R_2 \circ R_1$ is $2$-conic
  (`not_fact_conic_composition_dim_one`, `not_three_way_conic_trichotomy_dim_one`).
-/

public section

open Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Conic Operators and Composition Laws -/

section ConicOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $C : H \to H$ is *$\lambda$-conic* ($\lambda \ge 0$) if there exists a
$1$-Lipschitz operator $N : H \to H$ such that $C(x) = (1 - \lambda) x + \lambda N(x)$ for all
$x \in H$. -/
@[expose] def IsConic (lam : ℝ) (C : H → H) : Prop :=
  0 ≤ lam ∧ ∃ N : H → H, LipschitzWith 1 N ∧ ∀ x : H, C x = (1 - lam) • x + lam • N x

/-- Definitional unfolding of `IsConic`. -/
theorem isConic_def (lam : ℝ) (C : H → H) :
    IsConic lam C =
      (0 ≤ lam ∧ ∃ N : H → H, LipschitzWith 1 N ∧ ∀ x : H, C x = (1 - lam) • x + lam • N x) :=
  rfl

/-- Logical characterization of `IsConic`. -/
@[simp, grind =] theorem isConic_iff {lam : ℝ} {C : H → H} :
    IsConic lam C ↔
      0 ≤ lam ∧ ∃ N : H → H, LipschitzWith 1 N ∧ ∀ x : H, C x = (1 - lam) • x + lam • N x :=
  Iff.rfl

/-- For $\lambda \in (0, 1)$, $\lambda$-conicity coincides with $\lambda$-averagedness. -/
theorem isConic_iff_isAveraged {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) {C : H → H} :
    IsConic lam C ↔ IsAveraged lam C := by
  rw [isConic_iff, isAveraged_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hlam, h⟩, fun ⟨_, h⟩ ↦ ⟨hlam.1.le, h⟩⟩

/-- Every $\lambda$-averaged operator is $\lambda$-conic. -/
theorem isConic_of_isAveraged {lam : ℝ} {C : H → H} (hC : IsAveraged lam C) : IsConic lam C :=
  (isConic_iff_isAveraged hC.1).mpr hC

/-- An operator is $1$-conic if and only if it is $1$-Lipschitz (nonexpansive). -/
theorem isConic_one_iff_lipschitzWith_one {C : H → H} : IsConic 1 C ↔ LipschitzWith 1 C := by
  rw [isConic_iff]
  refine ⟨fun ⟨_, N, hN, hC⟩ ↦ ?_, fun hC ↦ ⟨zero_le_one, C, hC, fun x ↦ by simp⟩⟩
  have heq : C = N := funext fun x ↦ by simpa using hC x
  rwa [heq]

/-- An operator is $0$-conic if and only if it is the identity map. -/
theorem isConic_zero_iff {C : H → H} : IsConic 0 C ↔ C = id := by
  rw [isConic_iff]
  refine ⟨fun ⟨_, _, _, hC⟩ ↦ funext fun x ↦ by simpa using hC x,
    fun hC ↦ ⟨le_rfl, id, LipschitzWith.id, fun x ↦ by simp [hC]⟩⟩

/-- Every $\lambda$-conic operator with $\lambda \le 1$ is $1$-Lipschitz (nonexpansive). -/
theorem IsConic.lipschitzWith_one_of_le_one {lam : ℝ} {C : H → H}
    (hC : IsConic lam C) (hlam1 : lam ≤ 1) : LipschitzWith 1 C := by
  obtain ⟨hlam0, N, hN, hCN⟩ := hC
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hCN x, hCN y]
  have hdiff : ((1 - lam) • x + lam • N x) - ((1 - lam) • y + lam • N y) =
      (1 - lam) • (x - y) + lam • (N x - N y) := by
    rw [smul_sub, smul_sub]; abel
  have hNxy : ‖N x - N y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using hN.dist_le_mul x y
  calc ‖((1 - lam) • x + lam • N x) - ((1 - lam) • y + lam • N y)‖
      = ‖(1 - lam) • (x - y) + lam • (N x - N y)‖ := by rw [hdiff]
    _ ≤ ‖(1 - lam) • (x - y)‖ + ‖lam • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - lam) * ‖x - y‖ + lam * ‖N x - N y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
          Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * ‖x - y‖ + lam * ‖x - y‖ := by gcongr
    _ = ‖x - y‖ := by ring

/-- Monotonicity of conicity in the parameter $\lambda$: if $0 \le \lambda_1 \le \lambda_2$ and
$C$ is $\lambda_1$-conic, then $C$ is $\lambda_2$-conic. -/
theorem IsConic.mono {lam₁ lam₂ : ℝ} {C : H → H} (hC : IsConic lam₁ C) (hle : lam₁ ≤ lam₂) :
    IsConic lam₂ C := by
  obtain ⟨hlam₁, N, hN, hCN⟩ := hC
  have hlam₂ : 0 ≤ lam₂ := hlam₁.trans hle
  rcases eq_or_lt_of_le hlam₂ with rfl | hpos
  · have : lam₁ = 0 := le_antisymm hle hlam₁
    subst this; exact ⟨le_rfl, N, hN, hCN⟩
  · let r : ℝ := lam₁ / lam₂
    have hr0 : 0 ≤ r := div_nonneg hlam₁ hpos.le
    have hr1 : r ≤ 1 := (div_le_one hpos).mpr hle
    let N' : H → H := fun x ↦ (1 - r) • x + r • N x
    have hN' : LipschitzWith 1 N' :=
      IsConic.lipschitzWith_one_of_le_one ⟨hr0, N, hN, fun _ ↦ rfl⟩ hr1
    refine ⟨hlam₂, N', hN', fun x ↦ ?_⟩
    rw [hCN x]
    have h1 : lam₂ * (1 - r) = lam₂ - lam₁ := by dsimp only [r]; field_simp [hpos.ne']
    have h2 : lam₂ * r = lam₁ := by dsimp only [r]; field_simp [hpos.ne']
    calc (1 - lam₁) • x + lam₁ • N x
        = (1 - lam₂) • x + (lam₂ - lam₁) • x + lam₁ • N x := by module
      _ = (1 - lam₂) • x + (lam₂ * (1 - r)) • x + (lam₂ * r) • N x := by rw [h1, h2]
      _ = (1 - lam₂) • x + lam₂ • ((1 - r) • x + r • N x) := by module

private lemma norm_sub_sq_add_conic_ident (lam : ℝ) (u v : H) :
    ‖((1 - lam) • u + lam • v)‖ ^ 2 +
        (1 - lam) / lam * ‖u - ((1 - lam) • u + lam • v)‖ ^ 2 - ‖u‖ ^ 2 =
      lam * (‖v‖ ^ 2 - ‖u‖ ^ 2) := by
  have hid : u - ((1 - lam) • u + lam • v) = lam • (u - v) := by module
  rw [norm_one_sub_smul_add_smul_sq, hid, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases h : lam = 0
  · subst h; simp
  · field_simp [h]; ring

/-- Quadratic characterization of $\lambda$-conicity for $\lambda > 0$: $C$ is $\lambda$-conic if
and only if $\|C x - C y\|^2 + \frac{1 - \lambda}{\lambda}\|(x - C x) - (y - C y)\|^2 \le
\|x - y\|^2$ for all $x, y \in H$. -/
theorem isConic_iff_norm_sub_sq {lam : ℝ} (hlam : 0 < lam) {C : H → H} :
    IsConic lam C ↔ ∀ x y : H,
      ‖C x - C y‖ ^ 2 + (1 - lam) / lam * ‖(x - C x) - (y - C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [isConic_iff]
  refine ⟨fun ⟨_, N, hN, hCN⟩ x y ↦ ?_, fun hineq ↦ ⟨hlam.le, ?_⟩⟩
  · have hsubC : C x - C y = (1 - lam) • (x - y) + lam • (N x - N y) := by
      rw [hCN x, hCN y, smul_sub, smul_sub]; abel
    have hsubIC : (x - C x) - (y - C y) = (x - y) - ((1 - lam) • (x - y) + lam • (N x - N y)) := by
      rw [← hsubC]; abel
    rw [hsubC, hsubIC]
    have hident := norm_sub_sq_add_conic_ident lam (x - y) (N x - N y)
    have hN_sq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hN.dist_le_mul x y) 2
    nlinarith
  · let N : H → H := fun x ↦ lam⁻¹ • (C x - (1 - lam) • x)
    refine ⟨N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsubC : C x - C y = (1 - lam) • (x - y) + lam • (N x - N y) := by
        dsimp only [N]; rw [← smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]; module
      have hsubIC : (x - C x) - (y - C y) =
          (x - y) - ((1 - lam) • (x - y) + lam • (N x - N y)) := by
        rw [← hsubC]; abel
      have hident := norm_sub_sq_add_conic_ident lam (x - y) (N x - N y)
      rw [← hsubIC, ← hsubC] at hident
      have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [hineq x y]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    · dsimp only [N]; rw [smul_inv_smul₀ hlam.ne', add_sub_cancel]

/-- An averaging $(1 - \mu) I + \mu C$ of a $\lambda$-conic operator $C$ with $\mu \in (0, 1)$,
$\lambda > 0$, and $\mu \lambda < 1$ is $(\mu \lambda)$-averaged. -/
theorem isAveraged_of_averaging_isConic {μ lam : ℝ} (hμ0 : 0 < μ) (hlam0 : 0 < lam)
    (hprod : μ * lam < 1) {C T : H → H} (hC : IsConic lam C)
    (hT : ∀ x : H, T x = (1 - μ) • x + μ • C x) :
    IsAveraged (μ * lam) T := by
  obtain ⟨_, N, hN, hCN⟩ := hC
  refine ⟨⟨mul_pos hμ0 hlam0, hprod⟩, N, hN, fun x ↦ ?_⟩
  rw [hT x, hCN x]; module

/-- An operator $T : H \to H$ is averaged if and only if it can be written as a $\mu$-averaging
$(1 - \mu) I + \mu C$ of a $\lambda$-conic operator $C$ with $\mu \in (0, 1)$, $\lambda > 0$,
and $\mu \lambda < 1$. -/
theorem exists_isAveraged_iff_averaging_isConic {T : H → H} :
    (∃ α : ℝ, IsAveraged α T) ↔
      ∃ μ lam : ℝ, ∃ C : H → H, μ ∈ Set.Ioo 0 1 ∧ 0 < lam ∧ μ * lam < 1 ∧
        IsConic lam C ∧ ∀ x : H, T x = (1 - μ) • x + μ • C x := by
  refine ⟨fun ⟨α, hα, N, hN, hTN⟩ ↦ ?_, fun ⟨μ, lam, C, hμ, hlam, hprod, hC, hT⟩ ↦
    ⟨μ * lam, isAveraged_of_averaging_isConic hμ.1 hlam hprod hC hT⟩⟩
  exact ⟨α, 1, N, hα, zero_lt_one, by simpa using hα.2,
    isConic_one_iff_lipschitzWith_one.mpr hN, hTN⟩

/-- **Composition of conic operators (subcritical regime)**: if $\lambda_1, \lambda_2 \ge 0$
satisfy $\lambda_1 \lambda_2 < 1$, and $R_1, R_2$ are $\lambda_1$-conic and $\lambda_2$-conic
respectively, then $R_2 \circ R_1$ is $\lambda$-conic with
$\lambda = \frac{\lambda_1 + \lambda_2 - 2\lambda_1\lambda_2}{1 - \lambda_1\lambda_2}$. -/
theorem IsConic.comp_of_mul_lt_one {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    (hmul : lam₁ * lam₂ < 1) {R₁ R₂ : H → H} (hR₁ : IsConic lam₁ R₁) (hR₂ : IsConic lam₂ R₂) :
    IsConic ((lam₁ + lam₂ - 2 * lam₁ * lam₂) / (1 - lam₁ * lam₂)) (R₂ ∘ R₁) := by
  rcases eq_or_lt_of_le h1 with rfl | h1_pos
  · have hR₁_id : R₁ = id := isConic_zero_iff.mp hR₁
    simpa [hR₁_id] using hR₂
  rcases eq_or_lt_of_le h2 with rfl | h2_pos
  · have hR₂_id : R₂ = id := isConic_zero_iff.mp hR₂
    simpa [hR₂_id] using hR₁
  have hden : 0 < 1 - lam₁ * lam₂ := sub_pos.mpr hmul
  have hnum_pos : 0 < lam₁ + lam₂ - 2 * lam₁ * lam₂ := by
    have hsq : 4 * (lam₁ * lam₂) ^ 2 < (lam₁ + lam₂) ^ 2 := by
      have h4 : (lam₁ * lam₂) ^ 2 < lam₁ * lam₂ := by nlinarith [mul_pos h1_pos h2_pos]
      nlinarith [sq_nonneg (lam₁ - lam₂)]
    have h2prod : 2 * (lam₁ * lam₂) < lam₁ + lam₂ := by
      have habs := sq_lt_sq.mp (show (2 * (lam₁ * lam₂)) ^ 2 < (lam₁ + lam₂) ^ 2 by linarith)
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
    linarith
  let lam : ℝ := (lam₁ + lam₂ - 2 * lam₁ * lam₂) / (1 - lam₁ * lam₂)
  have hlam_pos : 0 < lam := div_pos hnum_pos hden
  rw [isConic_iff_norm_sub_sq hlam_pos]
  have hq₁ := (isConic_iff_norm_sub_sq h1_pos).mp hR₁
  have hq₂ := (isConic_iff_norm_sub_sq h2_pos).mp hR₂
  intro x y
  let d₁ : H := (x - R₁ x) - (y - R₁ y)
  let d₂ : H := (R₁ x - R₂ (R₁ x)) - (R₁ y - R₂ (R₁ y))
  have hd_sum : d₁ + d₂ = (x - (R₂ ∘ R₁) x) - (y - (R₂ ∘ R₁) y) := by
    dsimp only [d₁, d₂, Function.comp_apply]; abel
  let a : ℝ := (1 - lam₁) / lam₁
  let b : ℝ := (1 - lam₂) / lam₂
  have hab_pos : 0 < a + b := by
    have heq : a + b = (lam₁ + lam₂ - 2 * lam₁ * lam₂) / (lam₁ * lam₂) := by
      dsimp only [a, b]; field_simp [h1_pos.ne', h2_pos.ne']; ring
    rw [heq]; exact div_pos hnum_pos (mul_pos h1_pos h2_pos)
  have hcoef : (1 - lam) / lam = (a * b) / (a + b) := by
    dsimp only [lam, a, b]
    field_simp [hden.ne', hnum_pos.ne', h1_pos.ne', h2_pos.ne']; ring
  have hcomb_sq : ‖a • d₁ - b • d₂‖ ^ 2 =
      a ^ 2 * ‖d₁‖ ^ 2 - 2 * (a * b) * ⟪d₁, d₂⟫_ℝ + b ^ 2 * ‖d₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hsum_sq : ‖d₁ + d₂‖ ^ 2 = ‖d₁‖ ^ 2 + 2 * ⟪d₁, d₂⟫_ℝ + ‖d₂‖ ^ 2 := norm_add_sq_real d₁ d₂
  have hkey : (a + b) * (a * ‖d₁‖ ^ 2 + b * ‖d₂‖ ^ 2) - a * b * ‖d₁ + d₂‖ ^ 2 =
      ‖a • d₁ - b • d₂‖ ^ 2 := by
    rw [hcomb_sq, hsum_sq]; ring
  have hdiv_le : (a * b) / (a + b) * ‖d₁ + d₂‖ ^ 2 ≤ a * ‖d₁‖ ^ 2 + b * ‖d₂‖ ^ 2 := by
    have hmul_le : a * b * ‖d₁ + d₂‖ ^ 2 ≤ (a + b) * (a * ‖d₁‖ ^ 2 + b * ‖d₂‖ ^ 2) := by
      linarith [sq_nonneg ‖a • d₁ - b • d₂‖]
    have hdiv := div_le_div_of_nonneg_right hmul_le hab_pos.le
    rw [mul_div_cancel_left₀ _ hab_pos.ne'] at hdiv
    simpa only [div_mul_eq_mul_div] using hdiv
  have hstep1 : ‖R₁ x - R₁ y‖ ^ 2 + a * ‖d₁‖ ^ 2 ≤ ‖x - y‖ ^ 2 := hq₁ x y
  have hstep2 : ‖R₂ (R₁ x) - R₂ (R₁ y)‖ ^ 2 + b * ‖d₂‖ ^ 2 ≤ ‖R₁ x - R₁ y‖ ^ 2 :=
    hq₂ (R₁ x) (R₁ y)
  rw [hcoef, ← hd_sum]
  change ‖R₂ (R₁ x) - R₂ (R₁ y)‖ ^ 2 + (a * b) / (a + b) * ‖d₁ + d₂‖ ^ 2 ≤ ‖x - y‖ ^ 2
  linarith

/-- **Composition of conic operators (critical regime)**: if $\lambda_1, \lambda_2 \ge 0$ satisfy
$\max(\lambda_1, \lambda_2) = 1$, and $R_1, R_2$ are $\lambda_1$-conic and $\lambda_2$-conic
respectively, then $R_2 \circ R_1$ is $1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_comp_of_max_eq_one {lam₁ lam₂ : ℝ} (hmax : max lam₁ lam₂ = 1)
    {R₁ R₂ : H → H} (hR₁ : IsConic lam₁ R₁) (hR₂ : IsConic lam₂ R₂) :
    LipschitzWith 1 (R₂ ∘ R₁) := by
  have h1 : lam₁ ≤ 1 := (le_max_left lam₁ lam₂).trans_eq hmax
  have h2 : lam₂ ≤ 1 := (le_max_right lam₁ lam₂).trans_eq hmax
  simpa only [mul_one] using (hR₂.lipschitzWith_one_of_le_one h2).comp
    (hR₁.lipschitzWith_one_of_le_one h1)

end ConicOperators

section SupercriticalConicCounterexamples

private lemma exists_orthonormal_pair_of_two_le_rank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  have hrank' : ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ H := by simpa using hrank
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hrank'
  have hv0 : v 0 ≠ 0 := hv.ne_zero 0
  let e₁ : H := ‖v 0‖⁻¹ • v 0
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  let w : H := v 1 - ⟪v 1, e₁⟫_ℝ • e₁
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hdep : v 1 - (⟪v 1, e₁⟫_ℝ * ‖v 0‖⁻¹) • v 0 = 0 := by
      rwa [show (⟪v 1, e₁⟫_ℝ * ‖v 0‖⁻¹) • v 0 = ⟪v 1, e₁⟫_ℝ • e₁ by
        dsimp only [e₁]; rw [mul_smul]]
    have hlin := (Fintype.linearIndependent_iff.mp hv)
      (![-(⟪v 1, e₁⟫_ℝ * ‖v 0‖⁻¹), 1]) (by
        simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg, add_comm] using hdep) 1
    simp at hlin
  let e₂ : H := ‖w‖⁻¹ • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    have hwe₁ : ⟪w, e₁⟫_ℝ = 0 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm,
        one_pow, mul_one, sub_self]
    rw [real_inner_comm, show e₂ = ‖w‖⁻¹ • w from rfl, real_inner_smul_left, hwe₁, mul_zero]
  exact ⟨e₁, e₂, he₁_norm, he₂_norm, horth⟩

private noncomputable def planeRotCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ : H) (s : ℝ) : H →L[ℝ] H :=
  let c : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  let d : ℝ := 2 * s / (1 + s ^ 2)
  ContinuousLinearMap.id ℝ H +
    ((c - 1) • ContinuousLinearMap.smulRight (innerSL ℝ e₁) e₁ -
      d • ContinuousLinearMap.smulRight (innerSL ℝ e₂) e₁) +
    (d • ContinuousLinearMap.smulRight (innerSL ℝ e₁) e₂ +
      (c - 1) • ContinuousLinearMap.smulRight (innerSL ℝ e₂) e₂)

private lemma planeRotCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ : H) (s : ℝ) (x : H) :
    planeRotCLM e₁ e₂ s x =
      x + (((1 - s ^ 2) / (1 + s ^ 2) - 1) * ⟪e₁, x⟫_ℝ - (2 * s / (1 + s ^ 2)) * ⟪e₂, x⟫_ℝ) • e₁ +
        ((2 * s / (1 + s ^ 2)) * ⟪e₁, x⟫_ℝ + ((1 - s ^ 2) / (1 + s ^ 2) - 1) * ⟪e₂, x⟫_ℝ) • e₂ := by
  dsimp only [planeRotCLM]
  simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

private lemma planeRotCLM_apply_e₁ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (s : ℝ) :
    planeRotCLM e₁ e₂ s e₁ =
      ((1 - s ^ 2) / (1 + s ^ 2)) • e₁ + (2 * s / (1 + s ^ 2)) • e₂ := by
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [planeRotCLM_apply, h11, h21]; module

private lemma planeRotCLM_apply_e₂ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₁ e₂ : H} (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (s : ℝ) :
    planeRotCLM e₁ e₂ s e₂ =
      -(2 * s / (1 + s ^ 2)) • e₁ + ((1 - s ^ 2) / (1 + s ^ 2)) • e₂ := by
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  rw [planeRotCLM_apply, horth, h22]; module

private lemma norm_planeRotCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (s : ℝ) (x : H) :
    ‖planeRotCLM e₁ e₂ s x‖ = ‖x‖ := by
  let x₁ : ℝ := ⟪e₁, x⟫_ℝ
  let x₂ : ℝ := ⟪e₂, x⟫_ℝ
  let y : H := x - x₁ • e₁ - x₂ • e₂
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hy1 : ⟪y, e₁⟫_ℝ = 0 := by
    dsimp only [y, x₁, x₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h11, h21,
      real_inner_comm x e₁]
    ring
  have hy2 : ⟪y, e₂⟫_ℝ = 0 := by
    dsimp only [y, x₁, x₂]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, horth, h22,
      real_inner_comm x e₂]
    ring
  have hnorm_decomp : ∀ (a b : ℝ),
      ‖y + a • e₁ + b • e₂‖ ^ 2 = ‖y‖ ^ 2 + a ^ 2 + b ^ 2 := fun a b ↦ by
    have hya : ⟪y, a • e₁⟫_ℝ = 0 := by rw [inner_smul_right, hy1, mul_zero]
    have hyb : ⟪y + a • e₁, b • e₂⟫_ℝ = 0 := by
      rw [inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right, hy2, horth]; ring
    rw [norm_add_sq_real, hyb, mul_zero, add_zero, norm_add_sq_real, hya, mul_zero, add_zero,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁, he₂, mul_one, mul_one,
      sq_abs, sq_abs]
  have hx_eq : x = y + x₁ • e₁ + x₂ • e₂ := by dsimp only [y]; abel
  let c : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  let d : ℝ := 2 * s / (1 + s ^ 2)
  have hrot_eq : planeRotCLM e₁ e₂ s x = y + (c * x₁ - d * x₂) • e₁ + (d * x₁ + c * x₂) • e₂ := by
    rw [planeRotCLM_apply]
    change x + ((c - 1) * x₁ - d * x₂) • e₁ + (d * x₁ + (c - 1) * x₂) • e₂ =
      (x - x₁ • e₁ - x₂ • e₂) + (c * x₁ - d * x₂) • e₁ + (d * x₁ + c * x₂) • e₂
    module
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have hden : (1 + s ^ 2) ≠ 0 := by positivity
    dsimp only [c, d]; field_simp [hden]; ring
  have hsq : ‖planeRotCLM e₁ e₂ s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hrot_eq, hnorm_decomp]
    conv_rhs => rw [hx_eq, hnorm_decomp]
    calc ‖y‖ ^ 2 + (c * x₁ - d * x₂) ^ 2 + (d * x₁ + c * x₂) ^ 2
        = ‖y‖ ^ 2 + (c ^ 2 + d ^ 2) * (x₁ ^ 2 + x₂ ^ 2) := by ring
      _ = ‖y‖ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by rw [hcd]; ring
  have habs := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  exact habs

private lemma lipschitzWith_one_planeRotCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (s : ℝ) : LipschitzWith 1 (planeRotCLM e₁ e₂ s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (norm_planeRotCLM he₁ he₂ horth s (x - y)).le

private lemma not_isConic_of_inner_gt_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} (hT0 : T 0 = 0) {e : H} (he : ‖e‖ = 1)
    (hgt : 1 < ⟪T e, e⟫_ℝ) : ∀ lam : ℝ, ¬ IsConic lam T := by
  intro lam ⟨hlam, N, hN, hTN⟩
  have hN_le : ‖N e - N 0‖ ≤ ‖e - 0‖ := by simpa [dist_eq_norm] using hN.dist_le_mul e 0
  rw [sub_zero, he] at hN_le
  have hT_diff : T e - (1 - lam) • e = lam • (N e - N 0) := by
    have h0 : T 0 = lam • N 0 := by simpa using hTN 0
    rw [hT0] at h0
    rw [hTN e, smul_sub, ← h0]; abel
  have hnorm_sq : ‖T e - (1 - lam) • e‖ ^ 2 ≤ lam ^ 2 := by
    rw [hT_diff, norm_smul, Real.norm_of_nonneg hlam]
    have hmul : lam * ‖N e - N 0‖ ≤ lam * 1 := mul_le_mul_of_nonneg_left hN_le hlam
    rw [mul_one] at hmul
    exact pow_le_pow_left₀ (mul_nonneg hlam (norm_nonneg _)) hmul 2
  have hexp : ‖T e - (1 - lam) • e‖ ^ 2 =
      ‖T e‖ ^ 2 - 2 * (1 - lam) * ⟪T e, e⟫_ℝ + (1 - lam) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one,
      sq_abs]; ring
  have hcs : ‖T e‖ ^ 2 ≥ ⟪T e, e⟫_ℝ ^ 2 := by
    have h1 := real_inner_le_norm (T e) e
    rw [he, mul_one] at h1
    nlinarith [sq_nonneg (‖T e‖ - ⟪T e, e⟫_ℝ)]
  nlinarith [sq_nonneg (⟪T e, e⟫_ℝ - 1)]

/-- **Conic composition failure in the supercritical regime ($\dim H \ge 2$)**: if
$\mathrm{rank}_{\mathbb{R}}(H) \ge 2$ and $\lambda_1, \lambda_2 \ge 0$ satisfy
$\lambda_1 \lambda_2 > 1$, then there exist continuous linear operators $\widetilde{R}_1,
\widetilde{R}_2 : H \to H$ that are $\lambda_1$-conic and $\lambda_2$-conic respectively,
such that $\widetilde{R}_2 \circ \widetilde{R}_1$ is not $\lambda$-conic for any $\lambda \in
\mathbb{R}$. -/
theorem exists_isConic_comp_not_isConic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) {lam₁ lam₂ : ℝ}
    (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) (hmul : 1 < lam₁ * lam₂) :
    ∃ R₁ R₂ : H → H, IsConic lam₁ R₁ ∧ IsConic lam₂ R₂ ∧
      ∀ lam : ℝ, ¬ IsConic lam (R₂ ∘ R₁) := by
  obtain ⟨e₁, e₂, he₁, he₂, horth⟩ := exists_orthonormal_pair_of_two_le_rank hrank
  have h1_pos : 0 < lam₁ := pos_of_mul_pos_left (zero_lt_one.trans hmul) h2
  have h2_pos : 0 < lam₂ := pos_of_mul_pos_right (zero_lt_one.trans hmul) h1
  let B : ℝ := 2 * lam₂ ^ 2 * |2 * lam₁ * lam₂ - lam₁ - lam₂| + 1
  let t : ℝ := √(lam₂ * (lam₁ * lam₂ - 1) / B)
  have ht_pos : 0 < t := by positivity
  have ht_sq : t ^ 2 = lam₂ * (lam₁ * lam₂ - 1) / B := by
    dsimp only [t]; exact Real.sq_sqrt (by positivity)
  let s₁ : ℝ := -(lam₂ * t)
  let s₂ : ℝ := t
  let N₁ := planeRotCLM e₁ e₂ s₁
  let N₂ := planeRotCLM e₁ e₂ s₂
  let R₁ : H → H := fun x ↦ (1 - lam₁) • x + lam₁ • N₁ x
  let R₂ : H → H := fun x ↦ (1 - lam₂) • x + lam₂ • N₂ x
  have hR₁ : IsConic lam₁ R₁ :=
    ⟨h1, N₁, lipschitzWith_one_planeRotCLM he₁ he₂ horth s₁, fun _ ↦ rfl⟩
  have hR₂ : IsConic lam₂ R₂ :=
    ⟨h2, N₂, lipschitzWith_one_planeRotCLM he₁ he₂ horth s₂, fun _ ↦ rfl⟩
  refine ⟨R₁, R₂, hR₁, hR₂, ?_⟩
  have hcomp0 : (R₂ ∘ R₁) 0 = 0 := by
    change (1 - lam₂) • ((1 - lam₁) • (0 : H) + lam₁ • N₁ 0) +
      lam₂ • N₂ ((1 - lam₁) • 0 + lam₁ • N₁ 0) = 0
    simp [map_zero]
  have hinner_gt : 1 < ⟪(R₂ ∘ R₁) e₁, e₁⟫_ℝ := by
    let c₁ : ℝ := (1 - s₁ ^ 2) / (1 + s₁ ^ 2)
    let d₁ : ℝ := 2 * s₁ / (1 + s₁ ^ 2)
    let c₂ : ℝ := (1 - s₂ ^ 2) / (1 + s₂ ^ 2)
    let d₂ : ℝ := 2 * s₂ / (1 + s₂ ^ 2)
    have hN₁e₁ : N₁ e₁ = c₁ • e₁ + d₁ • e₂ := planeRotCLM_apply_e₁ he₁ horth s₁
    have hN₂e₁ : N₂ e₁ = c₂ • e₁ + d₂ • e₂ := planeRotCLM_apply_e₁ he₁ horth s₂
    have hN₂e₂ : N₂ e₂ = -d₂ • e₁ + c₂ • e₂ := planeRotCLM_apply_e₂ he₂ horth s₂
    have hR₁e₁ : R₁ e₁ = ((1 - lam₁) + lam₁ * c₁) • e₁ + (lam₁ * d₁) • e₂ := by
      dsimp only [R₁]; rw [hN₁e₁]; module
    have hR₂R₁ : (R₂ ∘ R₁) e₁ =
        (((1 - lam₂) + lam₂ * c₂) * ((1 - lam₁) + lam₁ * c₁) -
          (lam₂ * d₂) * (lam₁ * d₁)) • e₁ +
        (((1 - lam₂) + lam₂ * c₂) * (lam₁ * d₁) +
          (lam₂ * d₂) * ((1 - lam₁) + lam₁ * c₁)) • e₂ := by
      change (1 - lam₂) • R₁ e₁ + lam₂ • N₂ (R₁ e₁) = _
      rw [hR₁e₁, map_add, map_smul, map_smul, hN₂e₁, hN₂e₂]; module
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hval : ⟪(R₂ ∘ R₁) e₁, e₁⟫_ℝ =
        ((1 - lam₂) + lam₂ * c₂) * ((1 - lam₁) + lam₁ * c₁) - (lam₂ * d₂) * (lam₁ * d₁) := by
      rw [hR₂R₁, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
    rw [hval]
    have hd1 : (1 + s₁ ^ 2) ≠ 0 := by positivity
    have hd2 : (1 + s₂ ^ 2) ≠ 0 := by positivity
    have hdiff : ((1 - lam₂) + lam₂ * c₂) * ((1 - lam₁) + lam₁ * c₁) -
          (lam₂ * d₂) * (lam₁ * d₁) - 1 =
        (2 * lam₂ * (lam₁ * lam₂ - 1) * t ^ 2 +
          2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 4) /
            ((1 + s₁ ^ 2) * (1 + s₂ ^ 2)) := by
      dsimp only [c₁, d₁, c₂, d₂, s₁, s₂]
      field_simp [hd1, hd2]; ring
    have hbound : lam₂ * (lam₁ * lam₂ - 1) ≤
        2 * lam₂ * (lam₁ * lam₂ - 1) +
          2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 2 := by
      have hB : 2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) ≥ -B := by
        dsimp only [B]
        nlinarith [neg_le_abs (2 * lam₁ * lam₂ - lam₁ - lam₂), sq_nonneg lam₂]
      have hmul_B : -B * t ^ 2 ≤ 2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hB (sq_nonneg t)
      have hBt : B * t ^ 2 = lam₂ * (lam₁ * lam₂ - 1) := by
        rw [ht_sq, mul_div_cancel₀ _ (by positivity)]
      linarith
    have hnum_pos : 0 < 2 * lam₂ * (lam₁ * lam₂ - 1) * t ^ 2 +
        2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 4 := by
      have hfac : 2 * lam₂ * (lam₁ * lam₂ - 1) * t ^ 2 +
            2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 4 =
          t ^ 2 * (2 * lam₂ * (lam₁ * lam₂ - 1) +
            2 * lam₂ ^ 2 * (2 * lam₁ * lam₂ - lam₁ - lam₂) * t ^ 2) := by ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos ht_pos) (lt_of_lt_of_le (by positivity) hbound)
    have hsub_pos : 0 < ((1 - lam₂) + lam₂ * c₂) * ((1 - lam₁) + lam₁ * c₁) -
        (lam₂ * d₂) * (lam₁ * d₁) - 1 := by
      rw [hdiff]; exact div_pos hnum_pos (by positivity)
    linarith
  exact not_isConic_of_inner_gt_norm_sq hcomp0 he₁ hinner_gt

private lemma isConic_real_bounds {lam : ℝ} {R : ℝ → ℝ} (hR : IsConic lam R)
    {a b : ℝ} (hab : b ≤ a) :
    (1 - 2 * lam) * (a - b) ≤ R a - R b ∧ R a - R b ≤ a - b := by
  obtain ⟨hlam, N, hN, hRN⟩ := hR
  have hN_bd : |N a - N b| ≤ a - b := by
    have := hN.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
      at this
    exact this
  have hdiff : R a - R b = (1 - lam) * (a - b) + lam * (N a - N b) := by
    rw [hRN a, hRN b]; simp only [smul_eq_mul]; ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hN_bd
  have h1 : -lam * (a - b) ≤ lam * (N a - N b) := by
    have := mul_le_mul_of_nonneg_left hlo hlam
    linarith
  have h2 : lam * (N a - N b) ≤ lam * (a - b) := mul_le_mul_of_nonneg_left hhi hlam
  constructor <;> linarith

private lemma isConic_two_of_bounds {F : ℝ → ℝ}
    (hbound : ∀ a b : ℝ, b ≤ a → -3 * (a - b) ≤ F a - F b ∧ F a - F b ≤ a - b) :
    IsConic (2 : ℝ) F := by
  let N : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (F x + x)
  refine ⟨by norm_num, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hN_diff : N x - N y = (1 / 2 : ℝ) * ((F x - F y) + (x - y)) := by
      dsimp only [N]; ring
    rw [hN_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rcases le_total y x with hxy | hxy
    · obtain ⟨hlo, hhi⟩ := hbound x y hxy
      have habs : |F x - F y + (x - y)| ≤ 2 * (x - y) := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
    · obtain ⟨hlo, hhi⟩ := hbound y x hxy
      have habs : |F x - F y + (x - y)| ≤ 2 * (y - x) := by
        rw [← abs_neg, neg_add, neg_sub, neg_sub]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
  · simp only [N, smul_eq_mul]; ring

/-- On $\mathbb{R}$ ($\dim H = 1$), every composition $R_2 \circ R_1$ of a $(2/3)$-conic operator
and a $2$-conic operator is $2$-conic. -/
theorem isConic_two_comp_of_isConic_two_thirds_and_two {R₁ R₂ : ℝ → ℝ}
    (hR₁ : IsConic (2 / 3 : ℝ) R₁) (hR₂ : IsConic (2 : ℝ) R₂) :
    IsConic (2 : ℝ) (R₂ ∘ R₁) := by
  refine isConic_two_of_bounds fun a b hab ↦ ?_
  dsimp only [Function.comp_apply]
  obtain ⟨h1_lo, h1_hi⟩ := isConic_real_bounds hR₁ hab
  rcases le_total (R₁ b) (R₁ a) with hR₁ab | hR₁ab
  · obtain ⟨h2_lo, h2_hi⟩ := isConic_real_bounds hR₂ hR₁ab
    constructor <;> linarith
  · obtain ⟨h2_lo, h2_hi⟩ := isConic_real_bounds hR₂ hR₁ab
    constructor <;> linarith

/-- On $\mathbb{R}$ ($\dim H = 1$), every composition $R_2 \circ R_1$ of a $2$-conic operator and
a $(2/3)$-conic operator is $2$-conic. -/
theorem isConic_two_comp_of_isConic_two_and_two_thirds {R₁ R₂ : ℝ → ℝ}
    (hR₁ : IsConic (2 : ℝ) R₁) (hR₂ : IsConic (2 / 3 : ℝ) R₂) :
    IsConic (2 : ℝ) (R₂ ∘ R₁) := by
  refine isConic_two_of_bounds fun a b hab ↦ ?_
  dsimp only [Function.comp_apply]
  obtain ⟨h1_lo, h1_hi⟩ := isConic_real_bounds hR₁ hab
  rcases le_total (R₁ b) (R₁ a) with hR₁ab | hR₁ab
  · obtain ⟨h2_lo, h2_hi⟩ := isConic_real_bounds hR₂ hR₁ab
    constructor <;> linarith
  · obtain ⟨h2_lo, h2_hi⟩ := isConic_real_bounds hR₂ hR₁ab
    constructor <;> linarith

/-- **One-dimensional counterexample to unconditional supercritical conic composition failure**:
on $H = \mathbb{R}$, the pair $(\lambda_1, \lambda_2) = (2/3, 2)$ satisfies $\lambda_1 \ge 0$,
$\lambda_2 \ge 0$, and $\lambda_1 \lambda_2 > 1$, yet every composition $R_2 \circ R_1$ of a
$(2/3)$-conic map and a $2$-conic map is $2$-conic (in particular conic). -/
theorem not_fact_conic_composition_dim_one :
    ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ 1 < lam₁ * lam₂ ∧
      ∀ R₁ R₂ : ℝ → ℝ, IsConic lam₁ R₁ → IsConic lam₂ R₂ → ∃ lam : ℝ, IsConic lam (R₂ ∘ R₁) :=
  ⟨2 / 3, 2, by norm_num, by norm_num, by norm_num, fun _ _ hR₁ hR₂ ↦
    ⟨2, isConic_two_comp_of_isConic_two_thirds_and_two hR₁ hR₂⟩⟩

end SupercriticalConicCounterexamples

/-! ### Relaxed Resolvents, Composition Form, and Conic Trichotomy -/

section RelaxedResolventComposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The relaxed resolvent operator
$R_A^{\alpha, \beta}(z) := \left(1 + \frac{\beta}{\alpha}\right) J_{\alpha A}(z) -
\frac{\beta}{\alpha} z$. -/
@[expose] noncomputable def relaxedResolvent (A : H → Set H) (α β : ℝ) (z : H) : H :=
  (1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z

/-- Definitional unfolding of `relaxedResolvent`. -/
theorem relaxedResolvent_def (A : H → Set H) (α β : ℝ) :
    relaxedResolvent A α β =
      fun z ↦ (1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z :=
  rfl

/-- Pointwise evaluation formula for `relaxedResolvent`. -/
@[simp, grind =] theorem relaxedResolvent_apply (A : H → Set H) (α β : ℝ) (z : H) :
    relaxedResolvent A α β z =
      (1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z :=
  rfl

/-- One-step operator of extended Douglas–Rachford splitting:
$T_{A, B}^{\alpha, \beta, \theta}(z) := z + \theta\left(J_{\beta B}\left(\left(1 +
\frac{\beta}{\alpha}\right) J_{\alpha A}(z) - \frac{\beta}{\alpha} z\right) -
J_{\alpha A}(z)\right)$. -/
@[expose] noncomputable def extendedDROp (A B : H → Set H) (α β θ : ℝ) (z : H) : H :=
  z + θ • (MonotoneOperator.resolvent B β
    ((1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z) -
      MonotoneOperator.resolvent A α z)

/-- Definitional unfolding of `extendedDROp`. -/
theorem extendedDROp_def (A B : H → Set H) (α β θ : ℝ) :
    extendedDROp A B α β θ = fun z ↦
      z + θ • (MonotoneOperator.resolvent B β
        ((1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z) -
          MonotoneOperator.resolvent A α z) :=
  rfl

/-- Pointwise evaluation formula for `extendedDROp`. -/
@[simp, grind =] theorem extendedDROp_apply (A B : H → Set H) (α β θ : ℝ) (z : H) :
    extendedDROp A B α β θ z =
      z + θ • (MonotoneOperator.resolvent B β
        ((1 + β / α) • MonotoneOperator.resolvent A α z - (β / α) • z) -
          MonotoneOperator.resolvent A α z) :=
  rfl

/-- Composition-averaging form of extended Douglas–Rachford splitting:
$z \mapsto \left(1 - \frac{\theta \beta}{\alpha + \beta}\right) z +
\frac{\theta \beta}{\alpha + \beta} R_B^{\beta, \alpha}\bigl(R_A^{\alpha, \beta}(z)\bigr)$. -/
@[expose] noncomputable def algCompositionOp (A B : H → Set H) (α β θ : ℝ) (z : H) : H :=
  (1 - θ * β / (α + β)) • z +
    (θ * β / (α + β)) • relaxedResolvent B β α (relaxedResolvent A α β z)

/-- Definitional unfolding of `algCompositionOp`. -/
theorem algCompositionOp_def (A B : H → Set H) (α β θ : ℝ) :
    algCompositionOp A B α β θ = fun z ↦
      (1 - θ * β / (α + β)) • z +
        (θ * β / (α + β)) • relaxedResolvent B β α (relaxedResolvent A α β z) :=
  rfl

/-- Pointwise evaluation formula for `algCompositionOp`. -/
@[simp, grind =] theorem algCompositionOp_apply (A B : H → Set H) (α β θ : ℝ) (z : H) :
    algCompositionOp A B α β θ z =
      (1 - θ * β / (α + β)) • z +
        (θ * β / (α + β)) • relaxedResolvent B β α (relaxedResolvent A α β z) :=
  rfl

/-- Equivalence between `extendedDROp` and the averaged composition form `algCompositionOp`
whenever $\alpha \ne 0$, $\beta \ne 0$, and $\alpha + \beta \ne 0$. -/
theorem extendedDROp_eq_algCompositionOp (A B : H → Set H) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsum : α + β ≠ 0) (θ : ℝ) :
    extendedDROp A B α β θ = algCompositionOp A B α β θ := by
  funext z
  simp only [extendedDROp_apply, algCompositionOp_apply, relaxedResolvent_apply]
  set x₁ : H := MonotoneOperator.resolvent A α z
  set r₁ : H := (1 + β / α) • x₁ - (β / α) • z
  set x₂ : H := MonotoneOperator.resolvent B β r₁
  have hc1 : (θ * β / (α + β)) * (1 + α / β) = θ := by field_simp [hβ, hsum]; ring
  have hc2 : (θ * β / (α + β)) * (α / β) * (1 + β / α) = θ := by field_simp [hα, hβ, hsum]
  have hc3 : (θ * β / (α + β)) * (α / β) * (β / α) = θ * β / (α + β) := by
    field_simp [hα, hβ, hsum]
  calc z + θ • (x₂ - x₁)
      = (1 - θ * β / (α + β)) • z + ((θ * β / (α + β)) • z + θ • x₂ - θ • x₁) := by module
    _ = (1 - θ * β / (α + β)) • z +
          ((θ * β / (α + β)) • z + ((θ * β / (α + β)) * (1 + α / β)) • x₂ -
            ((θ * β / (α + β)) * (α / β) * (1 + β / α)) • x₁) := by rw [hc1, hc2]
    _ = (1 - θ * β / (α + β)) • z +
          ((θ * β / (α + β)) • ((1 + α / β) • x₂ -
            (α / β) • ((1 + β / α) • x₁ - (β / α) • z))) := by
        have hstep : (θ * β / (α + β)) • ((1 + α / β) • x₂ -
              (α / β) • ((1 + β / α) • x₁ - (β / α) • z)) =
            ((θ * β / (α + β)) * (1 + α / β)) • x₂ -
              ((θ * β / (α + β)) * (α / β) * (1 + β / α)) • x₁ +
              ((θ * β / (α + β)) * (α / β) * (β / α)) • z := by module
        rw [hstep, hc3]; abel

/-- In the unconditional convergence region $0 < \theta < \min(2, 2\alpha/\beta)$, the averaging
weight $\frac{\theta \beta}{\alpha + \beta}$ lies strictly in $(0, 1)$. -/
theorem averagingWeight_mem_Ioo {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ0 : 0 < θ)
    (hθ_top : θ < min 2 (2 * α / β)) :
    θ * β / (α + β) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hθ2 : θ < 2 := lt_of_lt_of_le hθ_top (min_le_left _ _)
  have hθr : θ < 2 * α / β := lt_of_lt_of_le hθ_top (min_le_right _ _)
  have h1 : θ * β < 2 * β := mul_lt_mul_of_pos_right hθ2 hβ
  have h2 : θ * β < 2 * α := (lt_div_iff₀ hβ).mp hθr
  refine ⟨div_pos (mul_pos hθ0 hβ) (add_pos hα hβ), (div_lt_one (add_pos hα hβ)).mpr ?_⟩
  linarith

/-- The conic parameter
$\lambda_{\alpha, \beta} := \frac{1}{2}\left(1 + \frac{\beta}{\alpha}\right)$
associated with the relaxed resolvent $R_A^{\alpha, \beta}$. -/
@[expose] noncomputable def conicConst (α β : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + β / α)

/-- Definitional unfolding of `conicConst`. -/
theorem conicConst_def (α β : ℝ) : conicConst α β = (1 / 2 : ℝ) * (1 + β / α) := rfl

/-- For $\alpha, \beta > 0$, $\lambda_{\alpha, \beta} > \frac{1}{2}$. -/
theorem conicConst_gt_one_half {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (1 / 2 : ℝ) < conicConst α β := by
  rw [conicConst_def]
  have hpos : 0 < β / α := div_pos hβ hα
  linarith

/-- For $\alpha, \beta > 0$, $\lambda_{\alpha, \beta} < 1$ if and only if $\beta < \alpha$. -/
theorem conicConst_lt_one_iff {α β : ℝ} (hα : 0 < α) : conicConst α β < 1 ↔ β < α := by
  rw [conicConst_def]
  constructor
  · intro h; exact (div_lt_one hα).mp (by linarith)
  · intro h; have := (div_lt_one hα).mpr h; linarith

/-- For $\alpha, \beta > 0$, $1 < \lambda_{\alpha, \beta}$ if and only if $\alpha < \beta$. -/
theorem conicConst_gt_one_iff {α β : ℝ} (hα : 0 < α) : 1 < conicConst α β ↔ α < β := by
  rw [conicConst_def]
  constructor
  · intro h; exact (one_lt_div hα).mp (by linarith)
  · intro h; have := (one_lt_div hα).mpr h; linarith

/-- For $\alpha > 0$, $\lambda_{\alpha, \beta} = 1$ if and only if $\alpha = \beta$. -/
theorem conicConst_eq_one_iff {α β : ℝ} (hα : 0 < α) : conicConst α β = 1 ↔ α = β := by
  rw [conicConst_def]
  constructor
  · intro h; exact ((div_eq_one_iff_eq hα.ne').mp (by linarith)).symm
  · intro h; subst h; rw [div_self hα.ne']; norm_num

/-- Product bound $\lambda_{\alpha, \beta} \lambda_{\beta, \alpha} \ge 1$ for $\alpha, \beta > 0$.
-/
theorem one_le_conicConst_mul_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 ≤ conicConst α β * conicConst β α := by
  rw [conicConst_def, conicConst_def]
  have hdiv : β / α + α / β ≥ 2 := by
    have hsq : 0 ≤ (α - β) ^ 2 := sq_nonneg _
    have hprod : 0 < α * β := mul_pos hα hβ
    field_simp [hα.ne', hβ.ne']
    nlinarith
  have hmul : (1 / 2 : ℝ) * (1 + β / α) * ((1 / 2 : ℝ) * (1 + α / β)) =
      (1 / 4 : ℝ) * (2 + (β / α + α / β)) := by
    field_simp [hα.ne', hβ.ne']; ring
  rw [hmul]; linarith

/-- Strict product bound $1 < \lambda_{\alpha, \beta} \lambda_{\beta, \alpha}$ if and only if
$\alpha \ne \beta$ (for $\alpha, \beta > 0$). -/
theorem one_lt_conicConst_mul_symm_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 < conicConst α β * conicConst β α ↔ α ≠ β := by
  rw [conicConst_def, conicConst_def]
  have hmul : (1 / 2 : ℝ) * (1 + β / α) * ((1 / 2 : ℝ) * (1 + α / β)) - 1 =
      (α - β) ^ 2 / (4 * α * β) := by
    field_simp [hα.ne', hβ.ne']; ring
  constructor
  · intro h hab; subst hab; rw [sub_self, zero_pow two_ne_zero, zero_div] at hmul; linarith
  · intro hne
    have hpos : 0 < (α - β) ^ 2 / (4 * α * β) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
    linarith

end RelaxedResolventComposition

section HilbertRelaxedResolvents

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For every maximally monotone operator $A$ on a real Hilbert space and $\alpha, \beta > 0$,
the relaxed resolvent $R_A^{\alpha, \beta}$ is $\lambda_{\alpha, \beta}$-conic. -/
theorem isConic_relaxedResolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsConic (conicConst α β) (relaxedResolvent A α β) := by
  have hJ : IsAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A α) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp (hA.isFirmlyNonexpansive_resolvent hα)
  obtain ⟨-, N, hN, hJN⟩ := isAveraged_iff.mp hJ
  refine ⟨(conicConst_gt_one_half hα hβ).le.trans' (by norm_num), N, hN, fun z ↦ ?_⟩
  rw [relaxedResolvent_apply, hJN z, conicConst_def]
  have hc1 : (1 + β / α) * (1 - (1 / 2 : ℝ)) - β / α = 1 - (1 / 2 : ℝ) * (1 + β / α) := by ring
  have hc2 : (1 + β / α) * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (1 + β / α) := by ring
  calc (1 + β / α) • ((1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • N z) - (β / α) • z
      = ((1 + β / α) * (1 - (1 / 2 : ℝ)) - β / α) • z + ((1 + β / α) * (1 / 2 : ℝ)) • N z := by
          module
    _ = (1 - (1 / 2 : ℝ) * (1 + β / α)) • z + ((1 / 2 : ℝ) * (1 + β / α)) • N z := by
        rw [hc1, hc2]

/-- If $0 < \beta < \alpha$ and $A$ is maximally monotone, then $R_A^{\alpha, \beta}$ is
$\lambda_{\alpha, \beta}$-averaged. -/
theorem isAveraged_relaxedResolvent_of_lt {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β < α) :
    IsAveraged (conicConst α β) (relaxedResolvent A α β) :=
  (isConic_iff_isAveraged
    ⟨by linarith [conicConst_gt_one_half hα hβ], (conicConst_lt_one_iff hα).mpr hβα⟩).mp
      (isConic_relaxedResolvent hA hα hβ)

/-- If $\alpha = \beta > 0$ and $A$ is maximally monotone, then $R_A^{\alpha, \alpha}$ is
$1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_relaxedResolvent_self {A : H → Set H}
    (hA : IsMaximalMonotone A) {α : ℝ} (hα : 0 < α) :
    LipschitzWith 1 (relaxedResolvent A α α) := by
  have hc := isConic_relaxedResolvent hA hα hα
  rw [(conicConst_eq_one_iff hα).mpr rfl, isConic_one_iff_lipschitzWith_one] at hc
  exact hc

/-- Every $\lambda_{\alpha, \beta}$-conic operator ($\alpha > 0$) on a real Hilbert space
equals the relaxed resolvent $R_A^{\alpha, \beta}$ for some maximally monotone operator $A$. -/
theorem exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic {α β : ℝ} (hα : 0 < α)
    {R : H → H} (hR : IsConic (conicConst α β) R) :
    ∃ A : H → Set H, IsMaximalMonotone A ∧ R = relaxedResolvent A α β := by
  obtain ⟨-, N, hN, hRN⟩ := hR
  let T : H → H := fun z ↦ (1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • N z
  have hT_firm : IsFirmlyNonexpansive T :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mpr ⟨by norm_num, N, hN, fun _ ↦ rfl⟩
  obtain ⟨A, hA, hAJ⟩ := (isFirmlyNonexpansive_iff_exists_isMaximalMonotone_resolvent hα).mp hT_firm
  refine ⟨A, hA, funext fun z ↦ ?_⟩
  rw [hRN z, relaxedResolvent_apply, hAJ]
  change (1 - (1 / 2 : ℝ) * (1 + β / α)) • z + ((1 / 2 : ℝ) * (1 + β / α)) • N z =
    (1 + β / α) • ((1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • N z) - (β / α) • z
  module

/-- **Characterization of relaxed resolvent classes**: for any real Hilbert space $H$ and
$\alpha, \beta > 0$, the class of $\lambda_{\alpha, \beta}$-conic operators coincides with the
class of relaxed resolvents $R_A^{\alpha, \beta}$ of maximally monotone operators $A$. -/
theorem setOf_isConic_conicConst_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    {R : H → H | IsConic (conicConst α β) R} =
      {R : H → H | ∃ A : H → Set H, IsMaximalMonotone A ∧ R = relaxedResolvent A α β} := by
  ext R
  refine ⟨exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic hα, ?_⟩
  rintro ⟨A, hA, rfl⟩
  exact isConic_relaxedResolvent hA hα hβ

/-- **Three-way conic trichotomy** in $\mathrm{rank}_{\mathbb{R}}(H) \ge 2$:
1. When $\alpha = \beta$, $R_B^{\beta, \alpha} \circ R_A^{\alpha, \beta}$ is $1$-Lipschitz for
   all maximally monotone $A, B$, and $T_{A, B}^{\alpha, \beta, \theta}$ is $(\theta/2)$-averaged
   for $\theta \in (0, 2)$.
2. When $\alpha < \beta$, $R_A^{\alpha, \beta}$ is $\lambda_{\alpha, \beta}$-conic with
   $\lambda_{\alpha, \beta} > 1$, $R_B^{\beta, \alpha}$ is $\lambda_{\beta, \alpha}$-averaged
   with $\lambda_{\beta, \alpha} \in (1/2, 1)$, and there exist maximally monotone $A, B$ whose
   composition $R_B^{\beta, \alpha} \circ R_A^{\alpha, \beta}$ is not conic.
3. When $\beta < \alpha$, $R_A^{\alpha, \beta}$ is $\lambda_{\alpha, \beta}$-averaged with
   $\lambda_{\alpha, \beta} \in (1/2, 1)$, $R_B^{\beta, \alpha}$ is $\lambda_{\beta, \alpha}$-conic
   with $\lambda_{\beta, \alpha} > 1$, and there exist maximally monotone $A, B$ whose composition
   $R_B^{\beta, \alpha} \circ R_A^{\alpha, \beta}$ is not conic. -/
theorem three_way_conic_trichotomy (hrank : (2 : Cardinal) ≤ Module.rank ℝ H)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (α = β →
      (∀ A B : H → Set H, IsMaximalMonotone A → IsMaximalMonotone B →
        LipschitzWith 1 (relaxedResolvent B β α ∘ relaxedResolvent A α β)) ∧
      (∀ (θ : ℝ) (A B : H → Set H), θ ∈ Set.Ioo 0 2 →
        IsMaximalMonotone A → IsMaximalMonotone B →
        IsAveraged (θ / 2) (extendedDROp A B α β θ))) ∧
    (α < β →
      (1 < conicConst α β ∧ conicConst β α ∈ Set.Ioo (1 / 2 : ℝ) 1) ∧
      (∀ A B : H → Set H, IsMaximalMonotone A → IsMaximalMonotone B →
        IsConic (conicConst α β) (relaxedResolvent A α β) ∧
        IsAveraged (conicConst β α) (relaxedResolvent B β α)) ∧
      (∃ A B : H → Set H, IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        ∀ lam : ℝ, ¬ IsConic lam (relaxedResolvent B β α ∘ relaxedResolvent A α β))) ∧
    (β < α →
      (conicConst α β ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ 1 < conicConst β α) ∧
      (∀ A B : H → Set H, IsMaximalMonotone A → IsMaximalMonotone B →
        IsAveraged (conicConst α β) (relaxedResolvent A α β) ∧
        IsConic (conicConst β α) (relaxedResolvent B β α)) ∧
      (∃ A B : H → Set H, IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        ∀ lam : ℝ, ¬ IsConic lam (relaxedResolvent B β α ∘ relaxedResolvent A α β))) := by
  have hfail : α ≠ β → ∃ A B : H → Set H, IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      ∀ lam : ℝ, ¬ IsConic lam (relaxedResolvent B β α ∘ relaxedResolvent A α β) := by
    intro hne
    have hmul : 1 < conicConst α β * conicConst β α :=
      (one_lt_conicConst_mul_symm_iff hα hβ).mpr hne
    have h1 : 0 ≤ conicConst α β := (conicConst_gt_one_half hα hβ).le.trans' (by norm_num)
    have h2 : 0 ≤ conicConst β α := (conicConst_gt_one_half hβ hα).le.trans' (by norm_num)
    obtain ⟨R₁, R₂, hR₁, hR₂, hnot⟩ := exists_isConic_comp_not_isConic hrank h1 h2 hmul
    obtain ⟨A, hA, rfl⟩ := exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic hα hR₁
    obtain ⟨B, hB, rfl⟩ := exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic hβ hR₂
    exact ⟨A, B, hA, hB, hnot⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨fun A B hA hB ↦ ?_, fun θ A B hθ hA hB ↦ ?_⟩
    · simpa only [mul_one] using
        (lipschitzWith_one_relaxedResolvent_self hB hα).comp
          (lipschitzWith_one_relaxedResolvent_self hA hα)
    · rw [extendedDROp_eq_algCompositionOp A B hα.ne' hα.ne' (by linarith) θ]
      have hw : θ * α / (α + α) = θ / 2 := by field_simp [hα.ne']; ring
      refine ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        relaxedResolvent B α α ∘ relaxedResolvent A α α, ?_, fun z ↦ ?_⟩
      · simpa only [mul_one] using
          (lipschitzWith_one_relaxedResolvent_self hB hα).comp
            (lipschitzWith_one_relaxedResolvent_self hA hα)
      · rw [algCompositionOp_apply, hw]; rfl
  · intro hlt
    exact ⟨⟨(conicConst_gt_one_iff hα).mpr hlt,
        ⟨conicConst_gt_one_half hβ hα, (conicConst_lt_one_iff hβ).mpr hlt⟩⟩,
      fun A B hA hB ↦ ⟨isConic_relaxedResolvent hA hα hβ,
        isAveraged_relaxedResolvent_of_lt hB hβ hα hlt⟩,
      hfail hlt.ne⟩
  · intro hlt
    exact ⟨⟨⟨conicConst_gt_one_half hα hβ, (conicConst_lt_one_iff hα).mpr hlt⟩,
        (conicConst_gt_one_iff hβ).mpr hlt⟩,
      fun A B hA hB ↦ ⟨isAveraged_relaxedResolvent_of_lt hA hα hβ hlt,
        isConic_relaxedResolvent hB hβ hα⟩,
      hfail hlt.ne'⟩

omit [CompleteSpace H] in
private lemma not_isAveraged_neg_smul_id [Nontrivial H] {c : ℝ} (hc : c ≤ -1 ∨ 1 < c) :
    ∀ μ : ℝ, ¬ IsAveraged μ (fun x : H ↦ c • x) := by
  intro μ ⟨⟨hμ0, hμ1⟩, N, hN, hT⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hNv : N v - N 0 = ((c - (1 - μ)) / μ) • v := by
    have hv' := hT v
    have h0' := hT 0
    simp only [smul_zero, zero_add] at h0'
    have hN0 : N 0 = 0 := (smul_eq_zero.mp h0'.symm).resolve_left hμ0.ne'
    rw [hN0, sub_zero]
    have hmul : μ • N v = (c - (1 - μ)) • v := by
      have : (1 - μ) • v + μ • N v = c • v := hv'.symm
      calc μ • N v = ((1 - μ) • v + μ • N v) - (1 - μ) • v := by abel
        _ = c • v - (1 - μ) • v := by rw [this]
        _ = (c - (1 - μ)) • v := by module
    rw [← inv_smul_smul₀ hμ0.ne' (N v), hmul, smul_smul, div_eq_inv_mul]
  have hle : ‖N v - N 0‖ ≤ ‖v - 0‖ := by simpa [dist_eq_norm] using hN.dist_le_mul v 0
  rw [hNv, sub_zero, norm_smul, Real.norm_eq_abs] at hle
  have habs : |(c - (1 - μ)) / μ| ≤ 1 := le_of_mul_le_mul_right (by simpa using hle) hvpos
  rw [abs_div, abs_of_pos hμ0, div_le_one hμ0, abs_le] at habs
  rcases hc with hc | hc <;> linarith

/-- **Averagedness characterization of Douglas–Rachford ($\mathrm{rank}_{\mathbb{R}}(H) \ge 2$)**:
for $\alpha, \beta > 0$ and $\theta \ne 0$, the algorithm operator
$T_{A, B}^{\alpha, \beta, \theta}$ is averaged for all maximally monotone $A, B$ if and only if
$\alpha = \beta$ and $\theta \in (0, 2)$. -/
theorem forall_isMaximalMonotone_exists_isAveraged_extendedDROp_iff
    (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : θ ≠ 0) :
    (∀ A B : H → Set H, IsMaximalMonotone A → IsMaximalMonotone B →
      ∃ μ : ℝ, IsAveraged μ (extendedDROp A B α β θ)) ↔
      α = β ∧ θ ∈ Set.Ioo (0 : ℝ) 2 := by
  constructor
  · intro h
    have hnontriv : Nontrivial H := by
      obtain ⟨e₁, _, he₁, _, _⟩ := exists_orthonormal_pair_of_two_le_rank hrank
      exact ⟨⟨e₁, 0, fun he ↦ by simp [he] at he₁⟩⟩
    have hzero_max : IsMaximalMonotone (ofFun (0 : H → H)) :=
      isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
    have hnorm0_max : IsMaximalMonotone (VariationalAnalysis.convexNormalCone ({0} : Set H)) :=
      isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
        (convex_singleton 0)
    have hres_zero : ∀ γ : ℝ, 0 < γ →
        MonotoneOperator.resolvent (ofFun (0 : H → H)) γ = id := fun γ hγ ↦ by
      funext z
      symm
      rw [hzero_max.eq_resolvent_iff_mem hγ]
      simp [mem_ofFun_iff]
    have hres_sing : ∀ γ : ℝ, 0 < γ →
        MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone ({0} : Set H)) γ =
          fun _ ↦ 0 := fun γ hγ ↦ by
      funext z
      symm
      rw [hnorm0_max.eq_resolvent_iff_mem hγ]
      simp [mem_convexNormalCone_iff]
    have hA0B : extendedDROp (ofFun (0 : H → H))
        (VariationalAnalysis.convexNormalCone ({0} : Set H)) α β θ =
        fun z : H ↦ (1 - θ) • z := by
      funext z
      simp only [extendedDROp_apply, hres_zero α hα, hres_sing β hβ, id_eq]
      module
    obtain ⟨μ₁, hμ₁⟩ := h _ _ hzero_max hnorm0_max
    rw [hA0B] at hμ₁
    have hθ_pos : 0 < θ := by
      by_contra hle
      have hlt : θ < 0 := lt_of_le_of_ne (not_lt.mp hle) hθ
      exact not_isAveraged_neg_smul_id (Or.inr (by linarith)) μ₁ hμ₁
    have hθ_lt2 : θ < 2 := by
      by_contra hge
      exact not_isAveraged_neg_smul_id (Or.inl (by linarith)) μ₁ hμ₁
    have hαβ : α = β := by
      by_contra hne
      obtain ⟨e₁, e₂, he₁, he₂, horth⟩ := exists_orthonormal_pair_of_two_le_rank hrank
      have hmul : 1 < conicConst α β * conicConst β α :=
        (one_lt_conicConst_mul_symm_iff hα hβ).mpr hne
      have h1 : 0 ≤ conicConst α β := (conicConst_gt_one_half hα hβ).le.trans' (by norm_num)
      have h2_pos : 0 < conicConst β α := lt_trans (by norm_num) (conicConst_gt_one_half hβ hα)
      have h2 : 0 ≤ conicConst β α := h2_pos.le
      -- Use the explicit rotational witness to force `1 < ‖T e₁‖`
      let B : ℝ := 2 * conicConst β α ^ 2 *
        |2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α| + 1
      let t : ℝ := √(conicConst β α * (conicConst α β * conicConst β α - 1) / B)
      have ht_pos : 0 < t := by positivity
      have ht_sq : t ^ 2 = conicConst β α * (conicConst α β * conicConst β α - 1) / B := by
        dsimp only [t]; exact Real.sq_sqrt (by positivity)
      let s₁ : ℝ := -(conicConst β α * t)
      let s₂ : ℝ := t
      let N₁ := planeRotCLM e₁ e₂ s₁
      let N₂ := planeRotCLM e₁ e₂ s₂
      let R₁ : H → H := fun x ↦ (1 - conicConst α β) • x + conicConst α β • N₁ x
      let R₂ : H → H := fun x ↦ (1 - conicConst β α) • x + conicConst β α • N₂ x
      have hR₁ : IsConic (conicConst α β) R₁ :=
        ⟨h1, N₁, lipschitzWith_one_planeRotCLM he₁ he₂ horth s₁, fun _ ↦ rfl⟩
      have hR₂ : IsConic (conicConst β α) R₂ :=
        ⟨h2, N₂, lipschitzWith_one_planeRotCLM he₁ he₂ horth s₂, fun _ ↦ rfl⟩
      obtain ⟨A, hA, hAR₁⟩ := exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic hα hR₁
      obtain ⟨Bm, hBm, hBR₂⟩ := exists_isMaximalMonotone_relaxedResolvent_eq_of_isConic hβ hR₂
      obtain ⟨μ₂, hμ₂⟩ := h A Bm hA hBm
      have hlip : LipschitzWith 1 (extendedDROp A Bm α β θ) := hμ₂.lipschitzWith_one
      have hT0 : extendedDROp A Bm α β θ 0 = 0 := by
        rw [extendedDROp_eq_algCompositionOp A Bm hα.ne' hβ.ne' (add_pos hα hβ).ne' θ,
          algCompositionOp_apply, ← hAR₁, ← hBR₂]
        have hR10 : R₁ 0 = 0 := by dsimp only [R₁]; simp [map_zero]
        have hR20 : R₂ 0 = 0 := by dsimp only [R₂]; simp [map_zero]
        rw [hR10, hR20]; simp
      have hnorm_le : ‖extendedDROp A Bm α β θ e₁‖ ≤ 1 := by
        have hd := hlip.dist_le_mul e₁ 0
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hT0, sub_zero, sub_zero, he₁]
          at hd
        exact hd
      have hinner_R : 1 < ⟪R₂ (R₁ e₁), e₁⟫_ℝ := by
        let c₁ : ℝ := (1 - s₁ ^ 2) / (1 + s₁ ^ 2)
        let d₁ : ℝ := 2 * s₁ / (1 + s₁ ^ 2)
        let c₂ : ℝ := (1 - s₂ ^ 2) / (1 + s₂ ^ 2)
        let d₂ : ℝ := 2 * s₂ / (1 + s₂ ^ 2)
        have hN₁e₁ : N₁ e₁ = c₁ • e₁ + d₁ • e₂ := planeRotCLM_apply_e₁ he₁ horth s₁
        have hN₂e₁ : N₂ e₁ = c₂ • e₁ + d₂ • e₂ := planeRotCLM_apply_e₁ he₁ horth s₂
        have hN₂e₂ : N₂ e₂ = -d₂ • e₁ + c₂ • e₂ := planeRotCLM_apply_e₂ he₂ horth s₂
        have hR₁e₁ : R₁ e₁ =
            ((1 - conicConst α β) + conicConst α β * c₁) • e₁ +
              (conicConst α β * d₁) • e₂ := by
          dsimp only [R₁]; rw [hN₁e₁]; module
        have hR₂R₁ : R₂ (R₁ e₁) =
            (((1 - conicConst β α) + conicConst β α * c₂) *
                ((1 - conicConst α β) + conicConst α β * c₁) -
              (conicConst β α * d₂) * (conicConst α β * d₁)) • e₁ +
            (((1 - conicConst β α) + conicConst β α * c₂) * (conicConst α β * d₁) +
              (conicConst β α * d₂) *
                ((1 - conicConst α β) + conicConst α β * c₁)) • e₂ := by
          dsimp only [R₂]; rw [hR₁e₁, map_add, map_smul, map_smul, hN₂e₁, hN₂e₂]; module
        have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
        rw [hR₂R₁, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]
        have hd1 : (1 + s₁ ^ 2) ≠ 0 := by positivity
        have hd2 : (1 + s₂ ^ 2) ≠ 0 := by positivity
        have hdiff : ((1 - conicConst β α) + conicConst β α * c₂) *
              ((1 - conicConst α β) + conicConst α β * c₁) -
            (conicConst β α * d₂) * (conicConst α β * d₁) - 1 =
            (2 * conicConst β α * (conicConst α β * conicConst β α - 1) * t ^ 2 +
              2 * conicConst β α ^ 2 *
                (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) *
                t ^ 4) / ((1 + s₁ ^ 2) * (1 + s₂ ^ 2)) := by
          dsimp only [c₁, d₁, c₂, d₂, s₁, s₂]; field_simp [hd1, hd2]; ring
        have hbound : conicConst β α * (conicConst α β * conicConst β α - 1) ≤
            2 * conicConst β α * (conicConst α β * conicConst β α - 1) +
              2 * conicConst β α ^ 2 *
                (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) *
                t ^ 2 := by
          have hB : 2 * conicConst β α ^ 2 *
              (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) ≥ -B := by
            dsimp only [B]
            nlinarith [neg_le_abs (2 * conicConst α β * conicConst β α -
              conicConst α β - conicConst β α), sq_nonneg (conicConst β α)]
          have hmul_B := mul_le_mul_of_nonneg_right hB (sq_nonneg t)
          have hBt : B * t ^ 2 = conicConst β α * (conicConst α β * conicConst β α - 1) := by
            rw [ht_sq, mul_div_cancel₀ _ (by positivity)]
          linarith
        have hnum_pos : 0 < 2 * conicConst β α * (conicConst α β * conicConst β α - 1) * t ^ 2 +
            2 * conicConst β α ^ 2 *
              (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) * t ^ 4 := by
          have hfac : 2 * conicConst β α * (conicConst α β * conicConst β α - 1) * t ^ 2 +
                2 * conicConst β α ^ 2 *
                  (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) *
                  t ^ 4 =
              t ^ 2 * (2 * conicConst β α * (conicConst α β * conicConst β α - 1) +
                2 * conicConst β α ^ 2 *
                  (2 * conicConst α β * conicConst β α - conicConst α β - conicConst β α) *
                  t ^ 2) := by ring
          rw [hfac]
          exact mul_pos (sq_pos_of_pos ht_pos)
            (lt_of_lt_of_le (mul_pos h2_pos (sub_pos.mpr hmul)) hbound)
        linarith [div_pos hnum_pos (by positivity : 0 < (1 + s₁ ^ 2) * (1 + s₂ ^ 2))]
      have hinner_T : 1 < ⟪extendedDROp A Bm α β θ e₁, e₁⟫_ℝ := by
        rw [extendedDROp_eq_algCompositionOp A Bm hα.ne' hβ.ne' (add_pos hα hβ).ne' θ,
          algCompositionOp_apply, ← hAR₁, ← hBR₂, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
        have hw_pos : 0 < θ * β / (α + β) := div_pos (mul_pos hθ_pos hβ) (add_pos hα hβ)
        nlinarith
      have hcs : ⟪extendedDROp A Bm α β θ e₁, e₁⟫_ℝ ≤ ‖extendedDROp A Bm α β θ e₁‖ := by
        simpa [he₁] using real_inner_le_norm (extendedDROp A Bm α β θ e₁) e₁
      linarith
    exact ⟨hαβ, hθ_pos, hθ_lt2⟩
  · rintro ⟨rfl, hθ⟩ A B hA hB
    exact ⟨θ / 2, (three_way_conic_trichotomy hrank hα hα).1 rfl |>.2 θ A B hθ hA hB⟩

end HilbertRelaxedResolvents

/-- **One-dimensional counterexample to the three-way conic trichotomy**: on $H = \mathbb{R}$,
both $(\alpha, \beta) = (1, 3)$ ($\alpha < \beta$) and $(\alpha, \beta) = (3, 1)$ ($\beta < \alpha$)
yield relaxed resolvents with conic constants $\{2, 2/3\}$, so
$R_B^{\beta, \alpha} \circ R_A^{\alpha, \beta}$ is always $2$-conic for every pair of maximally
monotone operators $(A, B)$ on $\mathbb{R}$. -/
theorem not_three_way_conic_trichotomy_dim_one :
    ∀ A B : ℝ → Set ℝ, IsMaximalMonotone A → IsMaximalMonotone B →
      IsConic (2 : ℝ) (relaxedResolvent B 3 1 ∘ relaxedResolvent A 1 3) ∧
        IsConic (2 : ℝ) (relaxedResolvent B 1 3 ∘ relaxedResolvent A 3 1) := by
  intro A B hA hB
  have hc13 : conicConst 1 3 = 2 := by rw [conicConst_def]; norm_num
  have hc31 : conicConst 3 1 = 2 / 3 := by rw [conicConst_def]; norm_num
  have hA13 : IsConic 2 (relaxedResolvent A 1 3) :=
    hc13 ▸ isConic_relaxedResolvent hA (by norm_num) (by norm_num)
  have hB31 : IsConic (2 / 3) (relaxedResolvent B 3 1) :=
    hc31 ▸ isConic_relaxedResolvent hB (by norm_num) (by norm_num)
  have hA31 : IsConic (2 / 3) (relaxedResolvent A 3 1) :=
    hc31 ▸ isConic_relaxedResolvent hA (by norm_num) (by norm_num)
  have hB13 : IsConic 2 (relaxedResolvent B 1 3) :=
    hc13 ▸ isConic_relaxedResolvent hB (by norm_num) (by norm_num)
  exact ⟨isConic_two_comp_of_isConic_two_and_two_thirds hA13 hB31,
    isConic_two_comp_of_isConic_two_thirds_and_two hA31 hB13⟩

end Papers.arxiv_2511_19637

