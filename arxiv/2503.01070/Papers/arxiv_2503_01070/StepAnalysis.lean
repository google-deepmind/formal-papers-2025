module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.Defs

/-!
# Adaptive Forward-Backward-Forward Splitting: Hilbert-Space One-Step and Trajectory Analysis

General Hilbert-space vector identities, domain invariance, zero-set stationarity, inclusion
certificates, Pythagorean equality, pseudo-monotone and weak Minty Fejér descent bounds,
finite-window telescoping dissipation, demiclosedness zero identification, and nontrivial Hilbert
non-vacuity for the AFBF algorithm (`arXiv:2503.01070v1`), proved under standard Lean axioms on
arbitrary complete real inner product spaces without assuming finite dimensionality.

## Main declarations

- **Step vector & residual bounds**: `afbfBackward_sub_afbfShadow`,
  `afbfShadow_eq_afbfBackward_sub`, `afbfForward_sub_afbfExtragrad`,
  `sub_afbfShadow_eq_smul_afbfResidual`, `norm_afbfForward_sub_afbfExtragrad_eq`,
  `norm_sub_afbfShadow_eq`, `norm_sub_afbfShadow_le`, `norm_afbfForward_sub_afbfExtragrad_sq_le`,
  `norm_afbfResidual_le`, `norm_afbfResidual_le_two_mul`.
- **Pythagorean identity, displacement bounds, and demiclosedness**:
  `norm_sub_sq_eq_afbfShadow`, `IsAFBFBaseSplitting.norm_sub_afbfBackward_le`,
  `IsAFBFBaseSplitting.mul_sq_afbfBackward_rpow_le`, `mem_zeroSet_threeOpSum_of_tendsto`.
- **Domain invariance, stationarity, inclusion certificates, and Fejér descent**:
  `afbfBackward_mem_effectiveDomain`, `afbfStep_mem_effectiveDomain`,
  `afbfIter_mem_effectiveDomain`, `afbfPSeq_mem_effectiveDomain`,
  `afbfBackward_eq_self_of_mem_zeroSet`, `afbfShadow_eq_self_of_mem_zeroSet`,
  `afbfStep_eq_self_of_mem_zeroSet`, `afbfResidual_eq_zero_of_mem_zeroSet`,
  `afbfIter_eq_self_of_mem_zeroSet`, `afbfResidual_mem_threeOpSum`,
  `afbfResidualSeq_mem_threeOpSum`, `IsAFBFBaseSplitting.mul_sq_norm_forward_diff_le`,
  `norm_afbfStep_sub_sq_le_raw`, `norm_afbfStep_sub_sq_le_of_lipschitz_step`,
  `inner_afbfResidual_sub_nonneg_of_weakMinty_zero`,
  `inner_afbfResidual_sub_nonneg_of_isSetPseudoMonotone`, `norm_afbfStep_sub_sq_le_of_weakMinty`,
  `norm_afbfStep_sub_sq_le_of_weakMinty_zero`, `norm_afbfStep_sub_sq_le_of_isSetPseudoMonotone`,
  `isFejerMonotone_afbfIter_of_weakMinty_zero`, `sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le`,
  `exists_nontrivial_isAFBFStandingSplitting`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Eq. (41), Eq. (42) (lines 1000–1034):
  `IsAFBFBaseSplitting.norm_sub_afbfBackward_le`,
  `IsAFBFBaseSplitting.mul_sq_norm_forward_diff_le`,
  `IsAFBFBaseSplitting.mul_sq_afbfBackward_rpow_le`.
- Eq. (45), Eq. (54) (lines 1080–1261, 1306–1318, 1669): `afbfResidual_mem_threeOpSum`,
  `norm_sub_sq_eq_afbfShadow`, `norm_afbfStep_sub_sq_le_raw`,
  `norm_afbfStep_sub_sq_le_of_lipschitz_step`, `norm_afbfStep_sub_sq_le_of_weakMinty`,
  `norm_afbfStep_sub_sq_le_of_weakMinty_zero`, `norm_afbfStep_sub_sq_le_of_isSetPseudoMonotone`,
  `isFejerMonotone_afbfIter_of_weakMinty_zero`, `sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le`,
  `norm_afbfForward_sub_afbfExtragrad_sq_le`, `norm_sub_afbfShadow_le`, `norm_afbfResidual_le`,
  `norm_afbfResidual_le_two_mul`, `mem_zeroSet_threeOpSum_of_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### General Step Vector Identities and Residual Norm Bounds -/

section StepVectorIdentities
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Difference between the backward point $p$ and the shadow update $\hat{x}$:
$p - \hat{x} = \gamma (A(p) + B(p) - A(x) - B(x))$. -/
theorem afbfBackward_sub_afbfShadow (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfBackward A B C γ x - afbfShadow A B C γ x =
      γ • (A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x) - A x - B x) := by
  rw [afbfShadow_apply, afbfExtragrad_apply, afbfForward_apply]; module

/-- Explicit forward-difference representation $\hat{x} = p - \gamma (A(p) + B(p) - A(x) - B(x))$.
-/
theorem afbfShadow_eq_afbfBackward_sub (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfShadow A B C γ x =
      afbfBackward A B C γ x -
        γ • (A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x) - A x - B x) := by
  rw [← afbfBackward_sub_afbfShadow]; abel

/-- Equality $z - q = x - \hat{x}$ between forward-extragradient and shadow displacements. -/
theorem afbfForward_sub_afbfExtragrad (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfForward A B γ x - afbfExtragrad A B C γ x = x - afbfShadow A B C γ x := by
  rw [afbfShadow_apply]; abel

/-- Shadow-residual proportionality $x - \hat{x} = \gamma u$ for nonzero $\gamma \ne 0$. -/
theorem sub_afbfShadow_eq_smul_afbfResidual {A B : H → H} {C : H → Set H} {γ : ℝ}
    (hγ : γ ≠ 0) (x : H) :
    x - afbfShadow A B C γ x = γ • afbfResidual A B C γ x := by
  rw [← afbfForward_sub_afbfExtragrad, afbfExtragrad_apply, afbfResidual_apply,
    smul_add, smul_add, smul_add, smul_inv_smul₀ hγ]
  abel

/-- Norm identity $\|z - q\| = \gamma \|u\|$ for $\gamma > 0$. -/
theorem norm_afbfForward_sub_afbfExtragrad_eq {A B : H → H} {C : H → Set H} {γ : ℝ}
    (hγ : 0 < γ) (x : H) :
    ‖afbfForward A B γ x - afbfExtragrad A B C γ x‖ = γ * ‖afbfResidual A B C γ x‖ := by
  rw [afbfForward_sub_afbfExtragrad, sub_afbfShadow_eq_smul_afbfResidual hγ.ne', norm_smul,
    Real.norm_of_nonneg hγ.le]

/-- Norm identity $\|x - \hat{x}\| = \gamma \|u\|$ for $\gamma > 0$. -/
theorem norm_sub_afbfShadow_eq {A B : H → H} {C : H → Set H} {γ : ℝ} (hγ : 0 < γ) (x : H) :
    ‖x - afbfShadow A B C γ x‖ = γ * ‖afbfResidual A B C γ x‖ := by
  rw [← afbfForward_sub_afbfExtragrad, norm_afbfForward_sub_afbfExtragrad_eq hγ]

/-- Shadow-displacement norm bound: if $\alpha \ge 0$ and
$\gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 \le \alpha \|x - p\|^2$, then
$\|x - \hat{x}\| \le (1 + \sqrt{\alpha}) \|x - p\|$. -/
theorem norm_sub_afbfShadow_le {A B : H → H} {C : H → Set H} {γ α : ℝ} (hα : 0 ≤ α) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖x - afbfShadow A B C γ x‖ ≤ (1 + Real.sqrt α) * ‖x - afbfBackward A B C γ x‖ := by
  set p : H := afbfBackward A B C γ x
  set dAB : H := A x + B x - A p - B p
  have hdecomp : x - afbfShadow A B C γ x = (x - p) - γ • dAB := by
    have hps : p - afbfShadow A B C γ x = -(γ • dAB) := by
      rw [afbfBackward_sub_afbfShadow, ← smul_neg]; congr 1; dsimp only [dAB, p]; abel
    calc x - afbfShadow A B C γ x = (x - p) + (p - afbfShadow A B C γ x) := by abel
      _ = (x - p) - γ • dAB := by rw [hps]; abel
  have hsq : ‖γ • dAB‖ ^ 2 ≤ (Real.sqrt α * ‖x - p‖) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt hα]; exact hlip
  have hterm : ‖γ • dAB‖ ≤ Real.sqrt α * ‖x - p‖ := by
    have hrhs_nn : 0 ≤ Real.sqrt α * ‖x - p‖ := mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg _)
    nlinarith [norm_nonneg (γ • dAB)]
  calc ‖x - afbfShadow A B C γ x‖ = ‖(x - p) - γ • dAB‖ := by rw [hdecomp]
    _ ≤ ‖x - p‖ + ‖γ • dAB‖ := norm_sub_le (x - p) (γ • dAB)
    _ ≤ ‖x - p‖ + Real.sqrt α * ‖x - p‖ := add_le_add_right hterm _
    _ = (1 + Real.sqrt α) * ‖x - p‖ := by ring

/-- Squared extragradient-displacement bound: if $\alpha \ge 0$ and
$\gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 \le \alpha \|x - p\|^2$, then
$\|z - q\|^2 \le (1 + \sqrt{\alpha})^2 \|x - p\|^2$. -/
theorem norm_afbfForward_sub_afbfExtragrad_sq_le {A B : H → H} {C : H → Set H} {γ α : ℝ}
    (hα : 0 ≤ α) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfForward A B γ x - afbfExtragrad A B C γ x‖ ^ 2 ≤
      (1 + Real.sqrt α) ^ 2 * ‖x - afbfBackward A B C γ x‖ ^ 2 := by
  rw [afbfForward_sub_afbfExtragrad, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_afbfShadow_le hα hlip) 2

/-- Inclusion-residual norm bound: for $\gamma > 0$ and $\alpha \ge 0$, a single-step Lipschitz
bound with factor $\alpha$ implies $\|u\| \le \gamma^{-1} (1 + \sqrt{\alpha}) \|x - p\|$. -/
theorem norm_afbfResidual_le {A B : H → H} {C : H → Set H} {γ α : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfResidual A B C γ x‖ ≤ γ⁻¹ * (1 + Real.sqrt α) * ‖x - afbfBackward A B C γ x‖ := by
  have hmul := mul_le_mul_of_nonneg_left (norm_sub_afbfShadow_le hα hlip) (inv_nonneg.mpr hγ.le)
  rw [norm_sub_afbfShadow_eq hγ, inv_mul_cancel_left₀ hγ.ne'] at hmul
  linarith

/-- Simplified inclusion-residual norm bound for $\gamma > 0$ and $\alpha \in [0, 1]$:
$\|u\| \le 2 \gamma^{-1} \|x - p\|$. -/
theorem norm_afbfResidual_le_two_mul {A B : H → H} {C : H → Set H} {γ α : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hα_le : α ≤ 1) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfResidual A B C γ x‖ ≤ 2 * γ⁻¹ * ‖x - afbfBackward A B C γ x‖ := by
  refine (norm_afbfResidual_le hγ hα hlip).trans ?_
  have hsqrt : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα_le
  have hcoef : γ⁻¹ * (1 + Real.sqrt α) ≤ 2 * γ⁻¹ := by
    have hinv_nn : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end StepVectorIdentities

/-! ### General Hilbert-Space Domain Invariance, Pythagorean Identity, and Fejér Inequalities -/

section InnerProductIdentities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact single-step Pythagorean identity for the AFBF shadow iterate $\hat{x}$ around any
reference point $\bar{z} \in H$ and stepsize $\gamma \in \mathbb{R}$:
$\|x - \bar{z}\|^2 = \|x - p\|^2 - \gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 +
\|\hat{x} - \bar{z}\|^2 + 2 \langle x - \hat{x}, p - \bar{z} \rangle$. -/
theorem norm_sub_sq_eq_afbfShadow (A B : H → H) (C : H → Set H) (γ : ℝ) (x zBar : H) :
    ‖x - zBar‖ ^ 2 =
      ‖x - afbfBackward A B C γ x‖ ^ 2 -
        γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 +
        ‖afbfShadow A B C γ x - zBar‖ ^ 2 +
        2 * ⟪x - afbfShadow A B C γ x, afbfBackward A B C γ x - zBar⟫_ℝ := by
  set p : H := afbfBackward A B C γ x
  set xHat : H := afbfShadow A B C γ x
  have h1 := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add x p zBar
  have h2 := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add p xHat zBar
  have h3 : ⟪p - xHat, xHat - zBar⟫_ℝ = ⟪p - xHat, p - zBar⟫_ℝ - ‖p - xHat‖ ^ 2 := by
    rw [show xHat - zBar = (p - zBar) - (p - xHat) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
  have h4 : ⟪x - p, p - zBar⟫_ℝ + ⟪p - xHat, p - zBar⟫_ℝ = ⟪x - xHat, p - zBar⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  have h5 : ‖p - xHat‖ ^ 2 = γ ^ 2 * ‖A x + B x - A p - B p‖ ^ 2 := by
    have hvec : p - xHat = -(γ • (A x + B x - A p - B p)) := by
      dsimp only [p, xHat]; rw [afbfBackward_sub_afbfShadow, ← smul_neg]; congr 1; abel
    rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

/-- Resolvent-projection displacement bound at any feasible iterate $x \in \mathrm{dom}(C)$ and
$\gamma > 0$: $\|x - p\| \le \gamma d(x) = \gamma (\zeta \|A(x) + B(x)\| + \tau)$. -/
theorem IsAFBFBaseSplitting.norm_sub_afbfBackward_le {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {x : H} (hx : x ∈ effectiveDomain C) {γ : ℝ} (hγ : 0 < γ) :
    ‖x - afbfBackward A B C γ x‖ ≤ γ * afbfDirBound A B ζ τ x := by
  rw [afbfBackward_apply, afbfForward_apply, afbfDirBound_apply]
  exact h.resolvent_growth.norm_sub_resolvent_le_of_mem hx (A x + B x) hγ

/-- Higher-order power factorization bound for $x \in \mathrm{dom}(C)$, $\gamma > 0$, and $s \ge 2$:
$\gamma^2 \|x - p\|^s \le d(x)^{s - 2} \gamma^s \|x - p\|^2$. -/
theorem IsAFBFBaseSplitting.mul_sq_afbfBackward_rpow_le
    {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {x : H} (hx : x ∈ effectiveDomain C) {γ s : ℝ} (hγ : 0 < γ) (hs : 2 ≤ s) :
    γ ^ 2 * ‖x - afbfBackward A B C γ x‖ ^ s ≤
      afbfDirBound A B ζ τ x ^ (s - 2) * γ ^ s * ‖x - afbfBackward A B C γ x‖ ^ 2 := by
  set t : ℝ := ‖x - afbfBackward A B C γ x‖
  set d : ℝ := afbfDirBound A B ζ τ x
  have ht_nn : 0 ≤ t := norm_nonneg _
  have hd_pos : 0 < d := h.afbfDirBound_pos x
  have htle : t ≤ γ * d := h.norm_sub_afbfBackward_le hx hγ
  have hts : t ^ s = t ^ (s - 2) * t ^ 2 := by
    rcases eq_or_lt_of_le ht_nn with h0 | ht_pos
    · rw [← h0, Real.zero_rpow (by linarith : s ≠ 0)]; ring
    · rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
  have hrpow_le : t ^ (s - 2) ≤ γ ^ (s - 2) * d ^ (s - 2) := by
    calc t ^ (s - 2) ≤ (γ * d) ^ (s - 2) := Real.rpow_le_rpow ht_nn htle (by linarith)
      _ = γ ^ (s - 2) * d ^ (s - 2) := Real.mul_rpow hγ.le hd_pos.le
  have hγs : γ ^ 2 * γ ^ (s - 2) = γ ^ s := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_add hγ]; congr 1; push_cast; ring
  calc γ ^ 2 * t ^ s = γ ^ 2 * (t ^ (s - 2) * t ^ 2) := by rw [hts]
    _ ≤ γ ^ 2 * ((γ ^ (s - 2) * d ^ (s - 2)) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg t)) (sq_nonneg γ)
    _ = d ^ (s - 2) * (γ ^ 2 * γ ^ (s - 2)) * t ^ 2 := by ring
    _ = d ^ (s - 2) * γ ^ s * t ^ 2 := by rw [hγs]

/-- Demiclosedness zero-identification principle for `threeOpSum A B C`: if $C$ is maximally
monotone with closed effective domain, $A, B$ are continuous on $\mathrm{dom}(C)$,
$p_n \in \mathrm{dom}(C)$ converges strongly to $w$, and $u_n \in (A + B + C)(p_n)$ converges
strongly to $0$, then $w \in \mathrm{zer}(A + B + C)$. -/
theorem mem_zeroSet_threeOpSum_of_tendsto {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hC : IsMaximalMonotone C)
    (hA : ContinuousOn A (effectiveDomain C)) (hB : ContinuousOn B (effectiveDomain C))
    {p u : ℕ → H} {w : H} (hp_dom : ∀ n, p n ∈ effectiveDomain C)
    (hu_mem : ∀ n, u n ∈ threeOpSum A B C (p n))
    (hp_lim : Tendsto p atTop (𝓝 w)) (hu_lim : Tendsto u atTop (𝓝 0)) :
    w ∈ zeroSet (threeOpSum A B C) := by
  have hw_dom : w ∈ effectiveDomain C :=
    hdom_closed.mem_of_tendsto hp_lim (Filter.Eventually.of_forall hp_dom)
  have hp_within : Tendsto p atTop (𝓝[effectiveDomain C] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p hp_lim
      (Filter.Eventually.of_forall hp_dom)
  have hAp : Tendsto (fun n ↦ A (p n)) atTop (𝓝 (A w)) := (hA w hw_dom).tendsto.comp hp_within
  have hBp : Tendsto (fun n ↦ B (p n)) atTop (𝓝 (B w)) := (hB w hw_dom).tendsto.comp hp_within
  have hc_mem : ∀ n, u n - (A (p n) + B (p n)) ∈ C (p n) :=
    fun n ↦ mem_threeOpSum_iff_sub_mem.mp (hu_mem n)
  have hc_lim : Tendsto (fun n ↦ u n - (A (p n) + B (p n))) atTop (𝓝 (-(A w + B w))) := by
    simpa only [zero_sub] using hu_lim.sub (hAp.add hBp)
  refine mem_zeroSet_threeOpSum_iff.mpr (hC.mem_of_monotone fun y v hv ↦ ?_)
  exact ge_of_tendsto
    ((hp_lim.sub tendsto_const_nhds).inner (hc_lim.sub tendsto_const_nhds))
    (Filter.Eventually.of_forall fun n ↦ hC.isSetMonotone (hc_mem n) hv)

end InnerProductIdentities

section HilbertStepAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $C$ and $\gamma > 0$, `afbfBackward A B C γ x ∈ effectiveDomain C`. -/
theorem afbfBackward_mem_effectiveDomain (A B : H → H) {C : H → Set H}
    (hC : IsMaximalMonotone C) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    afbfBackward A B C γ x ∈ effectiveDomain C := by
  rw [afbfBackward_apply, hC.effectiveDomain_eq_range_resolvent hγ]; exact Set.mem_range_self _

/-- When $\mathrm{dom}(C)$ is nonempty, closed, and convex, `afbfStep A B C γ x` belongs to
`effectiveDomain C`. -/
theorem afbfStep_mem_effectiveDomain (A B : H → H) {C : H → Set H}
    (hdom_ne : (effectiveDomain C).Nonempty) (hdom_closed : IsClosed (effectiveDomain C))
    (hdom_conv : Convex ℝ (effectiveDomain C)) (γ : ℝ) (x : H) :
    afbfStep A B C γ x ∈ effectiveDomain C := by
  rw [afbfStep_apply]
  exact (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hdom_ne hdom_closed
    hdom_conv (afbfShadow A B C γ x)).1

/-- Starting from $x_0 \in \mathrm{dom}(C)$ on closed convex $\mathrm{dom}(C)$, every AFBF iterate
`afbfIter A B C γ x₀ k` remains in `effectiveDomain C`. -/
theorem afbfIter_mem_effectiveDomain (A B : H → H) {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (γ : ℕ → ℝ) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) :
    ∀ k : ℕ, afbfIter A B C γ x₀ k ∈ effectiveDomain C
  | 0 => by rw [afbfIter_zero]; exact hx₀
  | k + 1 => by
    rw [afbfIter_succ]
    exact afbfStep_mem_effectiveDomain A B ⟨x₀, hx₀⟩ hdom_closed hdom_conv (γ k)
      (afbfIter A B C γ x₀ k)

/-- For maximally monotone $C$ and $\gamma_k > 0$, `afbfPSeq A B C γ x₀ k ∈ effectiveDomain C`. -/
theorem afbfPSeq_mem_effectiveDomain (A B : H → H) {C : H → Set H} (hC : IsMaximalMonotone C)
    {γ : ℕ → ℝ} (x₀ : H) {k : ℕ} (hγ : 0 < γ k) :
    afbfPSeq A B C γ x₀ k ∈ effectiveDomain C := by
  rw [afbfPSeq_apply]
  exact afbfBackward_mem_effectiveDomain A B hC hγ (afbfIter A B C γ x₀ k)

/-- Every zero $\bar{z} \in \mathrm{zer}(A + B + C)$ is fixed by `afbfBackward A B C γ` for
$\gamma > 0$. -/
theorem afbfBackward_eq_self_of_mem_zeroSet {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℝ} (hγ : 0 < γ) : afbfBackward A B C γ zBar = zBar := by
  rw [afbfBackward_apply, afbfForward_apply]; symm; rw [hC.eq_resolvent_iff hγ]
  exact ⟨-(A zBar + B zBar), mem_zeroSet_threeOpSum_iff.mp hzBar, by
    rw [smul_neg, ← sub_eq_add_neg]⟩

/-- Every zero $\bar{z} \in \mathrm{zer}(A + B + C)$ is fixed by `afbfShadow A B C γ` for
$\gamma > 0$. -/
theorem afbfShadow_eq_self_of_mem_zeroSet {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℝ} (hγ : 0 < γ) : afbfShadow A B C γ zBar = zBar := by
  rw [afbfShadow_apply, afbfExtragrad_apply, afbfBackward_eq_self_of_mem_zeroSet hC hzBar hγ,
    afbfForward_apply, sub_self, zero_add]

/-- Every zero $\bar{z} \in \mathrm{zer}(A + B + C)$ is fixed by `afbfStep A B C γ` ($\gamma > 0$).
-/
theorem afbfStep_eq_self_of_mem_zeroSet {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℝ} (hγ : 0 < γ) : afbfStep A B C γ zBar = zBar := by
  rw [afbfStep_apply, afbfShadow_eq_self_of_mem_zeroSet hC hzBar hγ]
  exact Metric.nearestPointProj_of_mem (zeroSet_threeOpSum_subset_effectiveDomain A B C hzBar)

/-- Every zero $\bar{z} \in \mathrm{zer}(A + B + C)$ satisfies `afbfResidual A B C γ zBar = 0` for
$\gamma > 0$. -/
theorem afbfResidual_eq_zero_of_mem_zeroSet {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℝ} (hγ : 0 < γ) : afbfResidual A B C γ zBar = 0 := by
  rw [afbfResidual_eq_alt hγ.ne', afbfBackward_eq_self_of_mem_zeroSet hC hzBar hγ,
    sub_self, smul_zero, zero_add]; abel

/-- Starting from $\bar{z} \in \mathrm{zer}(A + B + C)$ with $\gamma_j > 0$, `afbfIter` remains
stationary at $\bar{z}$ for all $k \in \mathbb{N}$. -/
theorem afbfIter_eq_self_of_mem_zeroSet {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) : ∀ k : ℕ, afbfIter A B C γ zBar k = zBar
  | 0 => by rw [afbfIter_zero]
  | k + 1 => by
    rw [afbfIter_succ, afbfIter_eq_self_of_mem_zeroSet hC hzBar hγ k,
      afbfStep_eq_self_of_mem_zeroSet hC hzBar (hγ k)]

/-- Fundamental three-operator inclusion certificate: for maximally monotone $C$ and $\gamma > 0$,
`afbfResidual A B C γ x ∈ threeOpSum A B C (afbfBackward A B C γ x)`. -/
theorem afbfResidual_mem_threeOpSum (A B : H → H) {C : H → Set H} (hC : IsMaximalMonotone C)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    afbfResidual A B C γ x ∈ threeOpSum A B C (afbfBackward A B C γ x) := by
  rw [mem_threeOpSum_iff]
  refine ⟨γ⁻¹ • (afbfForward A B γ x - afbfBackward A B C γ x), ?_, ?_⟩
  · rw [afbfBackward_apply]; exact hC.sub_resolvent_mem hγ (afbfForward A B γ x)
  · rw [afbfResidual_apply]; abel

/-- Trajectory version of `afbfResidual_mem_threeOpSum`: for $\gamma_k > 0$,
`afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k)`. -/
theorem afbfResidualSeq_mem_threeOpSum (A B : H → H) {C : H → Set H} (hC : IsMaximalMonotone C)
    {γ : ℕ → ℝ} (x₀ : H) {k : ℕ} (hγ : 0 < γ k) :
    afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) := by
  rw [afbfResidualSeq_apply, afbfPSeq_apply]
  exact afbfResidual_mem_threeOpSum A B hC hγ (afbfIter A B C γ x₀ k)

/-- Generalized-Lipschitz forward-difference bound for
$p = \mathrm{afbfBackward}(A, B, C, \gamma, x)$ at $x \in \mathrm{dom}(C)$ and $\gamma > 0$:
$\gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 \le 2 \gamma^2 L_B^2 \|x - p\|^2 +
2 \gamma^2 a(x) \|x - p\|^\mu + 2 \gamma^2 b(x) \|x - p\|^\theta +
2 \gamma^2 c(x) \|x - p\|^\beta$. -/
theorem IsAFBFBaseSplitting.mul_sq_norm_forward_diff_le
    {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {x : H} (hx : x ∈ effectiveDomain C) {γ : ℝ} (hγ : 0 < γ) :
    γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      2 * γ ^ 2 * LB ^ 2 * ‖x - afbfBackward A B C γ x‖ ^ 2 +
        2 * γ ^ 2 * a x * ‖x - afbfBackward A B C γ x‖ ^ μ +
        2 * γ ^ 2 * b x * ‖x - afbfBackward A B C γ x‖ ^ θ +
        2 * γ ^ 2 * c x * ‖x - afbfBackward A B C γ x‖ ^ β := by
  set p : H := afbfBackward A B C γ x
  have hp : p ∈ effectiveDomain C := afbfBackward_mem_effectiveDomain A B h.maximalMonotone_C hγ x
  have hsum_sq : ‖A x + B x - A p - B p‖ ^ 2 ≤ 2 * ‖B x - B p‖ ^ 2 + 2 * ‖A x - A p‖ ^ 2 := by
    rw [show A x + B x - A p - B p = (B x - B p) + (A x - A p) by abel]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B x - B p) (A x - A p)) 2
    nlinarith [sq_nonneg (‖B x - B p‖ - ‖A x - A p‖)]
  have hB_sq : ‖B x - B p‖ ^ 2 ≤ LB ^ 2 * ‖x - p‖ ^ 2 := by
    calc ‖B x - B p‖ ^ 2 ≤ (LB * ‖x - p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h.lipschitz_B hx hp) 2
      _ = LB ^ 2 * ‖x - p‖ ^ 2 := mul_pow LB ‖x - p‖ 2
  have hA_sq := h.gen_lipschitz_A.norm_sub_sq_le hx hp
  have hcomb : ‖A x + B x - A p - B p‖ ^ 2 ≤
      2 * LB ^ 2 * ‖x - p‖ ^ 2 + 2 * a x * ‖x - p‖ ^ μ +
        2 * b x * ‖x - p‖ ^ θ + 2 * c x * ‖x - p‖ ^ β := by linarith
  calc γ ^ 2 * ‖A x + B x - A p - B p‖ ^ 2
      ≤ γ ^ 2 * (2 * LB ^ 2 * ‖x - p‖ ^ 2 + 2 * a x * ‖x - p‖ ^ μ +
          2 * b x * ‖x - p‖ ^ θ + 2 * c x * ‖x - p‖ ^ β) :=
        mul_le_mul_of_nonneg_left hcomb (sq_nonneg γ)
    _ = 2 * γ ^ 2 * LB ^ 2 * ‖x - p‖ ^ 2 + 2 * γ ^ 2 * a x * ‖x - p‖ ^ μ +
          2 * γ ^ 2 * b x * ‖x - p‖ ^ θ + 2 * γ ^ 2 * c x * ‖x - p‖ ^ β := by ring

/-- Nonexpansiveness of projection onto closed convex $\mathrm{dom}(C)$ relative to any anchor
$\bar{z} \in \mathrm{dom}(C)$: $\|x^+ - \bar{z}\| \le \|\hat{x} - \bar{z}\|$. -/
theorem norm_afbfStep_sub_le (A B : H → H) {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    {zBar : H} (hzBar : zBar ∈ effectiveDomain C) (γ : ℝ) (x : H) :
    ‖afbfStep A B C γ x - zBar‖ ≤ ‖afbfShadow A B C γ x - zBar‖ := by
  rw [afbfStep_apply]
  exact norm_nearestPointProj_sub_le_of_mem hdom_closed hdom_conv hzBar (afbfShadow A B C γ x)

/-- Projected one-step AFBF inequality around any feasible point $\bar{z} \in \mathrm{dom}(C)$:
$\|x^+ - \bar{z}\|^2 \le \|x - \bar{z}\|^2 - \|x - p\|^2 +
\gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 - 2 \langle x - \hat{x}, p - \bar{z} \rangle$. -/
theorem norm_afbfStep_sub_sq_le_raw (A B : H → H) {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    {zBar : H} (hzBar : zBar ∈ effectiveDomain C) (γ : ℝ) (x : H) :
    ‖afbfStep A B C γ x - zBar‖ ^ 2 ≤
      ‖x - zBar‖ ^ 2 - ‖x - afbfBackward A B C γ x‖ ^ 2 +
        γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 -
        2 * ⟪x - afbfShadow A B C γ x, afbfBackward A B C γ x - zBar⟫_ℝ := by
  have hproj := pow_le_pow_left₀ (norm_nonneg _)
    (norm_afbfStep_sub_le A B hdom_closed hdom_conv hzBar γ x) 2
  linarith [norm_sub_sq_eq_afbfShadow A B C γ x zBar]

/-- One-step AFBF inequality under the Lipschitz-type step bound
$\gamma^2 \|A(x) + B(x) - A(p) - B(p)\|^2 \le \alpha \|x - p\|^2$ ($\gamma > 0$) relative to any
$\bar{z} \in \mathrm{dom}(C)$:
$\|x^+ - \bar{z}\|^2 \le \|x - \bar{z}\|^2 - (1 - \alpha) \|x - p\|^2 -
2 \gamma \langle u, p - \bar{z} \rangle$. -/
theorem norm_afbfStep_sub_sq_le_of_lipschitz_step {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    {zBar : H} (hzBar : zBar ∈ effectiveDomain C) {γ α : ℝ} (hγ : 0 < γ) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfStep A B C γ x - zBar‖ ^ 2 ≤
      ‖x - zBar‖ ^ 2 - (1 - α) * ‖x - afbfBackward A B C γ x‖ ^ 2 -
        2 * γ * ⟪afbfResidual A B C γ x, afbfBackward A B C γ x - zBar⟫_ℝ := by
  have hraw := norm_afbfStep_sub_sq_le_raw A B hdom_closed hdom_conv hzBar γ x
  rw [sub_afbfShadow_eq_smul_afbfResidual hγ.ne', real_inner_smul_left] at hraw
  linarith

/-- Under the $0$-weak Minty condition on $\mathrm{zer}(A + B + C)$ and maximal monotonicity of $C$,
$\langle u, p - \bar{z} \rangle \ge 0$ for every $\bar{z} \in \mathrm{zer}(A + B + C)$ and
$\gamma > 0$. -/
theorem inner_afbfResidual_sub_nonneg_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    0 ≤ ⟪afbfResidual A B C γ x, afbfBackward A B C γ x - zBar⟫_ℝ := by
  simpa using hwm hzBar (afbfResidual_mem_threeOpSum A B hC hγ x)

/-- Under set-valued pseudo-monotonicity of $A + B + C$ and maximal monotonicity of $C$,
$\langle u, p - \bar{z} \rangle \ge 0$ for every $\bar{z} \in \mathrm{zer}(A + B + C)$ and
$\gamma > 0$. -/
theorem inner_afbfResidual_sub_nonneg_of_isSetPseudoMonotone {A B : H → H} {C : H → Set H}
    (hC : IsMaximalMonotone C) (hpm : IsSetPseudoMonotone (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    0 ≤ ⟪afbfResidual A B C γ x, afbfBackward A B C γ x - zBar⟫_ℝ :=
  inner_afbfResidual_sub_nonneg_of_weakMinty_zero hC hpm.satisfiesWeakMintyOn_zeroSet hzBar hγ x

/-- One-step AFBF quasi-descent inequality under the $\rho$-weak Minty condition on
$\mathrm{zer}(A + B + C)$:
$\|x^+ - \bar{z}\|^2 \le \|x - \bar{z}\|^2 - (1 - \alpha) \|x - p\|^2 + 2 \gamma \rho \|u\|^2$. -/
theorem norm_afbfStep_sub_sq_le_of_weakMinty {A B : H → H} {C : H → Set H} {ρ : ℝ}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (hC : IsMaximalMonotone C)
    (hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) {γ α : ℝ} (hγ : 0 < γ) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfStep A B C γ x - zBar‖ ^ 2 ≤
      ‖x - zBar‖ ^ 2 - (1 - α) * ‖x - afbfBackward A B C γ x‖ ^ 2 +
        2 * γ * ρ * ‖afbfResidual A B C γ x‖ ^ 2 := by
  have hstep := norm_afbfStep_sub_sq_le_of_lipschitz_step hdom_closed hdom_conv
    (zeroSet_threeOpSum_subset_effectiveDomain A B C hzBar) hγ hlip
  have hminty := hwm hzBar (afbfResidual_mem_threeOpSum A B hC hγ x)
  linarith [mul_le_mul_of_nonneg_left hminty (by positivity : 0 ≤ 2 * γ)]

/-- One-step Fejér descent inequality under the $0$-weak Minty condition on
$\mathrm{zer}(A + B + C)$:
$\|x^+ - \bar{z}\|^2 \le \|x - \bar{z}\|^2 - (1 - \alpha) \|x - p\|^2$. -/
theorem norm_afbfStep_sub_sq_le_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (hC : IsMaximalMonotone C)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) {γ α : ℝ} (hγ : 0 < γ) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfStep A B C γ x - zBar‖ ^ 2 ≤
      ‖x - zBar‖ ^ 2 - (1 - α) * ‖x - afbfBackward A B C γ x‖ ^ 2 := by
  simpa using norm_afbfStep_sub_sq_le_of_weakMinty hdom_closed hdom_conv hC hwm hzBar hγ hlip

/-- One-step Fejér descent inequality under set-valued pseudo-monotonicity of $A + B + C$:
$\|x^+ - \bar{z}\|^2 \le \|x - \bar{z}\|^2 - (1 - \alpha) \|x - p\|^2$. -/
theorem norm_afbfStep_sub_sq_le_of_isSetPseudoMonotone {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (hC : IsMaximalMonotone C) (hpm : IsSetPseudoMonotone (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) {γ α : ℝ} (hγ : 0 < γ) {x : H}
    (hlip : γ ^ 2 * ‖A x + B x - A (afbfBackward A B C γ x) - B (afbfBackward A B C γ x)‖ ^ 2 ≤
      α * ‖x - afbfBackward A B C γ x‖ ^ 2) :
    ‖afbfStep A B C γ x - zBar‖ ^ 2 ≤
      ‖x - zBar‖ ^ 2 - (1 - α) * ‖x - afbfBackward A B C γ x‖ ^ 2 :=
  norm_afbfStep_sub_sq_le_of_weakMinty_zero hdom_closed hdom_conv hC
    hpm.satisfiesWeakMintyOn_zeroSet hzBar hγ hlip

/-- Metric Fejér monotonicity of `afbfIter A B C γ x₀` with respect to `zeroSet (threeOpSum A B C)`
whenever $\gamma_k > 0$ and the single-step Lipschitz inequality holds with factor $\alpha_k \le 1$.
-/
theorem isFejerMonotone_afbfIter_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (hC : IsMaximalMonotone C)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (x₀ : H)
    (hlip : ∀ k, ∃ α ≤ (1 : ℝ),
      γ k ^ 2 * ‖A (afbfIter A B C γ x₀ k) + B (afbfIter A B C γ x₀ k) -
          A (afbfPSeq A B C γ x₀ k) - B (afbfPSeq A B C γ x₀ k)‖ ^ 2 ≤
        α * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro zBar hzBar k
  obtain ⟨α, hα_le, hlip_k⟩ := hlip k
  rw [afbfPSeq_apply] at hlip_k
  have hsq := norm_afbfStep_sub_sq_le_of_weakMinty_zero hdom_closed hdom_conv hC hwm hzBar
    (hγ k) hlip_k
  have hnn : 0 ≤ (1 - α) * ‖afbfIter A B C γ x₀ k -
      afbfBackward A B C (γ k) (afbfIter A B C γ x₀ k)‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hα_le) (sq_nonneg _)
  have hsq_le : ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 := by rw [afbfIter_succ]; linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (afbfIter A B C γ x₀ (k + 1) - zBar),
    norm_nonneg (afbfIter A B C γ x₀ k - zBar)]

/-- Finite-window telescoping dissipation bound over $j \in [k_0, k_0 + K)$:
$(1 - \alpha_{\max}) \sum_{j = k_0}^{k_0 + K - 1} \|x_j - p_j\|^2 \le \|x_{k_0} - \bar{z}\|^2$. -/
theorem sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le {A B : H → H} {C : H → Set H}
    (hdom_closed : IsClosed (effectiveDomain C)) (hdom_conv : Convex ℝ (effectiveDomain C))
    (hC : IsMaximalMonotone C)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    {γ : ℕ → ℝ} {αMax : ℝ} (x₀ : H) (k₀ K : ℕ)
    (hγ : ∀ j ∈ Finset.Ico k₀ (k₀ + K), 0 < γ j)
    (hlip : ∀ j ∈ Finset.Ico k₀ (k₀ + K),
      γ j ^ 2 * ‖A (afbfIter A B C γ x₀ j) + B (afbfIter A B C γ x₀ j) -
          A (afbfPSeq A B C γ x₀ j) - B (afbfPSeq A B C γ x₀ j)‖ ^ 2 ≤
        αMax * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2) :
    (1 - αMax) * ∑ j ∈ Finset.Ico k₀ (k₀ + K),
        ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k₀ - zBar‖ ^ 2 := by
  have htelesc : (1 - αMax) * ∑ j ∈ Finset.Ico k₀ (k₀ + K),
      ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k₀ - zBar‖ ^ 2 - ‖afbfIter A B C γ x₀ (k₀ + K) - zBar‖ ^ 2 := by
    induction K with
    | zero => simp
    | succ m ih =>
      have htop_mem : k₀ + m ∈ Finset.Ico k₀ (k₀ + (m + 1)) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right k₀ m, by omega⟩
      have hsub_mem : ∀ j ∈ Finset.Ico k₀ (k₀ + m), j ∈ Finset.Ico k₀ (k₀ + (m + 1)) :=
        fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by
          have := (Finset.mem_Ico.mp hj).2; omega⟩
      have hih := ih (fun j hj ↦ hγ j (hsub_mem j hj)) (fun j hj ↦ hlip j (hsub_mem j hj))
      have hm_lip := hlip (k₀ + m) htop_mem
      rw [afbfPSeq_apply] at hm_lip
      have hdesc := norm_afbfStep_sub_sq_le_of_weakMinty_zero hdom_closed hdom_conv hC hwm hzBar
        (hγ (k₀ + m) htop_mem) hm_lip
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right k₀ m), mul_add, afbfPSeq_apply, afbfIter_succ]
      linarith
  linarith [sq_nonneg ‖afbfIter A B C γ x₀ (k₀ + K) - zBar‖]

end HilbertStepAnalysis

/-! ### Non-Vacuity Witness on Nontrivial Hilbert Spaces -/

section NonVacuity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Joint non-vacuity of `IsAFBFStandingSplitting` on every nontrivial real Hilbert space:
there exist operators $A, B : H \to H$ and $C : H \to \mathcal{P}(H)$, a solution
$\bar{z} \in \mathrm{zer}(A + B + C)$, and a distinct initial point $x_0 \in \mathrm{dom}(C)$
satisfying all standing assumptions with $\mu = 2$. -/
theorem exists_nontrivial_isAFBFStandingSplitting [Nontrivial H] :
    ∃ (A B : H → H) (C : H → Set H) (zBar x₀ : H),
      IsAFBFStandingSplitting A B C 1 1 1 2 2 2
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      zBar ∈ zeroSet (threeOpSum A B C) ∧
      x₀ ∈ effectiveDomain C ∧
      x₀ ≠ zBar := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : H := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have he_ne : e ≠ 0 := fun h ↦ by rw [h, norm_zero] at he_norm; norm_num at he_norm
  let D : Set H := Metric.closedBall (0 : H) 1
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall (0 : H) 1
  let C : H → Set H := VariationalAnalysis.convexNormalCone D
  have hdom : effectiveDomain C = D := effectiveDomain_convexNormalCone D
  have hC_max : IsMaximalMonotone C := isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv
  have hmono_id : IsMonotoneOperator (id : H → H) := by
    rw [isMonotoneOperator_iff]; intro x y; rw [id_eq, id_eq, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hbase : IsAFBFBaseSplitting id id C 1 1 1 2 2 2
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    { dom_nonempty := hdom ▸ hD_ne, dom_closed := hdom ▸ hD_closed, dom_convex := hdom ▸ hD_conv,
      maximalMonotone_C := hC_max, continuousOn_A := continuous_id.continuousOn,
      pos_LB := zero_lt_one, lipschitz_B := fun _ _ _ _ ↦ by simp,
      pos_ζ := zero_lt_one, pos_τ := zero_lt_one,
      resolvent_growth := hasResolventProjGrowth_convexNormalCone hD_ne hD_closed hD_conv
        le_rfl zero_le_one,
      pos_μ := zero_lt_two, μ_le_two := le_rfl, two_le_θ := le_rfl, two_le_β := le_rfl,
      gen_lipschitz_A := by
        simpa only [one_pow] using
          isGeneralizedLipschitzOn_of_lipschitz (D := effectiveDomain C) (A := id)
            (L := 1) 2 2 fun _ _ _ _ ↦ by simp }
  have hstand : IsAFBFStandingSplitting id id C 1 1 1 2 2 2
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    { toIsAFBFBaseSplitting := hbase
      pseudoMonotone_sum :=
        isSetPseudoMonotone_threeOpSum_of_isSetMonotone hmono_id hmono_id hC_max.isSetMonotone }
  have hzBar : (0 : H) ∈ zeroSet (threeOpSum id id C) := by
    rw [mem_zeroSet_threeOpSum_iff, id_eq, zero_add, neg_zero]
    exact VariationalAnalysis.zero_mem_convexNormalCone (Metric.mem_closedBall_self zero_le_one)
  have he_mem : e ∈ effectiveDomain C := by
    rw [hdom, Metric.mem_closedBall, dist_zero_right, he_norm]
  exact ⟨id, id, C, 0, e, hstand, hzBar, he_mem, he_ne⟩

end NonVacuity

end Papers.arxiv_2503_01070
