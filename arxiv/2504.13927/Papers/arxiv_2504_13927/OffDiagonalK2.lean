module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13927.AsymmetricChannels
public import Papers.arxiv_2504_13927.SymmetricBifurcation
public import Papers.arxiv_2504_13927.TreeRecursion

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General $k = 2$ Off-Diagonal Reduction, Bridges, and Invariant-Plane Exhaustion

Extends Section 4 of F. Herrera, U. A. Rozikov, and M. V. Velasco (`arXiv:2504.13927v2`):
unified $k = 2$ scaled-root coordinates, prefactor discrepancy, involutions, diagonal and $k = 1$
symmetric-channel SGM bridges, closed-form $k = 2$ invariant-plane fixed points, uniform-channel
remark conjecture for $k = 2$, and general $k = 2$ off-diagonal reduction, uniqueness ($\le 3$
positive solutions), and reconstruction.
-/

public section

namespace Papers.arxiv_2504_13927

section UnifiedK2AndInvolution

/-- Scaled square-root fixed-point system for $k = 2$ with effective prefactor $A = \sqrt{a}$. -/
@[expose] def IsScaledRootTIFixedPoint (θ A x y z : ℝ) : Prop :=
  x = A * ((θ + x ^ 2 + y ^ 2 + θ⁻¹ * z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) ∧
    y = A * ((θ⁻¹ + x ^ 2 + y ^ 2 + θ * z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) ∧
    z = (1 + θ⁻¹ * x ^ 2 + θ * y ^ 2 + z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)

/-- Definitional unfolding of `IsScaledRootTIFixedPoint`. -/
theorem isScaledRootTIFixedPoint_def (θ A x y z : ℝ) :
    IsScaledRootTIFixedPoint θ A x y z ↔
      x = A * ((θ + x ^ 2 + y ^ 2 + θ⁻¹ * z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) ∧
        y = A * ((θ⁻¹ + x ^ 2 + y ^ 2 + θ * z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) ∧
        z = (1 + θ⁻¹ * x ^ 2 + θ * y ^ 2 + z ^ 2) / tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) := Iff.rfl

/-- `IsRootTIFixedPoint 2` coincides definitionally with `IsScaledRootTIFixedPoint`. -/
theorem isRootTIFixedPoint_k2_iff_scaled (θ a x y z : ℝ) :
    IsRootTIFixedPoint 2 θ a x y z ↔ IsScaledRootTIFixedPoint θ a x y z := Iff.rfl

/-- Exact equivalence between `IsRootTIFixedPoint k θ a` and `IsTIFixedPoint k θ (a^k) (a^k) 1`
on the positive orthant for every $k \ge 1$. -/
theorem isRootTIFixedPoint_iff_isTIFixedPoint {k : ℕ} (hk : 1 ≤ k) {θ a x y z : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IsRootTIFixedPoint k θ a x y z ↔
      IsTIFixedPoint k θ (a ^ k) (a ^ k) 1 (x ^ k) (y ^ k) (z ^ k) := by
  refine ⟨IsRootTIFixedPoint.to_isTIFixedPoint, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  have hD := tiDenom_pos hθ (pow_pos hx k) (pow_pos hy k) (pow_pos hz k)
  have hk0 : k ≠ 0 := by omega
  rw [← mul_pow] at h1 h2; rw [one_mul] at h3
  exact ⟨(pow_left_inj₀ hx.le (by positivity) hk0).mp h1,
    (pow_left_inj₀ hy.le (by positivity) hk0).mp h2,
    (pow_left_inj₀ hz.le (by positivity) hk0).mp h3⟩

/-- Equivalence between `IsTIFixedPoint 2 θ a a 1 u v w` and `IsScaledRootTIFixedPoint` in
square-root coordinates $(\sqrt{u}, \sqrt{v}, \sqrt{w})$ with prefactor $\sqrt{a}$. -/
theorem isTIFixedPoint_k2_iff_scaled {θ a u v w : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    IsTIFixedPoint 2 θ a a 1 u v w ↔
      IsScaledRootTIFixedPoint θ (Real.sqrt a) (Real.sqrt u) (Real.sqrt v) (Real.sqrt w) := by
  rw [← isRootTIFixedPoint_k2_iff_scaled,
    isRootTIFixedPoint_iff_isTIFixedPoint (by omega) hθ (Real.sqrt_pos.mpr ha)
      (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hw),
    Real.sq_sqrt ha.le, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, Real.sq_sqrt hw.le]

/-- Counterexample to the prefactor substitution at line 535: $(2, 2, 1)$ solves
`IsRootTIFixedPoint 2 1 2` while $(2^2, 2^2, 1^2)$ does not solve `IsTIFixedPoint 2 1 2 2 1`. -/
theorem erratum_sec4_av_prefactor :
    IsRootTIFixedPoint 2 1 2 2 2 1 ∧ ¬ IsTIFixedPoint 2 1 2 2 1 (2 ^ 2) (2 ^ 2) (1 ^ 2) :=
  ⟨⟨by rw [tiDenom_def]; norm_num, by rw [tiDenom_def]; norm_num, by rw [tiDenom_def]; norm_num⟩,
    fun ⟨h1, _, _⟩ ↦ by rw [tiDenom_def] at h1; norm_num at h1⟩

private lemma tiDenom_inv_ratios {θ U V W : ℝ} (hW : W ≠ 0) :
    tiDenom θ (V / W) (U / W) W⁻¹ = (1 + θ⁻¹ * U + θ * V + W) / W ∧
      θ + V / W + U / W + θ⁻¹ * W⁻¹ = (θ⁻¹ + U + V + θ * W) / W ∧
      θ⁻¹ + V / W + U / W + θ * W⁻¹ = (θ + U + V + θ⁻¹ * W) / W ∧
      1 + θ⁻¹ * (V / W) + θ * (U / W) + W⁻¹ = tiDenom θ U V W / W := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try rw [tiDenom_def]) <;> field_simp [hW] <;> ring

/-- Involution symmetry $(x, y, z) \mapsto (y / z, x / z, z^{-1})$ of `IsRootTIFixedPoint k θ a`
on the positive orthant. -/
theorem IsRootTIFixedPoint.involution {k : ℕ} {θ a x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : IsRootTIFixedPoint k θ a x y z) :
    0 < y / z ∧ 0 < x / z ∧ 0 < z⁻¹ ∧ IsRootTIFixedPoint k θ a (y / z) (x / z) z⁻¹ := by
  rcases h with ⟨hx_eq, hy_eq, hz_eq⟩
  have hD := tiDenom_pos hθ (pow_pos hx k) (pow_pos hy k) (pow_pos hz k)
  have hzk : 0 < z ^ k := pow_pos hz k
  obtain ⟨hD', h1, h2, h3⟩ := tiDenom_inv_ratios (θ := θ) (U := x ^ k) (V := y ^ k) hzk.ne'
  have hN3 := ((eq_div_iff hD.ne').mp hz_eq).symm
  refine ⟨div_pos hy hz, div_pos hx hz, inv_pos.mpr hz, ?_, ?_, ?_⟩ <;>
    rw [div_pow, div_pow, inv_pow, hD']
  · rw [h1, div_div_div_cancel_right₀ hzk.ne', hN3]; conv_lhs => rw [hy_eq]
    field_simp [hD.ne', hz.ne']
  · rw [h2, div_div_div_cancel_right₀ hzk.ne', hN3]; conv_lhs => rw [hx_eq]
    field_simp [hD.ne', hz.ne']
  · rw [h3, div_div_div_cancel_right₀ hzk.ne', hN3]; field_simp [hD.ne', hz.ne']

/-- Involution symmetry $(x, y, z) \mapsto (y / z, x / z, z^{-1})$ of
`IsScaledRootTIFixedPoint θ A`. -/
theorem IsScaledRootTIFixedPoint.involution {θ A x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : IsScaledRootTIFixedPoint θ A x y z) :
    0 < y / z ∧ 0 < x / z ∧ 0 < z⁻¹ ∧ IsScaledRootTIFixedPoint θ A (y / z) (x / z) z⁻¹ :=
  IsRootTIFixedPoint.involution hθ hx hy hz h

/-- Involution symmetry $(u, v, w) \mapsto (v / w, u / w, w^{-1})$ of
`IsTIFixedPoint k θ a a 1` on the positive orthant. -/
theorem IsTIFixedPoint.involution {k : ℕ} {θ a u v w : ℝ}
    (hθ : 0 < θ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : IsTIFixedPoint k θ a a 1 u v w) :
    0 < v / w ∧ 0 < u / w ∧ 0 < w⁻¹ ∧ IsTIFixedPoint k θ a a 1 (v / w) (u / w) w⁻¹ := by
  rcases h with ⟨hu_eq, hv_eq, hw_eq⟩
  have hD := tiDenom_pos hθ hu hv hw
  obtain ⟨hD', h1, h2, h3⟩ := tiDenom_inv_ratios (θ := θ) (U := u) (V := v) hw.ne'
  have hw' : w = ((1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w) ^ k := by rwa [one_mul] at hw_eq
  refine ⟨div_pos hv hw, div_pos hu hw, inv_pos.mpr hw, ?_, ?_, ?_⟩
  · rw [hD', h1, div_div_div_cancel_right₀ hw.ne', congrArg₂ (· / ·) hv_eq hw',
      mul_div_assoc, ← div_pow, div_div_div_cancel_right₀ hD.ne']
  · rw [hD', h2, div_div_div_cancel_right₀ hw.ne', congrArg₂ (· / ·) hu_eq hw',
      mul_div_assoc, ← div_pow, div_div_div_cancel_right₀ hD.ne']
  · rw [hD', h3, one_mul, div_div_div_cancel_right₀ hw.ne', congrArg Inv.inv hw',
      ← inv_pow, inv_div]

end UnifiedK2AndInvolution

section DiagonalBridgesAndSymmetricChannels

private lemma ti_diag_eq_iff (k : ℕ) {θ a u : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hu : 0 < u) :
    IsTIFixedPoint k θ a a 1 u u 1 ↔ u / a = ((1 + thetaSymm θ * u) / (thetaSymm θ + u)) ^ k := by
  have hD : 0 < tiDenom θ u u 1 := tiDenom_pos hθ hu hu zero_lt_one
  have hrat : (θ + u + u + θ⁻¹ * 1) / tiDenom θ u u 1 =
      (1 + thetaSymm θ * u) / (thetaSymm θ + u) := by
    rw [div_eq_div_iff hD.ne' (add_pos (thetaSymm_pos hθ) hu).ne', tiDenom_def, thetaSymm_def]
    field_simp [(by positivity : 0 < θ + θ⁻¹).ne']; ring
  have hrat2 : (θ⁻¹ + u + u + θ * 1) / tiDenom θ u u 1 =
      (1 + thetaSymm θ * u) / (thetaSymm θ + u) := by rw [← hrat]; congr 1; ring
  have h3 : (1 : ℝ) = 1 * ((1 + θ⁻¹ * u + θ * u + 1) / tiDenom θ u u 1) ^ k := by
    rw [one_mul, eq_comm, show (1 + θ⁻¹ * u + θ * u + 1) / tiDenom θ u u 1 = 1 by
      rw [div_eq_one_iff_eq hD.ne', tiDenom_def]; ring, one_pow]
  rw [isTIFixedPoint_def, hrat, hrat2]
  exact ⟨fun ⟨h1, _, _⟩ ↦ by rw [div_eq_iff ha.ne', mul_comm _ a]; exact h1, fun h1 ↦ by
    have hu_eq : u = a * ((1 + thetaSymm θ * u) / (thetaSymm θ + u)) ^ k := by
      rw [mul_comm, ← div_eq_iff ha.ne']; exact h1
    exact ⟨hu_eq, hu_eq, h3⟩⟩

/-- **Proposition 2 bridge**: for $k \ge 1$, $\theta > 0$, $a > 0$,
`IsTIFixedPoint k θ a a 1` has a unique positive diagonal solution $(u, u, 1)$. -/
theorem existsUnique_ti_diag_sol {k : ℕ} (hk : 1 ≤ k) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃! u : ℝ, 0 < u ∧ IsTIFixedPoint k θ a a 1 u u 1 := by
  obtain ⟨u, ⟨hu, heq⟩, huniq⟩ := existsUnique_symmDiag_sol hk hθ ha
  exact ⟨u, ⟨hu, (ti_diag_eq_iff k hθ ha hu).mpr heq⟩,
    fun v ⟨hv, hv_fix⟩ ↦ huniq v ⟨hv, (ti_diag_eq_iff k hθ ha hv).mp hv_fix⟩⟩

/-- **Proposition 2 bridge in $k$-th root coordinates**: for $k \ge 1$, $\theta > 0$, $a > 0$,
`IsRootTIFixedPoint k θ a` has a unique positive diagonal solution $(x, x, 1)$. -/
theorem existsUnique_rootTI_diag_sol {k : ℕ} (hk : 1 ≤ k) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃! x : ℝ, 0 < x ∧ IsRootTIFixedPoint k θ a x x 1 := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨u, ⟨hu, hu_fix⟩, hu_uniq⟩ := existsUnique_ti_diag_sol hk hθ (pow_pos ha k)
  let x : ℝ := u ^ ((k : ℝ)⁻¹); have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hxk : x ^ k = u := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk0), Real.rpow_one]
  refine ⟨x, ⟨hx, ?_⟩, fun y ⟨hy, hy_fix⟩ ↦ (pow_left_inj₀ hy.le hx.le hk0).mp ((hu_uniq (y ^ k)
    ⟨pow_pos hy k, by
      simpa [one_pow] using
        (isRootTIFixedPoint_iff_isTIFixedPoint hk hθ ha hy hy zero_lt_one).mp hy_fix⟩).trans
    hxk.symm)⟩
  rw [isRootTIFixedPoint_iff_isTIFixedPoint hk hθ ha hx hx zero_lt_one, hxk, one_pow]; exact hu_fix

/-- **Proposition 2 bridge for $k = 2$**: for $\theta > 0$, $A > 0$, `IsScaledRootTIFixedPoint θ A`
has a unique positive diagonal solution $(x, x, 1)$. -/
theorem existsUnique_scaled_diag_sol {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    ∃! x : ℝ, 0 < x ∧ IsScaledRootTIFixedPoint θ A x x 1 :=
  existsUnique_rootTI_diag_sol (k := 2) (by omega) hθ hA

/-- Symmetric binary emission channel condition:
$p(1 \mid 1) = p(-1 \mid -1)$ and $p(-1 \mid 1) = p(1 \mid -1)$. -/
@[expose] def IsSymmChannel (p : Bool → Bool → ℝ) : Prop :=
  p true true = p false false ∧ p true false = p false true

/-- Definitional unfolding of `IsSymmChannel`. -/
theorem isSymmChannel_def (p : Bool → Bool → ℝ) :
    IsSymmChannel p ↔ p true true = p false false ∧ p true false = p false true := Iff.rfl

/-- A symmetric emission channel yields $b = a$ and $c = 1$ in the tree recursion parameters. -/
theorem IsSymmChannel.channelParams (β : ℝ) {p : Bool → Bool → ℝ} (hp : IsSymmChannel p) :
    channelParamB β p = channelParamA β p ∧ channelParamC β p = 1 := by
  rw [channelParamA_def, channelParamB_def, channelParamC_def, hp.1, hp.2, sub_self, mul_zero,
    Real.exp_zero]; exact ⟨rfl, rfl⟩

/-- **Subsection 4.2 SGM bridge**: for a symmetric emission channel on the $1$-branching Cayley
tree ($k = 1$), $(u_1, u_1, 1)$ is the unique positive translation-invariant fixed point and
induces a unique translation-invariant splitting Gibbs measure. -/
theorem existsUnique_tiBoundary_k1_symm (β J : ℝ) {p : Bool → Bool → ℝ} (hp : IsSymmChannel p) :
    let θ : ℝ := Real.exp (2 * J * β); let a : ℝ := channelParamA β p
    (∃! t : ℝ × ℝ × ℝ, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      IsTIFixedPoint 1 θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
        t.1 t.2.1 t.2.2) ∧
    (∃ hfix₀ : IsTIFixedPoint 1 θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
        (uniqueSolK1 θ a) (uniqueSolK1 θ a) 1,
      ∀ {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
        (hfix : IsTIFixedPoint 1 θ (channelParamA β p) (channelParamB β p)
          (channelParamC β p) u v w),
        tiSplittingGibbsMeasure 1 β J p hu hv hw hfix =
          tiSplittingGibbsMeasure 1 β J p (uniqueSolK1_pos (Real.exp_pos _))
            (uniqueSolK1_pos (Real.exp_pos _)) zero_lt_one hfix₀) := by
  dsimp only; set θ := Real.exp (2 * J * β); set a := channelParamA β p
  have hθ : 0 < θ := Real.exp_pos _; have ha : 0 < a := Real.exp_pos _
  obtain ⟨hba, hc1⟩ := hp.channelParams β
  have hfix₀ : IsTIFixedPoint 1 θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
      (uniqueSolK1 θ a) (uniqueSolK1 θ a) 1 := by
    rw [hba, hc1]; exact (isTIFixedPoint_k1_iff hθ ha (uniqueSolK1_pos ha) (uniqueSolK1_pos ha)
      zero_lt_one).mpr ⟨rfl, rfl, rfl⟩
  refine ⟨⟨(uniqueSolK1 θ a, uniqueSolK1 θ a, 1),
    ⟨uniqueSolK1_pos ha, uniqueSolK1_pos ha, zero_lt_one, hfix₀⟩,
    fun ⟨u, v, w⟩ ⟨hu, hv, hw, hfix⟩ ↦ ?_⟩, ⟨hfix₀, fun {u v w} hu hv hw hfix ↦ ?_⟩⟩
  · rw [hba, hc1] at hfix
    obtain ⟨rfl, rfl, rfl⟩ := (isTIFixedPoint_k1_iff hθ ha hu hv hw).mp hfix; rfl
  · have hfix' : IsTIFixedPoint 1 θ a a 1 u v w := by rwa [hba, hc1] at hfix
    obtain ⟨rfl, rfl, rfl⟩ := (isTIFixedPoint_k1_iff hθ ha hu hv hw).mp hfix'; rfl

private lemma oneDimRecursionMap_k2_eq_iff {γ v : ℝ} (hγ : 3 < γ) (hv : 0 < v) :
    oneDimRecursionMap 2 γ v = v ↔ v = 1 ∨ v = k2BranchMinus γ ∨ v = k2BranchPlus γ := by
  obtain ⟨hm_pos, hm_lt, _, hprod⟩ := k2Branch_bounds hγ
  have hm_fp := k2BranchMinus_fixedPoint hγ
  rw [oneDimRecursionMap_def, div_pow, div_eq_iff (pow_ne_zero 2 (by linarith only [hγ, hm_pos]))]
    at hm_fp
  have hm_q : k2BranchMinus γ ^ 2 - (γ ^ 2 - 2 * γ - 1) * k2BranchMinus γ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -hm_fp :
      (k2BranchMinus γ - 1) * (k2BranchMinus γ ^ 2 - (γ ^ 2 - 2 * γ - 1) * k2BranchMinus γ + 1) =
        0)).resolve_left (by linarith only [hm_lt])
  have hsum : k2BranchMinus γ + k2BranchPlus γ = γ ^ 2 - 2 * γ - 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hm_q + hprod :
      k2BranchMinus γ * (k2BranchMinus γ + k2BranchPlus γ - (γ ^ 2 - 2 * γ - 1)) = 0)).resolve_left
      hm_pos.ne')
  rw [oneDimRecursionMap_def, div_pow, div_eq_iff (pow_ne_zero 2 (by linarith only [hγ, hv]))]
  have hfac : v * (γ + v) ^ 2 - (1 + γ * v) ^ 2 =
      (v - 1) * (v - k2BranchMinus γ) * (v - k2BranchPlus γ) := by
    linear_combination (v - 1) * v * hsum - (v - 1) * hprod
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith only [hfac]⟩
  rcases mul_eq_zero.mp (by linarith only [h, hfac] :
      (v - 1) * (v - k2BranchMinus γ) * (v - k2BranchPlus γ) = 0) with h12 | h3
  · exact (mul_eq_zero.mp h12).elim (fun h1 ↦ Or.inl (sub_eq_zero.mp h1))
      (fun h2 ↦ Or.inr (Or.inl (sub_eq_zero.mp h2)))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- Complete closed-form classification of fixed points on $I_1$ for $k = 2$ and $\theta > 3$. -/
theorem fixedPoints_invariantPlane1_k2 {θ : ℝ} (hθ : 3 < θ)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ invariantPlane1) :
    tiRecursionOp 2 θ t = t ↔ t = (1, 1, 1) ∨ t = (1, k2BranchMinus θ, k2BranchMinus θ) ∨
      t = (1, k2BranchPlus θ, k2BranchPlus θ) := by
  rcases t with ⟨u, v, w⟩; rcases ht with ⟨⟨_, hv, _⟩, hu1, hvw⟩
  dsimp only at hu1 hvw; subst hu1; subst hvw
  rw [tiRecursionOp_on_invariantPlane1 2 (by linarith only [hθ]) hv]
  simp only [Prod.mk.injEq, true_and, and_self]; exact oneDimRecursionMap_k2_eq_iff hθ hv

/-- Complete closed-form classification of fixed points on $I_2$ for $k = 2$ and
$0 < \theta < 1/3$. -/
theorem fixedPoints_invariantPlane2_k2 {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 3)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ invariantPlane2) :
    tiRecursionOp 2 θ t = t ↔ t = (1, 1, 1) ∨ t = (k2BranchMinus θ⁻¹, 1, k2BranchMinus θ⁻¹) ∨
      t = (k2BranchPlus θ⁻¹, 1, k2BranchPlus θ⁻¹) := by
  have hinv : 3 < θ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hθ]; linarith only [hθ']
  rcases t with ⟨u, v, w⟩; rcases ht with ⟨⟨hu, _, _⟩, huw, hv1⟩
  dsimp only at huw hv1; subst huw; subst hv1
  rw [tiRecursionOp_on_invariantPlane2 2 hθ hu]
  simp only [Prod.mk.injEq, true_and, and_self]; exact oneDimRecursionMap_k2_eq_iff hinv hu

end DiagonalBridgesAndSymmetricChannels

section GeneralK2OffDiagonalReduction

/-- Auxiliary symmetric rational function $u_*(z) = \frac{1 + z^2}{(1 + z)^2}$. -/
@[expose] noncomputable def uStar (z : ℝ) : ℝ := (1 + z ^ 2) / (1 + z) ^ 2

/-- Definitional unfolding of `uStar`. -/
theorem uStar_def (z : ℝ) : uStar z = (1 + z ^ 2) / (1 + z) ^ 2 := rfl

/-- Reduced one-dimensional off-diagonal polynomial
$f_\rho(T, M, \alpha, \rho) = M^2 (\alpha \rho^3 - 1)^2 - 16 \alpha \rho (1 - \rho^2)^2$. -/
@[expose] noncomputable def fRho (_T M α ρ : ℝ) : ℝ :=
  M ^ 2 * (α * ρ ^ 3 - 1) ^ 2 - 16 * α * ρ * (1 - ρ ^ 2) ^ 2

/-- Definitional unfolding of `fRho`. -/
theorem fRho_def (T M α ρ : ℝ) :
    fRho T M α ρ = M ^ 2 * (α * ρ ^ 3 - 1) ^ 2 - 16 * α * ρ * (1 - ρ ^ 2) ^ 2 := rfl

/-- Rational expression for $u_*(z)$ as a function of $\rho$:
$u_{\mathrm{from}}(\rho) = \frac{(T \rho - 2)(\alpha \rho^3 - 1)}{4(1 - \rho^2)}$. -/
@[expose] noncomputable def uFromRho (T α ρ : ℝ) : ℝ :=
  (T * ρ - 2) * (α * ρ ^ 3 - 1) / (4 * (1 - ρ ^ 2))

/-- Definitional unfolding of `uFromRho`. -/
theorem uFromRho_def (T α ρ : ℝ) :
    uFromRho T α ρ = (T * ρ - 2) * (α * ρ ^ 3 - 1) / (4 * (1 - ρ ^ 2)) := rfl

/-- Any off-diagonal positive solution ($x \ne y$ or $z \ne 1$) forces $\theta \ne 1$ and both
$x \ne y$ and $z \ne 1$. -/
theorem IsScaledRootTIFixedPoint.theta_ne_one_of_offDiag {θ A x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : IsScaledRootTIFixedPoint θ A x y z) (hoff : x ≠ y ∨ z ≠ 1) :
    θ ≠ 1 ∧ x ≠ y ∧ z ≠ 1 := by
  have hiff := isRootTIFixedPoint_eq_iff_z_eq_one (k := 2) (by omega) hθ hx hy hz h
  have hxy : x ≠ y := hoff.elim id fun hz1 hxy ↦ hz1 (hiff.mp hxy)
  refine ⟨fun h1 ↦ ?_, hxy, fun h1 ↦ hxy (hiff.mpr h1)⟩
  subst h1; rcases h with ⟨hx_eq, hy_eq, _⟩
  simp only [inv_one, one_mul] at hx_eq hy_eq; exact hxy (hx_eq.trans hy_eq.symm)

private lemma theta_M_ne_zero {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) : θ - θ⁻¹ ≠ 0 := fun heq ↦ by
  have hsq : θ ^ 2 = 1 := by linear_combination θ * heq + mul_inv_cancel₀ hθ.ne'
  exact (mul_eq_zero.mp (by linarith only [hsq] : (θ - 1) * (θ + 1) = 0)).elim
    (fun h ↦ hθ1 (sub_eq_zero.mp h)) (fun h ↦ by linarith only [hθ, h])

private lemma theta_T_sq_sub_four {θ : ℝ} (hθ : 0 < θ) : (θ + θ⁻¹) ^ 2 - 4 = (θ - θ⁻¹) ^ 2 := by
  linear_combination 4 * mul_inv_cancel₀ hθ.ne'

private lemma uStar_identities {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    1 / 2 < uStar z ∧ uStar z < 1 ∧ 1 + z ^ 2 = (1 + z) ^ 2 * uStar z ∧
      (1 - z ^ 2) ^ 2 = (1 + z) ^ 4 * (2 * uStar z - 1) := by
  have hP : 0 < 1 + z := by positivity
  refine ⟨?_, ?_, by rw [uStar_def]; field_simp [hP.ne'],
    by rw [uStar_def]; field_simp [hP.ne']; ring⟩
  · rw [uStar_def, div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hP)]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hz1.symm)]
  · rw [uStar_def, div_lt_one (sq_pos_of_pos hP)]; nlinarith only [hz]

private lemma offDiag_linear_identities {θ A x y z : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : IsScaledRootTIFixedPoint θ A x y z) :
    let T := θ + θ⁻¹; let M := θ - θ⁻¹; let D := tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)
    let ρ := (x + y) / (A * (1 + z))
    x + y = A * ρ * (1 + z) ∧ (x - y) * D = A * M * (1 - z ^ 2) ∧
      M ^ 2 * (1 + z ^ 2) = (T * ρ - 2) * (1 + z) * D ∧
      M ^ 2 * (x ^ 2 + y ^ 2) = (T - 2 * ρ) * (1 + z) * D := by
  dsimp only; have hP : 0 < 1 + z := by positivity
  have hD := tiDenom_pos hθ (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)
  have hxy_s : x + y = A * ((x + y) / (A * (1 + z))) * (1 + z) := by field_simp [hA.ne', hP.ne']
  rcases h with ⟨hx_eq, hy_eq, hz_eq⟩; rw [← mul_div_assoc] at hx_eq hy_eq
  have h1 := (eq_div_iff hD.ne').mp hx_eq; have h2 := (eq_div_iff hD.ne').mp hy_eq
  have h3 := (eq_div_iff hD.ne').mp hz_eq
  have h4 : tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) = 1 + θ * x ^ 2 + θ⁻¹ * y ^ 2 + z ^ 2 := rfl
  have hsum12 : (x + y) / (A * (1 + z)) * (1 + z) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) =
      (θ + θ⁻¹) * (1 + z ^ 2) + 2 * (x ^ 2 + y ^ 2) := by
    have hadd : (x + y) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) =
        A * ((θ + θ⁻¹) * (1 + z ^ 2) + 2 * (x ^ 2 + y ^ 2)) := by linarith only [h1, h2]
    rw [hxy_s] at hadd; exact mul_left_cancel₀ hA.ne' (by linarith only [hadd])
  have hsum34 : (1 + z) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) =
      2 * (1 + z ^ 2) + (θ + θ⁻¹) * (x ^ 2 + y ^ 2) := by linarith only [h3, h4]
  exact ⟨hxy_s, by linarith only [h1, h2],
    by linear_combination -(1 + z ^ 2) * theta_T_sq_sub_four hθ - (θ + θ⁻¹) * hsum12 + 2 * hsum34,
    by linear_combination -(x ^ 2 + y ^ 2) * theta_T_sq_sub_four hθ - (θ + θ⁻¹) * hsum34 +
      2 * hsum12⟩

private lemma offDiag_rho_signs {T α ρ u : ℝ} (hρ : 0 < ρ) (hTr2 : 0 < T * ρ - 2) (hu : 0 < u)
    (hα0 : 0 ≤ α) (hstar4 : 4 * (1 - ρ ^ 2) * u = (T * ρ - 2) * (α * ρ ^ 3 - 1)) :
    (α < 1 → 1 < ρ ∧ α * ρ ^ 3 < 1) ∧ (1 < α → ρ < 1 ∧ 1 < α * ρ ^ 3) ∧ (α = 1 → ρ = 1) := by
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_, fun hα ↦ ?_⟩
  · have hρ1 : 1 < ρ := by
      by_contra hle; push Not at hle
      have hpos := mul_nonneg (by nlinarith only [hρ, hle] : 0 ≤ 4 * (1 - ρ ^ 2)) hu.le
      have h3 : α * ρ ^ 3 < 1 := by nlinarith only [hα, hα0, pow_le_one₀ (n := 3) hρ.le hle]
      nlinarith only [hstar4, hTr2, hpos, h3]
    have hneg : 4 * (1 - ρ ^ 2) * u < 0 :=
      mul_neg_of_neg_of_pos (show 4 * (1 - ρ ^ 2) < 0 by nlinarith only [hρ1]) hu
    exact ⟨hρ1, by nlinarith only [hstar4, hTr2, hneg]⟩
  · have hρ1 : ρ < 1 := by
      by_contra hle; push Not at hle
      have hneg := mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hle] : 4 * (1 - ρ ^ 2) ≤ 0)
        hu.le
      have h3 : 1 < α * ρ ^ 3 := by nlinarith only [hα, one_le_pow₀ (n := 3) hle]
      nlinarith only [hstar4, hTr2, hneg, h3]
    have hpos : 0 < 4 * (1 - ρ ^ 2) * u :=
      mul_pos (show 0 < 4 * (1 - ρ ^ 2) by nlinarith only [hρ, hρ1]) hu
    exact ⟨hρ1, by nlinarith only [hstar4, hTr2, hpos]⟩
  · rw [hα, one_mul] at hstar4
    rcases lt_trichotomy ρ 1 with hlt | heq | hgt
    · have hpos : 0 < 4 * (1 - ρ ^ 2) * u :=
        mul_pos (show 0 < 4 * (1 - ρ ^ 2) by nlinarith only [hρ, hlt]) hu
      have h3 : ρ ^ 3 < 1 := pow_lt_one₀ (n := 3) hρ.le hlt (by norm_num)
      nlinarith only [hstar4, hTr2, h3, hpos]
    · exact heq
    · have hneg : 4 * (1 - ρ ^ 2) * u < 0 :=
        mul_neg_of_neg_of_pos (show 4 * (1 - ρ ^ 2) < 0 by nlinarith only [hgt]) hu
      have h3 : 1 < ρ ^ 3 := one_lt_pow₀ (n := 3) hgt (by norm_num)
      nlinarith only [hstar4, hTr2, h3, hneg]

/-- Exact algebraic reduction of any $k = 2$ off-diagonal positive solution $(x, y, z)$ of
`IsScaledRootTIFixedPoint θ A` to the one-dimensional parameter $\rho = (x+y)/(A(1+z))$. -/
theorem IsScaledRootTIFixedPoint.offDiag_reduction {θ A x y z : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hA : 0 < A) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hz1 : z ≠ 1) (h : IsScaledRootTIFixedPoint θ A x y z) :
    let T := θ + θ⁻¹; let M := θ - θ⁻¹; let α := A ^ 2; let ρ := (x + y) / (A * (1 + z))
    2 / T < ρ ∧ 4 * (1 - ρ ^ 2) * uStar z = (T * ρ - 2) * (α * ρ ^ 3 - 1) ∧
      M ^ 2 * uStar z ^ 2 = α * ρ * (T * ρ - 2) ^ 2 ∧
      (A ≠ 1 → ρ ≠ 1 ∧ uStar z = uFromRho T α ρ) ∧
      ((α < 1 → 1 < ρ ∧ α * ρ ^ 3 < 1) ∧ (1 < α → ρ < 1 ∧ 1 < α * ρ ^ 3) ∧ (α = 1 → ρ = 1)) ∧
      1 / 2 < uStar z ∧ uStar z < 1 ∧ 2 * uStar z - 1 < α * ρ ^ 3 ∧ fRho T M α ρ = 0 ∧
      x + y = A * ρ * (1 + z) ∧
      x - y = A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2)) := by
  dsimp only
  obtain ⟨hxy_sum, hdiff12, hstar1, hstar2⟩ := offDiag_linear_identities hθ hA hx hy hz h
  obtain ⟨hu_gt, hu_lt, h1z2, h1z2_sq⟩ := uStar_identities hz hz1
  set T := θ + θ⁻¹; set M := θ - θ⁻¹; set α := A ^ 2
  set D := tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2); set ρ := (x + y) / (A * (1 + z))
  have hT : 0 < T := by positivity
  have hM := theta_M_ne_zero hθ hθ1; have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hP : 0 < 1 + z := by positivity
  have hρ : 0 < ρ := by positivity
  have hD := tiDenom_pos hθ (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)
  have hquart : D ^ 2 = α * M ^ 2 * ρ * (1 + z) ^ 2 := by
    have hq := offDiag_k2_algebraic_relation hθ hx hy hz h hxy hz1
    change D ^ 2 = A * M ^ 2 * (x + y) * (1 + z) at hq; rw [hq, hxy_sum]; dsimp [α]; ring
  have hTr2 : 0 < T * ρ - 2 := pos_of_mul_pos_left
    (by linarith only [hstar1, show 0 < M ^ 2 * (1 + z ^ 2) by positivity] :
      0 < (T * ρ - 2) * ((1 + z) * D)) (mul_pos hP hD).le
  have hstar3 : M ^ 2 * uStar z ^ 2 = α * ρ * (T * ρ - 2) ^ 2 := by
    have hsq1 := congrArg (· ^ 2) hstar1; rw [h1z2] at hsq1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hsq1 + ((T * ρ - 2) ^ 2 * (1 + z) ^ 2) * hquart :
      M ^ 2 * (1 + z) ^ 4 * (M ^ 2 * uStar z ^ 2 - α * ρ * (T * ρ - 2) ^ 2) = 0)).resolve_left
      (by positivity))
  have hd_sq : (x - y) ^ 2 = (1 + z) ^ 2 * (2 * uStar z - 1) / ρ := by
    have h1 := congrArg (· ^ 2) hdiff12; rw [mul_pow, hquart] at h1; rw [eq_div_iff hρ.ne']
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 + (α * M ^ 2) * h1z2_sq :
      α * M ^ 2 * (1 + z) ^ 2 * ((x - y) ^ 2 * ρ - (1 + z) ^ 2 * (2 * uStar z - 1)) = 0
      )).resolve_left (by positivity))
  have h2u_lt : 2 * uStar z - 1 < α * ρ ^ 3 := by
    have hd_lt : (x - y) ^ 2 < (x + y) ^ 2 := by nlinarith only [mul_pos hx hy]
    rw [hd_sq, hxy_sum, div_lt_iff₀ hρ] at hd_lt
    exact lt_of_mul_lt_mul_left (by
      rw [show (1 + z) ^ 2 * (α * ρ ^ 3) = (A * ρ * (1 + z)) ^ 2 * ρ by dsimp [α]; ring]
      exact hd_lt) (sq_nonneg _)
  have hstar4 : 4 * (1 - ρ ^ 2) * uStar z = (T * ρ - 2) * (α * ρ ^ 3 - 1) := by
    have hcross : (T * ρ - 2) * (x ^ 2 + y ^ 2) = (T - 2 * ρ) * (1 + z ^ 2) :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination ((T * ρ - 2) * (1 + z) * D) * hstar2 -
          ((T - 2 * ρ) * (1 + z) * D) * hstar1 :
        M ^ 2 * ((1 + z) * D) * ((T * ρ - 2) * (x ^ 2 + y ^ 2) - (T - 2 * ρ) * (1 + z ^ 2)) = 0
      )).resolve_left (by positivity))
    have hxy2 : 2 * ρ * (x ^ 2 + y ^ 2) = (1 + z) ^ 2 * (α * ρ ^ 3 + 2 * uStar z - 1) := by
      rw [show 2 * ρ * (x ^ 2 + y ^ 2) = ρ * ((x + y) ^ 2 + (x - y) ^ 2) by ring,
        hxy_sum, hd_sq, mul_add, mul_div_cancel₀ _ hρ.ne']; dsimp [α]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination (T * ρ - 2) * hxy2 - (2 * ρ) * hcross - (2 * ρ * (T - 2 * ρ)) * h1z2 :
      (1 + z) ^ 2 * (4 * (1 - ρ ^ 2) * uStar z - (T * ρ - 2) * (α * ρ ^ 3 - 1)) = 0
      )).resolve_left (pow_ne_zero 2 hP.ne'))
  have hsigns := offDiag_rho_signs hρ hTr2 (by linarith only [hu_gt]) (sq_nonneg A) hstar4
  refine ⟨by rw [div_lt_iff₀ hT]; linarith only [hTr2], hstar4, hstar3, fun hA1 ↦ ?_, hsigns,
    hu_gt, hu_lt, h2u_lt, ?_, hxy_sum, ?_⟩
  · have hα1 : α ≠ 1 := fun heq ↦ hA1 (by dsimp [α] at heq; nlinarith only [hA, heq])
    have hρ1 := (lt_or_gt_of_ne hα1).elim (fun h ↦ (hsigns.1 h).1.ne') (fun h ↦ (hsigns.2.1 h).1.ne)
    exact ⟨hρ1, by rw [uFromRho_def, eq_div_iff (fun h0 ↦ hρ1 (by nlinarith only [hρ, h0])),
      mul_comm _ (4 * (1 - ρ ^ 2))]; exact hstar4⟩
  · rw [fRho_def]
    exact (mul_eq_zero.mp (by
      linear_combination -(M ^ 2 * (4 * (1 - ρ ^ 2) * uStar z + (T * ρ - 2) * (α * ρ ^ 3 - 1))) *
        hstar4 + (16 * (1 - ρ ^ 2) ^ 2) * hstar3 :
      (T * ρ - 2) ^ 2 * (M ^ 2 * (α * ρ ^ 3 - 1) ^ 2 - 16 * α * ρ * (1 - ρ ^ 2) ^ 2) = 0
      )).resolve_left (pow_ne_zero 2 hTr2.ne')
  · rw [eq_div_iff (mul_ne_zero hM (by positivity))]
    exact mul_left_cancel₀ hD.ne' (by linear_combination (M * (1 + z ^ 2)) * hdiff12 +
      (A * (1 - z ^ 2)) * hstar1)

/-- **Remark Conjecture (line 443) for $k = 2$**: for all $\theta > 0$, every positive fixed
point of the uniform-channel system ($a = b = c = 1$) lies in $I_1 \cup I_2 \cup I_3$. -/
theorem isTIFixedPoint_k2_uniform_mem_invariantPlanes {θ u v w : ℝ}
    (hθ : 0 < θ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : IsTIFixedPoint 2 θ 1 1 1 u v w) :
    (u, v, w) ∈ invariantPlane1 ∪ invariantPlane2 ∪ invariantPlane3 := by
  have hsc : IsScaledRootTIFixedPoint θ 1 (Real.sqrt u) (Real.sqrt v) (Real.sqrt w) := by
    simpa [Real.sqrt_one] using (isTIFixedPoint_k2_iff_scaled hθ zero_lt_one hu hv hw).mp h
  set x := Real.sqrt u; set y := Real.sqrt v; set z := Real.sqrt w
  have hx : 0 < x := Real.sqrt_pos.mpr hu; have hy : 0 < y := Real.sqrt_pos.mpr hv
  have hz : 0 < z := Real.sqrt_pos.mpr hw
  have hxu : x ^ 2 = u := Real.sq_sqrt hu.le; have hyv : y ^ 2 = v := Real.sq_sqrt hv.le
  have hzw : z ^ 2 = w := Real.sq_sqrt hw.le
  by_cases hxy : x = y
  · right
    have hz1 := (isRootTIFixedPoint_eq_iff_z_eq_one (k := 2) (by omega) hθ hx hy hz hsc).mp hxy
    exact ⟨⟨hu, hv, hw⟩, by dsimp; rw [← hxu, ← hyv, hxy], by dsimp; rw [← hzw, hz1, one_pow]⟩
  · obtain ⟨hθ1, _, hz1⟩ := hsc.theta_ne_one_of_offDiag hθ hx hy hz (Or.inl hxy)
    obtain ⟨_, _, _, _, ⟨_, _, hρ1⟩, _, _, _, _, hsum, _⟩ :=
      hsc.offDiag_reduction hθ hθ1 zero_lt_one hx hy hz hxy hz1
    have hxy_s : x + y = 1 + z := by rw [hρ1 (one_pow 2)] at hsum; linarith only [hsum]
    set D := tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2); set M := θ - θ⁻¹
    have hM_ne : M * (1 + z) ≠ 0 := mul_ne_zero (theta_M_ne_zero hθ hθ1) (by positivity)
    have hD_sq : D ^ 2 = (M * (1 + z)) ^ 2 := by
      have hq := offDiag_k2_algebraic_relation hθ hx hy hz hsc hxy hz1
      change D ^ 2 = 1 * M ^ 2 * (x + y) * (1 + z) at hq; rw [hq, hxy_s]; ring
    have hdiff' : (x - y) * D = M * (1 - z) * (1 + z) := by
      linarith only [(offDiag_linear_identities hθ zero_lt_one hx hy hz hsc).2.1]
    rcases mul_eq_zero.mp (by linear_combination hD_sq :
        (D - M * (1 + z)) * (D + M * (1 + z)) = 0) with hpos | hneg
    · left; left
      have hxy_d : x - y = 1 - z := sub_eq_zero.mp ((mul_eq_zero.mp (by
        rw [sub_eq_zero.mp hpos] at hdiff'; linear_combination hdiff' :
        M * (1 + z) * ((x - y) - (1 - z)) = 0)).resolve_left hM_ne)
      exact ⟨⟨hu, hv, hw⟩,
        by dsimp; rw [← hxu, show x = 1 by linarith only [hxy_s, hxy_d], one_pow],
        by dsimp; rw [← hyv, ← hzw, show y = z by linarith only [hxy_s, hxy_d]]⟩
    · left; right
      have hxy_d : x - y = z - 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
        rw [eq_neg_of_add_eq_zero_left hneg] at hdiff'; linear_combination -hdiff' :
        M * (1 + z) * ((x - y) - (z - 1)) = 0)).resolve_left hM_ne)
      exact ⟨⟨hu, hv, hw⟩,
        by dsimp; rw [← hxu, ← hzw, show x = z by linarith only [hxy_s, hxy_d]],
        by dsimp; rw [← hyv, show y = 1 by linarith only [hxy_s, hxy_d], one_pow]⟩

/-- Strict antitonicity of $\rho \mapsto f_\rho(T, M, \alpha, \rho)$ on
$\{\rho \mid 1 < \rho,\, \alpha \rho^3 < 1\}$ for $M \ne 0$ and $\alpha > 0$. -/
theorem strictAntiOn_fRho_lt_one {T M α : ℝ} (hM : M ≠ 0) (hα0 : 0 < α)
    {ρ₁ ρ₂ : ℝ} (h1 : 1 < ρ₁) (h12 : ρ₁ < ρ₂) (h2 : α * ρ₂ ^ 3 < 1) :
    fRho T M α ρ₂ < fRho T M α ρ₁ := by
  rw [fRho_def, fRho_def]
  have hαρ := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (n := 3) h12 (by linarith only [h1]) (by norm_num)) hα0
  have hterm1 := mul_lt_mul_of_pos_left
    (show (α * ρ₂ ^ 3 - 1) ^ 2 < (α * ρ₁ ^ 3 - 1) ^ 2 by nlinarith only [h2, hαρ])
    (sq_pos_of_ne_zero hM)
  have hsq2 : (1 - ρ₁ ^ 2) ^ 2 < (1 - ρ₂ ^ 2) ^ 2 := by
    nlinarith only [show 1 < ρ₁ ^ 2 by nlinarith only [h1],
      show ρ₁ ^ 2 < ρ₂ ^ 2 by nlinarith only [h1, h12]]
  nlinarith only [hα0, mul_lt_mul'' h12 hsq2 (by linarith only [h1]) (sq_nonneg _), hterm1]

/-- Strict monotonicity of $\rho \mapsto f_\rho(T, M, \alpha, \rho) / (\alpha^2 \rho^6)$ on
$\{\rho \mid 1 < \alpha \rho^3,\, \rho < 1\}$ for $M \ne 0$ and $\alpha > 1$, proved via
inversion $\rho \mapsto \rho^{-1}$. -/
theorem strictMonoOn_fRho_div_gt_one {T M α : ℝ} (hM : M ≠ 0) (hα : 1 < α)
    {ρ₁ ρ₂ : ℝ} (h1 : 1 < α * ρ₁ ^ 3) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ < 1) :
    fRho T M α ρ₁ / (α ^ 2 * ρ₁ ^ 6) < fRho T M α ρ₂ / (α ^ 2 * ρ₂ ^ 6) := by
  have hα0 : 0 < α := by linarith only [hα]
  have hρ₁ : 0 < ρ₁ := by
    by_contra hle; push Not at hle
    nlinarith only [hα0, h1, show ρ₁ ^ 3 ≤ 0 by nlinarith only [hle, sq_nonneg ρ₁]]
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
  have hsc : ∀ ρ : ℝ, ρ ≠ 0 → fRho T M α ρ / (α ^ 2 * ρ ^ 6) = fRho T M α⁻¹ ρ⁻¹ :=
    fun ρ hρ ↦ by rw [fRho_def, fRho_def]; field_simp [hα0.ne', hρ]; ring
  rw [hsc ρ₁ hρ₁.ne', hsc ρ₂ hρ₂.ne']
  exact strictAntiOn_fRho_lt_one hM (inv_pos.mpr hα0) ((one_lt_inv₀ hρ₂).mpr h2)
    (inv_strictAnti₀ hρ₁ h12) (by rw [inv_pow, ← mul_inv, inv_lt_one_iff₀]; exact Or.inr h1)

/-- Closed-form quadratic inversion of $u_*(z) = u$ for $u \in (1/2, 1)$ and $z > 0$: the two
reciprocal roots $z_\pm = \frac{1}{2}(\zeta \pm \sqrt{\zeta^2 - 4})$ satisfy
$0 < z_- < 1 < z_+$ and $z_- z_+ = 1$, where $\zeta = \frac{2u}{1 - u}$. -/
theorem uStar_eq_iff {u z : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) (hz : 0 < z) :
    let ζ : ℝ := 2 * u / (1 - u)
    (uStar z = u ↔
        z = (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 ∨ z = (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) ∧
      0 < (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 ∧ (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 < 1 ∧
      1 < (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2 ∧
      ((ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) * ((ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) = 1 := by
  dsimp only; set ζ := 2 * u / (1 - u)
  have h1u : 0 < 1 - u := by linarith only [hu2]
  have hζ : 2 < ζ := by dsimp [ζ]; rw [lt_div_iff₀ h1u]; linarith only [hu1]
  have hdisc : 0 < ζ ^ 2 - 4 := by nlinarith only [hζ]
  have hsq := Real.sq_sqrt hdisc.le
  have hprod : ((ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) * ((ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) = 1 := by
    linear_combination -hsq / 4
  have hplus : 1 < (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2 := by linarith only [hζ, Real.sqrt_pos.mpr hdisc]
  have hminus : 0 < (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 :=
    pos_of_mul_pos_left (by linarith only [hprod] : 0 < ((ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) *
      ((ζ + Real.sqrt (ζ ^ 2 - 4)) / 2)) (by linarith only [hplus])
  refine ⟨?_, hminus, by nlinarith only [hprod, hplus, hminus], hplus, hprod⟩
  rw [uStar_def, div_eq_iff (pow_ne_zero 2 (by positivity : (1 + z) ≠ 0))]
  have hquad : (1 + z ^ 2) - u * (1 + z) ^ 2 = (1 - u) *
      ((z - (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) * (z - (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2)) := by
    rw [show (z - (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) * (z - (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) =
      z ^ 2 - ζ * z + 1 by linear_combination -hsq / 4]; dsimp [ζ]; field_simp [h1u.ne']; ring
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hzero : (1 - u) *
        ((z - (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) * (z - (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2)) = 0 := by
      linarith only [heq, hquad]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h1u.ne')).elim
      (fun h ↦ Or.inl (sub_eq_zero.mp h)) (fun h ↦ Or.inr (sub_eq_zero.mp h))
  · rcases h with rfl | rfl
    · have h0 : ((ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 - (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) *
          ((ζ - Real.sqrt (ζ ^ 2 - 4)) / 2 - (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) = 0 := by
        rw [sub_self, zero_mul]
      linarith only [hquad, h0]
    · have h0 : ((ζ + Real.sqrt (ζ ^ 2 - 4)) / 2 - (ζ - Real.sqrt (ζ ^ 2 - 4)) / 2) *
          ((ζ + Real.sqrt (ζ ^ 2 - 4)) / 2 - (ζ + Real.sqrt (ζ ^ 2 - 4)) / 2) = 0 := by
        rw [sub_self, mul_zero]
      linarith only [hquad, h0]

private lemma offDiag_reconstruct_u_rels {T M α ρ u : ℝ} (hρ1 : 1 - ρ ^ 2 ≠ 0)
    (hTr2 : T * ρ - 2 ≠ 0) (hf : M ^ 2 * (α * ρ ^ 3 - 1) ^ 2 - 16 * α * ρ * (1 - ρ ^ 2) ^ 2 = 0)
    (hstar4 : 4 * (1 - ρ ^ 2) * u = (T * ρ - 2) * (α * ρ ^ 3 - 1)) :
    M ^ 2 * u ^ 2 = α * ρ * (T * ρ - 2) ^ 2 := by
  have hmul : 16 * (1 - ρ ^ 2) ^ 2 * (T * ρ - 2) ^ 2 *
      (M ^ 2 * u ^ 2 - α * ρ * (T * ρ - 2) ^ 2) = 0 := by
    linear_combination (M ^ 2 * (T * ρ - 2) ^ 2 *
      (4 * (1 - ρ ^ 2) * u + (T * ρ - 2) * (α * ρ ^ 3 - 1))) * hstar4 +
      (T * ρ - 2) ^ 4 * hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hρ1)) (pow_ne_zero 2 hTr2)))

private lemma offDiag_reconstruct_delta_sq {T M A ρ z u Δ : ℝ} (hM : M ≠ 0) (hρ : 0 < ρ)
    (h1z2_pos : 0 < 1 + z ^ 2) (h1z2 : 1 + z ^ 2 = (1 + z) ^ 2 * u)
    (h1z2_sq : (1 - z ^ 2) ^ 2 = (1 + z) ^ 4 * (2 * u - 1))
    (hstar3 : M ^ 2 * u ^ 2 = A ^ 2 * ρ * (T * ρ - 2) ^ 2)
    (hΔ : Δ = A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2))) :
    Δ ^ 2 = (1 + z) ^ 2 * (2 * u - 1) / ρ := by
  have hM2_ne : M ^ 2 * (1 + z ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hM) (pow_ne_zero 2 h1z2_pos.ne')
  rw [eq_div_iff hρ.ne']
  have hnum : Δ ^ 2 * (M ^ 2 * (1 + z ^ 2) ^ 2) =
      A ^ 2 * (T * ρ - 2) ^ 2 * (1 + z) ^ 2 * (1 - z ^ 2) ^ 2 := by
    rw [hΔ]; field_simp [hM, h1z2_pos.ne']
  have hkey : Δ ^ 2 * ρ * (M ^ 2 * (1 + z ^ 2) ^ 2) =
      (1 + z) ^ 2 * (2 * u - 1) * (M ^ 2 * (1 + z ^ 2) ^ 2) := by
    calc Δ ^ 2 * ρ * (M ^ 2 * (1 + z ^ 2) ^ 2)
        = (A ^ 2 * ρ * (T * ρ - 2) ^ 2) * (1 + z) ^ 2 * (1 - z ^ 2) ^ 2 := by
          linear_combination ρ * hnum
      _ = (M ^ 2 * u ^ 2) * (1 + z) ^ 2 * ((1 + z) ^ 4 * (2 * u - 1)) := by
          rw [hstar3, h1z2_sq]
      _ = (1 + z) ^ 2 * (2 * u - 1) * (M ^ 2 * ((1 + z) ^ 2 * u) ^ 2) := by ring
      _ = (1 + z) ^ 2 * (2 * u - 1) * (M ^ 2 * (1 + z ^ 2) ^ 2) := by rw [← h1z2]
  exact mul_right_cancel₀ hM2_ne hkey

private lemma offDiag_reconstruct_cross {T A ρ z u S Δ x y : ℝ} (hρ : 0 < ρ)
    (h1z2 : 1 + z ^ 2 = (1 + z) ^ 2 * u)
    (hstar4 : 4 * (1 - ρ ^ 2) * u = (T * ρ - 2) * (A ^ 2 * ρ ^ 3 - 1))
    (hS : S = A * ρ * (1 + z)) (hΔ_sq : Δ ^ 2 = (1 + z) ^ 2 * (2 * u - 1) / ρ)
    (hx : x = (S + Δ) / 2) (hy : y = (S - Δ) / 2) :
    (T * ρ - 2) * (x ^ 2 + y ^ 2) = (T - 2 * ρ) * (1 + z ^ 2) := by
  have hxy2 : 2 * ρ * (x ^ 2 + y ^ 2) = (1 + z) ^ 2 * (A ^ 2 * ρ ^ 3 + 2 * u - 1) := by
    have hss : 2 * (x ^ 2 + y ^ 2) = S ^ 2 + Δ ^ 2 := by rw [hx, hy]; ring
    rw [show 2 * ρ * (x ^ 2 + y ^ 2) = ρ * (2 * (x ^ 2 + y ^ 2)) by ring,
      hss, mul_add, hΔ_sq, mul_div_cancel₀ _ hρ.ne', hS]; ring
  have hprod : 2 * ρ * ((T * ρ - 2) * (x ^ 2 + y ^ 2)) = 2 * ρ * ((T - 2 * ρ) * (1 + z ^ 2)) := by
    calc 2 * ρ * ((T * ρ - 2) * (x ^ 2 + y ^ 2))
        = (T * ρ - 2) * (2 * ρ * (x ^ 2 + y ^ 2)) := by ring
      _ = (1 + z) ^ 2 * ((T * ρ - 2) * (A ^ 2 * ρ ^ 3 - 1) + 2 * (T * ρ - 2) * u) := by
          rw [hxy2]; ring
      _ = (1 + z) ^ 2 * u * (2 * ρ * (T - 2 * ρ)) := by rw [← hstar4]; ring
      _ = 2 * ρ * ((T - 2 * ρ) * (1 + z ^ 2)) := by rw [← h1z2]; ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hρ.ne') hprod

private lemma offDiag_reconstruct_fixedPoint {θ A ρ z T M u S Δ x y D₀ : ℝ}
    (hT : T = θ + θ⁻¹) (hM_def : M = θ - θ⁻¹) (hT2 : T ^ 2 - 4 = M ^ 2)
    (hM : M ≠ 0) (hP : 0 < 1 + z) (h1z2_pos : 0 < 1 + z ^ 2) (hTr2 : 0 < T * ρ - 2)
    (hu_pos : 0 < u) (h1z2 : 1 + z ^ 2 = (1 + z) ^ 2 * u)
    (hstar3 : M ^ 2 * u ^ 2 = A ^ 2 * ρ * (T * ρ - 2) ^ 2)
    (hS : S = A * ρ * (1 + z))
    (hΔ : Δ = A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2)))
    (hx : x = (S + Δ) / 2) (hy : y = (S - Δ) / 2)
    (hcross : (T * ρ - 2) * (x ^ 2 + y ^ 2) = (T - 2 * ρ) * (1 + z ^ 2))
    (hD₀ : D₀ = M ^ 2 * (1 + z ^ 2) / ((1 + z) * (T * ρ - 2))) :
    IsScaledRootTIFixedPoint θ A x y z := by
  have hD₀_pos : 0 < D₀ := by rw [hD₀]; positivity [sq_pos_of_ne_zero hM]
  have hD₀_mul : (1 + z) * (T * ρ - 2) * D₀ = M ^ 2 * (1 + z ^ 2) := by
    rw [hD₀]; field_simp [hP.ne', hTr2.ne']
  have hsum_D0 : (1 + z) * D₀ = 2 * (1 + z ^ 2) + T * (x ^ 2 + y ^ 2) := by
    apply mul_left_cancel₀ hTr2.ne'
    calc (T * ρ - 2) * ((1 + z) * D₀) = (1 + z) * (T * ρ - 2) * D₀ := by ring
      _ = M ^ 2 * (1 + z ^ 2) := hD₀_mul
      _ = (T ^ 2 - 4) * (1 + z ^ 2) := by rw [hT2]
      _ = 2 * (T * ρ - 2) * (1 + z ^ 2) + T * ((T - 2 * ρ) * (1 + z ^ 2)) := by ring
      _ = (T * ρ - 2) * (2 * (1 + z ^ 2) + T * (x ^ 2 + y ^ 2)) := by rw [← hcross]; ring
  have hdiff_D0 : (1 - z) * D₀ = M * (x ^ 2 - y ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hu_pos.ne' hTr2.ne')
    have hL : u * (T * ρ - 2) * ((1 - z) * D₀) = (1 - z ^ 2) * (M ^ 2 * u ^ 2) := by
      apply mul_right_cancel₀ hP.ne'
      calc u * (T * ρ - 2) * ((1 - z) * D₀) * (1 + z)
          = (1 - z) * u * ((1 + z) * (T * ρ - 2) * D₀) := by ring
        _ = (1 - z) * u * (M ^ 2 * (1 + z ^ 2)) := by rw [hD₀_mul]
        _ = (1 - z) * u * (M ^ 2 * ((1 + z) ^ 2 * u)) := by rw [h1z2]
        _ = (1 - z ^ 2) * (M ^ 2 * u ^ 2) * (1 + z) := by ring
    have hR : u * (T * ρ - 2) * (M * (x ^ 2 - y ^ 2)) =
        (1 - z ^ 2) * (A ^ 2 * ρ * (T * ρ - 2) ^ 2) := by
      apply mul_right_cancel₀ h1z2_pos.ne'
      have hsqdiff : M * (x ^ 2 - y ^ 2) * (1 + z ^ 2) =
          A ^ 2 * ρ * (T * ρ - 2) * (1 + z) ^ 2 * (1 - z ^ 2) := by
        rw [show x ^ 2 - y ^ 2 = S * Δ by rw [hx, hy]; ring, hS, hΔ]
        field_simp [hM, h1z2_pos.ne']
      calc u * (T * ρ - 2) * (M * (x ^ 2 - y ^ 2)) * (1 + z ^ 2)
          = u * (T * ρ - 2) * (M * (x ^ 2 - y ^ 2) * (1 + z ^ 2)) := by ring
        _ = u * (T * ρ - 2) * (A ^ 2 * ρ * (T * ρ - 2) * (1 + z) ^ 2 * (1 - z ^ 2)) := by
            rw [hsqdiff]
        _ = (1 - z ^ 2) * (A ^ 2 * ρ * (T * ρ - 2) ^ 2) * ((1 + z) ^ 2 * u) := by ring
        _ = (1 - z ^ 2) * (A ^ 2 * ρ * (T * ρ - 2) ^ 2) * (1 + z ^ 2) := by rw [← h1z2]
    rw [hL, hR, hstar3]
  have hD_eq : tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) = D₀ := by
    have h2 : 2 * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) =
        2 * (1 + z ^ 2) + T * (x ^ 2 + y ^ 2) + M * (x ^ 2 - y ^ 2) := by
      rw [tiDenom_def, hT, hM_def]; ring
    linarith only [h2, hsum_D0, hdiff_D0]
  have hdiff12 : (x - y) * D₀ = A * M * (1 - z ^ 2) := by
    rw [show x - y = Δ by rw [hx, hy]; ring, hΔ, hD₀]
    field_simp [hM, h1z2_pos.ne', hP.ne', hTr2.ne']
  have hsum12 : (x + y) * D₀ = A * (T * (1 + z ^ 2) + 2 * (x ^ 2 + y ^ 2)) := by
    apply mul_left_cancel₀ hTr2.ne'
    calc (T * ρ - 2) * ((x + y) * D₀)
        = A * ρ * ((1 + z) * (T * ρ - 2) * D₀) := by
          rw [show x + y = S by rw [hx, hy]; ring, hS]; ring
      _ = A * ρ * (M ^ 2 * (1 + z ^ 2)) := by rw [hD₀_mul]
      _ = A * ρ * ((T ^ 2 - 4) * (1 + z ^ 2)) := by rw [hT2]
      _ = A * (T * (T * ρ - 2) * (1 + z ^ 2) + 2 * ((T - 2 * ρ) * (1 + z ^ 2))) := by ring
      _ = (T * ρ - 2) * (A * (T * (1 + z ^ 2) + 2 * (x ^ 2 + y ^ 2))) := by rw [← hcross]; ring
  rw [isScaledRootTIFixedPoint_def, hD_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, eq_div_iff hD₀_pos.ne']; rw [hT] at hsum12; rw [hM_def] at hdiff12
    linear_combination (hsum12 + hdiff12) / 2
  · rw [← mul_div_assoc, eq_div_iff hD₀_pos.ne']; rw [hT] at hsum12; rw [hM_def] at hdiff12
    linear_combination (hsum12 - hdiff12) / 2
  · rw [eq_div_iff hD₀_pos.ne']
    have hD_def : D₀ = 1 + θ * x ^ 2 + θ⁻¹ * y ^ 2 + z ^ 2 := by rw [← hD_eq, tiDenom_def]
    rw [hT] at hsum_D0; linear_combination hsum_D0 - hD_def

private lemma offDiag_k2_reconstruct_aux {θ A ρ z T M S Δ x y : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hA : 0 < A) (hρ : 0 < ρ) (hρ1 : ρ ≠ 1)
    (hTr2 : 2 < T * ρ) (hf : fRho T M (A ^ 2) ρ = 0)
    (h2u : 2 * uFromRho T (A ^ 2) ρ - 1 < A ^ 2 * ρ ^ 3)
    (hz : 0 < z) (hz1 : z ≠ 1) (huz : uStar z = uFromRho T (A ^ 2) ρ)
    (hT : T = θ + θ⁻¹) (hM_def : M = θ - θ⁻¹) (hS : S = A * ρ * (1 + z))
    (hΔ : Δ = A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2)))
    (hx_def : x = (S + Δ) / 2) (hy_def : y = (S - Δ) / 2) :
    0 < x ∧ 0 < y ∧ x ≠ y ∧ IsScaledRootTIFixedPoint θ A x y z ∧
      (x + y) / (A * (1 + z)) = ρ := by
  have hM : M ≠ 0 := by rw [hM_def]; exact theta_M_ne_zero hθ hθ1
  have hT2 : T ^ 2 - 4 = M ^ 2 := by rw [hT, hM_def]; exact theta_T_sq_sub_four hθ
  obtain ⟨hu_gt, _, h1z2, h1z2_sq⟩ := uStar_identities hz hz1
  have hP : 0 < 1 + z := by positivity
  have h1z2_pos : 0 < 1 + z ^ 2 := by positivity
  have hρ_sq1 : 1 - ρ ^ 2 ≠ 0 := fun h0 ↦ hρ1 (by nlinarith only [hρ, h0])
  have hTr2' : 0 < T * ρ - 2 := sub_pos.mpr hTr2
  have hstar4 : 4 * (1 - ρ ^ 2) * uStar z = (T * ρ - 2) * (A ^ 2 * ρ ^ 3 - 1) := by
    rw [huz, uFromRho_def]; field_simp [hρ_sq1]
  have hstar3 : M ^ 2 * uStar z ^ 2 = A ^ 2 * ρ * (T * ρ - 2) ^ 2 :=
    offDiag_reconstruct_u_rels hρ_sq1 hTr2'.ne' (by rwa [fRho_def] at hf) hstar4
  have hS_pos : 0 < S := by rw [hS]; positivity
  have hsum_xy : x + y = S := by rw [hx_def, hy_def]; ring
  have hdiff_xy : x - y = Δ := by rw [hx_def, hy_def]; ring
  have hρ_eq : (x + y) / (A * (1 + z)) = ρ := by
    rw [hsum_xy, hS]; field_simp [hA.ne', hP.ne']
  have hΔ_sq : Δ ^ 2 = (1 + z) ^ 2 * (2 * uStar z - 1) / ρ :=
    offDiag_reconstruct_delta_sq hM hρ h1z2_pos h1z2 h1z2_sq hstar3 hΔ
  have hΔ_sq_pos : 0 < Δ ^ 2 := by
    rw [hΔ_sq]; exact div_pos (mul_pos (pow_pos hP 2) (by linarith only [hu_gt])) hρ
  have hxy_ne : x ≠ y := fun heq ↦ by
    have hΔ0 : Δ = 0 := by linarith only [hdiff_xy, heq]
    rw [hΔ0, sq, mul_zero] at hΔ_sq_pos; exact lt_irrefl 0 hΔ_sq_pos
  have hΔ_lt_S : Δ ^ 2 < S ^ 2 := by
    rw [hΔ_sq, div_lt_iff₀ hρ]
    have h2u' : 2 * uStar z - 1 < A ^ 2 * ρ ^ 3 := by rwa [huz]
    have hS2 : S ^ 2 * ρ = (1 + z) ^ 2 * (A ^ 2 * ρ ^ 3) := by rw [hS]; ring
    rw [hS2]; exact mul_lt_mul_of_pos_left h2u' (pow_pos hP 2)
  have h4xy : x * y = (S ^ 2 - Δ ^ 2) / 4 := by rw [hx_def, hy_def]; ring
  have hx_pos : 0 < x := by
    by_contra hle; push Not at hle
    have hy_pos : 0 < y := by linarith only [hS_pos, hsum_xy, hle]
    nlinarith only [hΔ_lt_S, h4xy, hle, hy_pos]
  have hy_pos : 0 < y := by
    by_contra hle; push Not at hle
    nlinarith only [hΔ_lt_S, h4xy, hle, hx_pos]
  have hcross := offDiag_reconstruct_cross hρ h1z2 hstar4 hS hΔ_sq hx_def hy_def
  refine ⟨hx_pos, hy_pos, hxy_ne, ?_, hρ_eq⟩
  exact offDiag_reconstruct_fixedPoint hT hM_def hT2 hM hP h1z2_pos hTr2'
    (by linarith only [hu_gt]) h1z2 hstar3 hS hΔ hx_def hy_def hcross rfl

/-- Exact algebraic reconstruction of an off-diagonal positive solution $(x, y, z)$ of
`IsScaledRootTIFixedPoint θ A` from a valid root $\rho$ of $f_\rho(T, M, A^2, \rho) = 0$ and
$z > 0, z \ne 1$ satisfying $u_*(z) = u_{\mathrm{from}}(T, A^2, \rho)$. -/
theorem offDiag_k2_reconstruct {θ A ρ z : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hA : 0 < A)
    (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (hTr2 : 2 < (θ + θ⁻¹) * ρ)
    (hf : fRho (θ + θ⁻¹) (θ - θ⁻¹) (A ^ 2) ρ = 0)
    (h2u : 2 * uFromRho (θ + θ⁻¹) (A ^ 2) ρ - 1 < A ^ 2 * ρ ^ 3)
    (hz : 0 < z) (hz1 : z ≠ 1) (huz : uStar z = uFromRho (θ + θ⁻¹) (A ^ 2) ρ) :
    let T := θ + θ⁻¹; let M := θ - θ⁻¹
    let x := (A * ρ * (1 + z) + A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2))) / 2
    let y := (A * ρ * (1 + z) - A * (T * ρ - 2) * (1 + z) * (1 - z ^ 2) / (M * (1 + z ^ 2))) / 2
    0 < x ∧ 0 < y ∧ x ≠ y ∧ IsScaledRootTIFixedPoint θ A x y z ∧
      (x + y) / (A * (1 + z)) = ρ :=
  offDiag_k2_reconstruct_aux hθ hθ1 hA hρ hρ1 hTr2 hf h2u hz hz1 huz rfl rfl rfl rfl rfl rfl

private lemma offDiag_rho_unique {θ A x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁) (hoff₁ : x₁ ≠ y₁ ∨ z₁ ≠ 1)
    (h₁ : IsScaledRootTIFixedPoint θ A x₁ y₁ z₁)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hz₂ : 0 < z₂) (hoff₂ : x₂ ≠ y₂ ∨ z₂ ≠ 1)
    (h₂ : IsScaledRootTIFixedPoint θ A x₂ y₂ z₂) :
    (x₁ + y₁) / (A * (1 + z₁)) = (x₂ + y₂) / (A * (1 + z₂)) := by
  obtain ⟨hθ1, hxy₁, hz₁1⟩ := h₁.theta_ne_one_of_offDiag hθ hx₁ hy₁ hz₁ hoff₁
  obtain ⟨_, hxy₂, hz₂1⟩ := h₂.theta_ne_one_of_offDiag hθ hx₂ hy₂ hz₂ hoff₂
  have hM := theta_M_ne_zero hθ hθ1
  obtain ⟨_, _, _, _, hs₁, _, _, _, hf₁, _, _⟩ :=
    h₁.offDiag_reduction hθ hθ1 hA hx₁ hy₁ hz₁ hxy₁ hz₁1
  obtain ⟨_, _, _, _, hs₂, _, _, _, hf₂, _, _⟩ :=
    h₂.offDiag_reduction hθ hθ1 hA hx₂ hy₂ hz₂ hxy₂ hz₂1
  set ρ₁ := (x₁ + y₁) / (A * (1 + z₁)); set ρ₂ := (x₂ + y₂) / (A * (1 + z₂))
  rcases lt_trichotomy (A ^ 2) 1 with hα | hα | hα
  · rcases lt_trichotomy ρ₁ ρ₂ with hlt | heq | hgt
    · linarith only [hf₁, hf₂, strictAntiOn_fRho_lt_one (T := θ + θ⁻¹) hM (sq_pos_of_pos hA)
        (hs₁.1 hα).1 hlt (hs₂.1 hα).2]
    · exact heq
    · linarith only [hf₁, hf₂, strictAntiOn_fRho_lt_one (T := θ + θ⁻¹) hM (sq_pos_of_pos hA)
        (hs₂.1 hα).1 hgt (hs₁.1 hα).2]
  · exact (hs₁.2.2 hα).trans (hs₂.2.2 hα).symm
  · rcases lt_trichotomy ρ₁ ρ₂ with hlt | heq | hgt
    · have h := strictMonoOn_fRho_div_gt_one (T := θ + θ⁻¹) hM hα (hs₁.2.1 hα).2 hlt (hs₂.2.1 hα).1
      rw [hf₁, hf₂, zero_div, zero_div] at h; exact (lt_irrefl 0 h).elim
    · exact heq
    · have h := strictMonoOn_fRho_div_gt_one (T := θ + θ⁻¹) hM hα (hs₂.2.1 hα).2 hgt (hs₁.2.1 hα).1
      rw [hf₁, hf₂, zero_div, zero_div] at h; exact (lt_irrefl 0 h).elim

/-- **Uniqueness of $\rho$ and at-most-two off-diagonal solutions for $k = 2$**: for all
$\theta > 0$ and $A > 0$, all positive off-diagonal solutions of `IsScaledRootTIFixedPoint θ A`
share the same value of $\rho = (x + y)/(A(1 + z))$, and there are at most two positive
off-diagonal solutions (forming an involution pair $(x, y, z)$ and $(y/z, x/z, z^{-1})$). -/
theorem fRho_unique_offDiag {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}, 0 < x₁ → 0 < y₁ → 0 < z₁ → (x₁ ≠ y₁ ∨ z₁ ≠ 1) →
      IsScaledRootTIFixedPoint θ A x₁ y₁ z₁ → 0 < x₂ → 0 < y₂ → 0 < z₂ → (x₂ ≠ y₂ ∨ z₂ ≠ 1) →
      IsScaledRootTIFixedPoint θ A x₂ y₂ z₂ →
      (x₁ + y₁) / (A * (1 + z₁)) = (x₂ + y₂) / (A * (1 + z₂))) ∧
    (∃ t₁ t₂ : ℝ × ℝ × ℝ, ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → (x ≠ y ∨ z ≠ 1) →
      IsScaledRootTIFixedPoint θ A x y z → (x, y, z) = t₁ ∨ (x, y, z) = t₂) := by
  refine ⟨fun hx₁ hy₁ hz₁ ho₁ h₁ hx₂ hy₂ hz₂ ho₂ h₂ ↦
    offDiag_rho_unique hθ hA hx₁ hy₁ hz₁ ho₁ h₁ hx₂ hy₂ hz₂ ho₂ h₂, ?_⟩
  by_cases hex : ∃ x₀ y₀ z₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ 0 < z₀ ∧ (x₀ ≠ y₀ ∨ z₀ ≠ 1) ∧
      IsScaledRootTIFixedPoint θ A x₀ y₀ z₀
  · rcases hex with ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hoff₀, h₀⟩
    obtain ⟨hθ1, hxy₀, hz₀1⟩ := h₀.theta_ne_one_of_offDiag hθ hx₀ hy₀ hz₀ hoff₀
    obtain ⟨hx₀', hy₀', hz₀', h₀'⟩ := h₀.involution hθ hx₀ hy₀ hz₀
    refine ⟨(x₀, y₀, z₀), (y₀ / z₀, x₀ / z₀, z₀⁻¹), fun {x y z} hx hy hz hoff h ↦ ?_⟩
    obtain ⟨_, hxy, hz1⟩ := h.theta_ne_one_of_offDiag hθ hx hy hz hoff
    have hρ_eq := offDiag_rho_unique hθ hA hx hy hz hoff h hx₀ hy₀ hz₀ hoff₀ h₀
    have hρ_eq' := offDiag_rho_unique hθ hA hx hy hz hoff h hx₀' hy₀' hz₀'
      (Or.inr (fun h ↦ hz₀1 (inv_eq_one.mp h))) h₀'
    have hxy_of_z : ∀ {x' y' : ℝ}, 0 < x' → 0 < y' → x' ≠ y' →
        IsScaledRootTIFixedPoint θ A x' y' z →
        (x + y) / (A * (1 + z)) = (x' + y') / (A * (1 + z)) → (x, y, z) = (x', y', z) := by
      intro x' y' hx' hy' hxy' h' hρ'
      obtain ⟨_, _, _, _, _, _, _, _, _, hs1, hd1⟩ := h.offDiag_reduction hθ hθ1 hA hx hy hz hxy hz1
      obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hd2⟩ :=
        h'.offDiag_reduction hθ hθ1 hA hx' hy' hz hxy' hz1
      rw [hρ'] at hs1 hd1
      exact Prod.ext (by linarith only [hs1, hs2, hd1, hd2])
        (Prod.ext (by linarith only [hs1, hs2, hd1, hd2]) rfl)
    obtain ⟨_, _, hu3, _, _, hu_gt, _, _, _, _, _⟩ := h.offDiag_reduction hθ hθ1 hA hx hy hz hxy hz1
    obtain ⟨_, _, hu3₀, _, _, hu_gt₀, _, _, _, _, _⟩ :=
      h₀.offDiag_reduction hθ hθ1 hA hx₀ hy₀ hz₀ hxy₀ hz₀1
    have hu_sq : uStar z ^ 2 = uStar z₀ ^ 2 := by
      rw [hρ_eq] at hu3
      exact mul_left_cancel₀ (sq_pos_of_ne_zero (theta_M_ne_zero hθ hθ1)).ne' (hu3.trans hu3₀.symm)
    have hu_eq : uStar z = uStar z₀ := by nlinarith only [hu_gt, hu_gt₀, hu_sq]
    rw [uStar_def, uStar_def, div_eq_div_iff (pow_ne_zero 2 (by positivity))
      (pow_ne_zero 2 (by positivity))] at hu_eq
    rcases mul_eq_zero.mp (by linear_combination hu_eq : 2 * (z - z₀) * (z * z₀ - 1) = 0) with
      h2z | hzz
    · obtain rfl : z = z₀ := sub_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left (by norm_num))
      exact Or.inl (hxy_of_z hx₀ hy₀ hxy₀ h₀ hρ_eq)
    · obtain rfl : z = z₀⁻¹ := eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hzz)
      exact Or.inr (hxy_of_z hx₀' hy₀' (fun heq ↦ hxy₀ (by
        have := congrArg (· * z₀) heq; field_simp [hz₀.ne'] at this; exact this.symm)) h₀' hρ_eq')
  · exact ⟨(0, 0, 0), (0, 0, 0), fun hx hy hz hoff h ↦ (hex ⟨_, _, _, hx, hy, hz, hoff, h⟩).elim⟩

/-- For all $\theta > 0$ and $A > 0$, `IsScaledRootTIFixedPoint θ A` has at most three positive
solutions (the unique diagonal solution plus at most two off-diagonal solutions). -/
theorem atMostThree_scaledRootTIFixedPoints {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    ∃ t₀ t₁ t₂ : ℝ × ℝ × ℝ, ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
      IsScaledRootTIFixedPoint θ A x y z → (x, y, z) = t₀ ∨ (x, y, z) = t₁ ∨ (x, y, z) = t₂ := by
  obtain ⟨x₀, _, hx₀_uniq⟩ := existsUnique_scaled_diag_sol hθ hA
  obtain ⟨_, t₁, t₂, hoff_two⟩ := fRho_unique_offDiag hθ hA
  refine ⟨(x₀, x₀, 1), t₁, t₂, fun {x y z} hx hy hz h ↦ ?_⟩
  by_cases hdiag : x = y ∧ z = 1
  · rcases hdiag with ⟨rfl, rfl⟩; exact Or.inl (by rw [hx₀_uniq x ⟨hx, h⟩])
  · exact Or.inr (hoff_two hx hy hz (by tauto) h)

end GeneralK2OffDiagonalReduction

end Papers.arxiv_2504_13927
