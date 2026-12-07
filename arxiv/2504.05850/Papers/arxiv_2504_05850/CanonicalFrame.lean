module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TwoPointFunctions

/-!
# Three-Point Integrals, Canonical Frame Vectors, and Multilinear Stabilizer Tools

Section 6 of `arXiv:2504.05850v2` (`gft2.tex:689--744`): three-point spin Feynman integrals
`threePointIntegral`, canonical frame vectors `frameZ1`, `frameZ2` (`\label{eqzdef}`), invariants
(`\label{eqinvs}`) and scalar products (`\label{zij}`), frame rotation equivalence
`exists_orth_frame_of_invariants`, two-vector stabilizer $O(D-2)$ invariance
`IsTwoVecStabInvariant`, and multilinear projection/contraction identities.

## Main declarations

* `threePointIntegral`, `threePointIntegral_def`, `threePointIntegral_smul`.
* `frameZ1`, `frameZ2`, `inner_frameZ1`, `inner_frameZ1_frameZ2`, `inner_frameZ2`,
  `norm_sq_frameZ2`, `norm_sq_frameZ2_sub_frameZ1`, `exists_orth_frame_of_invariants`.
* `IsTwoVecStabInvariant`, `isTwoVecStabInvariant_def`.
* `multilinEval_stab2_orth`, `multilinEval_decomp_vec`, `multilinEval_sub_perp2`,
  `multilinEval_pairTensor1_eq`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 6
(`\label{sectthreept}`, `\label{eqzdef}`, `\label{eqinvs}`, `\label{zij}`, lines 689--744).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

/-! ### Three-point integrals and canonical frame vectors (`\label{eqzdef}`, `\label{eqinvs}`) -/

/-- Three-point spin Feynman integral $A_G^\alpha(z_0, z_1, z_2)$ (`gft2.tex:690--711`). -/
def threePointIntegral {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) : ℝ :=
  feynmanIntegral D G ![z₀, z₁, z₂] α

theorem threePointIntegral_def {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    threePointIntegral D G z₀ z₁ z₂ α = feynmanIntegral D G ![z₀, z₁, z₂] α := by
  unfold threePointIntegral; rfl

/-- Homogeneous scaling of three-point integrals (`gft2.tex:692`):
$A_G^\alpha(0, z_1, z_2) = \|z_1\|^{-2\lambda N_G} A_G^\alpha(0, \hat z_1, \hat z_2)$. -/
theorem threePointIntegral_smul {Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) {z₁ : EuclideanSpace ℝ (Fin D)} (hz : z₁ ≠ 0)
    (z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    threePointIntegral D G 0 z₁ z₂ α =
      ‖z₁‖ ^ (-(2 * lambdaDim D * scalingWeight D G)) *
        threePointIntegral D G 0 (‖z₁‖⁻¹ • z₁) (‖z₁‖⁻¹ • z₂) α := by
  have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz
  have hvec : (![0, z₁, z₂] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      fun j ↦ ‖z₁‖ • ![0, ‖z₁‖⁻¹ • z₁, ‖z₁‖⁻¹ • z₂] j := by
    ext j μ; fin_cases j
    · simp
    · simp [smul_inv_smul₀ hnz.ne']
    · simp [smul_inv_smul₀ hnz.ne']
  rw [threePointIntegral_def, threePointIntegral_def, hvec, feynmanIntegral_smul hD G hnz]

/-- Canonical first coordinate frame vector $\hat z_1 = (1, 0, \dots, 0)^T \in \mathbb{R}^D$
(`\label{eqzdef}`, `gft2.tex:696`). -/
def frameZ1 (D : ℕ) (hD : 2 ≤ D) : EuclideanSpace ℝ (Fin D) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

/-- Canonical second coordinate frame vector $\hat z_2 = (\mathrm{Re}\,z, \mathrm{Im}\,z, 0,
\dots, 0)^T \in \mathbb{R}^D$ (`\label{eqzdef}`, `gft2.tex:697`). -/
def frameZ2 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) : EuclideanSpace ℝ (Fin D) :=
  z.re • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    z.im • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

theorem frameZ1_def (D : ℕ) (hD : 2 ≤ D) :
    frameZ1 D hD = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  unfold frameZ1; rfl

theorem frameZ2_def (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    frameZ2 D hD z = z.re • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      z.im • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  unfold frameZ2; rfl

@[simp] theorem frameZ1_apply (D : ℕ) (hD : 2 ≤ D) (μ : Fin D) :
    frameZ1 D hD μ = if μ = ⟨0, by omega⟩ then 1 else 0 := by
  simp [frameZ1_def, PiLp.single_apply]

@[simp] theorem frameZ2_apply (D : ℕ) (hD : 2 ≤ D) (z : ℂ) (μ : Fin D) :
    frameZ2 D hD z μ =
      (if μ = ⟨0, by omega⟩ then z.re else 0) + (if μ = ⟨1, by omega⟩ then z.im else 0) := by
  simp [frameZ2_def, PiLp.single_apply]

theorem frameZ2_eq_add_smul (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    frameZ2 D hD z = z.re • frameZ1 D hD + z.im • frameZ2 D hD Complex.I := by
  ext μ; simp [frameZ1_apply, frameZ2_apply]

@[simp] theorem norm_frameZ1 (D : ℕ) (hD : 2 ≤ D) : ‖frameZ1 D hD‖ = 1 := by
  have h1 : ‖frameZ1 D hD‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, frameZ1_def, EuclideanSpace.inner_single_left]
    simp
  nlinarith [norm_nonneg (frameZ1 D hD)]

/-- Scalar product $\hat z_1 \cdot \hat z_1 = 1$ (`\label{zij}`, `gft2.tex:729`). -/
theorem inner_frameZ1 (D : ℕ) (hD : 2 ≤ D) :
    ⟪frameZ1 D hD, frameZ1 D hD⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_frameZ1, one_pow]

/-- Scalar product $\hat z_1 \cdot \hat z_2 = \frac{z + \bar z}{2}$ (`\label{zij}`,
`gft2.tex:729`). -/
theorem inner_frameZ1_frameZ2 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    ⟪frameZ1 D hD, frameZ2 D hD z⟫ = ((z + starRingEnd ℂ z) / 2).re := by
  have h01 : (⟨0, by omega⟩ : Fin D) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  rw [frameZ1_def, EuclideanSpace.inner_single_left]
  simp only [frameZ2_apply, ite_true, h01, ite_false, add_zero]
  simp [Complex.add_conj]

/-- Scalar product $\hat z_2 \cdot \hat z_2 = z\bar z$ (`\label{zij}`, `gft2.tex:729`). -/
theorem inner_frameZ2 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    ⟪frameZ2 D hD z, frameZ2 D hD z⟫ = (z * starRingEnd ℂ z).re := by
  have h01 : (⟨0, by omega⟩ : Fin D) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  simp only [frameZ2_def, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, ite_true, h01, ite_false, h01.symm,
    mul_one, mul_zero, add_zero, zero_add]
  simp

/-- Invariant identity $\|\hat z_2\|^2 / \|\hat z_1\|^2 = z\bar z$ (`\label{eqinvs}`,
`gft2.tex:706`). -/
theorem norm_sq_frameZ2 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    ‖frameZ2 D hD z‖ ^ 2 / ‖frameZ1 D hD‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [norm_frameZ1, one_pow, div_one, ← real_inner_self_eq_norm_sq, inner_frameZ2]

/-- Invariant identity $\|\hat z_2 - \hat z_1\|^2 / \|\hat z_1\|^2 = (z - 1)(\bar z - 1)$
(`\label{eqinvs}`, `gft2.tex:706`). -/
theorem norm_sq_frameZ2_sub_frameZ1 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    ‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2 / ‖frameZ1 D hD‖ ^ 2 =
      ((z - 1) * (starRingEnd ℂ z - 1)).re := by
  rw [norm_frameZ1, one_pow, div_one, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_frameZ2, inner_frameZ1, real_inner_comm,
    inner_frameZ1_frameZ2]
  simp; ring

/-- Frame rotation lemma (`\label{eqzdef}`, `\label{eqinvs}`, `gft2.tex:694--710`): for $2 \le D$,
any two vectors $z_1 \ne 0, z_2 \in \mathbb{R}^D$ satisfying the invariant relations
$\|z_2\|^2 / \|z_1\|^2 = z \bar z$ and $\|z_2 - z_1\|^2 / \|z_1\|^2 = (z - 1)(\bar z - 1)$
can be rotated by an orthogonal transformation $U \in O(D)$ into the canonical frame
$(U(\|z_1\|^{-1} z_1), U(\|z_1\|^{-1} z_2)) = (\hat z_1, \hat z_2(z))$. -/
theorem exists_orth_frame_of_invariants {D : ℕ} (hD : 2 ≤ D)
    {z₁ z₂ : EuclideanSpace ℝ (Fin D)} (hz₁ : z₁ ≠ 0) {z : ℂ}
    (h0 : ‖z₂‖ ^ 2 / ‖z₁‖ ^ 2 = (z * starRingEnd ℂ z).re)
    (h1 : ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 2 = ((z - 1) * (starRingEnd ℂ z - 1)).re) :
    ∃ U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D),
      U (‖z₁‖⁻¹ • z₁) = frameZ1 D hD ∧ U (‖z₁‖⁻¹ • z₂) = frameZ2 D hD z := by
  have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  let u₁ : EuclideanSpace ℝ (Fin D) := ‖z₁‖⁻¹ • z₁
  let u₂ : EuclideanSpace ℝ (Fin D) := ‖z₁‖⁻¹ • z₂
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
  have hu₂_sq : ‖u₂‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have hu2n : ‖u₂‖ ^ 2 = ‖z₂‖ ^ 2 / ‖z₁‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), mul_pow, inv_pow]; ring
    rw [hu2n, h0]; simp; ring
  have hu12_sq : ‖u₂ - u₁‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    have hu12n : ‖u₂ - u₁‖ ^ 2 = ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 2 := by
      rw [show u₂ - u₁ = ‖z₁‖⁻¹ • (z₂ - z₁) by simp [u₁, u₂, smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), mul_pow, inv_pow]; ring
    rw [hu12n, h1]; simp; ring
  have hinner12 : ⟪u₁, u₂⟫ = z.re := by
    have hexp : ‖u₂ - u₁‖ ^ 2 = ‖u₂‖ ^ 2 - 2 * ⟪u₁, u₂⟫ + ‖u₁‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm u₂ u₁]; ring
    rw [hu12_sq, hu₂_sq, hu₁, one_pow] at hexp; linarith
  have h1D : 1 ≤ D := by omega
  let e₀ : EuclideanSpace ℝ (Fin D) := frameZ1 D hD
  have he₀ : ‖e₀‖ = 1 := norm_frameZ1 D hD
  let U₁ := householderEquiv u₁ e₀
  have hU₁ : U₁ u₁ = e₀ := householderEquiv_apply u₁ e₀ hu₁ he₀
  let v := U₁ u₂
  have hv0 : v ⟨0, h1D⟩ = z.re := by
    have h1' : v ⟨0, h1D⟩ = ⟪e₀, v⟫ := by
      dsimp only [e₀]; rw [frameZ1_def, EuclideanSpace.inner_single_left]; simp
    have hiso := U₁.inner_map_map u₁ u₂
    rw [hU₁] at hiso
    exact h1'.trans (hiso.trans hinner12)
  have hvp_sq : ‖projPerp0 h1D v‖ ^ 2 = z.im ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_projPerp0, real_inner_self_eq_norm_sq,
      U₁.norm_map, hu₂_sq, hv0]; ring
  by_cases him : z.im = 0
  · refine ⟨U₁, hU₁, ?_⟩
    have hvp0 : projPerp0 h1D v = 0 := norm_eq_zero.mp (by
      have hsq0 : ‖projPerp0 h1D v‖ ^ 2 = 0 := by rw [hvp_sq, him, zero_pow two_ne_zero]
      exact sq_eq_zero_iff.mp hsq0)
    change v = frameZ2 D hD z
    rw [eq_single0_add_embPerp0 h1D v, hvp0, map_zero, add_zero, hv0,
      frameZ2_def, him, zero_smul, add_zero]
  · let e₀' : EuclideanSpace ℝ (Fin (D - 1)) := projPerp0 h1D (frameZ2 D hD Complex.I)
    have hI0 : frameZ2 D hD Complex.I ⟨0, h1D⟩ = 0 := by simp
    have hemb_e0' : embPerp0 h1D e₀' = frameZ2 D hD Complex.I := by
      conv_rhs =>
        rw [eq_single0_add_embPerp0 h1D (frameZ2 D hD Complex.I), hI0, zero_smul, zero_add]
    have he₀' : ‖e₀'‖ = 1 := by
      have h1' : ‖e₀'‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_embPerp0 h1D, hemb_e0', inner_frameZ2]
        simp
      nlinarith [norm_nonneg e₀']
    let w := z.im⁻¹ • projPerp0 h1D v
    have hw : ‖w‖ = 1 := by
      have hw_sq : ‖w‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hvp_sq,
          inv_mul_cancel₀ (pow_ne_zero 2 him)]
      nlinarith [norm_nonneg w]
    let V := householderEquiv w e₀'
    have hV : V w = e₀' := householderEquiv_apply w e₀' hw he₀'
    have hVp : V (projPerp0 h1D v) = z.im • e₀' := by
      have hproj : projPerp0 h1D v = z.im • w := by
        simp [w, smul_smul, mul_inv_cancel₀ him]
      rw [hproj, V.map_smul, hV]
    let U₂ := liftOrthPerp0 h1D V
    refine ⟨U₁.trans U₂, ?_, ?_⟩
    · change U₂ (U₁ u₁) = frameZ1 D hD
      rw [hU₁]; exact liftOrthPerp0_single0 h1D V
    · change U₂ v = frameZ2 D hD z
      conv_lhs => rw [eq_single0_add_embPerp0 h1D v, map_add, U₂.map_smul,
        liftOrthPerp0_single0 h1D V, liftOrthPerp0_embPerp0 h1D V, hVp, map_smul, hv0, hemb_e0']
      exact (frameZ2_eq_add_smul D hD z).symm

/-! ### Two-vector stabilizer invariance and multilinear helpers -/

/-- Invariance of a real spin tensor $T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$ under all
orthogonal transformations $U \in O(D)$ fixing both `u₁` and `u₂` (`gft2.tex:713--744`). -/
def IsTwoVecStabInvariant {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin D)) (T : (I → Fin D) → ℝ) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D),
    U u₁ = u₁ → U u₂ = u₂ →
    ∀ α : I → Fin D,
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α

theorem isTwoVecStabInvariant_def {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin D)) (T : (I → Fin D) → ℝ) :
    IsTwoVecStabInvariant u₁ u₂ T ↔
      ∀ U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D),
        U u₁ = u₁ → U u₂ = u₂ →
        ∀ α : I → Fin D,
          ∑ β : I → Fin D,
            (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α :=
  Iff.rfl

theorem multilinEval_stab2_orth {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin D)} {T : (I → Fin D) → ℝ}
    (hT : IsTwoVecStabInvariant u₁ u₂ T)
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (hU₁ : U u₁ = u₁) (hU₂ : U u₂ = u₂) (v : I → EuclideanSpace ℝ (Fin D)) :
    multilinEval T (fun i ↦ U (v i)) = multilinEval T v := by
  have hsym : ∀ μ ν : Fin D, U.symm (EuclideanSpace.single μ (1 : ℝ)) ν =
      U (EuclideanSpace.single ν (1 : ℝ)) μ := fun μ ν ↦ by
    have h1 : ⟪U.symm (EuclideanSpace.single μ (1 : ℝ)), EuclideanSpace.single ν (1 : ℝ)⟫ =
        U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := by
      rw [EuclideanSpace.inner_single_right]; simp
    have h2 : ⟪EuclideanSpace.single μ (1 : ℝ), U (EuclideanSpace.single ν (1 : ℝ))⟫ =
        U (EuclideanSpace.single ν (1 : ℝ)) μ := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hiso := U.inner_map_map (U.symm (EuclideanSpace.single μ (1 : ℝ)))
      (EuclideanSpace.single ν (1 : ℝ))
    rw [U.apply_symm_apply] at hiso
    exact h1.symm.trans (hiso.symm.trans h2)
  have he : ∀ (i : I) (μ : Fin D), (U (v i)) μ =
      ∑ ν : Fin D, v i ν * U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := fun i μ ↦ by
    have hv : v i = ∑ ν : Fin D, v i ν • EuclideanSpace.single ν (1 : ℝ) := by
      ext ρ; change (v i) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_lhs => rw [hv]
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) (U (∑ ν, _)) = _
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change (U (v i ν • EuclideanSpace.single ν (1 : ℝ))) μ = _
    rw [U.map_smul, PiLp.smul_apply, smul_eq_mul, ← hsym μ ν]
  simp_rw [multilinEval_def, he, Fintype.prod_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, mul_assoc]; rw [← Finset.mul_sum]; congr 1
  exact (isTwoVecStabInvariant_def u₁ u₂ T).mp hT U.symm
    ((U.symm_apply_eq).mpr hU₁.symm) ((U.symm_apply_eq).mpr hU₂.symm) β

theorem multilinEval_decomp_vec {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) (u₀ : EuclideanSpace ℝ (Fin D)) (v : I → EuclideanSpace ℝ (Fin D))
    (a : I → ℝ) (w : I → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, v i = a i • u₀ + w i) :
    multilinEval T v = ∑ S : Finset I, (∏ j ∈ S, a j) *
      multilinEval T (fun i ↦ if i ∈ S then u₀ else w i) := by
  have hprod : ∀ α : I → Fin D, (∏ i : I, v i (α i)) =
      ∏ i : I, (a i * u₀ (α i) + w i (α i)) := fun α ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [hv i]; rfl
  simp_rw [multilinEval_def, hprod, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hterm : (∏ i : I, (if i ∈ S then u₀ else w i) (α i)) =
      (∏ j ∈ S, u₀ (α j)) * ∏ j ∈ Finset.univ \ S, w j (α j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_left hj]
    · refine Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_sdiff.mp hj).2]
  rw [hterm, Finset.prod_mul_distrib]; ring

theorem multilinEval_sub_perp2 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 1 ≤ D) (T : (I → Fin D) → ℝ) (u₀ : EuclideanSpace ℝ (Fin D)) (S : Finset I)
    (subTS : ({j : I // j ∉ S} → Fin (D - 1)) → ℝ)
    (hsub : ∀ β, subTS β = multilinEval T fun i ↦ if hs : i ∈ S then u₀ else
      embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))
    (w : {j : I // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1))) :
    multilinEval T (fun i ↦ if hs : i ∈ S then u₀ else embPerp0 hD (w ⟨i, hs⟩)) =
      multilinEval subTS w := by
  let K := {j : I // j ∉ S}
  let eK : K ≃ ↑(Finset.univ \ S) :=
    ⟨fun k ↦ ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, k.2⟩⟩,
     fun k ↦ ⟨k.1, (Finset.mem_sdiff.mp k.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hexp : ∀ (k : K) (μ : Fin D), (embPerp0 hD (w k)) μ = ∑ ν : Fin (D - 1),
      w k ν * (embPerp0 hD (EuclideanSpace.single ν (1 : ℝ))) μ := fun k μ ↦ by
    have hw : w k = ∑ ν : Fin (D - 1), w k ν • EuclideanSpace.single ν (1 : ℝ) := by
      ext ρ; change (w k) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_lhs => rw [hw]
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) ((embPerp0 hD) (∑ ν, _)) = _
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change (embPerp0 hD (w k ν • EuclideanSpace.single ν (1 : ℝ))) μ = _
    rw [(embPerp0 hD).map_smul, PiLp.smul_apply, smul_eq_mul]
  have hprod_K : ∀ α : I → Fin D, (∏ i : I, (if hs : i ∈ S then u₀ else
      embPerp0 hD (w ⟨i, hs⟩)) (α i)) = ∑ β : K → Fin (D - 1),
      (∏ k : K, w k (β k)) * ∏ i : I, (if hs : i ∈ S then u₀ else
        embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i) := fun α ↦ by
    have hL_eq : (∏ i : I, (if hs : i ∈ S then u₀ else embPerp0 hD (w ⟨i, hs⟩)) (α i)) =
        ∏ i : I, if hi : i ∈ S then u₀ (α i) else embPerp0 hD (w ⟨i, hi⟩) (α i) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hL_eq]
    have hsplit_d : ∀ (f : ∀ i : I, i ∉ S → ℝ),
        (∏ i : I, if hi : i ∈ S then u₀ (α i) else f i hi) =
        (∏ j ∈ S, u₀ (α j)) * ∏ k : K, f k.1 k.2 := fun f ↦ by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]; congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ dite_eq_left hj
      · rw [← Finset.prod_coe_sort (Finset.univ \ S), ← eK.prod_comp]
        refine Finset.prod_congr rfl fun k _ ↦ dite_eq_right k.2
    rw [hsplit_d]
    have hK_w : (∏ k : K, (embPerp0 hD (w k)) (α k.1)) =
        ∑ β : K → Fin (D - 1), (∏ k : K, w k (β k)) *
          ∏ k : K, (embPerp0 hD (EuclideanSpace.single (β k) (1 : ℝ))) (α k.1) := by
      simp_rw [fun k ↦ hexp k (α k.1), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.prod_mul_distrib]
    rw [hK_w, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hR_eq : (∏ i : I, (if hs : i ∈ S then u₀ else
        embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i)) =
        ∏ i : I, if hs : i ∈ S then u₀ (α i) else
          (embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hR_eq, hsplit_d]; ring
  simp_rw [multilinEval_def, hprod_K, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hsub β, multilinEval_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring

theorem multilinEval_pairTensor1_eq {K : Type*} [Fintype K] [DecidableEq K] {D : ℕ}
    (u : EuclideanSpace ℝ (Fin D)) (π : PairPartition1 K) (w : K → EuclideanSpace ℝ (Fin D)) :
    let eK := Fintype.equivFin K
    let M := π.pair
    let P_half := Finset.univ.filter fun x : K ↦ eK x < eK (M x)
    let F_fix := Finset.univ.filter fun x : K ↦ M x = x
    multilinEval (pairTensor1 ℝ u π) w =
      (∏ p ∈ P_half, ⟪w p, w (M p)⟫) * ∏ q ∈ F_fix, ⟪w q, u⟫ := by
  intro eK M P_half F_fix
  have hM_inv : ∀ x, M (M x) = x := π.apply_apply
  have hmem_iff : ∀ x : K, x ∉ F_fix → (M x ∈ P_half ↔ x ∉ P_half) := fun x hxF ↦ by
    have hne : M x ≠ x := by simpa [F_fix] using hxF
    simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, hM_inv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hne (eK.injective heq)⟩
  have hdisj_PF : Disjoint P_half F_fix := by
    rw [Finset.disjoint_left]; intro x hxP hxF
    simp only [P_half, F_fix, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxF
    rw [hxF] at hxP; exact lt_irrefl _ hxP
  have hdisj_ImF : Disjoint (P_half.image M) F_fix := by
    rw [Finset.disjoint_left]; intro y hyIm hyF
    rcases Finset.mem_image.mp hyIm with ⟨x, hxP, rfl⟩
    simp only [P_half, F_fix, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hyF
    rw [hM_inv x] at hyF; rw [← hyF] at hxP; exact lt_irrefl _ hxP
  have hdisj_PIm : Disjoint P_half (P_half.image M) := by
    rw [Finset.disjoint_left]; intro y hyP hyIm
    rcases Finset.mem_image.mp hyIm with ⟨x, hxP, rfl⟩
    exact (hmem_iff x fun h ↦ Finset.disjoint_left.mp hdisj_PF hxP h).mp hyP hxP
  have hunion : P_half ∪ P_half.image M ∪ F_fix = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hxF : x ∈ F_fix
    · exact Or.inr hxF
    · by_cases hxP : x ∈ P_half
      · exact Or.inl (Or.inl hxP)
      · exact Or.inl (Or.inr ⟨M x, (hmem_iff x hxF).mpr hxP, hM_inv x⟩)
  let e_pair : {β : K → Fin D // ∀ x, β (M x) = β x} ≃ (P_half → Fin D) × (F_fix → Fin D) :=
    { toFun := fun β ↦ (fun p ↦ β.1 p.1, fun q ↦ β.1 q.1)
      invFun := fun ⟨gP, gF⟩ ↦ ⟨fun k ↦
        if hP : k ∈ P_half then gP ⟨k, hP⟩
        else if hF : k ∈ F_fix then gF ⟨k, hF⟩
        else gP ⟨M k, (hmem_iff k hF).mpr hP⟩, fun k ↦ by
          dsimp only
          by_cases hP : k ∈ P_half
          · have hxF : k ∉ F_fix := fun h ↦ Finset.disjoint_left.mp hdisj_PF hP h
            have hMP : M k ∉ P_half := fun h ↦ (hmem_iff k hxF).mp h hP
            have hMF : M k ∉ F_fix := fun h ↦ Finset.disjoint_left.mp hdisj_ImF
              (Finset.mem_image_of_mem _ hP) h
            rw [dite_eq_right hMP, dite_eq_right hMF, dite_eq_left hP]
            exact congrArg gP (Subtype.ext (hM_inv k))
          · by_cases hF : k ∈ F_fix
            · have hk : M k = k := (Finset.mem_filter.mp hF).2
              have hMP : M k ∉ P_half := fun h ↦ hP (hk ▸ h)
              have hMF : M k ∈ F_fix := by rw [hk]; exact hF
              rw [dite_eq_right hMP, dite_eq_left hMF, dite_eq_right hP, dite_eq_left hF]
              exact congrArg gF (Subtype.ext hk)
            · rw [dite_eq_left ((hmem_iff k hF).mpr hP), dite_eq_right hP, dite_eq_right hF]⟩
      left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (funext fun k ↦ by
        dsimp only
        by_cases hP : k ∈ P_half
        · rw [dite_eq_left hP]
        · by_cases hF : k ∈ F_fix
          · rw [dite_eq_right hP, dite_eq_left hF]
          · rw [dite_eq_right hP, dite_eq_right hF]; exact hβ k)
      right_inv := fun ⟨gP, gF⟩ ↦ Prod.ext
        (funext fun ⟨p, hp⟩ ↦ dite_eq_left hp)
        (funext fun ⟨q, hq⟩ ↦ by
          dsimp only; rw [dite_eq_right (fun h ↦ Finset.disjoint_left.mp hdisj_PF h hq),
            dite_eq_left hq]) }
  rw [multilinEval_def]; simp_rw [pairTensor1_def, pairTensor_eq_ite]
  have hsum_filt : (∑ β : K → Fin D, (∏ k : K, w k (β k)) *
      ((if ∀ x, β (π.pair x) = β x then (1 : ℝ) else 0) *
        ∏ x ∈ Finset.univ.filter (fun x ↦ π.pair x = x), u (β x))) =
      ∑ β ∈ Finset.univ.filter (fun β : K → Fin D ↦ ∀ x, β (M x) = β x),
        (∏ k : K, w k (β k)) * ∏ x ∈ F_fix, u (β x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change (∏ k : K, w k (β k)) *
      ((if ∀ x, β (M x) = β x then (1 : ℝ) else 0) * ∏ x ∈ F_fix, u (β x)) = _
    by_cases h : ∀ x, β (M x) = β x
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
  rw [hsum_filt]
  have hbij : (∑ β ∈ Finset.univ.filter (fun β : K → Fin D ↦ ∀ x, β (M x) = β x),
      (∏ k : K, w k (β k)) * ∏ x ∈ F_fix, u (β x)) =
      ∑ p : (P_half → Fin D) × (F_fix → Fin D),
        (∏ x : P_half, (w x.1 (p.1 x) * w (M x.1) (p.1 x))) *
          ∏ q : F_fix, (w q.1 (p.2 q) * u (p.2 q)) := by
    rw [← e_pair.sum_comp]; symm
    refine Finset.sum_bij (fun β _ ↦ β.1)
      (fun β _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun β hβ ↦ ⟨⟨β, (Finset.mem_filter.mp hβ).2⟩, Finset.mem_univ _, rfl⟩)
      fun β _ ↦ ?_
    have hsplit : (∏ k : K, w k (β.1 k)) =
        (∏ x ∈ P_half, w x (β.1 x) * w (M x) (β.1 (M x))) * ∏ q ∈ F_fix, w q (β.1 q) := by
      conv_lhs => rw [← hunion]
      rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_PF, hdisj_ImF⟩),
        Finset.prod_union hdisj_PIm,
        Finset.prod_image (fun x _ y _ h ↦ π.pair.injective h), ← Finset.prod_mul_distrib]
    change (∏ x : P_half, w x.1 (β.1 x.1) * w (M x.1) (β.1 x.1)) *
        (∏ q : F_fix, w q.1 (β.1 q.1) * u (β.1 q.1)) = _
    rw [hsplit]
    have hP : (∏ x ∈ P_half, w x (β.1 x) * w (M x) (β.1 (M x))) =
        ∏ x : P_half, w x.1 (β.1 x.1) * w (M x.1) (β.1 x.1) := by
      rw [← Finset.prod_coe_sort P_half]; refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [β.2 x.1]
    have hF : (∏ q ∈ F_fix, w q (β.1 q)) * (∏ q ∈ F_fix, u (β.1 q)) =
        ∏ q : F_fix, w q.1 (β.1 q.1) * u (β.1 q.1) := by
      rw [← Finset.prod_coe_sort F_fix, ← Finset.prod_coe_sort F_fix, ← Finset.prod_mul_distrib]
    rw [hP, ← hF]; ring
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1
  · rw [← Fintype.prod_sum (fun (x : P_half) (b : Fin D) ↦ w x.1 b * w (M x.1) b),
      Finset.prod_coe_sort P_half (fun x ↦ ∑ b : Fin D, w x b * w (M x) b)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · rw [← Fintype.prod_sum (fun (q : F_fix) (b : Fin D) ↦ w q.1 b * u b),
      Finset.prod_coe_sort F_fix (fun q ↦ ∑ b : Fin D, w q b * u b)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

end Papers.arxiv_2504_05850
end
