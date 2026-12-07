module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.DFELinearization
public import PaperLib.Analysis.ODE.Chetaev
public import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local Asymptotic Stability and Instability of Disease-Free Equilibria (Theorem 2.3)

General $C^1$ Hurwitz local asymptotic stability, Chetaev quadratic hyperbolic instability in
invariant subsets, and **Theorem 2.3** (`\label{thm:DFEStability}`) across all three DFE regimes
for Section 2 (`\label{sec:OurModel}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`),
formalized under standard Lean axioms.

## Main declarations

* `isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable`: $C^1$ Hurwitz stability.
* `not_isLyapunovStableIn_of_hasFDerivAt_isSpectrallyHyperbolic`,
  `not_isLyapunovStable_of_hasFDerivAt_isSpectrallyHyperbolic`: Chetaev hyperbolic instability.
* `dfeStability_part1`, `dfeStability_part2`, `dfeStability_part3`: **Theorem 2.3**
  (`\label{thm:DFEStability}`).

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 2
  (`\label{sec:OurModel}`), Theorem 2.3 (lines 284–290).
-/

public section

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. General $C^1$ Hurwitz Asymptotic Stability and Chetaev Hyperbolic Instability -/

/-- Any equilibrium of a Fréchet-differentiable vector field on a finite-dimensional real inner
product space whose linearization is Hurwitz stable is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {A : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖A‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  obtain ⟨c₂, hc₂, hub⟩ := hA.exists_abs_lyapunovBilinForm_le
  obtain ⟨r₀, hr₀, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let V : H → ℝ := fun y ↦ A.lyapunovQuadratic (y - x₀)
  let V' : H → H →L[ℝ] ℝ := fun y ↦
    Classical.choose (hA.exists_hasFDerivAt_lyapunovQuadratic (y - x₀))
  have hstab : ODE.IsLyapunovStable f x₀ := by
    refine ODE.isLyapunovStable_of_lyapunov_hasFDerivAt (V := V) (V' := V') hr₀ hf0
      (by simp only [V, sub_self, ContinuousLinearMap.lyapunovQuadratic_zero])
      (hA.continuous_lyapunovQuadratic.comp (continuous_id.sub continuous_const)).continuousAt
      (fun ε hε ↦ ⟨c₁ * ε ^ 2, mul_pos hc₁ (sq_pos_of_pos hε.1), fun y hy ↦ by
        simpa only [V, c₁, hy] using hA.le_lyapunovQuadratic (y - x₀)⟩) fun y hy ↦ ?_
    obtain ⟨hL, hL_eq⟩ := Classical.choose_spec (hA.exists_hasFDerivAt_lyapunovQuadratic (y - x₀))
    have hcomp : HasFDerivAt V (V' y) y := by
      simpa only [V, comp_def, id_eq, ContinuousLinearMap.comp_id] using
        hL.comp y ((hasFDerivAt_id y).sub_const x₀)
    refine ⟨hcomp, ?_⟩
    set u : H := y - x₀; set w : H := f y - A u
    have hw : ‖w‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, w, u] using hrem (Metric.mem_ball.mp hy)
    have hV' : V' y (f y) = -(‖u‖ ^ 2) + 2 * A.lyapunovBilinForm u w := by
      rw [hL_eq, show f y = A u + w by simp [w], hA.lyapunovBilinForm_add_right, mul_add,
        hA.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * A.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 := (le_abs_self (A.lyapunovBilinForm u w)).trans (hub u w)
      have h2 := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ c₂ * ‖u‖)).trans_eq
        (show c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 by field_simp [hc₂.ne'])
      linarith
    linarith [sq_nonneg ‖u‖]
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA
  refine ⟨hstab, δ, hδ, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      hdec x hx.continuousOn (fun _ hs ↦ hx.hasDerivWithinAt hs) hx0 t ht) ?_
  simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K).mul_const ‖x 0 - x₀‖

private lemma bilin_comp_bound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : F →L[ℝ] F} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hub : ∀ a b, |L.lyapunovBilinForm a b| ≤ c₂ * ‖a‖ * ‖b‖) (P : E →L[ℝ] F) (u w : E) :
    |2 * L.lyapunovBilinForm (P u) (P w)| ≤ 2 * c₂ * ‖P‖ ^ 2 * ‖u‖ * ‖w‖ := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |L.lyapunovBilinForm (P u) (P w)| ≤ 2 * (c₂ * ‖P u‖ * ‖P w‖) := by gcongr; exact hub _ _
    _ ≤ 2 * (c₂ * (‖P‖ * ‖u‖) * (‖P‖ * ‖w‖)) := by gcongr <;> exact P.le_opNorm _
    _ = 2 * c₂ * ‖P‖ ^ 2 * ‖u‖ * ‖w‖ := by ring

private noncomputable def splitProjL {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin k ↦ y (e.symm (Sum.inl i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def splitProjR {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin (m - k) ↦ y (e.symm (Sum.inr j))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem splitProjL_apply {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k))
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    (splitProjL e y).ofLp i = y.ofLp (e.symm (Sum.inl i)) := by rfl

private theorem splitProjR_apply {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k))
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin (m - k)) :
    (splitProjR e y).ofLp j = y.ofLp (e.symm (Sum.inr j)) := by rfl

private lemma splitProj_norm_sq {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ‖splitProjL e y‖ ^ 2 + ‖splitProjR e y‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← Equiv.sum_comp e.symm (fun a ↦ y.ofLp a ^ 2), Fintype.sum_sum_type]; rfl

private lemma exists_hyperbolic_projections {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : J.IsSpectrallyHyperbolic) :
    ∃ (k : ℕ) (π₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (π₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - k)))
      (L₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (L₂ : EuclideanSpace ℝ (Fin (m - k)) →L[ℝ] EuclideanSpace ℝ (Fin (m - k)))
      (C : ℝ), 0 < C ∧ L₁.IsHurwitzStable ∧ L₂.IsHurwitzStable ∧
      (∀ u, ‖u‖ ^ 2 ≤ C * (‖π₁ u‖ ^ 2 + ‖π₂ u‖ ^ 2)) ∧
      (∀ u, π₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) J u) = L₁ (π₁ u)) ∧
      (∀ u, π₂ (Matrix.toEuclideanCLM (𝕜 := ℝ) J u) = -(L₂ (π₂ u))) ∧
      (∀ (lam : ℝ) (v : EuclideanSpace ℝ (Fin m)), 0 < lam →
        Matrix.toEuclideanCLM (𝕜 := ℝ) J v = lam • v → π₁ v = 0) := by
  obtain ⟨k, e, B, B₁, B₂, _, hB_det, hblock, hB₁, hB₂⟩ := hJ.exists_blockDiagonal_similarity
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) J; let T_B := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  let T_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹
  let L₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) B₁; let L₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (-B₂)
  let π₁ := (splitProjL e).comp T_inv; let π₂ := (splitProjR e).comp T_inv
  have hinv (u) : T_B (T_inv u) = u :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hB_det u
  have hconj (y) : T_inv (A (T_B y)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) y := by
    rw [← hblock, map_mul, map_mul]; rfl
  have hπ₁ (u) : π₁ (A u) = L₁ (π₁ u) := by
    ext i; change (splitProjL e (T_inv (A u))).ofLp i = (L₁ (splitProjL e (T_inv u))).ofLp i
    conv_lhs => rw [← hinv u, hconj]
    rw [splitProjL_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    simp [Matrix.reindex_apply, Matrix.fromBlocks, splitProjL_apply]
  have hπ₂ (u) : π₂ (A u) = -(L₂ (π₂ u)) := by
    ext i; change (splitProjR e (T_inv (A u))).ofLp i = (-(L₂ (splitProjR e (T_inv u)))).ofLp i
    conv_lhs => rw [← hinv u, hconj]
    rw [splitProjR_apply, PiLp.neg_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.toEuclideanCLM_apply_apply, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    simp [Matrix.reindex_apply, Matrix.fromBlocks, splitProjR_apply]
  refine ⟨k, π₁, π₂, L₁, L₂, (‖T_B‖ + 1) ^ 2, by positivity,
    (Matrix.isHurwitzStable_toEuclideanCLM_iff B₁).mpr hB₁,
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (-B₂)).mpr hB₂, fun u ↦ ?_, hπ₁, hπ₂, ?_⟩
  · have h1 : ‖u‖ ≤ (‖T_B‖ + 1) * ‖T_inv u‖ := (congrArg norm (hinv u).symm).le.trans
      ((T_B.le_opNorm _).trans (by nlinarith [norm_nonneg (T_inv u)]))
    dsimp only [π₁, π₂]
    simpa only [mul_pow, splitProj_norm_sq e (T_inv u), ContinuousLinearMap.comp_apply] using
      pow_le_pow_left₀ (norm_nonneg u) h1 2
  · intro lam v hlam hAv; by_contra h0
    have hL₁v : L₁ (π₁ v) = lam • π₁ v := by rw [← hπ₁, show A v = lam • v from hAv, map_smul]
    let w : Fin k → ℂ := fun i ↦ ((π₁ v i : ℝ) : ℂ)
    have hw_ne : w ≠ 0 := fun hw0 ↦ h0 (by ext i; exact Complex.ofReal_eq_zero.mp (congrFun hw0 i))
    have hmv : (B₁.map (algebraMap ℝ ℂ)) *ᵥ w = (lam : ℂ) • w := by
      ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp i) hL₁v
      rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul] at hi
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.map_apply, Complex.coe_algebraMap, w]
      simpa [Complex.ofReal_sum] using congrArg Complex.ofReal hi
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hB₁
    have hre := hB₁ (lam : ℂ) w hw_ne hmv
    simp only [Complex.ofReal_re] at hre; linarith

/-- Chetaev quadratic instability in a set `S`: if a locally Lipschitz vector field on
`EuclideanSpace ℝ (Fin m)` vanishes at `x₀`, has a spectrally hyperbolic Jacobian `J`, and
admits a positive real eigenvector `v` accumulating on `S` along `x₀ + t • v`, then `x₀` is not
Lyapunov stable in `S`. -/
theorem not_isLyapunovStableIn_of_hasFDerivAt_isSpectrallyHyperbolic {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x₀ : EuclideanSpace ℝ (Fin m)}
    {J : Matrix (Fin m) (Fin m) ℝ}
    (hf_lip : LocallyLipschitzOn univ f) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hJ : J.IsSpectrallyHyperbolic)
    (hv_ray : ∃ lam : ℝ, 0 < lam ∧ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) J v = lam • v ∧
      ∀ δ : ℝ, 0 < δ → ∃ t ∈ Ioo 0 δ, x₀ + t • v ∈ S) :
    ¬ ODE.IsLyapunovStableIn f S x₀ := by
  obtain ⟨k, π₁, π₂, L₁, L₂, C_norm, hC_norm, hL₁, hL₂, hnorm_u, hπ₁, hπ₂, heig0⟩ :=
    exists_hyperbolic_projections hJ
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) J
  obtain ⟨c₂₁, hc₂₁, hub₁⟩ := hL₁.exists_abs_lyapunovBilinForm_le
  obtain ⟨c₂₂, hc₂₂, hub₂⟩ := hL₂.exists_abs_lyapunovBilinForm_le
  let M_rem : ℝ := 2 * (c₂₁ * ‖π₁‖ ^ 2 + c₂₂ * ‖π₂‖ ^ 2) + 1
  have hM_rem : 0 < M_rem := by positivity
  let ε_rem : ℝ := 1 / (2 * C_norm * M_rem)
  obtain ⟨r₁, hr₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : 0 < ε_rem))
  let r₀ : ℝ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let V : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ L₂.lyapunovQuadratic (π₂ (y - x₀)) - L₁.lyapunovQuadratic (π₁ (y - x₀))
  let V'₁ (u) := Classical.choose (hL₁.exists_hasFDerivAt_lyapunovQuadratic u)
  let V'₂ (u) := Classical.choose (hL₂.exists_hasFDerivAt_lyapunovQuadratic u)
  let V' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun y ↦ (V'₂ (π₂ (y - x₀))).comp π₂ - (V'₁ (π₁ (y - x₀))).comp π₁
  have hV_cont : ContinuousOn V (closedBall x₀ r₀) :=
    ((hL₂.continuous_lyapunovQuadratic.comp (π₂.continuous.comp
      (continuous_id.sub continuous_const))).sub (hL₁.continuous_lyapunovQuadratic.comp
        (π₁.continuous.comp (continuous_id.sub continuous_const)))).continuousOn
  have hV_deriv : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y := fun y _ _ ↦ by
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) y :=
      (hasFDerivAt_id y).sub_const x₀
    have h1 := (Classical.choose_spec
      (hL₁.exists_hasFDerivAt_lyapunovQuadratic (π₁ (y - x₀)))).1.comp y
        (π₁.hasFDerivAt.comp y hsub)
    have h2 := (Classical.choose_spec
      (hL₂.exists_hasFDerivAt_lyapunovQuadratic (π₂ (y - x₀)))).1.comp y
        (π₂.hasFDerivAt.comp y hsub)
    exact (h2.sub h1).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by simp [V', V'₁, V'₂])
  let C_up : ℝ := c₂₂ * (‖π₂‖ + 1) ^ 2 + 1; have hC_up : 0 < C_up := by positivity
  have hmargin : ∀ c > 0, ∃ η > 0, ∀ y ∈ closedBall x₀ r₀, c ≤ V y → η ≤ V' y (f y) := by
    intro c hc; refine ⟨(1 / (2 * C_norm)) * (c / C_up), by positivity, fun y hy hVy ↦ ?_⟩
    set u := y - x₀; set w := f y - A u
    have hw : ‖w‖ ≤ ε_rem * ‖u‖ := by
      simpa only [hf0, sub_zero, w, u] using
        hrem ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr₁))
    have hV'₁_eq := (Classical.choose_spec (hL₁.exists_hasFDerivAt_lyapunovQuadratic (π₁ u))).2
    have hV'₂_eq := (Classical.choose_spec (hL₂.exists_hasFDerivAt_lyapunovQuadratic (π₂ u))).2
    have hV'_eq : V' y (f y) = (‖π₂ u‖ ^ 2 + ‖π₁ u‖ ^ 2) +
        2 * L₂.lyapunovBilinForm (π₂ u) (π₂ w) - 2 * L₁.lyapunovBilinForm (π₁ u) (π₁ w) := by
      change V'₂ (π₂ u) (π₂ (f y)) - V'₁ (π₁ u) (π₁ (f y)) = _
      rw [hV'₂_eq, hV'₁_eq, show f y = A u + w by simp [w], map_add, map_add, hπ₁, hπ₂,
        hL₂.lyapunovBilinForm_add_right, hL₁.lyapunovBilinForm_add_right,
        ← neg_one_smul ℝ (L₂ (π₂ u)), ContinuousLinearMap.lyapunovBilinForm_smul_right]
      linarith [hL₂.two_mul_lyapunovBilinForm_apply (π₂ u),
        hL₁.two_mul_lyapunovBilinForm_apply (π₁ u)]
    have hb₁ := bilin_comp_bound hc₂₁.le hub₁ π₁ u w
    have hb₂ := bilin_comp_bound hc₂₂.le hub₂ π₂ u w
    have hrem_bd : |2 * L₂.lyapunovBilinForm (π₂ u) (π₂ w)| +
        |2 * L₁.lyapunovBilinForm (π₁ u) (π₁ w)| ≤ (1 / (2 * C_norm)) * ‖u‖ ^ 2 := by
      have h1 : (2 * c₂₂ * ‖π₂‖ ^ 2 + 2 * c₂₁ * ‖π₁‖ ^ 2) * ‖u‖ * ‖w‖ ≤
          M_rem * ‖u‖ * (ε_rem * ‖u‖) := by gcongr; dsimp [M_rem]; linarith
      have h2 : M_rem * ‖u‖ * (ε_rem * ‖u‖) = (1 / (2 * C_norm)) * ‖u‖ ^ 2 := by
        dsimp [ε_rem]; field_simp [hC_norm.ne', hM_rem.ne']
      linarith
    have hquad_low : (1 / C_norm) * ‖u‖ ^ 2 ≤ ‖π₂ u‖ ^ 2 + ‖π₁ u‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC_norm]; linarith [hnorm_u u]
    have hhalf : (1 / (2 * C_norm)) * ‖u‖ ^ 2 =
        (1 / C_norm) * ‖u‖ ^ 2 - (1 / (2 * C_norm)) * ‖u‖ ^ 2 := by ring
    have hV'_low : (1 / (2 * C_norm)) * ‖u‖ ^ 2 ≤ V' y (f y) := by
      linarith [hV'_eq, neg_le_abs (2 * L₂.lyapunovBilinForm (π₂ u) (π₂ w)),
        le_abs_self (2 * L₁.lyapunovBilinForm (π₁ u) (π₁ w)), hrem_bd, hquad_low, hhalf]
    have hV_up : V y ≤ C_up * ‖u‖ ^ 2 := by
      have h1 : L₂.lyapunovQuadratic (π₂ u) ≤ c₂₂ * ‖π₂ u‖ ^ 2 :=
        (le_abs_self _).trans ((hub₂ _ _).trans_eq (by ring))
      have h2 : ‖π₂ u‖ ≤ (‖π₂‖ + 1) * ‖u‖ := (π₂.le_opNorm u).trans (by nlinarith [norm_nonneg u])
      calc V y ≤ L₂.lyapunovQuadratic (π₂ u) := sub_le_self _ (L₁.lyapunovQuadratic_nonneg _)
        _ ≤ c₂₂ * ‖π₂ u‖ ^ 2 := h1
        _ ≤ c₂₂ * ((‖π₂‖ + 1) * ‖u‖) ^ 2 := by gcongr
        _ ≤ C_up * ‖u‖ ^ 2 := by dsimp [C_up]; nlinarith [sq_nonneg ‖u‖]
    have hu_sq : c / C_up ≤ ‖u‖ ^ 2 := (div_le_iff₀ hC_up).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hu_sq (by positivity)).trans hV'_low
  have haccum : ∀ δ > 0, ∃ y₀ ∈ ball x₀ δ ∩ S, 0 < V y₀ := by
    obtain ⟨lam, hlam, v, hv_ne, hAv, hray⟩ := hv_ray
    have hπ₁_v : π₁ v = 0 := heig0 lam v hlam hAv
    have hπ₂_v : π₂ v ≠ 0 := fun h2 ↦ hv_ne (norm_eq_zero.mp (by
      have hsq : ‖v‖ ^ 2 ≤ 0 := by simpa [hπ₁_v, h2] using hnorm_u v
      nlinarith [sq_nonneg ‖v‖, norm_nonneg v]))
    intro δ hδ; obtain ⟨t, ht, htS⟩ := hray (δ / (‖v‖ + 1)) (div_pos hδ (by positivity))
    refine ⟨x₀ + t • v, ⟨?_, htS⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      calc t * ‖v‖ < (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
            mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht.2 (by linarith) ht.1.le (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
    · have h1 : π₁ (x₀ + t • v - x₀) = 0 := by rw [add_sub_cancel_left, map_smul, hπ₁_v, smul_zero]
      have h2 : 0 < ‖π₂ (x₀ + t • v - x₀)‖ := by
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_pos ht.1 (norm_pos_iff.mpr hπ₂_v)
      have hV_y : V (x₀ + t • v) = L₂.lyapunovQuadratic (π₂ (x₀ + t • v - x₀)) := by
        dsimp only [V]; rw [h1, L₁.lyapunovQuadratic_zero, sub_zero]
      rw [hV_y]
      exact lt_of_lt_of_le (mul_pos (by positivity : 0 < 1 / (2 * (‖L₂‖ + 1))) (sq_pos_of_pos h2))
        (hL₂.le_lyapunovQuadratic _)
  exact ODE.not_isLyapunovStableIn_of_chetaev_margin isOpen_univ hr₀ (subset_univ _) hf_lip
    hV_cont hV_deriv hmargin haccum

/-- Unconstrained Chetaev instability for a spectrally hyperbolic equilibrium with a positive real
eigenvalue. -/
theorem not_isLyapunovStable_of_hasFDerivAt_isSpectrallyHyperbolic {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin m)}
    {J : Matrix (Fin m) (Fin m) ℝ}
    (hf_lip : LocallyLipschitzOn univ f) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hJ : J.IsSpectrallyHyperbolic)
    (heig : ∃ lam : ℝ, 0 < lam ∧ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) J v = lam • v) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  rw [← ODE.isLyapunovStableIn_univ_iff]; obtain ⟨lam, hlam, v, hv_ne, hAv⟩ := heig
  exact not_isLyapunovStableIn_of_hasFDerivAt_isSpectrallyHyperbolic hf_lip hf0 hfderiv hJ
    ⟨lam, hlam, v, hv_ne, hAv, fun δ hδ ↦ ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, mem_univ _⟩⟩

/-! ### 2. Theorem 2.3 (`\label{thm:DFEStability}`): Stability of the Disease-Free Equilibria -/

private lemma dfeStability_of_behav_hurwitz {b δ β γ ξ μStar α η μ ν s sStar : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hξ : ξ ≤ 1) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar)
    (heq : autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν (dfeState s sStar) = 0)
    (hB : (dfeBehavMatrix δ μStar μ ν s sStar).IsHurwitzStable) :
    (reprodRatio β γ δ μStar α η μ ν s sStar < 1 →
      ODE.IsLocallyAsymptoticallyStable
        (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν) (dfeState s sStar)) ∧
    (1 < reprodRatio β γ δ μStar α η μ ν s sStar →
      ¬ ODE.IsLyapunovStableIn (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
          (ODE.nonnegOrthant (Fin 6)) (dfeState s sStar) ∧
        ¬ ODE.IsLyapunovStable (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
          (dfeState s sStar)) := by
  refine ⟨fun hR ↦ isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable heq
    (hasFDerivAt_autonomousBehavioralSIRDrift_dfeState b δ β γ ξ μStar α η μ ν s sStar)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_dfeJacobianMatrix_iff hβ hγ hδ hα hη hμ hν hs hsStar hB).mpr hR)),
    fun hR ↦ ?_⟩
  have hf_lip : LocallyLipschitzOn univ (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν) :=
    (contDiff_autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν
      (n := 1)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨lam, hlam, v, hv_ne, hJv, hv_nn, hv0_0, hv3_0⟩ :=
    exists_pos_eigenpair_dfeJacobianMatrix hβ hγ hδ hα hη hμ hν hs hsStar hB hR
  have hs0_eq : s = 0 → ν = 0 := fun hs0 ↦ by
    obtain ⟨hc0, hc3⟩ := autonomousBehavioralSIRDrift_dfeState_eq_zero_iff.mp heq
    simp only [hs0, mul_zero, zero_mul, sub_zero, add_zero] at hc0 hc3
    have hνs : ν * sStar = 0 := by
      linarith [mul_nonneg hν hsStar, mul_nonneg (sub_nonneg.mpr hξ) hb.le]
    exact (mul_eq_zero.mp hνs).resolve_right fun h0 ↦ by
      simp only [h0, mul_zero, sub_zero] at hc0 hc3; linarith
  have hinstab : ¬ ODE.IsLyapunovStableIn
      (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
      (ODE.nonnegOrthant (Fin 6)) (dfeState s sStar) := by
    refine not_isLyapunovStableIn_of_hasFDerivAt_isSpectrallyHyperbolic hf_lip heq
      (hasFDerivAt_autonomousBehavioralSIRDrift_dfeState b δ β γ ξ μStar α η μ ν s sStar)
      (isSpectrallyHyperbolic_dfeJacobianMatrix hγ hδ hη hμ hν hsStar hB hR)
      ⟨lam, hlam, v, hv_ne, hJv, fun δ₀ hδ₀ ↦ ?_⟩
    let t₁ : ℝ := if 0 < s then s / (|v 0| + 1) else 1
    let t₂ : ℝ := if 0 < sStar then sStar / (|v 3| + 1) else 1
    have ht₁ : 0 < t₁ := by dsimp [t₁]; split_ifs <;> positivity
    have ht₂ : 0 < t₂ := by dsimp [t₂]; split_ifs <;> positivity
    let t₀ : ℝ := min (δ₀ / 2) (min t₁ t₂)
    have ht₀ : 0 < t₀ := lt_min (half_pos hδ₀) (lt_min ht₁ ht₂)
    have ht0_1 : t₀ ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
    have ht0_2 : t₀ ≤ t₂ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨t₀, ⟨ht₀, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩, ?_⟩
    have hcoord {a c : ℝ} (ha : 0 ≤ a) (ha0 : a = 0 → c = 0)
        (ht_le : 0 < a → t₀ ≤ a / (|c| + 1)) : 0 ≤ a + t₀ * c := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [ha0 rfl, mul_zero, add_zero]
      · have hm := mul_le_mul_of_nonneg_right (ht_le ha_pos) (abs_nonneg c)
        have hdiv : a / (|c| + 1) * |c| ≤ a := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le c) ht₀.le]
    rw [ODE.mem_nonnegOrthant_iff]; intro j
    change 0 ≤ dfeState s sStar j + t₀ * v j
    fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk, dfeState_apply_0, dfeState_apply_1,
      dfeState_apply_2, dfeState_apply_3, dfeState_apply_4, dfeState_apply_5]
    · exact hcoord hs (fun hs0 ↦ hv0_0 hs0 (hs0_eq hs0))
        fun hs_pos ↦ by simpa [t₁, hs_pos] using ht0_1
    · exact add_nonneg le_rfl (mul_nonneg ht₀.le (hv_nn 1 (by decide) (by decide)))
    · exact add_nonneg le_rfl (mul_nonneg ht₀.le (hv_nn 2 (by decide) (by decide)))
    · exact hcoord hsStar hv3_0 fun hsStar_pos ↦ by simpa [t₂, hsStar_pos] using ht0_2
    · exact add_nonneg le_rfl (mul_nonneg ht₀.le (hv_nn 4 (by decide) (by decide)))
    · exact add_nonneg le_rfl (mul_nonneg ht₀.le (hv_nn 5 (by decide) (by decide)))
  exact ⟨hinstab, ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (dfeState_mem_nonnegOrthant_iff.mpr ⟨hs, hsStar⟩) hinstab⟩

/-- **Theorem 2.3(i)** (`\label{thm:DFEStability}`): when $\xi = 0$ and
$(b / \delta)(\mu^* - \mu)/(\nu + \delta) < 1$, $(s_1, s_1^*) = (b / \delta, 0)$ is locally
asymptotically stable if $\mathscr{R}_0(s_1, 0) < 1$ and unstable if $\mathscr{R}_0(s_1, 0) > 1$. -/
theorem dfeStability_part1 {b δ β γ μStar α η μ ν : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hbehav : (b / δ) * ((μStar - μ) / (ν + δ)) < 1) :
    (reprodRatio β γ δ μStar α η μ ν (dfe1Susceptible b δ) 0 < 1 →
      ODE.IsLocallyAsymptoticallyStable (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
        (dfeState (dfe1Susceptible b δ) 0)) ∧
    (1 < reprodRatio β γ δ μStar α η μ ν (dfe1Susceptible b δ) 0 →
      ¬ ODE.IsLyapunovStableIn (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
          (ODE.nonnegOrthant (Fin 6)) (dfeState (dfe1Susceptible b δ) 0) ∧
        ¬ ODE.IsLyapunovStable (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
          (dfeState (dfe1Susceptible b δ) 0)) :=
  dfeStability_of_behav_hurwitz hb hβ hγ hδ hα hη hμ hν zero_le_one
    (dfe1Susceptible_def b δ ▸ div_nonneg hb.le hδ.le) le_rfl
    (autonomousBehavioralSIRDrift_dfe1_eq_zero hδ.ne')
    (isHurwitzStable_dfeBehavMatrix_dfe1 hδ hν hbehav)

/-- **Theorem 2.3(ii)** (`\label{thm:DFEStability}`): when $\xi = 0$ and
$(b / \delta)(\mu^* - \mu)/(\nu + \delta) > 1$, $(s_2, s_2^*)$ is locally asymptotically stable
for $\mathscr{R}_0(s_2, s_2^*) < 1$ and unstable for $\mathscr{R}_0(s_2, s_2^*) > 1$. -/
theorem dfeStability_part2 {b δ β γ μStar α η μ ν : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hbehav : 1 < (b / δ) * ((μStar - μ) / (ν + δ))) :
    (reprodRatio β γ δ μStar α η μ ν (dfe2Compliant δ μStar μ ν)
        (dfe2Noncompliant b δ μStar μ ν) < 1 →
      ODE.IsLocallyAsymptoticallyStable (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
        (dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν))) ∧
    (1 < reprodRatio β γ δ μStar α η μ ν (dfe2Compliant δ μStar μ ν)
        (dfe2Noncompliant b δ μStar μ ν) →
      ¬ ODE.IsLyapunovStableIn (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
          (ODE.nonnegOrthant (Fin 6))
          (dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν)) ∧
        ¬ ODE.IsLyapunovStable (autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν)
          (dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν))) := by
  have hμ_lt : μ < μStar := hμ.eq_or_lt.resolve_left fun h ↦ by
    subst h; simp only [sub_self, zero_div, mul_zero] at hbehav; linarith
  have hs : 0 ≤ dfe2Compliant δ μStar μ ν := by
    rw [dfe2Compliant_def]; exact div_nonneg (by linarith) (sub_pos.mpr hμ_lt).le
  have hsStar := ((behavioralSIS_threshold_iff hδ hν hμ_lt).mpr hbehav).le
  exact dfeStability_of_behav_hurwitz hb hβ hγ hδ hα hη hμ hν zero_le_one hs hsStar
    (autonomousBehavioralSIRDrift_dfe2_eq_zero hδ.ne' hμ_lt)
    (isHurwitzStable_dfeBehavMatrix_dfe2 hδ hν hμ hbehav)

/-- **Theorem 2.3(iii)** (`\label{thm:DFEStability}`): when $\xi \in (0, 1]$, the unique
nonnegative equilibrium $(s_3, s_3^*)$ is locally asymptotically stable for
$\mathscr{R}_0(s_3, s_3^*) < 1$ and unstable for $\mathscr{R}_0(s_3, s_3^*) > 1$. -/
theorem dfeStability_part3 {b δ β γ ξ μStar α η μ ν : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hξ : ξ ∈ Ioc 0 1) :
    (reprodRatio β γ δ μStar α η μ ν (dfe3Compliant b δ μStar μ ν ξ)
        (dfe3Noncompliant b δ μStar μ ν ξ) < 1 →
      ODE.IsLocallyAsymptoticallyStable (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
        (dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ))) ∧
    (1 < reprodRatio β γ δ μStar α η μ ν (dfe3Compliant b δ μStar μ ν ξ)
        (dfe3Noncompliant b δ μStar μ ν ξ) →
      ¬ ODE.IsLyapunovStableIn (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
          (ODE.nonnegOrthant (Fin 6))
          (dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ)) ∧
        ¬ ODE.IsLyapunovStable (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
          (dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ))) :=
  dfeStability_of_behav_hurwitz hb hβ hγ hδ hα hη hμ hν hξ.2
    (dfe3Compliant_nonneg hb.le hδ hν hμ ⟨hξ.1.le, hξ.2⟩)
    (dfe3Noncompliant_nonneg hb.le hδ hν hμ hξ.1.le)
    (autonomousBehavioralSIRDrift_dfe3_eq_zero hb.le hδ hν hμ hξ.1.le)
    (isHurwitzStable_dfeBehavMatrix_dfe3 hb hδ hν hμ hξ.1)

end Papers.arxiv_2509_09075
