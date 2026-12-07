module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation

/-!
# Martingale Difference Array CLT and Non-Row-Nested Counterexample (`arXiv:2504.03560`)

This module formalizes the deterministic-variance martingale difference array central limit theorem
and constructs an explicit counterexample showing that the random-variance Lindeberg CLT fails
without row-to-row filtration nesting, for *Stochastic Optimization with Optimal Importance
Sampling* (`arXiv:2504.03560v3`), under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

/-! ### Martingale Difference Array CLT and Non-Row-Nested Counterexample -/

/-- **Deterministic-variance martingale difference array central limit theorem**: if `Y` satisfies
the conditional Lindeberg condition and `rowPredictableQuadVar Y ℱ k (fun _ ↦ P) n` converges in
`P`-probability to `ηSq : ℝ≥0`, then row sums converge in distribution to `gaussianReal 0 ηSq`. -/
theorem martingale_array_clt_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → Filtration ℕ mΩ} {k : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    {ηSq : ℝ≥0} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hY : ProbabilityTheory.IsMartingaleDiffArray Y ℱ k (fun _ ↦ P))
    (hL : ProbabilityTheory.IsCondLindebergArray Y ℱ k (fun _ ↦ P))
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real
      {ω | ε ≤ |ProbabilityTheory.rowPredictableQuadVar Y ℱ k (fun _ ↦ P) n ω - (ηSq : ℝ)|})
      atTop (𝓝 0))
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ηSq) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), Y n j ω) atTop Z (fun _ ↦ P) P' ∧
      ∀ t : ℝ, charFun (P'.map Z) t = Complex.exp (-((ηSq : ℝ) * (t : ℂ) ^ 2 / 2)) := by
  refine ⟨hY.tendstoInDistribution_sum_of_condLindeberg hV hL hZ, fun t ↦ ?_⟩
  rw [hZ.map_eq, ProbabilityTheory.charFun_gaussianReal]; congr 1; simp

private noncomputable def householderSpec (m : ℕ) (hm : 2 ≤ m) :
    { R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) //
      Function.Involutive R ∧ ∀ x, (√(m : ℝ))⁻¹ * ∑ i : Fin m, R x i = x ⟨0, by omega⟩ } := by
  let i0 : Fin m := ⟨0, by omega⟩; let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i0 1
  let um : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (√(m : ℝ))⁻¹)
  let v := e0 - um; have hm_pos : (0 : ℝ) < m := by positivity
  have hv : v ≠ 0 := fun h ↦ by
    have h1 : v ⟨1, by omega⟩ = 0 := by rw [h]; simp
    have h0 : e0 ⟨1, by omega⟩ = 0 := by
      simp [e0, EuclideanSpace.single, show (⟨1, by omega⟩ : Fin m) ≠ i0 from
        fun h' ↦ Nat.one_ne_zero (congrArg Fin.val h')]
    dsimp only [v] at h1; rw [PiLp.sub_apply, h0, zero_sub, neg_eq_zero] at h1
    exact inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne' h1
  have hnv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ x - (2 / ‖v‖ ^ 2 * ⟪v, x⟫) • v
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
  have hinv : Function.Involutive f := fun x ↦ by
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ⟪v, x - (2 / ‖v‖ ^ 2 * ⟪v, x⟫) • v⟫ = -⟪v, x⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnv2]; ring
    rw [h1, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        dsimp only [LinearEquiv.coe_ofInvolutive, f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_comm x v]; field_simp [hnv2]; ring }
  refine ⟨R, hinv, fun x ↦ ?_⟩
  have he0_sq : ‖e0‖ ^ 2 = 1 := by simp [e0]
  have hum_sq : ‖um‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [um, inv_pow, Real.sq_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  have hve0 : 2 / ‖v‖ ^ 2 * ⟪v, e0⟫ = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hnv2]
    dsimp only [v]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, he0_sq, hum_sq,
      real_inner_comm]; ring
  have hRe0 : R e0 = um := by
    ext j; change (e0 - (2 / ‖v‖ ^ 2 * ⟪v, e0⟫) • v) j = um j; rw [hve0, one_smul]; simp [v]
  calc (√(m : ℝ))⁻¹ * ∑ i : Fin m, R x i = ⟪R x, um⟫ := by
        rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [um]
    _ = ⟪x, e0⟫ := by rw [← hRe0, R.inner_map_map]
    _ = x i0 := by simp [e0, EuclideanSpace.inner_single_right]

private noncomputable def ceRowCoord (m : ℕ) (hm : 2 ≤ m) (j : Fin (2 * m)) (ω : ℕ → ℝ) : ℝ :=
  if hj : j.1 < m then
    ((householderSpec m hm).1 (WithLp.toLp 2 fun r : Fin m ↦ ω (2 * r.1))) ⟨j.1, hj⟩
  else
    ((householderSpec m hm).1 (WithLp.toLp 2 fun r : Fin m ↦ ω (2 * r.1 + 1))) ⟨j.1 - m, by omega⟩

private lemma map_ceRow_and_iIndepFun (m : ℕ) (hm : 2 ≤ m) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1
    (∀ j, Measurable (ceRowCoord m hm j)) ∧
    (∀ j, P.map (ceRowCoord m hm j) = ProbabilityTheory.gaussianReal 0 1) ∧
    ProbabilityTheory.iIndepFun (ceRowCoord m hm) P := by
  intro P; let γ₁ := ProbabilityTheory.gaussianReal 0 1; let R := (householderSpec m hm).1
  have hR_inv : Function.Involutive R := (householderSpec m hm).2.1
  let eLp : (Fin (2 * m) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (2 * m)) := MeasurableEquiv.toLp 2 _
  let f : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin (2 * m) ↦
        if hi : i.1 < m then (R (WithLp.toLp 2 fun r : Fin m ↦ z ⟨r.1, by omega⟩)) ⟨i.1, hi⟩
        else (R (WithLp.toLp 2 fun r : Fin m ↦ z ⟨m + r.1, by omega⟩)) ⟨i.1 - m, by omega⟩
      map_add' := fun x y ↦ by
        ext i; dsimp only [PiLp.toLp_apply, PiLp.add_apply]
        have h0 : (WithLp.toLp 2 fun r : Fin m ↦ x ⟨r.1, by omega⟩ + y ⟨r.1, by omega⟩) =
            (WithLp.toLp 2 fun r : Fin m ↦ x ⟨r.1, by omega⟩) +
            WithLp.toLp 2 fun r : Fin m ↦ y ⟨r.1, by omega⟩ := rfl
        have h1 : (WithLp.toLp 2 fun r : Fin m ↦ x ⟨m + r.1, by omega⟩ + y ⟨m + r.1, by omega⟩) =
            (WithLp.toLp 2 fun r : Fin m ↦ x ⟨m + r.1, by omega⟩) +
            WithLp.toLp 2 fun r : Fin m ↦ y ⟨m + r.1, by omega⟩ := rfl
        split_ifs <;> [rw [h0, map_add]; rw [h1, map_add]] <;> rfl
      map_smul' := fun c x ↦ by
        ext i; dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply]
        have h0 : (WithLp.toLp 2 fun r : Fin m ↦ c • x ⟨r.1, by omega⟩) =
            c • WithLp.toLp 2 fun r : Fin m ↦ x ⟨r.1, by omega⟩ := rfl
        have h1 : (WithLp.toLp 2 fun r : Fin m ↦ c • x ⟨m + r.1, by omega⟩) =
            c • WithLp.toLp 2 fun r : Fin m ↦ x ⟨m + r.1, by omega⟩ := rfl
        split_ifs <;> [rw [h0, map_smul]; rw [h1, map_smul]] <;> rfl }
  have hinv_f : Function.Involutive f := fun z ↦ by
    ext i; dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    have hl : (WithLp.toLp 2 fun r : Fin m ↦
        if hr : r.1 < m then (R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨q.1, by omega⟩)) ⟨r.1, hr⟩
        else (R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨m + q.1, by omega⟩)) ⟨r.1 - m, by omega⟩) =
        R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨q.1, by omega⟩) := by ext r; simp [r.2]
    have hr : (WithLp.toLp 2 fun r : Fin m ↦
        if hm : m + r.1 < m then
          (R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨q.1, by omega⟩)) ⟨m + r.1, hm⟩
        else (R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨m + q.1, by omega⟩)) ⟨m + r.1 - m, by omega⟩) =
        R (WithLp.toLp 2 fun q : Fin m ↦ z ⟨m + q.1, by omega⟩) := by
      ext r; simp [show ¬ m + r.1 < m by omega]
    split_ifs with hi
    · rw [hl, hR_inv]
    · rw [hr, hR_inv]; simp [show m + (i.1 - m) = i.1 by omega]
  let B : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv_f
      norm_map' := fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        let z0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r ↦ z ⟨r.1, by omega⟩
        let z1 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r ↦ z ⟨m + r.1, by omega⟩
        let e1 : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
          ⟨fun | .inl r => ⟨r.1, by omega⟩ | .inr r => ⟨m + r.1, by omega⟩,
           fun i ↦ if hi : i.1 < m then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - m, by omega⟩,
           fun | .inl r => by simp [r.2] | .inr r => by simp [show ¬ m + r.1 < m by omega],
           fun i ↦ by
             by_cases hi : i.1 < m
             · simp [hi]
             · simp [hi, Fin.ext_iff]; omega⟩
        have hlhs : ‖f z‖ ^ 2 = ‖R z0‖ ^ 2 + ‖R z1‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, ← e1.sum_comp, Fintype.sum_sum_type,
            EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; congr 1
          · exact Finset.sum_congr rfl fun r _ ↦ by
              change (f z (e1 (.inl r))) ^ 2 = _
              dsimp only [f, e1, LinearMap.coe_mk, AddHom.coe_mk]; simp [r.2, z0]
          · exact Finset.sum_congr rfl fun r _ ↦ by
              change (f z (e1 (.inr r))) ^ 2 = _
              dsimp only [f, e1, LinearMap.coe_mk, AddHom.coe_mk]
              simp [show ¬ m + r.1 < m by omega, z1]
        have hrhs : ‖z‖ ^ 2 = ‖z0‖ ^ 2 + ‖z1‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, ← e1.sum_comp, Fintype.sum_sum_type,
            EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          congr 1
        change ‖f z‖ ^ 2 = ‖z‖ ^ 2; rw [hlhs, hrhs, R.norm_map, R.norm_map] }
  let idx (k : Fin (2 * m)) : ℕ := if k.1 < m then 2 * k.1 else 2 * (k.1 - m) + 1
  have hidx_inj : Function.Injective idx := fun a b h ↦ by
    dsimp only [idx] at h; split_ifs at h <;> exact Fin.ext (by omega)
  let proj : (ℕ → ℝ) → (Fin (2 * m) → ℝ) := fun ω k ↦ ω (idx k)
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (idx k)
  have hproj_map : P.map proj = Measure.pi fun _ : Fin (2 * m) ↦ γ₁ := by
    have hV_ind : ProbabilityTheory.iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω (idx k)) P :=
      (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ γ₁) (X := fun _ (x : ℝ) ↦ x)
        fun _ ↦ measurable_id).precomp hidx_inj
    have h_eval (k : Fin (2 * m)) : P.map (fun ω : ℕ → ℝ ↦ ω (idx k)) = γ₁ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ γ₁) (idx k)
    rw [show proj = fun ω k ↦ ω (idx k) from rfl,
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun k ↦
        (measurable_pi_apply (idx k)).aemeasurable).mp hV_ind]
    simp_rw [h_eval]
  let rowVec : (ℕ → ℝ) → (Fin (2 * m) → ℝ) := ⇑eLp.symm ∘ ⇑B ∘ ⇑eLp ∘ proj
  have hrv_meas : Measurable rowVec := eLp.symm.measurable.comp
    (B.continuous.measurable.comp (eLp.measurable.comp hproj_meas))
  have hrv_eq (ω : ℕ → ℝ) (j : Fin (2 * m)) : rowVec ω j = ceRowCoord m hm j ω := by
    have h0 : (WithLp.toLp 2 fun r : Fin m ↦ (eLp (proj ω)) ⟨r.1, by omega⟩) =
        WithLp.toLp 2 fun r : Fin m ↦ ω (2 * r.1) := by
      ext r; dsimp only [eLp, proj, idx]; simp [r.2]
    have h1 : (WithLp.toLp 2 fun r : Fin m ↦ (eLp (proj ω)) ⟨m + r.1, by omega⟩) =
        WithLp.toLp 2 fun r : Fin m ↦ ω (2 * r.1 + 1) := by
      ext r; dsimp only [eLp, proj, idx]; simp [show ¬ m + r.1 < m by omega]
    change (if hj : j.1 < m then
        (R (WithLp.toLp 2 fun r : Fin m ↦ (eLp (proj ω)) ⟨r.1, by omega⟩)) ⟨j.1, hj⟩
      else (R (WithLp.toLp 2 fun r : Fin m ↦ (eLp (proj ω)) ⟨m + r.1, by omega⟩))
        ⟨j.1 - m, by omega⟩) = _
    rw [h0, h1]; rfl
  have hmeas (j : Fin (2 * m)) : Measurable (ceRowCoord m hm j) := by
    rw [show ceRowCoord m hm j = (fun v : Fin (2 * m) → ℝ ↦ v j) ∘ rowVec from
      funext fun ω ↦ (hrv_eq ω j).symm]
    exact (measurable_pi_apply j).comp hrv_meas
  have hrv_map : P.map rowVec = Measure.pi fun _ : Fin (2 * m) ↦ γ₁ := by
    dsimp only [rowVec]
    rw [← Measure.map_map eLp.symm.measurable (B.continuous.measurable.comp
        (eLp.measurable.comp hproj_meas)),
      ← Measure.map_map B.continuous.measurable (eLp.measurable.comp hproj_meas),
      ← Measure.map_map eLp.measurable hproj_meas, hproj_map]
    have hstd : (Measure.pi fun _ : Fin (2 * m) ↦ γ₁).map eLp =
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * m))) :=
      ProbabilityTheory.map_pi_eq_stdGaussian
    rw [hstd, ProbabilityTheory.stdGaussian_map B, ← hstd,
      Measure.map_map eLp.symm.measurable eLp.measurable]; simp
  have hmarg (j : Fin (2 * m)) : P.map (ceRowCoord m hm j) = γ₁ := by
    rw [show ceRowCoord m hm j = (fun v : Fin (2 * m) → ℝ ↦ v j) ∘ rowVec from
      funext fun ω ↦ (hrv_eq ω j).symm, ← Measure.map_map (measurable_pi_apply j) hrv_meas, hrv_map]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * m) ↦ γ₁) j).map_eq
  refine ⟨hmeas, hmarg,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hmeas j).aemeasurable).mpr ?_⟩
  rw [show (fun (ω : ℕ → ℝ) j ↦ ceRowCoord m hm j ω) = rowVec from
    funext fun ω ↦ funext fun j ↦ (hrv_eq ω j).symm, hrv_map]
  simp_rw [hmarg]

/-- **Counterexample for random `ηSq` without row-to-row filtration nesting**: on the canonical
standard Gaussian sequence space `(ℕ → ℝ, infinitePi (gaussianReal 0 1))`, there exist a
martingale difference array `Y`, row filtrations `ℱ` (nested within each row, `ℱ n i ≤ ℱ n (i+1)`,
but not nested across rows), strictly increasing row lengths `k n = 2 * (n + 2) → ∞`, and a
bounded nonnegative random variable `ηSq` such that `Y` satisfies the conditional Lindeberg
condition and `rowPredictableQuadVar Y ℱ k (fun _ ↦ P) n =ᵐ[P] ηSq` for every `n`, yet the row
sums do not converge in distribution to any Gaussian mixture with characteristic function
`t ↦ ∫ ω, exp(-ηSq ω * t^2 / 2) ∂P`. -/
theorem exists_non_row_nested_martingale_array_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1)
    ∃ (Y : ℕ → ℕ → (ℕ → ℝ) → ℝ) (ℱ : ℕ → Filtration ℕ inferInstance)
      (k : ℕ → ℕ) (ηSq : (ℕ → ℝ) → ℝ),
      StrictMono k ∧ Tendsto k atTop atTop ∧ (∀ ω, 0 ≤ ηSq ω ∧ ηSq ω ≤ 2) ∧
      ProbabilityTheory.IsMartingaleDiffArray Y ℱ k (fun _ ↦ P) ∧
      ProbabilityTheory.IsCondLindebergArray Y ℱ k (fun _ ↦ P) ∧
      (∀ n, ProbabilityTheory.rowPredictableQuadVar Y ℱ k (fun _ ↦ P) n =ᵐ[P] ηSq) ∧
      ¬ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (Z : Ω' → ℝ),
          (∀ t : ℝ, charFun (P'.map Z) t =
            ∫ ω, Complex.exp (-((ηSq ω : ℂ) * (t : ℂ) ^ 2 / 2)) ∂P) ∧
          TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), Y n j ω)
            atTop Z (fun _ ↦ P) P' := by
  intro P; let γ₁ := ProbabilityTheory.gaussianReal 0 1; let k (n : ℕ) := 2 * (n + 2)
  let ind0 : (ℕ → ℝ) → ℝ := Set.indicator {ω | 0 < ω 0} 1
  let ηSq (ω : ℕ → ℝ) : ℝ := 1 + ind0 ω
  let U (n : ℕ) (j : Fin (k n)) := ceRowCoord (n + 2) (by omega) j
  have hU_sm (n : ℕ) (j : Fin (k n)) : StronglyMeasurable (U n j) :=
    ((map_ceRow_and_iIndepFun (n + 2) (by omega)).1 j).stronglyMeasurable
  have hU_marg (n : ℕ) (j : Fin (k n)) : P.map (U n j) = γ₁ :=
    (map_ceRow_and_iIndepFun (n + 2) (by omega)).2.1 j
  have hU_ind (n : ℕ) : ProbabilityTheory.iIndepFun (U n) P :=
    (map_ceRow_and_iIndepFun (n + 2) (by omega)).2.2
  let ℱnat (n : ℕ) := Filtration.natural (U n) (hU_sm n)
  let ℱ (n : ℕ) : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun | 0 => ⊥ | j + 1 => ℱnat n ⟨min j (k n - 1), by dsimp [k]; omega⟩
      mono' := fun | 0, _, _ => bot_le
                   | _ + 1, 0, h => by omega
                   | _ + 1, _ + 1, h => (ℱnat n).mono (Fin.mk_le_mk.mpr (by omega))
      le' := fun | 0 => bot_le | _ + 1 => (ℱnat n).le _ }
  let Y0 (n j : ℕ) (ω : ℕ → ℝ) := if hj : j < k n then (√((n : ℝ) + 2))⁻¹ * U n ⟨j, hj⟩ ω else 0
  let H_mult (n j : ℕ) (ω : ℕ → ℝ) := if j < n + 2 then 1 else ind0 ω
  let Y (n j : ℕ) (ω : ℕ → ℝ) := H_mult n j ω * Y0 n j ω
  have hℱ_succ (n j : ℕ) (hj : j < k n) : ℱ n (j + 1) = ℱnat n ⟨j, hj⟩ := by
    change ℱnat n ⟨min j (k n - 1), _⟩ = ℱnat n ⟨j, hj⟩; congr 2; omega
  have h_sum_left (n : ℕ) (ω : ℕ → ℝ) : ∑ j ∈ Finset.range (n + 2), Y0 n j ω = ω 0 := by
    let x0 : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 fun r ↦ ω (2 * r.1)
    calc ∑ j ∈ Finset.range (n + 2), Y0 n j ω = ∑ i : Fin (n + 2), Y0 n i.1 ω :=
          (Fin.sum_univ_eq_sum_range _ _).symm
      _ = (√(((n + 2 : ℕ) : ℝ)))⁻¹ *
            ∑ i : Fin (n + 2), (householderSpec (n + 2) (by omega)).1 x0 i := by
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            have hik : i.1 < k n := by dsimp [k]; omega
            simp [Y0, hik, U, ceRowCoord, i.2, x0]
      _ = ω 0 := (householderSpec (n + 2) (by omega)).2.2 x0
  have h_sum_right (n : ℕ) (ω : ℕ → ℝ) : ∑ j ∈ Finset.Ico (n + 2) (k n), Y0 n j ω = ω 1 := by
    let x1 : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 fun r ↦ ω (2 * r.1 + 1)
    have hbij : ∑ j ∈ Finset.Ico (n + 2) (k n), Y0 n j ω =
        ∑ i : Fin (n + 2), Y0 n (n + 2 + i.1) ω := by
      rw [Finset.sum_Ico_eq_sum_range, show k n - (n + 2) = n + 2 by dsimp [k]; omega]
      exact (Fin.sum_univ_eq_sum_range (fun r ↦ Y0 n (n + 2 + r) ω) (n + 2)).symm
    calc ∑ j ∈ Finset.Ico (n + 2) (k n), Y0 n j ω
        = (√(((n + 2 : ℕ) : ℝ)))⁻¹ *
            ∑ i : Fin (n + 2), (householderSpec (n + 2) (by omega)).1 x1 i := by
          rw [hbij]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            have hik : n + 2 + i.1 < k n := by dsimp [k]; omega
            simp [Y0, hik, U, ceRowCoord, show ¬ n + 2 + i.1 < n + 2 by omega, x1]
      _ = ω 1 := (householderSpec (n + 2) (by omega)).2.2 x1
  have h_Hmult_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (H_mult n j) := by
    dsimp only [H_mult]; split_ifs with hj
    · exact stronglyMeasurable_const
    · refine StronglyMeasurable.mono ?_ ((ℱ n).mono (show n + 2 ≤ j by omega))
      rw [show ind0 = Set.indicator {ω | 0 < ∑ i ∈ Finset.range (n + 2), Y0 n i ω} 1 by
        ext ω; simp only [ind0, Set.indicator_apply, Set.mem_ofPred_eq, h_sum_left n ω]]
      have hn1 : n + 1 < k n := by dsimp [k]; omega
      rw [show ℱ n (n + 2) = ℱnat n ⟨n + 1, hn1⟩ from hℱ_succ n (n + 1) hn1]
      have hsm_sum : StronglyMeasurable[ℱnat n ⟨n + 1, hn1⟩]
          (fun ω ↦ ∑ i ∈ Finset.range (n + 2), Y0 n i ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
          have hi_lt : i < n + 2 := Finset.mem_range.mp hi
          have hik : i < k n := by dsimp [k]; omega
          simp only [Y0, hik, ↓reduceDIte]
          exact stronglyMeasurable_const.mul (((Measurable.of_comap_le le_rfl).mono
            (le_iSup₂ (f := fun r (_ : r ≤ (⟨n + 1, hn1⟩ : Fin (k n))) ↦
              MeasurableSpace.comap (U n r) inferInstance) ⟨i, hik⟩
                (Fin.mk_le_mk.mpr (by omega))) le_rfl).stronglyMeasurable)
      exact (@stronglyMeasurable_const _ _ (ℱnat n ⟨n + 1, hn1⟩) _ _).indicator
        (measurableSet_lt measurable_const hsm_sum.measurable)
  have hγ₁_L2 : MemLp (id : ℝ → ℝ) 2 γ₁ := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hγ₁_L4 : MemLp (id : ℝ → ℝ) 4 γ₁ := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have hγ₁_sq : ∫ x, x ^ 2 ∂γ₁ = 1 := by
    have hvar : Var[id; γ₁] = (1 : ℝ≥0) := ProbabilityTheory.variance_id_gaussianReal
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [γ₁] using hvar
  have hU_L2 (n : ℕ) (j : Fin (k n)) : MemLp (U n j) 2 P := by
    rw [show U n j = id ∘ U n j from rfl]
    exact (memLp_map_measure_iff (hU_marg n j ▸ hγ₁_L2.aestronglyMeasurable)
      (hU_sm n j).measurable.aemeasurable).mp (hU_marg n j ▸ hγ₁_L2)
  have hU_L4 (n : ℕ) (j : Fin (k n)) : MemLp (U n j) 4 P := by
    rw [show U n j = id ∘ U n j from rfl]
    exact (memLp_map_measure_iff (hU_marg n j ▸ hγ₁_L4.aestronglyMeasurable)
      (hU_sm n j).measurable.aemeasurable).mp (hU_marg n j ▸ hγ₁_L4)
  have hU_mean (n : ℕ) (j : Fin (k n)) : ∫ ω, U n j ω ∂P = 0 := by
    have hm := integral_map (hU_sm n j).measurable.aemeasurable
      (hU_marg n j ▸ hγ₁_L2.aestronglyMeasurable)
    rw [hU_marg n j] at hm; simpa [γ₁] using hm.symm
  have hU_sq (n : ℕ) (j : Fin (k n)) : ∫ ω, U n j ω ^ 2 ∂P = 1 := by
    have hm := integral_map (μ := P) (hU_sm n j).measurable.aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable
    rw [hU_marg n j] at hm; exact hm.symm.trans hγ₁_sq
  have hY0_mda : ProbabilityTheory.IsMartingaleDiffArray Y0 ℱ k (fun _ ↦ P) :=
    ProbabilityTheory.isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      let jf : Fin (k n) := ⟨j, hj⟩
      have hY0_eq : Y0 n j = fun ω ↦ (√((n : ℝ) + 2))⁻¹ * U n jf ω := by ext ω; simp [Y0, hj, jf]
      have hsm1 : StronglyMeasurable[ℱ n (j + 1)] (U n jf) := by
        rw [hℱ_succ n j hj]
        exact ((Measurable.of_comap_le le_rfl).mono (le_iSup₂ (f := fun i (_ : i ≤ jf) ↦
          MeasurableSpace.comap (U n i) inferInstance) jf le_rfl) le_rfl).stronglyMeasurable
      have hcondU : P[U n jf | ℱ n j] =ᵐ[P] 0 := by
        cases j with
        | zero => change P[U n ⟨0, hj⟩ | ⊥] =ᵐ[P] 0; rw [condExp_bot, hU_mean n ⟨0, hj⟩]; rfl
        | succ r =>
          rw [hℱ_succ n r (by omega)]
          refine (ProbabilityTheory.iIndepFun.condExp_natural_ae_eq_of_lt (hU_sm n) (hU_ind n)
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))).trans ?_
          rw [hU_mean n jf]; rfl
      rw [hY0_eq]; refine ⟨stronglyMeasurable_const.mul hsm1, (hU_L2 n jf).const_mul _,
        ((hU_L2 n jf).integrable one_le_two).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := P) (√((n : ℝ) + 2))⁻¹ (U n jf) (ℱ n j), hcondU]
        with ω h1 h2
      change P[(√((n : ℝ) + 2))⁻¹ • U n jf | ℱ n j] ω = 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2; rw [h1, h2, mul_zero]
  have h_Hmult_abs (n j : ℕ) (ω : ℕ → ℝ) : |H_mult n j ω| ≤ 1 := by
    dsimp only [H_mult, ind0]; split_ifs <;> by_cases hω : 0 < ω 0 <;> simp [hω]
  have hY_mda : ProbabilityTheory.IsMartingaleDiffArray Y ℱ k (fun _ ↦ P) :=
    hY0_mda.bdd_mul (fun n j _ ↦ h_Hmult_sm n j) (fun n j _ ↦ ⟨1, h_Hmult_abs n j⟩)
  have hV_row (n : ℕ) :
      ProbabilityTheory.rowPredictableQuadVar Y ℱ k (fun _ ↦ P) n =ᵐ[P] ηSq := by
    have hall (jf : Fin (k n)) : ∀ᵐ ω ∂P, (P[fun ω' ↦ Y n jf.1 ω' ^ 2 | ℱ n jf.1]) ω =
        H_mult n jf.1 ω ^ 2 * ((n : ℝ) + 2)⁻¹ := by
      have hU_sq_cond : P[fun ω ↦ U n jf ω ^ 2 | ℱ n jf.1] =ᵐ[P] fun _ ↦ 1 := by
        rcases jf with ⟨j, hj⟩; cases j with
        | zero =>
          change P[fun ω ↦ U n ⟨0, hj⟩ ω ^ 2 | ⊥] =ᵐ[P] fun _ ↦ 1; rw [condExp_bot, hU_sq n ⟨0, hj⟩]
        | succ r =>
          rw [hℱ_succ n r (by omega)]
          refine (MeasureTheory.condExp_indep_eq ((hU_sm n ⟨r + 1, hj⟩).measurable.comap_le)
            ((ℱnat n).le ⟨r, by omega⟩)
            (((continuous_pow 2).measurable.comp
              (Measurable.of_comap_le le_rfl)).stronglyMeasurable)
            (ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt (hU_sm n) (hU_ind n)
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))).trans ?_
          dsimp only [Function.comp_def]; rw [hU_sq n ⟨r + 1, hj⟩]
      have hY0_sq : P[fun ω' ↦ Y0 n jf.1 ω' ^ 2 | ℱ n jf.1] =ᵐ[P] fun _ ↦ ((n : ℝ) + 2)⁻¹ := by
        rw [show (fun ω' ↦ Y0 n jf.1 ω' ^ 2) = ((n : ℝ) + 2)⁻¹ • fun ω' ↦ U n jf ω' ^ 2 by
          ext ω'; simp [Y0, jf.2, mul_pow, inv_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]]
        filter_upwards [condExp_smul (μ := P) ((n : ℝ) + 2)⁻¹ (fun ω' ↦ U n jf ω' ^ 2) (ℱ n jf.1),
          hU_sq_cond] with ω ha hb
        simpa [Pi.smul_apply, hb] using ha
      filter_upwards [hY0_mda.condExp_bdd_mul_sq_ae_eq jf.2 (h_Hmult_sm n jf.1)
        (h_Hmult_abs n jf.1), hY0_sq] with ω h1 h2; dsimp only [Y]; rw [h1, h2]
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [ProbabilityTheory.rowPredictableQuadVar_def,
      ← Finset.sum_range_add_sum_Ico _ (show n + 2 ≤ k n by dsimp only [k]; omega)]
    have hm_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hL_sum : ∑ j ∈ Finset.range (n + 2), (P[fun ω' ↦ Y n j ω' ^ 2 | ℱ n j]) ω =
        ∑ _j ∈ Finset.range (n + 2), ((n : ℝ) + 2)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hω ⟨j, by have := Finset.mem_range.mp hj; dsimp only [k]; omega⟩]
        simp [H_mult, Finset.mem_range.mp hj]
    have hL : ∑ j ∈ Finset.range (n + 2), (P[fun ω' ↦ Y n j ω' ^ 2 | ℱ n j]) ω = 1 := by
      rw [hL_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; exact mul_inv_cancel₀ hm_ne
    have hind_sq : ind0 ω ^ 2 = ind0 ω := by dsimp only [ind0]; by_cases h : 0 < ω 0 <;> simp [h]
    have hR_sum : ∑ j ∈ Finset.Ico (n + 2) (k n), (P[fun ω' ↦ Y n j ω' ^ 2 | ℱ n j]) ω =
        ∑ _j ∈ Finset.Ico (n + 2) (k n), ind0 ω * ((n : ℝ) + 2)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hω ⟨j, (Finset.mem_Ico.mp hj).2⟩]
        simp [H_mult, not_lt.mpr (Finset.mem_Ico.mp hj).1, hind_sq]
    have hR : ∑ j ∈ Finset.Ico (n + 2) (k n), (P[fun ω' ↦ Y n j ω' ^ 2 | ℱ n j]) ω = ind0 ω := by
      rw [hR_sum, Finset.sum_const, Nat.card_Ico,
        show k n - (n + 2) = n + 2 by dsimp only [k]; omega, nsmul_eq_mul]
      push_cast; field_simp [hm_ne]
    rw [hL, hR]
  have hY_lind : ProbabilityTheory.IsCondLindebergArray Y ℱ k (fun _ ↦ P) := by
    have hpow4 (x : ℝ) : |x| ^ (2 + (2 : ℝ)) = ‖x‖ ^ 4 := by
      rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    have hsqrt4 (n : ℕ) : ((√((n : ℝ) + 2))⁻¹) ^ 4 = ((n : ℝ) + 2)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    have hY_L4 (n j : ℕ) (hj : j < k n) : Integrable (fun ω ↦ |Y n j ω| ^ (2 + (2 : ℝ))) P := by
      let jf : Fin (k n) := ⟨j, hj⟩
      simp_rw [hpow4]
      refine ((hU_L4 n jf).integrable_norm_pow (by norm_num)).const_mul (((n : ℝ) + 2)⁻¹ ^ 2)
        |>.mono' ((continuous_norm.pow 4).comp_stronglyMeasurable
          (hY_mda.stronglyMeasurable_ambient n hj)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      dsimp only [Y, Y0]; simp only [hj, ↓reduceDIte, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (√((n : ℝ) + 2))⁻¹), mul_pow]
      rw [hsqrt4 n]
      have hH4 : |H_mult n j ω| ^ 4 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (h_Hmult_abs n j ω) 4
      calc |H_mult n j ω| ^ 4 * (((n : ℝ) + 2)⁻¹ ^ 2 * |U n jf ω| ^ 4)
          ≤ 1 * (((n : ℝ) + 2)⁻¹ ^ 2 * |U n jf ω| ^ 4) :=
            mul_le_mul_of_nonneg_right hH4 (by positivity)
        _ = _ := by rw [one_mul]
    have hlind : ProbabilityTheory.IsLindebergArray Y k (fun _ ↦ P) :=
      ProbabilityTheory.isLindebergArray_of_lyapunov (δ := 2) zero_lt_two
        (fun n j hj ↦ (hY_mda.stronglyMeasurable_ambient n hj).aestronglyMeasurable) hY_L4 <| by
          let m4 := ∫ x : ℝ, ‖x‖ ^ 4 ∂γ₁
          refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun n ↦ ?_)
            (by simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (2 : ℝ))))).const_mul (2 * m4)) :
                Tendsto (fun n : ℕ ↦ 2 * m4 * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0))
          have hterm (j : ℕ) (hj : j < k n) :
              ∫ ω, |Y n j ω| ^ (2 + (2 : ℝ)) ∂P ≤ ((n : ℝ) + 2)⁻¹ ^ 2 * m4 := by
            let jf : Fin (k n) := ⟨j, hj⟩
            have hU4 : ∫ ω, ‖U n jf ω‖ ^ 4 ∂P = m4 := by
              have hm := integral_map (μ := P) (hU_sm n jf).measurable.aemeasurable
                (f := fun x : ℝ ↦ ‖x‖ ^ 4) (continuous_norm.pow 4).measurable.aestronglyMeasurable
              rw [hU_marg n jf] at hm; exact hm.symm
            calc ∫ ω, |Y n j ω| ^ (2 + (2 : ℝ)) ∂P
                ≤ ∫ ω, ((n : ℝ) + 2)⁻¹ ^ 2 * ‖U n jf ω‖ ^ 4 ∂P :=
                  integral_mono (hY_L4 n j hj) (((hU_L4 n jf).integrable_norm_pow
                    (by norm_num)).const_mul _) fun ω ↦ by
                    rw [hpow4]; dsimp only [Y, Y0]; simp only [hj, ↓reduceDIte, norm_mul,
                      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 2))⁻¹),
                      mul_pow]
                    rw [hsqrt4 n]
                    exact (mul_le_of_le_one_left (by positivity)
                      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (h_Hmult_abs n j ω) 4))
              _ = ((n : ℝ) + 2)⁻¹ ^ 2 * m4 := by rw [integral_const_mul, hU4]
          refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.mp hj)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [k]; push_cast
          field_simp [(by positivity : ((n : ℝ) + 2) ≠ 0)]
    exact ((ProbabilityTheory.isLindebergArray_iff_memLp_and_isUncondLindebergArray
      Y k (fun _ ↦ P)).mp hlind).2.isCondLindebergArray
  refine ⟨Y, ℱ, k, ηSq, fun _ _ hab ↦ by dsimp only [k]; omega,
    tendsto_atTop_mono (fun n ↦ by dsimp only [k, id_eq]; omega) tendsto_id,
    fun ω ↦ by dsimp only [ηSq, ind0]; by_cases h : 0 < ω 0 <;> simp [h]; norm_num,
    hY_mda, hY_lind, hV_row, ?_⟩
  rintro ⟨Ω', mΩ', P', hP', Z, hchar, hdist⟩
  let S₀ (ω : ℕ → ℝ) := ω 0 + ind0 ω * ω 1
  have hS₀_meas : Measurable S₀ := (measurable_pi_apply 0).add
    ((measurable_const.indicator (measurableSet_lt measurable_const (measurable_pi_apply 0))).mul
      (measurable_pi_apply 1))
  have hSn_eq (n : ℕ) (ω : ℕ → ℝ) : ∑ j ∈ Finset.range (k n), Y n j ω = S₀ ω := by
    rw [← Finset.sum_range_add_sum_Ico _ (show n + 2 ≤ k n by dsimp only [k]; omega)]
    have hL : ∑ j ∈ Finset.range (n + 2), Y n j ω = ω 0 :=
      (Finset.sum_congr rfl fun j hj ↦ by simp [Y, H_mult, Finset.mem_range.mp hj]).trans
        (h_sum_left n ω)
    have hR1 : ∑ j ∈ Finset.Ico (n + 2) (k n), Y n j ω =
        ∑ j ∈ Finset.Ico (n + 2) (k n), ind0 ω * Y0 n j ω :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Y, H_mult, not_lt.mpr (Finset.mem_Ico.mp hj).1]
    have hR : ∑ j ∈ Finset.Ico (n + 2) (k n), Y n j ω = ind0 ω * ω 1 := by
      rw [hR1, ← Finset.mul_sum, h_sum_right n ω]
    rw [hL, hR]
  let μ : Measure ℝ := P.map S₀
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hS₀_meas.aemeasurable).mpr inferInstance
  have hμ_eq_Z : μ = P'.map Z := by
    let pμ : ProbabilityMeasure ℝ := ⟨μ, hμ_prob⟩
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (tendsto_const_nhds (x := pμ))
      (hdist.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective
        (by simp [pμ, μ, funext (hSn_eq n)])))
  have hμ_sym : μ.map Neg.neg = μ := by
    apply MeasureTheory.Measure.ext_of_charFun; ext t
    rw [MeasureTheory.charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop)]
    have hneg : ∫ x, Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I) ∂μ = charFun μ (-t) := by
      rw [MeasureTheory.charFun_apply_real]; congr 1; ext x; push_cast; ring_nf
    rw [hneg, hμ_eq_Z, hchar (-t), hchar t]; simp
  have h_ioi : μ (Set.Iio 0) = μ (Set.Ioi 0) := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioi 0)) hμ_sym
    rwa [Measure.map_apply measurable_neg measurableSet_Ioi,
      show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at h
  have hm0 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ γ₁) 0
  have hm1 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ γ₁) 1
  have h01_ind : ProbabilityTheory.IndepFun (fun ω : ℕ → ℝ ↦ ω 0) (fun ω : ℕ → ℝ ↦ ω 1) P :=
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ γ₁) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).indepFun (by decide)
  have hγ₁_sym : γ₁ (Set.Iio 0) = γ₁ (Set.Ioi 0) := by
    simpa [Measure.map_apply measurable_neg measurableSet_Ioi] using
      congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioi 0))
        (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
  let A_neg := {ω : ℕ → ℝ | ω 0 < 0}
  let B_box := (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioo 0 1 ∩ (fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' Set.Ioo (-2) (-1)
  have hineq : P A_neg + P B_box ≤ P {ω | 0 < ω 0} :=
    calc P A_neg + P B_box = P (A_neg ∪ B_box) := (measure_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.1.1])
          ((measurable_pi_apply 0 measurableSet_Ioo).inter
            (measurable_pi_apply 1 measurableSet_Ioo))).symm
      _ ≤ P (S₀ ⁻¹' Set.Iio 0) := measure_mono <| by
          rintro ω (hA | ⟨h0, h1⟩)
          · simp [S₀, ind0, not_lt.mpr hA.out.le, hA.out]
          · simp only [Set.mem_preimage, Set.mem_Ioo] at h0 h1
            simp only [Set.mem_preimage, Set.mem_Iio, S₀, show ind0 ω = 1 by simp [ind0, h0.1],
              one_mul]; linarith
      _ = P (S₀ ⁻¹' Set.Ioi 0) := (Measure.map_apply hS₀_meas measurableSet_Iio).symm.trans
          (h_ioi.trans (Measure.map_apply hS₀_meas measurableSet_Ioi))
      _ ≤ P {ω | 0 < ω 0} := measure_mono fun ω hω ↦ by
          by_contra hle; simp only [Set.mem_preimage, Set.mem_Ioi, S₀, ind0,
            Set.indicator_of_notMem hle, zero_mul, add_zero] at hω; exact hle hω
  have hPA_eq : P A_neg = P {ω | 0 < ω 0} := by
    have h1 : P A_neg = γ₁ (Set.Iio 0) :=
      (Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio).symm.trans (by rw [hm0])
    have h2 : P {ω | 0 < ω 0} = γ₁ (Set.Ioi 0) :=
      (Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi).symm.trans (by rw [hm0])
    rw [h1, h2, hγ₁_sym]
  rw [hPA_eq] at hineq
  have hPB_zero : P B_box = 0 := by
    have hreal := ENNReal.toReal_mono (measure_ne_top P _) hineq
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
    exact ((ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm (by linarith) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top P _)
  have hB_prod : P B_box = γ₁ (Set.Ioo 0 1) * γ₁ (Set.Ioo (-2) (-1)) := by
    rw [h01_ind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioo,
      ← Measure.map_apply (measurable_pi_apply 1) measurableSet_Ioo, hm0, hm1]
  have h_ioo_pos (a b : ℝ) (hab : a < b) : γ₁ (Set.Ioo a b) ≠ 0 := fun h0 ↦
    (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne'
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
  exact mul_ne_zero (h_ioo_pos 0 1 (by norm_num)) (h_ioo_pos (-2) (-1) (by norm_num))
    (hB_prod.symm.trans hPB_zero)

end Papers.arxiv_2504_03560
