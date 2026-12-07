module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_01933.Basic

import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Nonsingularity of Block KKT Matrices and Implicit Function Smoothness

Formalization of Lemma 1 and Theorem 2
of Catteau, Glancy, Holder, Milkowski, Renner, Tasik, and Testa, *Central Path Art*
(`arXiv:2510.01933v1`):

1. **Block KKT Jacobian nonsingularity (Lemma 1)**: `nonsingular_block_matrix`.
2. **Existence, uniqueness, and $C^{k+1} \to C^k$ Implicit Function regularity (Theorem 2)**:
   `existsUnique_kktSystem`, `existsUnique_isMaxOn_barrierObj`, `primalPath`, `slackPath`,
   `dualPath`, `kktSystem_paths`, `eq_paths_of_kktSystem`, `centralPath_eq_image_primalPath`,
   `contDiffOn_centralPath_paths`, and `contDiffOn_primalPath`.
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set
open scoped Matrix Topology BigOperators

/-! ### 4. Nonsingularity of Block KKT Matrices (Lemma 1) -/

section BlockMatrix

variable {m n : ℕ}

private lemma quadForm_finsupp_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    (Finsupp.equivFunOnFinite.symm v).sum
      (fun i xi ↦ (Finsupp.equivFunOnFinite.symm v).sum fun j xj ↦ star xi * A i j * xj) =
      v ⬝ᵥ (A *ᵥ v) := by
  simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma posSemidef_quad_nonneg {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  rw [← quadForm_finsupp_eq]
  exact hA.2 (Finsupp.equivFunOnFinite.symm v)

private lemma posDef_quad_pos {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (A *ᵥ v) := by
  rw [← quadForm_finsupp_eq]
  refine hA.2 ?_
  intro h0
  apply hv
  ext i
  exact DFunLike.congr_fun h0 i

/-- **Lemma 1** (lines 326–335): If $Q \in \mathbb{R}^{n \times n}$ is
positive semidefinite, $D \in \mathbb{R}^{m \times m}$ is positive definite, and
$B \in \mathbb{R}^{m \times n}$ has full column rank, then the $(n + m) \times (n + m)$ block matrix
$\begin{bmatrix} Q & B^T \\ D B & -I_m \end{bmatrix}$ has injective `mulVec` and nonzero
determinant (is nonsingular). -/
theorem nonsingular_block_matrix {Q : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hQ : Q.PosSemidef) (hD : D.PosDef)
    (hB : Function.Injective B.mulVec) :
    Function.Injective (Matrix.fromBlocks Q Bᵀ (D * B) (-1 : Matrix (Fin m) (Fin m) ℝ)).mulVec ∧
      IsUnit (Matrix.fromBlocks Q Bᵀ (D * B) (-1 : Matrix (Fin m) (Fin m) ℝ)).det := by
  let M := Matrix.fromBlocks Q Bᵀ (D * B) (-1 : Matrix (Fin m) (Fin m) ℝ)
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
    have hw_eq : Q *ᵥ (z ∘ Sum.inl) + Bᵀ *ᵥ (z ∘ Sum.inr) = 0 := by
      ext j
      have h1 := congr_fun hz (Sum.inl j)
      simpa [M, Matrix.fromBlocks_mulVec] using h1
    have hu_eq : (D * B) *ᵥ (z ∘ Sum.inl) - (z ∘ Sum.inr) = 0 := by
      ext i
      have h2 := congr_fun hz (Sum.inr i)
      simpa [M, Matrix.fromBlocks_mulVec, sub_eq_add_neg, Matrix.neg_mulVec,
        Matrix.one_mulVec] using h2
    have hu : z ∘ Sum.inr = D *ᵥ (B *ᵥ (z ∘ Sum.inl)) := by
      have hsub := sub_eq_zero.mp hu_eq
      rw [← Matrix.mulVec_mulVec] at hsub
      exact hsub.symm
    have hschur : Q *ᵥ (z ∘ Sum.inl) + Bᵀ *ᵥ (D *ᵥ (B *ᵥ (z ∘ Sum.inl))) = 0 := by
      rwa [hu] at hw_eq
    have hquad : (z ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inl)) +
        (B *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (D *ᵥ (B *ᵥ (z ∘ Sum.inl))) = 0 := by
      have h0 : (z ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inl) + Bᵀ *ᵥ (D *ᵥ (B *ᵥ (z ∘ Sum.inl)))) = 0 := by
        rw [hschur, dotProduct_zero]
      rw [dotProduct_add, Matrix.mulVec_transpose,
        dotProduct_comm (z ∘ Sum.inl) ((D *ᵥ (B *ᵥ (z ∘ Sum.inl))) ᵥ* B),
        ← Matrix.dotProduct_mulVec,
        dotProduct_comm (D *ᵥ (B *ᵥ (z ∘ Sum.inl))) (B *ᵥ (z ∘ Sum.inl))] at h0
      exact h0
    have hQ_nonneg : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inl)) :=
      posSemidef_quad_nonneg hQ (z ∘ Sum.inl)
    have hD_nonneg : 0 ≤ (B *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (D *ᵥ (B *ᵥ (z ∘ Sum.inl))) :=
      posSemidef_quad_nonneg hD.posSemidef (B *ᵥ (z ∘ Sum.inl))
    have hD_zero : (B *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (D *ᵥ (B *ᵥ (z ∘ Sum.inl))) = 0 := by linarith
    have hBw : B *ᵥ (z ∘ Sum.inl) = 0 := by
      by_contra hne
      exact (posDef_quad_pos hD hne).ne' hD_zero
    have hw : z ∘ Sum.inl = 0 := hB (by simpa using hBw)
    have hu0 : z ∘ Sum.inr = 0 := by rw [hu, hBw, Matrix.mulVec_zero]
    ext (j | i)
    · exact congr_fun hw j
    · exact congr_fun hu0 i
  have hunit : IsUnit M.det := by
    let e : (Fin n ⊕ Fin m → ℝ) ≃ₗ[ℝ] (Fin n ⊕ Fin m → ℝ) :=
      LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let N : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
      Matrix.of fun a b ↦ e.symm (Pi.single b (1 : ℝ)) a
    have hMN : M * N = 1 := by
      ext a b
      have hcol : M.mulVecLin (e.symm (Pi.single b (1 : ℝ))) = Pi.single b (1 : ℝ) :=
        e.apply_symm_apply _
      have ha := congr_fun hcol a
      simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, N,
        Matrix.one_apply, Pi.single_apply, eq_comm] using ha
    have hdet : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact ⟨⟨M.det, N.det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  exact ⟨hinj, hunit⟩

end BlockMatrix

/-! ### 5. Uniqueness and Implicit Function Regularity (Theorem 2) -/

section UniquenessAndSmoothness

variable {m n : ℕ}

private lemma log_midpoint_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log b ≤
      Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  set u := (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b
  have hu : 0 < u := by dsimp [u]; linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hu)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div ha.ne' hu.ne'] at h1
  rw [Real.log_div hb.ne' hu.ne'] at h2
  have hsum : a / u + b / u = 2 := by
    rw [← add_div, div_eq_iff hu.ne']
    dsimp [u]; ring
  linarith

private lemma log_midpoint_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (1 / 2 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log b <
      Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  set u := (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b
  have hu : 0 < u := by dsimp [u]; linarith
  have hne1 : a / u ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hu.ne'] at h
    apply hne
    dsimp [u] at h
    linarith
  have hexp : a / u < Real.exp (a / u - 1) := by
    have := Real.add_one_lt_exp (sub_ne_zero.mpr hne1)
    linarith
  have h1 : Real.log (a / u) < a / u - 1 := by
    have hlt := Real.log_lt_log (div_pos ha hu) hexp
    rwa [Real.log_exp] at hlt
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div ha.ne' hu.ne'] at h1
  rw [Real.log_div hb.ne' hu.ne'] at h2
  have hsum : a / u + b / u = 2 := by
    rw [← add_div, div_eq_iff hu.ne']
    dsimp [u]; ring
  linarith

private lemma convexOn_sub_ge_fderiv_ir {g : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) (x₀ x : Fin n → ℝ) :
    fderiv ℝ g x₀ (x - x₀) ≤ g x - g x₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • (x - x₀))) (fderiv ℝ g x₀ (x - x₀)) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
    have hdx0 : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • (x - x₀)) := by
      simpa using (hdiff x₀).hasFDerivAt
    exact hdx0.comp_hasDerivAt 0 hc
  have hlim : Tendsto (fun t : ℝ ↦ (g (x₀ + t • (x - x₀)) - g x₀) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ g x₀ (x - x₀))) := by
    have hs := h1.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope] at hs
    have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 :=
      Set.sdiff_singleton_eq_self (lt_irrefl 0)
    rw [hset] at hs
    exact hs.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
      simp [slope_def_field])
  refine le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.le
  have hcomb : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by
    ext j; simp; ring
  have hcv := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x) (sub_nonneg.mpr ht1) ht0.le (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb, div_le_iff₀ ht0]
  have hcv' : g ((1 - t) • x₀ + t • x) - g x₀ ≤ (g x - g x₀) * t := by
    have : (1 - t) * g x₀ + t * g x - g x₀ = (g x - g x₀) * t := by ring
    linarith
  exact hcv'

private lemma fderiv_component_apply_ir {G : (Fin n → ℝ) → (Fin m → ℝ)} {x v : Fin n → ℝ}
    (hG : DifferentiableAt ℝ G x) (i : Fin m) :
    fderiv ℝ (fun y ↦ G y i) x v = (jac G x *ᵥ v) i := by
  have hproj : HasFDerivAt (fun w : Fin m → ℝ ↦ w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) (G x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ G y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp (fderiv ℝ G x)) x :=
    hproj.comp x hG.hasFDerivAt
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  calc fderiv ℝ (fun y ↦ G y i) x v
    _ = fderiv ℝ G x v i := by rw [hcomp.fderiv]; rfl
    _ = fderiv ℝ G x (∑ j : Fin n, v j • Pi.single j (1 : ℝ)) i := by rw [← hv]
    _ = ∑ j : Fin n, (fderiv ℝ G x (Pi.single j (1 : ℝ)) i) * v j := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = ∑ j : Fin n, (fderiv ℝ (fun y ↦ G y i) x (Pi.single j (1 : ℝ))) * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcomp.fderiv]; rfl
    _ = (jac G x *ᵥ v) i := by
      simp [Matrix.mulVec, dotProduct, jac_apply]

/-- Uniqueness of the primal-dual KKT solution `(x(μ), s(μ), y(μ))` for each `μ > 0` under the
standing assumptions of Section 2. -/
theorem existsUnique_kktSystem (S : SmoothConvexSystem m n) (c : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃! t : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ),
      kktSystem S.G c μ t.1 t.2.1 t.2.2 := by
  have hdiff : Differentiable ℝ S.G := S.contDiff_G.differentiable (by decide)
  obtain ⟨x₁, s₁, hfeas₁, _, hmax₁⟩ := exists_isMaxOn_barrierObj S (c := c) hμ
  obtain ⟨y₁, hkkt₁⟩ := (isMaxOn_barrierObj_iff_kkt hdiff S.convex_component
    S.nonempty_strictInterior hμ hfeas₁).mp hmax₁
  refine ⟨(x₁, s₁, y₁), hkkt₁, ?_⟩
  rintro ⟨x₂, s₂, y₂⟩ hkkt₂
  dsimp only at hkkt₂
  have hfeas₂ : (x₂, s₂) ∈ barrierFeasibleSet S.G :=
    ⟨hkkt₂.2.1, fun i ↦ (hkkt₂.2.2.2.1 i).le⟩
  have hmax₂ : IsMaxOn (barrierObj c μ) (barrierFeasibleSet S.G) (x₂, s₂) :=
    (isMaxOn_barrierObj_iff_kkt hdiff S.convex_component
      S.nonempty_strictInterior hμ hfeas₂).mpr ⟨y₂, hkkt₂⟩
  have hs_eq : s₂ = s₁ := by
    by_contra hne
    let x_mid : Fin n → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    let s_mid : Fin m → ℝ := -S.G x_mid
    have hs_mid_ge : ∀ i, (1 / 2 : ℝ) * s₁ i + (1 / 2 : ℝ) * s₂ i ≤ s_mid i := fun i ↦ by
      have hcv := (S.convex_component i).2 (Set.mem_univ x₁) (Set.mem_univ x₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h1 := congr_fun hkkt₁.2.1 i
      have h2 := congr_fun hkkt₂.2.1 i
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
      have hsm : s_mid i = -S.G x_mid i := rfl
      simp only [x_mid, smul_eq_mul] at hcv hsm
      linarith
    have hmid_pos : ∀ i, 0 < s_mid i := fun i ↦ by
      have := hs_mid_ge i
      linarith [hkkt₁.2.2.2.1 i, hkkt₂.2.2.2.1 i]
    have hmid_mem : (x_mid, s_mid) ∈ barrierFeasibleSet S.G :=
      ⟨add_neg_cancel _, fun i ↦ (hmid_pos i).le⟩
    have h12 : barrierObj c μ (x₂, s₂) ≤ barrierObj c μ (x₁, s₁) := hmax₁ hfeas₂
    have h21 : barrierObj c μ (x₁, s₁) ≤ barrierObj c μ (x₂, s₂) := hmax₂ hfeas₁
    have hval_eq : barrierObj c μ (x₁, s₁) = barrierObj c μ (x₂, s₂) := le_antisymm h21 h12
    have hle_mid : barrierObj c μ (x_mid, s_mid) ≤ barrierObj c μ (x₁, s₁) := hmax₁ hmid_mem
    rw [barrierObj_of_pos (p := (x₁, s₁)) hkkt₁.2.2.2.1,
      barrierObj_of_pos (p := (x_mid, s_mid)) hmid_pos,
      EReal.coe_le_coe_iff] at hle_mid
    rw [barrierObj_of_pos (p := (x₁, s₁)) hkkt₁.2.2.2.1,
      barrierObj_of_pos (p := (x₂, s₂)) hkkt₂.2.2.2.1,
      EReal.coe_eq_coe_iff] at hval_eq
    dsimp only at hval_eq hle_mid
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, s₁ i₀ ≠ s₂ i₀ := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ (hall i).symm)
    have hstrict_log : ∑ i, ((1 / 2 : ℝ) * Real.log (s₁ i) + (1 / 2 : ℝ) * Real.log (s₂ i)) <
        ∑ i, Real.log (s_mid i) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have hlog_ge : Real.log ((1 / 2 : ℝ) * s₁ i + (1 / 2 : ℝ) * s₂ i) ≤ Real.log (s_mid i) :=
          Real.log_le_log (by linarith [hkkt₁.2.2.2.1 i, hkkt₂.2.2.2.1 i]) (hs_mid_ge i)
        exact (log_midpoint_le (hkkt₁.2.2.2.1 i) (hkkt₂.2.2.2.1 i)).trans hlog_ge
      · have hlog_ge : Real.log ((1 / 2 : ℝ) * s₁ i₀ + (1 / 2 : ℝ) * s₂ i₀) ≤
            Real.log (s_mid i₀) :=
          Real.log_le_log (by linarith [hkkt₁.2.2.2.1 i₀, hkkt₂.2.2.2.1 i₀]) (hs_mid_ge i₀)
        exact (log_midpoint_lt (hkkt₁.2.2.2.1 i₀) (hkkt₂.2.2.2.1 i₀) hi₀).trans_le hlog_ge
    have hdot_mid : c ⬝ᵥ x_mid = (1 / 2 : ℝ) * (c ⬝ᵥ x₁) + (1 / 2 : ℝ) * (c ⬝ᵥ x₂) := by
      simp only [x_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_split : ∑ i, ((1 / 2 : ℝ) * Real.log (s₁ i) + (1 / 2 : ℝ) * Real.log (s₂ i)) =
        (1 / 2 : ℝ) * ∑ i, Real.log (s₁ i) + (1 / 2 : ℝ) * ∑ i, Real.log (s₂ i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hμ_lt := mul_lt_mul_of_pos_left hstrict_log hμ
    rw [hsum_split] at hμ_lt
    linarith
  have hx_eq : x₂ = x₁ := by
    have hGx_eq : S.G x₂ = S.G x₁ := by
      ext i
      have hi1 := congr_fun hkkt₁.2.1 i
      have hi2 := congr_fun hkkt₂.2.1 i
      rw [hs_eq] at hi2
      simp only [Pi.add_apply, Pi.zero_apply] at hi1 hi2
      linarith
    have hjac_zero : jac S.G x₁ *ᵥ (x₂ - x₁) = 0 := by
      ext i
      have hle0 : ((jac S.G x₁) *ᵥ (x₂ - x₁)) i ≤ 0 := by
        rw [← fderiv_component_apply_ir (hdiff x₁) i]
        have hcv := convexOn_sub_ge_fderiv_ir (S.convex_component i)
          ((differentiable_pi.mp hdiff) i) x₁ x₂
        have hi : S.G x₂ i - S.G x₁ i = 0 := by rw [congr_fun hGx_eq i, sub_self]
        linarith
      have hge0 : 0 ≤ ((jac S.G x₁) *ᵥ (x₂ - x₁)) i := by
        by_contra hlt
        push Not at hlt
        have hderiv : HasDerivAt (fun t : ℝ ↦ S.G (x₁ + t • (x₂ - x₁)) i)
            (((jac S.G x₁) *ᵥ (x₂ - x₁)) i) 0 := by
          rw [← fderiv_component_apply_ir (hdiff x₁) i]
          have hc : HasDerivAt (fun t : ℝ ↦ x₁ + t • (x₂ - x₁)) (x₂ - x₁) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₂ - x₁)).const_add x₁
          have hx0 : HasFDerivAt (fun x ↦ S.G x i) (fderiv ℝ (fun x ↦ S.G x i) x₁)
              (x₁ + (0 : ℝ) • (x₂ - x₁)) := by
            simpa using ((differentiable_pi.mp hdiff) i x₁).hasFDerivAt
          convert hx0.comp_hasDerivAt (0 : ℝ) hc using 1
          rfl
        have hslope : Tendsto (fun t : ℝ ↦ (S.G (x₁ + t • (x₂ - x₁)) i - S.G x₁ i) / t)
            (𝓝[>] 0) (𝓝 (((jac S.G x₁) *ᵥ (x₂ - x₁)) i)) := by
          have hs := hderiv.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
          rw [hasDerivWithinAt_iff_tendsto_slope] at hs
          have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 :=
            Set.sdiff_singleton_eq_self (lt_irrefl 0)
          rw [hset] at hs
          exact hs.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
            simp [slope_def_field])
        obtain ⟨t, ht0, ht1, ht_neg⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            (S.G (x₁ + t • (x₂ - x₁)) i - S.G x₁ i) / t < 0 := by
          have hev := (hslope.eventually (gt_mem_nhds hlt)).and
            (Ioo_mem_nhdsGT zero_lt_one)
          obtain ⟨t, h1t, h2t⟩ := hev.exists
          exact ⟨t, h2t.1, h2t.2, h1t⟩
        let xt : Fin n → ℝ := x₁ + t • (x₂ - x₁)
        let st : Fin m → ℝ := -S.G xt
        have hxt_comb : xt = (1 - t) • x₁ + t • x₂ := by ext k; simp [xt]; ring
        have hst_ge : ∀ j, s₁ j ≤ st j := fun j ↦ by
          have hcv := (S.convex_component j).2 (Set.mem_univ x₁) (Set.mem_univ x₂)
            (sub_nonneg.mpr ht1.le) ht0.le (by ring)
          rw [← hxt_comb] at hcv
          have hj1 : S.G x₁ j = -s₁ j := eq_neg_of_add_eq_zero_left (congr_fun hkkt₁.2.1 j)
          have hj2 : S.G x₂ j = -s₁ j := by rw [congr_fun hGx_eq j]; exact hj1
          have hstj : st j = -S.G xt j := rfl
          simp only [smul_eq_mul] at hcv
          rw [hj1, hj2] at hcv
          have hlin : (1 - t) * -s₁ j + t * -s₁ j = -s₁ j := by ring
          linarith
        have hst_gt : s₁ i < st i := by
          have hdiff_i : S.G xt i < S.G x₁ i := by
            have := (div_neg_iff.mp ht_neg).resolve_left (fun h ↦ by linarith)
            linarith
          have hi1 : S.G x₁ i = -s₁ i := eq_neg_of_add_eq_zero_left (congr_fun hkkt₁.2.1 i)
          have hsti : st i = -S.G xt i := rfl
          linarith
        have hmem_t : (xt, st) ∈ barrierFeasibleSet S.G :=
          ⟨add_neg_cancel _, fun j ↦ (hkkt₁.2.2.2.1 j).le.trans (hst_ge j)⟩
        have hpos_t : ∀ j, 0 < st j := fun j ↦ (hkkt₁.2.2.2.1 j).trans_le (hst_ge j)
        have hle_t : barrierObj c μ (xt, st) ≤ barrierObj c μ (x₁, s₁) := hmax₁ hmem_t
        rw [barrierObj_of_pos (p := (xt, st)) hpos_t,
          barrierObj_of_pos (p := (x₁, s₁)) hkkt₁.2.2.2.1, EReal.coe_le_coe_iff] at hle_t
        have hdot_eq : c ⬝ᵥ x₂ = c ⬝ᵥ x₁ := by
          have h12 : barrierObj c μ (x₂, s₂) ≤ barrierObj c μ (x₁, s₁) := hmax₁ hfeas₂
          have h21 : barrierObj c μ (x₁, s₁) ≤ barrierObj c μ (x₂, s₂) := hmax₂ hfeas₁
          have hval_eq : barrierObj c μ (x₁, s₁) = barrierObj c μ (x₂, s₂) := le_antisymm h21 h12
          rw [barrierObj_of_pos (p := (x₁, s₁)) hkkt₁.2.2.2.1,
            barrierObj_of_pos (p := (x₂, s₂)) hkkt₂.2.2.2.1,
            EReal.coe_eq_coe_iff, hs_eq] at hval_eq
          linarith
        have hdot_t : c ⬝ᵥ xt = c ⬝ᵥ x₁ := by
          have hcomb : c ⬝ᵥ xt = (1 - t) * (c ⬝ᵥ x₁) + t * (c ⬝ᵥ x₂) := by
            rw [hxt_comb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
              smul_eq_mul]
          rw [hdot_eq] at hcomb
          linarith [show (1 - t) * (c ⬝ᵥ x₁) + t * (c ⬝ᵥ x₁) = c ⬝ᵥ x₁ by ring]
        have hlog_lt : ∑ j, Real.log (s₁ j) < ∑ j, Real.log (st j) :=
          Finset.sum_lt_sum (fun j _ ↦ Real.log_le_log (hkkt₁.2.2.2.1 j) (hst_ge j))
            ⟨i, Finset.mem_univ i, Real.log_lt_log (hkkt₁.2.2.2.1 i) hst_gt⟩
        linarith [mul_lt_mul_of_pos_left hlog_lt hμ]
      exact le_antisymm hle0 hge0
    exact sub_eq_zero.mp (S.fullColumnRank x₁ (by simpa using hjac_zero))
  have hy_eq : y₂ = y₁ := by
    ext i
    have h1 := hkkt₁.2.2.1 i
    have h2 := hkkt₂.2.2.1 i
    rw [hs_eq] at h2
    exact mul_left_cancel₀ (hkkt₁.2.2.2.1 i).ne' (h2.trans h1.symm)
  simp [hx_eq, hs_eq, hy_eq]

/-- Uniqueness of the primal-slack maximizer `(x(μ), s(μ))` of `barrierObj c μ` on
`barrierFeasibleSet S.G` for each `μ > 0`. -/
theorem existsUnique_isMaxOn_barrierObj (S : SmoothConvexSystem m n) (c : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃! p : (Fin n → ℝ) × (Fin m → ℝ),
      p ∈ barrierFeasibleSet S.G ∧ IsMaxOn (barrierObj c μ) (barrierFeasibleSet S.G) p := by
  have hdiff : Differentiable ℝ S.G := S.contDiff_G.differentiable (by decide)
  obtain ⟨x₁, s₁, hfeas₁, _, hmax₁⟩ := exists_isMaxOn_barrierObj S (c := c) hμ
  obtain ⟨y₁, hkkt₁⟩ := (isMaxOn_barrierObj_iff_kkt hdiff S.convex_component
    S.nonempty_strictInterior hμ hfeas₁).mp hmax₁
  refine ⟨(x₁, s₁), ⟨hfeas₁, hmax₁⟩, ?_⟩
  rintro ⟨x₂, s₂⟩ ⟨hfeas₂, hmax₂⟩
  obtain ⟨y₂, hkkt₂⟩ := (isMaxOn_barrierObj_iff_kkt hdiff S.convex_component
    S.nonempty_strictInterior hμ hfeas₂).mp hmax₂
  have huniq : (x₂, s₂, y₂) = (x₁, s₁, y₁) :=
    (existsUnique_kktSystem S c hμ).unique hkkt₂ hkkt₁
  exact Prod.ext (Prod.mk.inj huniq).1 (Prod.mk.inj (Prod.mk.inj huniq).2).1

/-- Unique primal central path trajectory $x(\mu)$ for $\mu > 0$. -/
noncomputable def primalPath (S : SmoothConvexSystem m n) (c : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  if hμ : 0 < μ then (Classical.choose (existsUnique_kktSystem S c hμ)).1 else 0

/-- Unique slack central path trajectory $s(\mu)$ for $\mu > 0$. -/
noncomputable def slackPath (S : SmoothConvexSystem m n) (c : Fin n → ℝ) (μ : ℝ) : Fin m → ℝ :=
  if hμ : 0 < μ then (Classical.choose (existsUnique_kktSystem S c hμ)).2.1 else 0

/-- Unique dual central path trajectory $y(\mu)$ for $\mu > 0$. -/
noncomputable def dualPath (S : SmoothConvexSystem m n) (c : Fin n → ℝ) (μ : ℝ) : Fin m → ℝ :=
  if hμ : 0 < μ then (Classical.choose (existsUnique_kktSystem S c hμ)).2.2 else 0

/-- Specification of `(primalPath S c μ, slackPath S c μ, dualPath S c μ)` for `μ > 0`. -/
theorem kktSystem_paths (S : SmoothConvexSystem m n) (c : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    kktSystem S.G c μ (primalPath S c μ) (slackPath S c μ) (dualPath S c μ) := by
  have hx : primalPath S c μ = (Classical.choose (existsUnique_kktSystem S c hμ)).1 := by
    simp only [primalPath, hμ, ↓reduceDIte]
  have hs : slackPath S c μ = (Classical.choose (existsUnique_kktSystem S c hμ)).2.1 := by
    simp only [slackPath, hμ, ↓reduceDIte]
  have hy : dualPath S c μ = (Classical.choose (existsUnique_kktSystem S c hμ)).2.2 := by
    simp only [dualPath, hμ, ↓reduceDIte]
  rw [hx, hs, hy]
  exact (Classical.choose_spec (existsUnique_kktSystem S c hμ)).1

/-- Uniqueness characterization of `(primalPath, slackPath, dualPath)`. -/
theorem eq_paths_of_kktSystem (S : SmoothConvexSystem m n) (c : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x : Fin n → ℝ} {s y : Fin m → ℝ} (hkkt : kktSystem S.G c μ x s y) :
    x = primalPath S c μ ∧ s = slackPath S c μ ∧ y = dualPath S c μ := by
  let t₀ := Classical.choose (existsUnique_kktSystem S c hμ)
  have ht₀ : kktSystem S.G c μ t₀.1 t₀.2.1 t₀.2.2 :=
    (Classical.choose_spec (existsUnique_kktSystem S c hμ)).1
  have huniq : (x, s, y) = t₀ := (existsUnique_kktSystem S c hμ).unique hkkt ht₀
  have hx : primalPath S c μ = t₀.1 := by simp only [primalPath, hμ, ↓reduceDIte]; rfl
  have hs : slackPath S c μ = t₀.2.1 := by simp only [slackPath, hμ, ↓reduceDIte]; rfl
  have hy : dualPath S c μ = t₀.2.2 := by simp only [dualPath, hμ, ↓reduceDIte]; rfl
  exact ⟨(congr_arg Prod.fst huniq).trans hx.symm,
    (congr_arg (fun q ↦ q.2.1) huniq).trans hs.symm,
    (congr_arg (fun q ↦ q.2.2) huniq).trans hy.symm⟩

/-- Characterization of `centralPath S.G c` as the image of `(0, ∞)` under `primalPath S c`. -/
theorem centralPath_eq_image_primalPath (S : SmoothConvexSystem m n) (c : Fin n → ℝ) :
    centralPath S.G c = primalPath S c '' Set.Ioi 0 := by
  ext x
  simp only [mem_centralPath_iff, Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨μ, hμ, s, y, hkkt⟩
    exact ⟨μ, hμ, (eq_paths_of_kktSystem S c hμ hkkt).1.symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ, hμ, slackPath S c μ, dualPath S c μ, kktSystem_paths S c hμ⟩

private lemma contDiff_jac {G : (Fin n → ℝ) → (Fin m → ℝ)} {k : WithTop ℕ∞}
    (hG : ContDiff ℝ (k + 1) G) :
    ContDiff ℝ k (fun x : Fin n → ℝ ↦ (fun i j ↦ jac G x i j)) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  have hgi : ContDiff ℝ (k + 1) (fun y ↦ G y i) := (contDiff_pi.mp hG) i
  have heq : (fun x : Fin n → ℝ ↦ jac G x i j) =
      (fun x : Fin n → ℝ ↦ fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1)) := by
    ext x; rw [jac_apply]
  rw [heq]
  exact (hgi.fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSymm_fderiv2_component {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) :
    (Matrix.of fun j l ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single l
        1)).IsSymm := by
  ext l j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by decide)
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single l 1) =
      fderiv ℝ (fderiv ℝ g) x (Pi.single l 1) (Pi.single j 1) := by
    have hfd : HasFDerivAt (fun y ↦ fderiv ℝ g y (Pi.single j 1))
        ((fderiv ℝ (fderiv ℝ g) x).flip (Pi.single j 1)) x := by
      simpa using (hg1 x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)
    rw [hfd.fderiv]; rfl
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single l 1)) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single l 1) := by
    have hfd : HasFDerivAt (fun y ↦ fderiv ℝ g y (Pi.single l 1))
        ((fderiv ℝ (fderiv ℝ g) x).flip (Pi.single l 1)) x := by
      simpa using (hg1 x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single l (1 : ℝ)) x)
    rw [hfd.fderiv]; rfl
  rw [h1, h2]
  exact (hg.contDiffAt.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le)
    (Pi.single l 1) (Pi.single j 1)

private lemma posSemidef_hessian_convex {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hconv : ConvexOn ℝ Set.univ g) (x : Fin n → ℝ) :
    (Matrix.of fun j l ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single l
        1)).PosSemidef := by
  let H := Matrix.of fun j l ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single l 1)
  have hsymm : H.IsSymm := isSymm_fderiv2_component hg x
  refine ⟨?_, fun vf ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial]
    exact congr_fun (congr_fun hsymm a) b
  let v : Fin n → ℝ := Finsupp.equivFunOnFinite vf
  have hv_eq : vf = Finsupp.equivFunOnFinite.symm v :=
    (Finsupp.equivFunOnFinite.symm_apply_apply vf).symm
  rw [hv_eq, quadForm_finsupp_eq]
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by decide)
  have hquad : v ⬝ᵥ (H *ᵥ v) = fderiv ℝ (fderiv ℝ g) x v v := by
    have hentry : ∀ j l, H j l = fderiv ℝ (fderiv ℝ g) x (Pi.single l 1) (Pi.single j 1) := fun j
        l ↦ by
      have hfd : HasFDerivAt (fun y ↦ fderiv ℝ g y (Pi.single j 1))
          ((fderiv ℝ (fderiv ℝ g) x).flip (Pi.single j 1)) x := by
        simpa using (hg1 x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)
      rw [show H j l = fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single l 1) from rfl,
        hfd.fderiv]; rfl
    calc v ⬝ᵥ (H *ᵥ v)
      _ = ∑ j, v j * ∑ l, fderiv ℝ (fderiv ℝ g) x (Pi.single l 1) (Pi.single j 1) * v l := by
        simp [dotProduct, Matrix.mulVec, hentry]
      _ = fderiv ℝ (fderiv ℝ g) x (∑ l, v l • Pi.single l 1) (∑ j, v j • Pi.single j 1) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hsw : fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single l 1) =
            fderiv ℝ (fderiv ℝ g) x (Pi.single l 1) (Pi.single j 1) :=
          (hg.contDiffAt.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le)
            (Pi.single j 1) (Pi.single l 1)
        rw [hsw]; ring
      _ = fderiv ℝ (fderiv ℝ g) x v v := by rw [← hv]
  rw [hquad]
  let φ : ℝ → ℝ := fun t ↦ g (x + t • v)
  have hφ_c2 : ContDiff ℝ 2 φ := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : x + (a * t₁ + b * t₂) • v = a • (x + t₁ • v) + b • (x + t₂ • v) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -x k * hab
    dsimp [φ]
    rw [hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h2_nonneg : 0 ≤ deriv (deriv φ) (0 : ℝ) := by
    have hmono : Monotone (deriv φ) :=
      monotoneOn_univ.mp (ConvexOn.monotoneOn_deriv hφ_conv fun t _ ↦
        (hφ_c2.differentiable (by decide)) t)
    exact Monotone.deriv_nonneg hmono
  have hderiv2_eq : deriv (deriv φ) (0 : ℝ) = fderiv ℝ (fderiv ℝ g) x v v := by
    have hd1 : ∀ t : ℝ, deriv φ t = fderiv ℝ g (x + t • v) v := fun t ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact ((hg.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t hc).deriv
    have hd2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v) v)
        (fderiv ℝ (fderiv ℝ g) x v v) (0 : ℝ) := by
      have hc : HasDerivAt (fun s : ℝ ↦ x + s • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hfd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v))
          (fderiv ℝ (fderiv ℝ g) x v) (0 : ℝ) := by
        have h0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (x + (0 : ℝ) • v) := by
          simpa using (hg1 x).hasFDerivAt
        exact h0.comp_hasDerivAt (0 : ℝ) hc
      simpa using hfd1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    have hfun : deriv φ = fun t : ℝ ↦ fderiv ℝ g (x + t • v) v := funext hd1
    rw [hfun]
    exact hd2.deriv
  linarith

private lemma posSemidef_sum_nonneg {k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i, (M i).PosSemidef) :
    (∑ i, M i).PosSemidef := by
  refine ⟨?_, fun vf ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, RCLike.star_def, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ congr_fun (congr_fun (hM i).1 a) b
  · let v : Fin n → ℝ := Finsupp.equivFunOnFinite vf
    have hv_eq : vf = Finsupp.equivFunOnFinite.symm v :=
      (Finsupp.equivFunOnFinite.symm_apply_apply vf).symm
    rw [hv_eq, quadForm_finsupp_eq]
    have hsum_quad : v ⬝ᵥ ((∑ i, M i) *ᵥ v) = ∑ i, v ⬝ᵥ (M i *ᵥ v) := by
      calc v ⬝ᵥ ((∑ i, M i) *ᵥ v)
        _ = ∑ j, v j * ∑ l, (∑ i, M i j l) * v l := by
          simp [dotProduct, Matrix.mulVec, Matrix.sum_apply]
        _ = ∑ j, ∑ l, ∑ i, v j * (M i j l * v l) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i, ∑ j, ∑ l, v j * (M i j l * v l) := by
          calc ∑ j, ∑ l, ∑ i, v j * (M i j l * v l)
            _ = ∑ l, ∑ j, ∑ i, v j * (M i j l * v l) := Finset.sum_comm
            _ = ∑ l, ∑ i, ∑ j, v j * (M i j l * v l) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i, ∑ l, ∑ j, v j * (M i j l * v l) := Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ l, v j * (M i j l * v l) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, v ⬝ᵥ (M i *ᵥ v) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum_quad]
    exact Finset.sum_nonneg fun i _ ↦ posSemidef_quad_nonneg (hM i) v

private lemma posSemidef_smul_nonneg {a : ℝ} (ha : 0 ≤ a) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    (a • A).PosSemidef := by
  refine ⟨?_, fun vf ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, RCLike.star_def, conj_trivial,
      smul_eq_mul]
    congr 1
    exact congr_fun (congr_fun hA.1 i) j
  · let v : Fin n → ℝ := Finsupp.equivFunOnFinite vf
    have hv_eq : vf = Finsupp.equivFunOnFinite.symm v :=
      (Finsupp.equivFunOnFinite.symm_apply_apply vf).symm
    rw [hv_eq, quadForm_finsupp_eq]
    have hsmul_quad : v ⬝ᵥ ((a • A) *ᵥ v) = a * (v ⬝ᵥ (A *ᵥ v)) := by
      simp [dotProduct, Matrix.mulVec, Matrix.smul_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hsmul_quad]
    exact mul_nonneg ha (posSemidef_quad_nonneg hA v)

/-- **Theorem 2 (Sharp Implicit Function Regularity)**:
For any $k \ge 1$ (`WithTop ℕ∞`), if $G$ is $C^{k+1}$ (`ContDiff ℝ (k + 1) G`) in addition to the
standing assumptions of Section 2, then the primal, slack, and dual central path trajectories
$x(\mu)$, $s(\mu)$, and $y(\mu)$ are $C^k$ on $(0, \infty)$. In particular, under the standing
$C^2$ assumption ($k = 1$), $(x(\mu), s(\mu), y(\mu))$ is $C^1$ on $(0, \infty)$. -/
theorem contDiffOn_centralPath_paths (S : SmoothConvexSystem m n) (c : Fin n → ℝ)
    {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hG : ContDiff ℝ (k + 1) S.G) :
    ContDiffOn ℝ k
      (fun μ ↦ (primalPath S c μ, slackPath S c μ, dualPath S c μ)) (Set.Ioi 0) := by
  intro μ₀ hμ₀
  have hμ₀_pos : 0 < μ₀ := hμ₀
  let E := (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ
  let Φ : E → E := fun p ↦
    ((jac S.G p.1)ᵀ *ᵥ p.2.2.1 - c,
     S.G p.1 + p.2.1,
     fun i ↦ p.2.1 i * p.2.2.1 i - p.2.2.2,
     p.2.2.2)
  have hG_le : ContDiff ℝ k S.G := hG.of_le (le_add_of_nonneg_right zero_le_one)
  have hjac_cd : ContDiff ℝ k (fun x : Fin n → ℝ ↦ (fun i j ↦ jac S.G x i j)) :=
    contDiff_jac hG
  have hΦ_cd : ContDiff ℝ k Φ := by
    refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_))
    · rw [contDiff_pi]
      intro j
      refine (ContDiff.sum (s := (Finset.univ : Finset (Fin m)))
        (f := fun (i : Fin m) (p : E) ↦ jac S.G p.1 i j * p.2.2.1 i) fun i _ ↦ ?_).sub
        contDiff_const
      have hij : ContDiff ℝ k (fun p : E ↦ jac S.G p.1 i j) :=
        ((contDiff_pi.mp ((contDiff_pi.mp hjac_cd) i)) j).comp
          (contDiff_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := (Fin m → ℝ) × (Fin m → ℝ) × ℝ))
      have hyi : ContDiff ℝ k (fun p : E ↦ p.2.2.1 i) :=
        ((contDiff_pi.mp contDiff_id) i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
      exact hij.mul hyi
    · exact (hG_le.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)
    · rw [contDiff_pi]
      intro i
      have hsi : ContDiff ℝ k (fun p : E ↦ p.2.1 i) :=
        ((contDiff_pi.mp contDiff_id) i).comp (contDiff_fst.comp contDiff_snd)
      have hyi : ContDiff ℝ k (fun p : E ↦ p.2.2.1 i) :=
        ((contDiff_pi.mp contDiff_id) i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
      have hμi : ContDiff ℝ k (fun p : E ↦ p.2.2.2) :=
        contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
      exact (hsi.mul hyi).sub hμi
    · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  let p₀ : E := (primalPath S c μ₀, slackPath S c μ₀, dualPath S c μ₀, μ₀)
  have hkkt₀ := kktSystem_paths S c hμ₀_pos
  have hΦ_p₀ : Φ p₀ = (0, 0, 0, μ₀) := by
    refine Prod.ext (sub_eq_zero.mpr hkkt₀.1) (Prod.ext hkkt₀.2.1 (Prod.ext ?_ rfl))
    ext i
    exact sub_eq_zero.mpr (hkkt₀.2.2.1 i)
  have hk_ne : k ≠ 0 := by intro h0; rw [h0] at hk1; exact absurd hk1 (by decide)
  have hΦ_diff : DifferentiableAt ℝ Φ p₀ := hΦ_cd.contDiffAt.differentiableAt hk_ne
  let L : E →ₗ[ℝ] E := (fderiv ℝ Φ p₀).toLinearMap
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcurve : HasDerivAt (fun t : ℝ ↦ Φ (p₀ + t • v)) (fderiv ℝ Φ p₀ v) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
      have hfd₀ : HasFDerivAt Φ (fderiv ℝ Φ p₀) (p₀ + (0 : ℝ) • v) := by
        simpa using hΦ_diff.hasFDerivAt
      exact hfd₀.comp_hasDerivAt 0 hc
    have hhv : fderiv ℝ Φ p₀ v = 0 := hv
    rw [hhv] at hcurve
    have hv4 : v.2.2.2 = 0 := by
      let π₄ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin m → ℝ) × ℝ)))
      have h4 : HasDerivAt (fun t : ℝ ↦ (Φ (p₀ + t • v)).2.2.2) 0 0 := by
        convert π₄.hasFDerivAt.comp_hasDerivAt 0 hcurve using 1
        · rfl
        · simp [π₄]
      have h4' : HasDerivAt (fun t : ℝ ↦ p₀.2.2.2 + t * v.2.2.2) (1 * v.2.2.2) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2).const_add p₀.2.2.2
      linarith [h4.unique h4']
    have hv2 : jac S.G p₀.1 *ᵥ v.1 + v.2.1 = 0 := by
      ext i
      have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0 hcurve.snd.fst)
      have hgi : HasDerivAt (fun t : ℝ ↦ S.G (p₀.1 + t • v.1) i + (p₀.2.1 i + t * v.2.1 i))
          (((jac S.G p₀.1) *ᵥ v.1) i + v.2.1 i) 0 := by
        have hc1 : HasDerivAt (fun t : ℝ ↦ p₀.1 + t • v.1) v.1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add p₀.1
        have hg0 : HasFDerivAt (fun x ↦ S.G x i) (fderiv ℝ (fun x ↦ S.G x i) p₀.1)
            (p₀.1 + (0 : ℝ) • v.1) := by
          simpa using ((differentiable_pi.mp (S.contDiff_G.differentiable (by decide))) i
            p₀.1).hasFDerivAt
        have hg1 := hg0.comp_hasDerivAt 0 hc1
        rw [fderiv_component_apply_ir (S.contDiff_G.differentiable (by decide) p₀.1) i] at hg1
        have hc2 : HasDerivAt (fun t : ℝ ↦ p₀.2.1 i + t * v.2.1 i) (1 * v.2.1 i) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.1 i)).const_add (p₀.2.1 i)
        convert hg1.add hc2 using 1
        · rfl
        · ring
      have heq2 := hgi.unique h2
      dsimp only [ContinuousLinearMap.proj_apply, Pi.zero_apply, Pi.add_apply] at heq2 ⊢
      exact heq2
    have hv3 : ∀ i, p₀.2.2.1 i * v.2.1 i + p₀.2.1 i * v.2.2.1 i = 0 := fun i ↦ by
      have h3 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0 hcurve.snd.snd.fst)
      have hprod : HasDerivAt
          (fun t : ℝ ↦ (p₀.2.1 i + t * v.2.1 i) * (p₀.2.2.1 i + t * v.2.2.1 i) - (p₀.2.2.2 + t *
              v.2.2.2))
          ((1 * v.2.1 i) * p₀.2.2.1 i + p₀.2.1 i * (1 * v.2.2.1 i) - 1 * v.2.2.2) 0 := by
        have ha : HasDerivAt (fun t : ℝ ↦ p₀.2.1 i + t * v.2.1 i) (1 * v.2.1 i) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.1 i)).const_add (p₀.2.1 i)
        have hb : HasDerivAt (fun t : ℝ ↦ p₀.2.2.1 i + t * v.2.2.1 i) (1 * v.2.2.1 i) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.1 i)).const_add (p₀.2.2.1 i)
        have hc : HasDerivAt (fun t : ℝ ↦ p₀.2.2.2 + t * v.2.2.2) (1 * v.2.2.2) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2).const_add p₀.2.2.2
        convert (ha.mul hb).sub hc using 1
        ring
      have heq := hprod.unique h3
      dsimp only [ContinuousLinearMap.proj_apply, Pi.zero_apply] at heq
      rw [hv4] at heq
      simp only [one_mul, mul_zero, sub_zero, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at heq
      linarith
    let Q : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin m, p₀.2.2.1 i •
      Matrix.of fun j l ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1)) p₀.1
          (Pi.single l 1)
    have hv1 : Q *ᵥ v.1 + (jac S.G p₀.1)ᵀ *ᵥ v.2.2.1 = 0 := by
      ext j
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        j).hasFDerivAt.comp_hasDerivAt 0 hcurve.fst)
      have hsum : HasDerivAt
          (fun t : ℝ ↦ (∑ i : Fin m, jac S.G (p₀.1 + t • v.1) i j * (p₀.2.2.1 i + t * v.2.2.1 i))
              - c j)
          (∑ i : Fin m, ((∑ l : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single
              j 1)) p₀.1 (Pi.single l 1) * v.1 l) * p₀.2.2.1 i +
            jac S.G p₀.1 i j * (1 * v.2.2.1 i))) 0 := by
        have hsum_raw : HasDerivAt
            (∑ i : Fin m, fun t : ℝ ↦ jac S.G (p₀.1 + t • v.1) i j * (p₀.2.2.1 i + t * v.2.2.1 i))
            (∑ i : Fin m, ((∑ l : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single
                j 1)) p₀.1 (Pi.single l 1) * v.1 l) * p₀.2.2.1 i +
              jac S.G p₀.1 i j * (1 * v.2.2.1 i))) 0 := by
          refine HasDerivAt.sum fun i _ ↦ ?_
          have hgi_c2 : ContDiff ℝ 2 (fun z ↦ S.G z i) := (contDiff_pi.mp S.contDiff_G) i
          have hgi1 : Differentiable ℝ (fderiv ℝ (fun z ↦ S.G z i)) :=
            (hgi_c2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by decide)
          have hdiff_j : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1))
              p₀.1 :=
            (hgi1 p₀.1).clm_apply (differentiableAt_const _)
          have hc1 : HasDerivAt (fun t : ℝ ↦ p₀.1 + t • v.1) v.1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add p₀.1
          have hjac_d : HasDerivAt (fun t : ℝ ↦ jac S.G (p₀.1 + t • v.1) i j)
              (∑ l : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1)) p₀.1
                  (Pi.single l 1) * v.1 l) 0 := by
            have heq_j : (fun t : ℝ ↦ jac S.G (p₀.1 + t • v.1) i j) =
                (fun t : ℝ ↦ fderiv ℝ (fun z ↦ S.G z i) (p₀.1 + t • v.1) (Pi.single j 1)) := by
              ext t; rw [jac_apply]
            rw [heq_j]
            have hdiff_j0 : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1))
                (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1)) p₀.1)
                (p₀.1 + (0 : ℝ) • v.1) := by
              simpa using hdiff_j.hasFDerivAt
            have hd := hdiff_j0.comp_hasDerivAt 0 hc1
            have hv1_exp : v.1 = ∑ l : Fin n, v.1 l • Pi.single l (1 : ℝ) := by
              ext k; simp [Pi.single_apply]
            conv at hd =>
              arg 2
              rw [hv1_exp, map_sum]
            convert hd using 1
            · rfl
            · simp [map_smul, smul_eq_mul, mul_comm]
          have hy_d : HasDerivAt (fun t : ℝ ↦ p₀.2.2.1 i + t * v.2.2.1 i) (1 * v.2.2.1 i) 0 :=
            ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.1 i)).const_add (p₀.2.2.1 i)
          convert hjac_d.mul hy_d using 1
          simp
        convert hsum_raw.sub_const (c j) using 1
        ext t; simp
      have heq := hsum.unique h1
      dsimp only [ContinuousLinearMap.proj_apply] at heq
      simp only [Pi.add_apply, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.transpose_apply, dotProduct, Q, Finset.sum_mul,
        smul_eq_mul] at heq ⊢
      rw [Finset.sum_comm]
      convert heq using 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ by ring
      · ring
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ p₀.2.2.1 i / p₀.2.1 i
    have hQ_psd : Q.PosSemidef :=
      posSemidef_sum_nonneg (fun i : Fin m ↦ p₀.2.2.1 i •
        Matrix.of fun j l ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ S.G z i) y (Pi.single j 1)) p₀.1
            (Pi.single l 1)) fun i ↦
        posSemidef_smul_nonneg (hkkt₀.2.2.2.2 i).le
          (posSemidef_hessian_convex ((contDiff_pi.mp S.contDiff_G) i) (S.convex_component i) p₀.1)
    have hD_pd : D.PosDef := by
      refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ star_trivial _),
        fun vf hvf ↦ ?_⟩
      let w : Fin m → ℝ := Finsupp.equivFunOnFinite vf
      have hw_eq : vf = Finsupp.equivFunOnFinite.symm w :=
        (Finsupp.equivFunOnFinite.symm_apply_apply vf).symm
      rw [hw_eq, quadForm_finsupp_eq]
      have hw_ne : w ≠ 0 := fun h0 ↦ hvf (by ext i; simp [hw_eq, h0])
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
      have hquad_d : w ⬝ᵥ (D *ᵥ w) = ∑ i, (p₀.2.2.1 i / p₀.2.1 i) * (w i * w i) := by
        simp only [dotProduct, D, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hquad_d]
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg
        (div_pos (hkkt₀.2.2.2.2 i) (hkkt₀.2.2.2.1 i)).le (mul_self_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos
          (div_pos (hkkt₀.2.2.2.2 i₀) (hkkt₀.2.2.2.1 i₀)) (mul_self_pos.mpr hi₀)⟩
    obtain ⟨hblk_inj, _⟩ := nonsingular_block_matrix hQ_psd hD_pd (S.fullColumnRank p₀.1)
    let z : Fin n ⊕ Fin m → ℝ := Sum.elim v.1 v.2.2.1
    have hz_zero : (Matrix.fromBlocks Q (jac S.G p₀.1)ᵀ (D * jac S.G p₀.1)
        (-1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ z = 0 := by
      ext (j | i)
      · simpa [Matrix.fromBlocks_mulVec, z] using congr_fun hv1 j
      · have hv2i : v.2.1 i = -(jac S.G p₀.1 *ᵥ v.1) i :=
          eq_neg_of_add_eq_zero_right (congr_fun hv2 i)
        have hv3i := hv3 i
        rw [hv2i] at hv3i
        have hyi : v.2.2.1 i = (p₀.2.2.1 i / p₀.2.1 i) * (jac S.G p₀.1 *ᵥ v.1) i := by
          have hs_ne : p₀.2.1 i ≠ 0 := (hkkt₀.2.2.2.1 i).ne'
          field_simp [hs_ne]
          linarith
        simp only [Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
          D, z, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.one_mulVec,
          Pi.neg_apply]
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec_diagonal]
        linarith
    have hz : z = 0 := hblk_inj (by simpa using hz_zero)
    have hv1_0 : v.1 = 0 := funext fun j ↦ congr_fun hz (.inl j)
    have hv221_0 : v.2.2.1 = 0 := funext fun i ↦ congr_fun hz (.inr i)
    have hv21_0 : v.2.1 = 0 := by rw [hv1_0, Matrix.mulVec_zero, zero_add] at hv2; exact hv2
    ext <;> simp [hv1_0, hv21_0, hv221_0, hv4]
  have hL_bij : Function.Bijective L := ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let f' : E ≃L[ℝ] E := (LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv
  have hf' : HasFDerivAt Φ (f' : E →L[ℝ] E) p₀ := by
    have : (f' : E →L[ℝ] E) = fderiv ℝ Φ p₀ := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [this]
    exact hΦ_diff.hasFDerivAt
  let φ := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hf' hk_ne
  have hφ_symm_cd : ContDiffAt ℝ k φ.symm (0, 0, 0, μ₀) := by
    rw [← hΦ_p₀]
    exact (hΦ_cd.contDiffAt.to_localInverse hf' hk_ne)
  have hmem_tgt : (0, 0, 0, μ₀) ∈ φ.target := by
    rw [← hΦ_p₀]
    exact hΦ_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hf' hk_ne
  have hopen_s : IsOpen {p : E | ∀ i, 0 < p.2.1 i} := by
    have heq : {p : E | ∀ i, 0 < p.2.1 i} = ⋂ i : Fin m, {p : E | 0 < p.2.1 i} := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const
        ((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp (continuous_fst.comp continuous_snd))
  have hopen_y : IsOpen {p : E | ∀ i, 0 < p.2.2.1 i} := by
    have heq : {p : E | ∀ i, 0 < p.2.2.1 i} = ⋂ i : Fin m, {p : E | 0 < p.2.2.1 i} := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const
        ((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hφ_symm_p₀ : φ.symm (0, 0, 0, μ₀) = p₀ := by
    rw [← hΦ_p₀]
    exact hΦ_cd.contDiffAt.localInverse_apply_image hf' hk_ne
  let emb : ℝ → E := fun μ ↦ ((0 : Fin n → ℝ), (0 : Fin m → ℝ), (0 : Fin m → ℝ), μ)
  have h_emb : ContinuousAt emb μ₀ :=
    continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk
        continuousAt_id))
  have hev_tgt : ∀ᶠ μ in 𝓝 μ₀, emb μ ∈ φ.target :=
    h_emb.eventually (φ.open_target.mem_nhds hmem_tgt)
  have hev_s : ∀ᶠ μ in 𝓝 μ₀, ∀ i, 0 < (φ.symm (emb μ)).2.1 i :=
    ((φ.continuousAt_symm hmem_tgt).comp (x := μ₀) h_emb).eventually
      (hopen_s.mem_nhds (by change φ.symm (0, 0, 0, μ₀) ∈ _; rw [hφ_symm_p₀]; exact hkkt₀.2.2.2.1))
  have hev_y : ∀ᶠ μ in 𝓝 μ₀, ∀ i, 0 < (φ.symm (emb μ)).2.2.1 i :=
    ((φ.continuousAt_symm hmem_tgt).comp (x := μ₀) h_emb).eventually
      (hopen_y.mem_nhds (by change φ.symm (0, 0, 0, μ₀) ∈ _; rw [hφ_symm_p₀]; exact hkkt₀.2.2.2.2))
  have hev_eq : (fun μ ↦ (primalPath S c μ, slackPath S c μ, dualPath S c μ)) =ᶠ[𝓝 μ₀]
      (fun μ ↦ ((φ.symm (emb μ)).1, (φ.symm (emb μ)).2.1, (φ.symm (emb μ)).2.2.1)) := by
    filter_upwards [Ioi_mem_nhds hμ₀_pos, hev_tgt, hev_s, hev_y] with μ hμ htgt hs hy
    have hright : Φ (φ.symm (emb μ)) = emb μ := φ.right_inv htgt
    have hμ_eq : (φ.symm (emb μ)).2.2.2 = μ := congr_arg (fun q : E ↦ q.2.2.2) hright
    have hkkt_μ : kktSystem S.G c μ (φ.symm (emb μ)).1
        (φ.symm (emb μ)).2.1 (φ.symm (emb μ)).2.2.1 := by
      refine ⟨sub_eq_zero.mp (congr_arg Prod.fst hright),
        congr_arg (fun q : E ↦ q.2.1) hright, fun i ↦ ?_, fun i ↦ hs i, fun i ↦ hy i⟩
      have h3i := congr_fun (congr_arg (fun q : E ↦ q.2.2.1) hright) i
      dsimp [Φ] at h3i
      rw [hμ_eq] at h3i
      exact sub_eq_zero.mp h3i
    obtain ⟨hx, hs', hy'⟩ := eq_paths_of_kktSystem S c hμ hkkt_μ
    exact Prod.ext hx.symm (Prod.ext hs'.symm hy'.symm)
  have hcomp_cd : ContDiffAt ℝ k
      (fun μ ↦ ((φ.symm (emb μ)).1, (φ.symm (emb μ)).2.1, (φ.symm (emb μ)).2.2.1)) μ₀ := by
    have h1 := hφ_symm_cd.comp μ₀ (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id))).contDiffAt
    exact h1.fst.prodMk (h1.snd.fst.prodMk h1.snd.snd.fst)
  exact (hcomp_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Corollary of Theorem 2: under the standing $C^2$ assumption on `G`, `primalPath S c` is $C^1$
on $(0, \infty)$; when `G` is $C^3$ (or $C^\infty$), `primalPath S c` is $C^2$ (respectively
$C^\infty$). -/
theorem contDiffOn_primalPath (S : SmoothConvexSystem m n) (c : Fin n → ℝ)
    {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hG : ContDiff ℝ (k + 1) S.G) :
    ContDiffOn ℝ k (primalPath S c) (Set.Ioi 0) :=
  (contDiffOn_centralPath_paths S c hk1 hG).fst

end UniquenessAndSmoothness


end Papers.arxiv_2510_01933
