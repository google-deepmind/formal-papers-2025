module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.FusedZeroProxRegular

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Uniform Nonzero-Magnitude Lower Bound for Fused Zero-Norm Proximal Mappings

Formalizes the uniform nonzero-magnitude lower bound `Eq. (32)`
(`[Wu–Pan–Yang, JMLR 25 (2024), Lemma 8]`) for proximal minimizers of
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)` (`0 ∈ int [l, u]`) from Yuqia Wu, Pengcheng Wu,
Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular
Optimization Problems* (`arXiv:2509.05765v1`), proved self-containedly under standard Lean axioms.

## Main declarations

- `uniform_lb_fusedZeroMatrixBoxReg_ball`: uniform positive lower bound `ν > 0` on
  `minSupportAbs x` (when `0 < λ`) and `minSupportAbs (B x)` (when `0 < λ₀`) across all
  `u₀ ∈ closedBall 0 R` and `x ∈ 𝒫_γ g(u₀)`.
- `uniform_lb_pgMap_fusedZeroMatrixBoxReg`: specialization `Eq. (32)` to the
  proximal-gradient mapping `𝒯_*` around `xBar ∈ O` when `0 < λ` and `0 < λ₀`.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Uniform Nonzero-Magnitude Lower Bound `Eq. (32)` -/

section UniformLowerBound

variable {p n : ℕ}

private lemma exists_norm_sub_starProjection_eq_mul_abs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) (φ : E →ₗ[ℝ] ℝ) [(U ⊓ LinearMap.ker φ).HasOrthogonalProjection] :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ U, ‖x - (U ⊓ LinearMap.ker φ).starProjection x‖ = C * |φ x| := by
  let V := U ⊓ LinearMap.ker φ
  let W := U ⊓ Vᗮ
  have hcol : ∀ w₁ ∈ W, ∀ w₂ ∈ W, φ w₁ • w₂ - φ w₂ • w₁ = 0 := fun w₁ hw₁ w₂ hw₂ ↦ by
    have hmemW : φ w₁ • w₂ - φ w₂ • w₁ ∈ W := W.sub_mem (W.smul_mem _ hw₂) (W.smul_mem _ hw₁)
    have hker : φ w₁ • w₂ - φ w₂ • w₁ ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hmemV : φ w₁ • w₂ - φ w₂ • w₁ ∈ V := ⟨hmemW.1, hker⟩
    exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal' V _).1 hmemW.2 _ hmemV)
  by_cases h0 : ∃ w₀ ∈ W, φ w₀ ≠ 0
  · obtain ⟨w₀, hw₀, hφ₀⟩ := h0
    refine ⟨‖w₀‖ / |φ w₀|, div_nonneg (norm_nonneg _) (abs_nonneg _), fun x hx ↦ ?_⟩
    let q := V.starProjection x
    have hqV : q ∈ V := V.starProjection_apply_mem x
    have hwW : x - q ∈ W := ⟨U.sub_mem hx hqV.1, V.sub_starProjection_mem_orthogonal x⟩
    have hφw : φ (x - q) = φ x := by
      have hq0 : φ q = 0 := LinearMap.mem_ker.1 hqV.2
      rw [map_sub, hq0, sub_zero]
    have hceq : φ w₀ • (x - q) = φ (x - q) • w₀ := sub_eq_zero.1 (hcol w₀ hw₀ (x - q) hwW)
    have hnorm := congrArg norm hceq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hφw] at hnorm
    have habs_pos : 0 < |φ w₀| := abs_pos.2 hφ₀
    calc ‖x - q‖ = (|φ w₀|)⁻¹ * (|φ w₀| * ‖x - q‖) := by field_simp [habs_pos.ne']
      _ = (|φ w₀|)⁻¹ * (|φ x| * ‖w₀‖) := by rw [hnorm]
      _ = (‖w₀‖ / |φ w₀|) * |φ x| := by ring
  · push Not at h0
    refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
    let q := V.starProjection x
    have hqV : q ∈ V := V.starProjection_apply_mem x
    have hwW : x - q ∈ W := ⟨U.sub_mem hx hqV.1, V.sub_starProjection_mem_orthogonal x⟩
    have hwV : x - q ∈ V := ⟨hwW.1, LinearMap.mem_ker.2 (h0 (x - q) hwW)⟩
    have hw0 : x - q = 0 := inner_self_eq_zero.1 (V.starProjection_inner_eq_zero x (x - q) hwV)
    dsimp only [q, V] at hw0; rw [hw0, norm_zero, zero_mul]

private lemma smul_mem_boxSet_of_dist {l u x x' : EuclideanSpace ℝ (Fin n)} {δ η : ℝ}
    (hδ : 0 < δ) (hl : ∀ i : Fin n, l i ≤ -δ) (hu : ∀ i : Fin n, δ ≤ u i)
    (hx : x ∈ boxSet l u) (hη : ‖x' - x‖ ≤ η) (hηδ : η ≤ δ) :
    (1 - η / δ) • x' ∈ boxSet l u ∧ ‖(1 - η / δ) • x' - x‖ ≤ (1 + ‖x‖ / δ) * η := by
  have hη_nn : 0 ≤ η := (norm_nonneg (x' - x)).trans hη
  have ht_nn : 0 ≤ η / δ := div_nonneg hη_nn hδ.le
  have ht_le : η / δ ≤ 1 := (div_le_one hδ).2 hηδ
  have h1t_nn : 0 ≤ 1 - η / δ := sub_nonneg.2 ht_le
  refine ⟨mem_boxSet_iff.2 fun i ↦ ?_, ?_⟩
  · have hcoord0 : |x' i - x i| ≤ ‖x' - x‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x' - x) i
    have hcoord : |x' i - x i| ≤ η := hcoord0.trans hη
    have hli : l i ≤ x i := (mem_boxSet_iff.1 hx i).1
    have hui : x i ≤ u i := (mem_boxSet_iff.1 hx i).2
    have hxi'_lo : l i - η ≤ x' i := by linarith [(abs_le.1 hcoord).1]
    have hxi'_hi : x' i ≤ u i + η := by linarith [(abs_le.1 hcoord).2]
    have hmul_lo : (1 - η / δ) * (l i - η) ≤ ((1 - η / δ) • x') i := by
      simpa [PiLp.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left hxi'_lo h1t_nn
    have hmul_hi : ((1 - η / δ) • x') i ≤ (1 - η / δ) * (u i + η) := by
      simpa [PiLp.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left hxi'_hi h1t_nn
    have hlo_diff : l i ≤ (1 - η / δ) * (l i - η) := by
      have hld : -(η / δ) * l i ≥ (η / δ) * δ := by nlinarith [hl i, ht_nn]
      have hhd : (η / δ) * δ = η := div_mul_cancel₀ _ hδ.ne'
      nlinarith [mul_le_mul_of_nonneg_left ht_le hη_nn]
    have hi_diff : (1 - η / δ) * (u i + η) ≤ u i := by
      have hud : (η / δ) * u i ≥ (η / δ) * δ := by nlinarith [hu i, ht_nn]
      have hhd : (η / δ) * δ = η := div_mul_cancel₀ _ hδ.ne'
      nlinarith [mul_le_mul_of_nonneg_left ht_le hη_nn]
    exact ⟨hlo_diff.trans hmul_lo, hmul_hi.trans hi_diff⟩
  · have heq : (1 - η / δ) • x' - x = (1 - η / δ) • (x' - x) - (η / δ) • x := by module
    rw [heq]
    have htri := norm_sub_le ((1 - η / δ) • (x' - x)) ((η / δ) • x)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t_nn, Real.norm_of_nonneg ht_nn] at htri
    have h1 : (1 - η / δ) * ‖x' - x‖ ≤ 1 * η :=
      mul_le_mul (by linarith) hη (norm_nonneg _) zero_le_one
    have h2 : (η / δ) * ‖x‖ = (‖x‖ / δ) * η := by ring
    linarith

private def subspaceOf (useX useB : Bool) (B : Matrix (Fin p) (Fin n) ℝ)
    (I : Finset (Fin n)) (J : Finset (Fin p)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {z : EuclideanSpace ℝ (Fin n) |
    (useX = true → ∀ i ∉ I, z i = 0) ∧ (useB = true → ∀ j ∉ J, (B.toEuclideanLin z) j = 0)}
  add_mem' {a b} ha hb := ⟨fun h i hi ↦ by simp [PiLp.add_apply, ha.1 h i hi, hb.1 h i hi],
    fun h j hj ↦ by simp [map_add, PiLp.add_apply, ha.2 h j hj, hb.2 h j hj]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ j _ ↦ by simp⟩
  smul_mem' c {a} ha := ⟨fun h i hi ↦ by simp [PiLp.smul_apply, ha.1 h i hi],
    fun h j hj ↦ by simp [map_smul, PiLp.smul_apply, ha.2 h j hj]⟩

private lemma mem_subspaceOf_iff (useX useB : Bool) (B : Matrix (Fin p) (Fin n) ℝ)
    (I : Finset (Fin n)) (J : Finset (Fin p)) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ subspaceOf useX useB B I J ↔
      (useX = true → ∀ i ∉ I, z i = 0) ∧ (useB = true → ∀ j ∉ J, (B.toEuclideanLin z) j = 0) :=
  Iff.rfl

private lemma effSubspace_eq_subspaceOf {lam lam₀ : ℝ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    effSubspace lam lam₀ B x = subspaceOf (decide (0 < lam)) (decide (0 < lam₀)) B
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0)
      (Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin x) j ≠ 0) := by
  ext z
  simp only [mem_effSubspace_iff, mem_subspaceOf_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, not_not, decide_eq_true_eq]

private lemma uniform_lb_coord_step {p n : ℕ} {lam lam₀ γ R δ Cmax m MK A ν : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hCmax : 1 ≤ Cmax)
    (hMK : MK = 1 + 2 * R / δ) (hA : A = ((2 * R + MK * δ) / (2 * γ)) * MK)
    (hν_l : ν ≤ δ / Cmax) (hν_r : ν ≤ m / ((A + 1) * Cmax)) (hA_nn : 0 ≤ A)
    {B : Matrix (Fin p) (Fin n) ℝ} {l u u₀ x : EuclideanSpace ℝ (Fin n)}
    (hl_le : ∀ i : Fin n, l i ≤ -δ) (hu_le : ∀ i : Fin n, δ ≤ u i)
    (hx_box : x ∈ boxSet l u)
    (hx : x ∈ highOrderProxOp (fusedZeroMatrixBoxReg lam lam₀ B l u) 2 γ u₀)
    (hux_le : ‖u₀ - x‖ ≤ R) (hx_norm : ‖x‖ ≤ 2 * R)
    {useX useB : Bool} {I : Finset (Fin n)} {J : Finset (Fin p)}
    (hx_sub : x ∈ subspaceOf useX useB B I J)
    (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (C : ℝ) (hC : C ≤ Cmax)
    (hCeq : ∀ z ∈ subspaceOf useX useB B I J,
      ‖z - (subspaceOf useX useB B I J ⊓ LinearMap.ker φ).starProjection z‖ = C * |φ z|)
    (hdrop : ∀ z ∈ boxSet l u, z ∈ subspaceOf useX useB B I J → φ z = 0 →
      (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + m ≤
        (fusedZeroMatrixBoxReg lam lam₀ B l u x).toReal) :
    ν ≤ |φ x| := by
  let x' := (subspaceOf useX useB B I J ⊓ LinearMap.ker φ).starProjection x
  let η : ℝ := ‖x' - x‖
  have hη_eq : η = C * |φ x| := by
    dsimp [η]; rw [norm_sub_rev]; exact hCeq x hx_sub
  by_cases hηδ : η ≤ δ
  · obtain ⟨hz_box, hz_dist⟩ :=
      smul_mem_boxSet_of_dist hδ hl_le hu_le hx_box (le_refl η) hηδ
    let z := (1 - η / δ) • x'
    have hz_sub : z ∈ subspaceOf useX useB B I J :=
      Submodule.smul_mem _ _
        ((subspaceOf useX useB B I J ⊓ LinearMap.ker φ).starProjection_apply_mem x).1
    have hφz : φ z = 0 := by
      dsimp [z]; rw [map_smul, smul_eq_mul, LinearMap.mem_ker.1
        ((subspaceOf useX useB B I J ⊓ LinearMap.ker φ).starProjection_apply_mem x).2, mul_zero]
    have hcost : (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + m ≤
        (fusedZeroMatrixBoxReg lam lam₀ B l u x).toReal := hdrop z hz_box hz_sub hφz
    have hmin := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx) z
    have hz_bot : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊥ :=
      fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u z
    have hz_top : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊤ := by
      rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hz_box
    rw [highOrderProxObj_apply, highOrderProxObj_apply,
      ← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hx)
        (fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u x),
      ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two] at hmin
    have h1MK : 1 + ‖x‖ / δ ≤ MK := by
      rw [hMK]; exact add_le_add_right (div_le_div_of_nonneg_right hx_norm hδ.le) 1
    have hzx_le : ‖z - x‖ ≤ MK * η :=
      hz_dist.trans (mul_le_mul_of_nonneg_right h1MK (norm_nonneg _))
    have hMK_nn : 0 ≤ MK := by
      have : 0 ≤ 1 + ‖x‖ / δ := by positivity
      linarith
    have hsq_diff : ‖u₀ - z‖ ^ 2 - ‖u₀ - x‖ ^ 2 ≤ (2 * R + MK * δ) * (MK * η) := by
      have h1 : ‖u₀ - z‖ - ‖u₀ - x‖ ≤ ‖z - x‖ := by
        have h1' := norm_sub_norm_le (u₀ - z) (u₀ - x)
        rwa [sub_sub_sub_cancel_left, norm_sub_rev x z] at h1'
      have h2 : ‖u₀ - z‖ + ‖u₀ - x‖ ≤ 2 * R + MK * δ := by
        have h3 : ‖u₀ - z‖ ≤ ‖u₀ - x‖ + ‖z - x‖ := by
          have h3' := norm_add_le (u₀ - x) (x - z)
          rwa [sub_add_sub_cancel, norm_sub_rev x z] at h3'
        have h4 : ‖z - x‖ ≤ MK * δ := hzx_le.trans (mul_le_mul_of_nonneg_left hηδ hMK_nn)
        linarith
      have hmul := mul_le_mul (h1.trans hzx_le) h2 (by positivity) (by positivity)
      linarith [show ‖u₀ - z‖ ^ 2 - ‖u₀ - x‖ ^ 2 =
        (‖u₀ - z‖ - ‖u₀ - x‖) * (‖u₀ - z‖ + ‖u₀ - x‖) by ring]
    have hm_le_A : m ≤ A * η := by
      have hdiff_div : (‖u₀ - z‖ ^ 2 - ‖u₀ - x‖ ^ 2) / (2 * γ) ≤ A * η :=
        calc
          (‖u₀ - z‖ ^ 2 - ‖u₀ - x‖ ^ 2) / (2 * γ)
            ≤ (2 * R + MK * δ) * (MK * η) / (2 * γ) :=
              div_le_div_of_nonneg_right hsq_diff (by positivity : (0 : ℝ) ≤ 2 * γ)
          _ = A * η := by rw [hA]; ring
      have hsub_le : (fusedZeroMatrixBoxReg lam lam₀ B l u x).toReal -
          (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal ≤
          (‖u₀ - z‖ ^ 2 - ‖u₀ - x‖ ^ 2) / (2 * γ) := by
        rw [sub_div]
        linarith
      linarith
    have hm_le_prod : m ≤ (A + 1) * Cmax * |φ x| := by
      have hη_le : η ≤ Cmax * |φ x| := hη_eq ▸ mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      have hA_le : A * η ≤ (A + 1) * (Cmax * |φ x|) :=
        mul_le_mul (by linarith) hη_le (norm_nonneg _) (by positivity)
      linarith
    have hdiv : m / ((A + 1) * Cmax) ≤ |φ x| :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    exact hν_r.trans hdiv
  · push Not at hηδ
    have hC_gt : δ < Cmax * |φ x| := by
      have h1 : η ≤ Cmax * |φ x| := hη_eq ▸ mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      linarith
    exact hν_l.trans ((div_le_iff₀ (by linarith)).2 (by linarith))

/-- Uniform nonzero-magnitude lower bound for proximal minimizers `x ∈ 𝒫_γ g(u₀)` when
`u₀ ∈ closedBall 0 R` and `0 ∈ int(boxSet l u)`. -/
theorem uniform_lb_fusedZeroMatrixBoxReg_ball {lam lam₀ γ R : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) (hγ : 0 < γ) (hR : 0 ≤ R) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u : EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u)) :
    ∃ ν > (0 : ℝ), ∀ u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ x ∈ highOrderProxOp (fusedZeroMatrixBoxReg lam lam₀ B l u) 2 γ u₀,
        (0 < lam → (ν : EReal) ≤ minSupportAbs x) ∧
        (0 < lam₀ → (ν : EReal) ≤ minSupportAbs (B.toEuclideanLin x)) := by
  classical
  by_cases hn : n = 0
  · subst hn; refine ⟨1, zero_lt_one, fun u₀ _ x _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · rw [coe_le_minSupportAbs_iff]; intro i; exact i.elim0
    · rw [coe_le_minSupportAbs_iff]; intro j hne
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, map_zero] at hne; exact False.elim (hne rfl)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hlu := mem_interior_boxSet_iff.1 h0
    let S : Finset ℝ :=
      (Finset.univ.image fun i : Fin n ↦ -l i) ∪ (Finset.univ.image fun i : Fin n ↦ u i)
    have hS : S.Nonempty := Finset.Nonempty.inl ⟨-l ⟨0, hn_pos⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let δ : ℝ := S.min' hS
    have hδ : 0 < δ := (Finset.lt_min'_iff S hS).2 fun r hr ↦ by
      rcases Finset.mem_union.1 hr with hr | hr
      · rcases Finset.mem_image.1 hr with ⟨i, _, rfl⟩
        have hli : l i < 0 := by simpa using (hlu i).1
        linarith
      · rcases Finset.mem_image.1 hr with ⟨i, _, rfl⟩
        simpa using (hlu i).2
    have hl_le : ∀ i : Fin n, l i ≤ -δ := fun i ↦ by
      have h1 : δ ≤ -l i := Finset.min'_le S _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      linarith
    have hu_le : ∀ i : Fin n, δ ≤ u i := fun i ↦
      Finset.min'_le S _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    let useX := decide (0 < lam); let useB := decide (0 < lam₀)
    have hC₁ : ∀ (IJ : Finset (Fin n) × Finset (Fin p)) (i₀ : Fin n),
        ∃ C ≥ (0 : ℝ), ∀ z ∈ subspaceOf useX useB B IJ.1 IJ.2,
          ‖z - (subspaceOf useX useB B IJ.1 IJ.2 ⊓
            LinearMap.ker (EuclideanSpace.proj i₀).toLinearMap).starProjection z‖ =
            C * |z i₀| := fun IJ i₀ ↦
      exists_norm_sub_starProjection_eq_mul_abs _ _
    have hC₂ : ∀ (IJ : Finset (Fin n) × Finset (Fin p)) (j₀ : Fin p),
        ∃ C ≥ (0 : ℝ), ∀ z ∈ subspaceOf useX useB B IJ.1 IJ.2,
          ‖z - (subspaceOf useX useB B IJ.1 IJ.2 ⊓ LinearMap.ker
            ((EuclideanSpace.proj j₀).toLinearMap.comp B.toEuclideanLin)).starProjection z‖ =
            C * |(B.toEuclideanLin z) j₀| := fun IJ j₀ ↦
      exists_norm_sub_starProjection_eq_mul_abs _ _
    choose C₁ hC₁_nn hC₁_eq using hC₁
    choose C₂ hC₂_nn hC₂_eq using hC₂
    let Cmax : ℝ := 1 + ∑ IJ : Finset (Fin n) × Finset (Fin p),
      ((∑ i₀ : Fin n, C₁ IJ i₀) + ∑ j₀ : Fin p, C₂ IJ j₀)
    have hCmax_ge : 1 ≤ Cmax := by
      have hs : 0 ≤ ∑ IJ : Finset (Fin n) × Finset (Fin p),
          ((∑ i₀ : Fin n, C₁ IJ i₀) + ∑ j₀ : Fin p, C₂ IJ j₀) :=
        Finset.sum_nonneg fun IJ _ ↦ add_nonneg
          (Finset.sum_nonneg fun i₀ _ ↦ hC₁_nn IJ i₀)
          (Finset.sum_nonneg fun j₀ _ ↦ hC₂_nn IJ j₀)
      dsimp [Cmax]; linarith
    have hC₁_le : ∀ IJ i₀, C₁ IJ i₀ ≤ Cmax := fun IJ i₀ ↦ by
      have hs₁ : C₁ IJ i₀ ≤ (∑ i : Fin n, C₁ IJ i) + ∑ j : Fin p, C₂ IJ j :=
        (Finset.single_le_sum (fun i _ ↦ hC₁_nn IJ i) (Finset.mem_univ i₀)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hC₂_nn IJ j))
      have hs₂ : (∑ i : Fin n, C₁ IJ i) + ∑ j : Fin p, C₂ IJ j ≤
          ∑ ab : Finset (Fin n) × Finset (Fin p),
            ((∑ i : Fin n, C₁ ab i) + ∑ j : Fin p, C₂ ab j) :=
        Finset.single_le_sum (fun ab _ ↦ add_nonneg (Finset.sum_nonneg fun i _ ↦ hC₁_nn ab i)
          (Finset.sum_nonneg fun j _ ↦ hC₂_nn ab j)) (Finset.mem_univ IJ)
      dsimp only [Cmax]; linarith
    have hC₂_le : ∀ IJ j₀, C₂ IJ j₀ ≤ Cmax := fun IJ j₀ ↦ by
      have hs₁ : C₂ IJ j₀ ≤ (∑ i : Fin n, C₁ IJ i) + ∑ j : Fin p, C₂ IJ j :=
        (Finset.single_le_sum (fun j _ ↦ hC₂_nn IJ j) (Finset.mem_univ j₀)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hC₁_nn IJ i))
      have hs₂ : (∑ i : Fin n, C₁ IJ i) + ∑ j : Fin p, C₂ IJ j ≤
          ∑ ab : Finset (Fin n) × Finset (Fin p),
            ((∑ i : Fin n, C₁ ab i) + ∑ j : Fin p, C₂ ab j) :=
        Finset.single_le_sum (fun ab _ ↦ add_nonneg (Finset.sum_nonneg fun i _ ↦ hC₁_nn ab i)
          (Finset.sum_nonneg fun j _ ↦ hC₂_nn ab j)) (Finset.mem_univ IJ)
      dsimp only [Cmax]; linarith
    let m : ℝ := min (if 0 < lam then lam else 1) (if 0 < lam₀ then lam₀ else 1)
    have hm : 0 < m := lt_min (by split_ifs with h <;> [exact h; exact zero_lt_one])
      (by split_ifs with h <;> [exact h; exact zero_lt_one])
    let MK : ℝ := 1 + 2 * R / δ
    have hMK : 1 ≤ MK := by dsimp [MK]; linarith [div_nonneg (mul_nonneg two_pos.le hR) hδ.le]
    let A : ℝ := ((2 * R + MK * δ) / (2 * γ)) * MK
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let ν : ℝ := min (δ / Cmax) (m / ((A + 1) * Cmax))
    have hν : 0 < ν := lt_min (div_pos hδ (by linarith)) (div_pos hm (by positivity))
    refine ⟨ν, hν, fun u₀ hu₀ x hx ↦ ?_⟩
    have hu₀_norm : ‖u₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₀
    have h0_box : (0 : EuclideanSpace ℝ (Fin n)) ∈ boxSet l u :=
      mem_boxSet_iff.2 fun i ↦
        ⟨le_of_lt (by simpa using (hlu i).1), le_of_lt (by simpa using (hlu i).2)⟩
    have hx_box : x ∈ boxSet l u := by
      rw [← effDom_fusedZeroMatrixBoxReg lam lam₀ B l u, mem_effDom_iff]
      exact apply_ne_top_of_mem_highOrderProxOp hx
    have hg0 : fusedZeroMatrixBoxReg lam lam₀ B l u 0 = 0 := by
      rw [fusedZeroMatrixBoxReg_of_mem h0_box]; simp [zeroNormCount_def]
    have hux_le : ‖u₀ - x‖ ≤ R := by
      have hmin := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx) 0
      rw [highOrderProxObj_apply, highOrderProxObj_apply, hg0, zero_add, sub_zero,
        ← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hx)
          (fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u x),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      have hgx_nn : 0 ≤ (fusedZeroMatrixBoxReg lam lam₀ B l u x).toReal :=
        EReal.toReal_nonneg (fusedZeroMatrixBoxReg_nonneg hlam hlam₀ B l u x)
      have hsq_le : ‖u₀ - x‖ ^ 2 ≤ R ^ 2 := by
        have h1 : ‖u₀ - x‖ ^ (2 : ℝ) / (2 * γ) ≤ ‖u₀‖ ^ (2 : ℝ) / (2 * γ) := by linarith
        rw [Real.rpow_two, Real.rpow_two] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
        rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at h2
        exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) hu₀_norm 2)
      exact (abs_le_of_sq_le_sq' hsq_le hR).2
    have hx_norm : ‖x‖ ≤ 2 * R := by
      have h1 : ‖x‖ ≤ ‖u₀‖ + ‖u₀ - x‖ := by
        simpa [sub_sub_cancel] using norm_sub_le u₀ (u₀ - x)
      linarith
    let I := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
    let J := Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin x) j ≠ 0
    have hUx : effSubspace lam lam₀ B x = subspaceOf useX useB B I J :=
      effSubspace_eq_subspaceOf B x
    have hx_sub : x ∈ subspaceOf useX useB B I J := by
      rw [← hUx]; exact mem_effSubspace_iff.2 ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
    refine ⟨fun hp ↦ coe_le_minSupportAbs_iff.2 fun i₀ hi₀ ↦ ?_,
        fun hp ↦ coe_le_minSupportAbs_iff.2 fun j₀ hj₀ ↦ ?_⟩
    · refine uniform_lb_coord_step hγ hδ hCmax_ge rfl rfl (min_le_left _ _) (min_le_right _ _)
        hA hl_le hu_le hx_box hx hux_le hx_norm hx_sub (EuclideanSpace.proj i₀).toLinearMap
        (C₁ (I, J) i₀) (hC₁_le _ _) (fun z hz ↦ by simpa using hC₁_eq (I, J) i₀ z hz)
        fun z hz_box hz_sub hzi₀ ↦ ?_
      have hzx_sub : z ∈ effSubspace lam lam₀ B x := hUx.symm ▸ hz_sub
      have hm_le : m ≤ lam := (min_le_left _ _).trans (by simp [hp])
      have hss : (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0) ⊂
          (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) := Finset.ssubset_iff_subset_ne.2
        ⟨fun i hi ↦ by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, fun hx0 ↦ hi.2 ((mem_effSubspace_iff.1 hzx_sub).1 hp i hx0)⟩,
        fun heq ↦ hi₀ (by
          have hi_x : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
          have hi_z : i₀ ∉ Finset.univ.filter fun i : Fin n ↦ z i ≠ 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            simpa using hzi₀
          exact absurd (heq ▸ hi_x) hi_z)⟩
      have hcard : zeroNormCount z + 1 ≤ zeroNormCount x := by
        rw [zeroNormCount_def, zeroNormCount_def]; exact Finset.card_lt_card hss
      have h1 : lam * (zeroNormCount z : ℝ) + lam ≤ lam * (zeroNormCount x : ℝ) := by
        have hcr : (zeroNormCount z : ℝ) + 1 ≤ zeroNormCount x := by exact_mod_cast hcard
        nlinarith
      have h2 : lam₀ * (zeroNormCount (B.toEuclideanLin z) : ℝ) ≤
          lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) := by
        rcases eq_or_lt_of_le hlam₀ with rfl | hp₀
        · simp
        · exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 (zeroNormCount_le_of_support ((mem_effSubspace_iff.1 hzx_sub).2 hp₀)))
            hp₀.le
      rw [toReal_fusedZeroMatrixBoxReg_of_mem hz_box, toReal_fusedZeroMatrixBoxReg_of_mem hx_box]
      linarith
    · refine uniform_lb_coord_step hγ hδ hCmax_ge rfl rfl (min_le_left _ _) (min_le_right _ _)
        hA hl_le hu_le hx_box hx hux_le hx_norm hx_sub
        ((EuclideanSpace.proj j₀).toLinearMap.comp B.toEuclideanLin)
        (C₂ (I, J) j₀) (hC₂_le _ _) (fun z hz ↦ by simpa using hC₂_eq (I, J) j₀ z hz)
        fun z hz_box hz_sub hzj₀ ↦ ?_
      have hzx_sub : z ∈ effSubspace lam lam₀ B x := hUx.symm ▸ hz_sub
      have hm_le : m ≤ lam₀ := (min_le_right _ _).trans (by simp [hp])
      have hss : (Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin z) j ≠ 0) ⊂
          (Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin x) j ≠ 0) :=
        Finset.ssubset_iff_subset_ne.2
          ⟨fun j hj ↦ by
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _,
              fun hx0 ↦ hj.2 ((mem_effSubspace_iff.1 hzx_sub).2 hp j hx0)⟩,
          fun heq ↦ hj₀ (by
            have hj_x : j₀ ∈ Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin x) j ≠ 0 :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩
            have hj_z : j₀ ∉ Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin z) j ≠ 0 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              exact hzj₀
            exact absurd (heq ▸ hj_x) hj_z)⟩
      have hcard : zeroNormCount (B.toEuclideanLin z) + 1 ≤
          zeroNormCount (B.toEuclideanLin x) := by
        rw [zeroNormCount_def, zeroNormCount_def]; exact Finset.card_lt_card hss
      have h2 : lam₀ * (zeroNormCount (B.toEuclideanLin z) : ℝ) + lam₀ ≤
          lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) := by
        have hcr : (zeroNormCount (B.toEuclideanLin z) : ℝ) + 1 ≤
            zeroNormCount (B.toEuclideanLin x) := by exact_mod_cast hcard
        nlinarith
      have h1 : lam * (zeroNormCount z : ℝ) ≤ lam * (zeroNormCount x : ℝ) := by
        rcases eq_or_lt_of_le hlam with rfl | hp₁
        · simp
        · exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 (zeroNormCount_le_of_support ((mem_effSubspace_iff.1 hzx_sub).1 hp₁)))
            hp₁.le
      rw [toReal_fusedZeroMatrixBoxReg_of_mem hz_box, toReal_fusedZeroMatrixBoxReg_of_mem hx_box]
      linarith

/-- Uniform nonzero-magnitude lower bound `Eq. (32)` (`[Wu–Pan–Yang 2024, Lemma 8]`)
for the proximal-gradient mapping `𝒯_*` when `0 < λ` and `0 < λ₀`. -/
theorem uniform_lb_pgMap_fusedZeroMatrixBoxReg {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L L₂ lam lam₀ lTilde : ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {l u : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hlam₀ : 0 < lam₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroMatrixBoxReg lam lam₀ B l u) L L₂)
    (hlTilde : 0 < lTilde) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ O) :
    ∃ ε₀ > (0 : ℝ), ∃ ν > (0 : ℝ),
      Metric.ball xBar ε₀ ⊆ O ∧
      ∀ y ∈ Metric.ball xBar ε₀,
        ∀ x ∈ pgMap f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde⁻¹ y,
          (ν : EReal) ≤ minSupportAbs x ∧ (ν : EReal) ≤ minSupportAbs (B.toEuclideanLin x) := by
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, _, _, _, _, hlip, _, _, _, _⟩
  obtain ⟨ε₀, hε₀, hball_O⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hxBar)
  let R : ℝ := ‖xBar - lTilde⁻¹ • gradient f xBar‖ + (1 + lTilde⁻¹ * L) * ε₀
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨ν, hν, hball⟩ := uniform_lb_fusedZeroMatrixBoxReg_ball hlam.le hlam₀.le
    (inv_pos.2 hlTilde) hR B h0
  refine ⟨ε₀, hε₀, ν, hν, hball_O, fun y hy x hx ↦ ?_⟩
  have hu_mem :
      y - lTilde⁻¹ • gradient f y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiff : y - lTilde⁻¹ • gradient f y - (xBar - lTilde⁻¹ • gradient f xBar) =
        (y - xBar) - lTilde⁻¹ • (gradient f y - gradient f xBar) := by rw [smul_sub]; abel
    have h1 : ‖y - lTilde⁻¹ • gradient f y - (xBar - lTilde⁻¹ • gradient f xBar)‖ ≤
        (1 + lTilde⁻¹ * L) * ‖y - xBar‖ := by
      rw [hdiff]
      have hns := norm_sub_le (y - xBar) (lTilde⁻¹ • (gradient f y - gradient f xBar))
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hlTilde).le] at hns
      linarith [mul_le_mul_of_nonneg_left (hlip y (hball_O hy) xBar hxBar)
        (inv_pos.2 hlTilde).le]
    have h2 : ‖y - lTilde⁻¹ • gradient f y‖ ≤
        ‖xBar - lTilde⁻¹ • gradient f xBar‖ +
          ‖y - lTilde⁻¹ • gradient f y - (xBar - lTilde⁻¹ • gradient f xBar)‖ := by
      simpa [add_sub_cancel] using norm_add_le (xBar - lTilde⁻¹ • gradient f xBar)
        (y - lTilde⁻¹ • gradient f y - (xBar - lTilde⁻¹ • gradient f xBar))
    have h3 : ‖y - xBar‖ ≤ ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.le
    nlinarith [show (0 : ℝ) ≤ 1 + lTilde⁻¹ * L by positivity]
  have hres := hball (y - lTilde⁻¹ • gradient f y) hu_mem x (mem_pgMap_iff.1 hx)
  exact ⟨hres.1 hlam, hres.2 hlam₀⟩

end UniformLowerBound

end Papers.arxiv_2509_05765
