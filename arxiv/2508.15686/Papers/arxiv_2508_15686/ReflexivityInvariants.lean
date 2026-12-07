module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Uniform
public import Papers.arxiv_2508_15686.SeparabilityAndInvariants

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Reflexivity Invariance, Non-Reflexive Banach Norms, and Uniform Convexity

This module formalizes the reflexivity invariance results, Corollary 3.8, and
the Section 3 concluding remark on uniform convexity of Isneri, Baca, and Fernandes (*Norms and
Non-Equivalence in Infinite-Dimensional Banach Spaces*, `arXiv:2508.15686`):
- Preservation of reflexivity (`IsReflexiveNorm`) under equivalent norms
  (`isReflexiveNorm_preservedUnderEquivNorms`), bijective linear isometries
  (`isReflexiveNorm_preservedUnderLinearIsometries`), and surjective real metric isometries via
  Mazur–Ulam (`isReflexiveNorm_preservedUnderIsometries_real`).
- Non-reflexivity of `ℓ^∞(ℕ, 𝕜)` (`lp_infty_not_reflexive`), proved via Hahn–Banach extension
  of the limit-like functional on `c₀₀ ⊕ 𝕜 · 1`.
- **Corollary 3.8** (`Ren-Jos-Luc__2025_.tex:495-497`, `reflexive_continuum_nonReflexive_norm`):
  every infinite-dimensional reflexive Banach space `(E, ‖·‖₁)` of cardinality `𝔠` admits a
  non-equivalent complete norm `‖·‖₂` under which `(E, ‖·‖₂)` is not reflexive.
- **Section 3 concluding remark** (`Ren-Jos-Luc__2025_.tex:502`, `euclidFin2Norm`, `sumFin2Norm`,
  `euclidFin2Norm_equiv_sumFin2Norm`, `euclidFin2Norm_uniformConvex`,
  `sumFin2Norm_not_uniformConvex`): on `ℝ² = Fin 2 → ℝ`, the Euclidean norm and the sum norm are
  equivalent, yet only the Euclidean norm is uniformly convex.

## Formalization Notes

- Corollary 3.8 (`Ren-Jos-Luc__2025_.tex:495-497`) implicitly assumes `E` is infinite-dimensional;
  the explicit hypothesis `¬ FiniteDimensional 𝕜 E` is included in
  `reflexive_continuum_nonReflexive_norm` (see `README.md ## Formalization Notes` and
  `Papers/arxiv_2508_15686/ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal ENNReal

universe u v

section ReflexivityPreservation

private def precompDual {𝕜 : Type*} [RCLike 𝕜] {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (u : A →L[𝕜] B) : StrongDual 𝕜 B →L[𝕜] StrongDual 𝕜 A :=
  let lin : StrongDual 𝕜 B →ₗ[𝕜] StrongDual 𝕜 A :=
    { toFun := fun g ↦ g.comp u
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
  { lin with
    cont := AddMonoidHomClass.continuous_of_bound lin.toAddMonoidHom ‖u‖
      (fun g ↦ (ContinuousLinearMap.opNorm_comp_le g u).trans_eq (mul_comm _ _)) }

private theorem bijective_inclusionInDoubleDual_of_cle {𝕜 : Type*} [RCLike 𝕜]
    (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃L[𝕜] Y)
    (hX : Function.Bijective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    Function.Bijective (NormedSpace.inclusionInDoubleDual 𝕜 Y) := by
  let pullXY : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := precompDual (e : X →L[𝕜] Y)
  let pullYX : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y := precompDual (e.symm : Y →L[𝕜] X)
  let e'' : StrongDual 𝕜 (StrongDual 𝕜 X) ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearEquiv.equivOfInverse (precompDual pullXY) (precompDual pullYX)
      (fun Φ ↦ ContinuousLinearMap.ext fun f ↦ congr_arg Φ
        (ContinuousLinearMap.ext fun x ↦ by
          change f (e.symm (e x)) = f x
          rw [e.symm_apply_apply]))
      (fun Ψ ↦ ContinuousLinearMap.ext fun g ↦ congr_arg Ψ
        (ContinuousLinearMap.ext fun y ↦ by
          change g (e (e.symm y)) = g y
          rw [e.apply_symm_apply]))
  have hcomm : ∀ x : X,
      e'' (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
        NormedSpace.inclusionInDoubleDual 𝕜 Y (e x) := by
    intro x
    ext g
    rfl
  have hcomp : (NormedSpace.inclusionInDoubleDual 𝕜 Y : Y → StrongDual 𝕜 (StrongDual 𝕜 Y)) =
      e'' ∘ (NormedSpace.inclusionInDoubleDual 𝕜 X) ∘ e.symm := by
    ext y
    simp only [Function.comp_apply, hcomm, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcomp]
  exact e''.bijective.comp (hX.comp e.symm.bijective)

private theorem isReflexiveNorm_iff_normedCarrier {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] (ν : VectorNorm 𝕜 X) :
    IsReflexiveNorm 𝕜 X ν ↔
      Function.Bijective (NormedSpace.inclusionInDoubleDual 𝕜 (NormedCarrier ν)) := by
  let _ := ν.toNormedAddCommGroup
  let _ := ν.toNormedSpace
  let e : X ≃ₗᵢ[𝕜] NormedCarrier ν :=
    { toFun := fun x ↦ ⟨x⟩
      invFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  exact ⟨fun h ↦ bijective_inclusionInDoubleDual_of_cle X (NormedCarrier ν)
      e.toContinuousLinearEquiv h,
    fun h ↦ bijective_inclusionInDoubleDual_of_cle (NormedCarrier ν) X
      e.symm.toContinuousLinearEquiv h⟩

private theorem isReflexiveNorm_of_linearEquiv_isometry {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Type*} [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (ν_X : VectorNorm 𝕜 X) (ν_Y : VectorNorm 𝕜 Y) (T : X ≃ₗ[𝕜] Y)
    (hisom : ∀ x : X, ν_Y (T x) = ν_X x)
    (hX : IsReflexiveNorm 𝕜 X ν_X) : IsReflexiveNorm 𝕜 Y ν_Y := by
  let lie : NormedCarrier ν_X ≃ₗᵢ[𝕜] NormedCarrier ν_Y :=
    { toFun := fun x : NormedCarrier ν_X ↦ ⟨T x.val⟩
      invFun := fun y : NormedCarrier ν_Y ↦ ⟨T.symm y.val⟩
      map_add' := fun x₁ x₂ ↦ NormedCarrier.ext (T.map_add x₁.val x₂.val)
      map_smul' := fun c x ↦ NormedCarrier.ext (T.map_smul c x.val)
      left_inv := fun ⟨x⟩ ↦ by simp
      right_inv := fun ⟨y⟩ ↦ by simp
      norm_map' := fun x ↦ hisom x.val }
  rw [isReflexiveNorm_iff_normedCarrier] at hX ⊢
  exact bijective_inclusionInDoubleDual_of_cle (NormedCarrier ν_X) (NormedCarrier ν_Y)
    lie.toContinuousLinearEquiv hX

/-- `VectorNorm.ofNormedSpace 𝕜 E` is reflexive if and only if
`NormedSpace.inclusionInDoubleDual 𝕜 E` is bijective. -/
theorem isReflexiveNorm_ofNormedSpace_iff (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsReflexiveNorm 𝕜 E (VectorNorm.ofNormedSpace 𝕜 E) ↔
      Function.Bijective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  rw [isReflexiveNorm_iff_normedCarrier]
  let e : NormedCarrier (VectorNorm.ofNormedSpace 𝕜 E) ≃ₗᵢ[𝕜] E :=
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  exact ⟨fun h ↦ bijective_inclusionInDoubleDual_of_cle _ E e.toContinuousLinearEquiv h,
    fun h ↦ bijective_inclusionInDoubleDual_of_cle E _ e.symm.toContinuousLinearEquiv h⟩

/-- Reflexivity (`IsReflexiveNorm 𝕜`) is preserved under equivalent norms. -/
theorem isReflexiveNorm_preservedUnderEquivNorms (𝕜 : Type*) [RCLike 𝕜] :
    PreservedUnderEquivNorms 𝕜 (IsReflexiveNorm 𝕜) := by
  intro X _ _ ν₁ ν₂ heq
  obtain ⟨hcont12, hcont21⟩ := (normsEquivalent_iff_continuous_id ν₁ ν₂).mp heq
  let clm12 : NormedCarrier ν₁ →L[𝕜] NormedCarrier ν₂ :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Metric.continuous_iff.mpr fun x ε hε ↦ by
        obtain ⟨δ, hδ, hmap⟩ :=
          (@Metric.continuous_iff X X ν₁.toNormedAddCommGroup.toPseudoMetricSpace
            ν₂.toNormedAddCommGroup.toPseudoMetricSpace id).mp hcont12 x.val ε hε
        exact ⟨δ, hδ, fun y hy ↦ hmap y.val hy⟩ }
  let clm21 : NormedCarrier ν₂ →L[𝕜] NormedCarrier ν₁ :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Metric.continuous_iff.mpr fun x ε hε ↦ by
        obtain ⟨δ, hδ, hmap⟩ :=
          (@Metric.continuous_iff X X ν₂.toNormedAddCommGroup.toPseudoMetricSpace
            ν₁.toNormedAddCommGroup.toPseudoMetricSpace id).mp hcont21 x.val ε hε
        exact ⟨δ, hδ, fun y hy ↦ hmap y.val hy⟩ }
  let e12 : NormedCarrier ν₁ ≃L[𝕜] NormedCarrier ν₂ :=
    ContinuousLinearEquiv.equivOfInverse clm12 clm21 (fun ⟨_⟩ ↦ rfl) (fun ⟨_⟩ ↦ rfl)
  rw [isReflexiveNorm_iff_normedCarrier ν₁, isReflexiveNorm_iff_normedCarrier ν₂]
  exact ⟨fun h1 ↦ bijective_inclusionInDoubleDual_of_cle (NormedCarrier ν₁) (NormedCarrier ν₂)
      e12 h1,
    fun h2 ↦ bijective_inclusionInDoubleDual_of_cle (NormedCarrier ν₂) (NormedCarrier ν₁)
      e12.symm h2⟩

/-- Reflexivity (`IsReflexiveNorm 𝕜`) is preserved under bijective linear isometries. -/
theorem isReflexiveNorm_preservedUnderLinearIsometries (𝕜 : Type*) [RCLike 𝕜] :
    PreservedUnderLinearIsometries 𝕜 (IsReflexiveNorm 𝕜) :=
  fun _ _ _ _ _ _ ν_X ν_Y T hisom hX ↦
    isReflexiveNorm_of_linearEquiv_isometry ν_X ν_Y T hisom hX

/-- Over `ℝ`, reflexivity (`IsReflexiveNorm ℝ`) is preserved under surjective metric
isometries `IsometryEquiv` by the Mazur–Ulam theorem. -/
theorem isReflexiveNorm_preservedUnderIsometries_real :
    PreservedUnderIsometries ℝ (IsReflexiveNorm ℝ) := by
  intro X Y _ _ _ _ ν_X ν_Y ⟨e⟩ hX
  let _ := ν_X.toNormedAddCommGroup.toPseudoEMetricSpace
  let _ := ν_Y.toNormedAddCommGroup.toPseudoEMetricSpace
  let eC : NormedCarrier ν_X ≃ᵢ NormedCarrier ν_Y :=
    { toFun := fun x ↦ ⟨e x.val⟩
      invFun := fun y ↦ ⟨e.symm y.val⟩
      left_inv := fun ⟨x⟩ ↦ by simp
      right_inv := fun ⟨y⟩ ↦ by simp
      isometry_toFun := fun x₁ x₂ ↦ e.isometry x₁.val x₂.val }
  rw [isReflexiveNorm_iff_normedCarrier] at hX ⊢
  exact bijective_inclusionInDoubleDual_of_cle (NormedCarrier ν_X) (NormedCarrier ν_Y)
    eC.toRealLinearIsometryEquiv.toContinuousLinearEquiv hX

end ReflexivityPreservation

section LpInftyAndCorollary3

private noncomputable def lpInftyOne (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
  ⟨fun _ : ℕ ↦ (1 : 𝕜), memℓp_infty_iff.mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

private theorem lpInftyOne_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    lpInftyOne 𝕜 n = 1 :=
  rfl

private theorem eventually_zero_of_mem_span_single {𝕜 : Type*} [RCLike 𝕜]
    {y : lp (fun _ : ℕ ↦ 𝕜) ⊤}
    (hy : y ∈ Submodule.span 𝕜 (Set.range (fun n : ℕ ↦ lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜)))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → y m = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨n + 1, fun m hm ↦ ?_⟩
    simp [lp.single_apply, Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm)]
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨N₁, hN₁⟩ := ihx; obtain ⟨N₂, hN₂⟩ := ihy
    exact ⟨max N₁ N₂, fun m hm ↦ by
      simp [hN₁ m ((le_max_left N₁ N₂).trans hm), hN₂ m ((le_max_right N₁ N₂).trans hm)]⟩
  | smul c x _ ihx =>
    obtain ⟨N, hN⟩ := ihx
    exact ⟨N, fun m hm ↦ by simp [hN m hm]⟩

private theorem lpInftyOne_not_mem_span_single (𝕜 : Type*) [RCLike 𝕜] :
    lpInftyOne 𝕜 ∉ Submodule.span 𝕜 (Set.range (fun n : ℕ ↦ lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜))) := by
  intro hmem
  obtain ⟨N, hN⟩ := eventually_zero_of_mem_span_single hmem
  have h1 := hN N le_rfl
  rw [lpInftyOne_apply] at h1
  exact one_ne_zero h1

private theorem exists_dual_vanish_single_one_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    ∃ g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤),
      (∀ n : ℕ, g (lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜)) = 0) ∧
      g (lpInftyOne 𝕜) = 1 := by
  let p : Subspace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
    Submodule.span 𝕜 (Set.range (fun n : ℕ ↦ lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜)))
  let q : Subspace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) := p ⊔ Submodule.span 𝕜 {lpInftyOne 𝕜}
  have hex_decomp : ∀ z : q,
      ∃ c : 𝕜, ∃ y ∈ p, (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) = y + c • lpInftyOne 𝕜 := by
    intro z
    obtain ⟨y, hy, w, hw, hzw⟩ := Submodule.mem_sup.mp z.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, y, hy, hzw.symm⟩
  have huniq_c : ∀ {c₁ c₂ : 𝕜} {y₁ y₂ : lp (fun _ : ℕ ↦ 𝕜) ⊤},
      y₁ ∈ p → y₂ ∈ p → y₁ + c₁ • lpInftyOne 𝕜 = y₂ + c₂ • lpInftyOne 𝕜 → c₁ = c₂ := by
    intro c₁ c₂ y₁ y₂ hy₁ hy₂ heq
    by_contra hne
    have hsub : (c₁ - c₂) • lpInftyOne 𝕜 = y₂ - y₁ := by
      have h1 : (y₁ + c₁ • lpInftyOne 𝕜) - y₁ - c₂ • lpInftyOne 𝕜 =
          (y₂ + c₂ • lpInftyOne 𝕜) - y₁ - c₂ • lpInftyOne 𝕜 := by rw [heq]
      have hL : (y₁ + c₁ • lpInftyOne 𝕜) - y₁ - c₂ • lpInftyOne 𝕜 =
          (c₁ - c₂) • lpInftyOne 𝕜 := by rw [sub_smul]; abel
      have hR : (y₂ + c₂ • lpInftyOne 𝕜) - y₁ - c₂ • lpInftyOne 𝕜 = y₂ - y₁ := by abel
      rwa [hL, hR] at h1
    have hmem : lpInftyOne 𝕜 ∈ p := by
      have hsmul : ((c₁ - c₂)⁻¹ * (c₁ - c₂)) • lpInftyOne 𝕜 =
          (c₁ - c₂)⁻¹ • (y₂ - y₁) := by rw [mul_smul, hsub]
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul
      rw [hsmul]; exact p.smul_mem _ (p.sub_mem hy₂ hy₁)
    exact lpInftyOne_not_mem_span_single 𝕜 hmem
  let φ_val : q → 𝕜 := fun z ↦ Classical.choose (hex_decomp z)
  have hφ_spec : ∀ z : q,
      ∃ y ∈ p, (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) = y + φ_val z • lpInftyOne 𝕜 :=
    fun z ↦ Classical.choose_spec (hex_decomp z)
  have hφ_eq : ∀ {z : q} {c : 𝕜} {y : lp (fun _ : ℕ ↦ 𝕜) ⊤},
      y ∈ p → (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) = y + c • lpInftyOne 𝕜 → φ_val z = c := by
    intro z c y hy hz
    obtain ⟨y₀, hy₀, hz₀⟩ := hφ_spec z
    exact huniq_c hy₀ hy (hz₀.symm.trans hz)
  let φ₀ : q →ₗ[𝕜] 𝕜 :=
    { toFun := φ_val
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨y₁, hy₁, hz₁⟩ := hφ_spec z₁; obtain ⟨y₂, hy₂, hz₂⟩ := hφ_spec z₂
        refine hφ_eq (p.add_mem hy₁ hy₂) ?_
        change (z₁ : lp (fun _ : ℕ ↦ 𝕜) ⊤) + (z₂ : lp (fun _ : ℕ ↦ 𝕜) ⊤) =
          (y₁ + y₂) + (φ_val z₁ + φ_val z₂) • lpInftyOne 𝕜
        rw [hz₁, hz₂, add_smul]; abel
      map_smul' := fun a z ↦ by
        obtain ⟨y, hy, hz⟩ := hφ_spec z
        refine hφ_eq (p.smul_mem a hy) ?_
        change a • (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) = a • y + (a * φ_val z) • lpInftyOne 𝕜
        rw [hz, smul_add, mul_smul] }
  have hφ_bound : ∀ z : q, ‖φ₀ z‖ ≤ 1 * ‖z‖ := by
    intro z; rw [one_mul]
    obtain ⟨y, hy, hz⟩ := hφ_spec z
    obtain ⟨N, hN⟩ := eventually_zero_of_mem_span_single hy
    have hzN : (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) N = φ_val z := by
      rw [hz, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        hN N le_rfl, lpInftyOne_apply, smul_eq_mul, mul_one, zero_add]
    change ‖φ_val z‖ ≤ ‖(z : lp (fun _ : ℕ ↦ 𝕜) ⊤)‖
    rw [← hzN]
    exact lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) ENNReal.top_ne_zero
      (z : lp (fun _ : ℕ ↦ 𝕜) ⊤) N
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq q
    { φ₀ with cont := AddMonoidHomClass.continuous_of_bound φ₀.toAddMonoidHom 1 hφ_bound }
  refine ⟨g, fun n ↦ ?_, ?_⟩
  · let sn : q := ⟨lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜),
      Submodule.mem_sup_left (Submodule.subset_span ⟨n, rfl⟩)⟩
    exact (hg sn).trans (hφ_eq (Submodule.subset_span ⟨n, rfl⟩) (by simp [sn]))
  · let s1 : q := ⟨lpInftyOne 𝕜,
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self (lpInftyOne 𝕜))⟩
    exact (hg s1).trans (hφ_eq p.zero_mem (by simp [s1]))

/-- The bounded sequence space `ℓ^∞(ℕ, 𝕜)` is not reflexive. -/
theorem lp_infty_not_reflexive (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsReflexiveNorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)
      (VectorNorm.ofNormedSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) ⊤ := fun n ↦ lp.single (⊤ : ℝ≥0∞) n (1 : 𝕜)
  have hsum_bound : ∀ f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤),
      Summable (fun n : ℕ ↦ f (e n)) ∧ ‖∑' n : ℕ, f (e n)‖ ≤ ‖f‖ := by
    intro f
    have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖f (e n)‖ ≤ ‖f‖ := by
      intro N
      let ε : ℕ → 𝕜 := fun n ↦
        if f (e n) = 0 then 1 else star (f (e n)) / ((‖f (e n)‖ : ℝ) : 𝕜)
      have hε_norm : ∀ n : ℕ, ‖ε n‖ = 1 := by
        intro n; dsimp only [ε]; split_ifs with h0
        · exact norm_one
        · have hn0 : ‖f (e n)‖ ≠ 0 := norm_ne_zero_iff.mpr h0
          rw [norm_div, norm_star, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr h0),
            div_self hn0]
      have hε_mul : ∀ n : ℕ, ε n * f (e n) = ((‖f (e n)‖ : ℝ) : 𝕜) := by
        intro n; dsimp only [ε]; split_ifs with h0
        · simp [h0]
        · have hn0 : ((‖f (e n)‖ : ℝ) : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
            mul_div_cancel_left₀ _ hn0]
      let sN : lp (fun _ : ℕ ↦ 𝕜) ⊤ := ∑ n ∈ Finset.range N, ε n • e n
      have hsN_norm : ‖sN‖ ≤ 1 := by
        rw [lp.norm_eq_ciSup]; refine ciSup_le fun m ↦ ?_
        have hval : sN m = ∑ n ∈ Finset.range N, ε n * (e n) m := by
          dsimp only [sN]; rw [lp.coeFn_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun n _ ↦ by simp
        rw [hval]
        by_cases hm : m < N
        · rw [Finset.sum_eq_single m]
          · dsimp only [e]; rw [lp.single_apply, Pi.single_eq_same, mul_one, hε_norm m]
          · intro n _ hnm; simp [e, lp.single_apply, Ne.symm hnm]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
        · have hzero : ∑ n ∈ Finset.range N, ε n * (e n) m = 0 := by
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            have hnm : m ≠ n :=
              Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hn) (not_lt.mp hm))
            simp [e, lp.single_apply, hnm]
          rw [hzero, norm_zero]; exact zero_le_one
      have hsum_eq : ((∑ n ∈ Finset.range N, ‖f (e n)‖ : ℝ) : 𝕜) = f sN := by
        dsimp only [sN]; rw [map_sum, RCLike.ofReal_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_eq_mul, hε_mul n]
      calc ∑ n ∈ Finset.range N, ‖f (e n)‖
        _ = ‖((∑ n ∈ Finset.range N, ‖f (e n)‖ : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ norm_nonneg _)]
        _ = ‖f sN‖ := by rw [hsum_eq]
        _ ≤ ‖f‖ * ‖sN‖ := f.le_opNorm sN
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hsN_norm (norm_nonneg f)
        _ = ‖f‖ := mul_one _
    have hsumm_norm : Summable (fun n : ℕ ↦ ‖f (e n)‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange
    refine ⟨Summable.of_norm hsumm_norm, ?_⟩
    calc ‖∑' n : ℕ, f (e n)‖
      _ ≤ ∑' n : ℕ, ‖f (e n)‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ‖f‖ := Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange
  let Φ_lin : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) →ₗ[𝕜] 𝕜 :=
    { toFun := fun f ↦ ∑' n : ℕ, f (e n)
      map_add' := fun f₁ f₂ ↦ by
        simp only [add_apply]; exact (hsum_bound f₁).1.tsum_add (hsum_bound f₂).1
      map_smul' := fun c f ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact (hsum_bound f).1.tsum_const_smul c }
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)) :=
    { Φ_lin with
      cont := AddMonoidHomClass.continuous_of_bound Φ_lin.toAddMonoidHom 1
        (fun f ↦ by rw [one_mul]; exact (hsum_bound f).2) }
  intro hbij_v
  have hbij : Function.Bijective
      (NormedSpace.inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)) :=
    (isReflexiveNorm_ofNormedSpace_iff 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)).mp hbij_v
  obtain ⟨x, hx⟩ := hbij.2 Φ
  have hx_eq : x = lpInftyOne 𝕜 := by
    ext k
    let evalk_lin : lp (fun _ : ℕ ↦ 𝕜) ⊤ →ₗ[𝕜] 𝕜 :=
      { toFun := fun y ↦ y k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let evalk : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
      { evalk_lin with
        cont := AddMonoidHomClass.continuous_of_bound evalk_lin.toAddMonoidHom 1
          (fun y ↦ by
            rw [one_mul]; exact lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) ENNReal.top_ne_zero y k) }
    have heval := congr_arg
      (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)) ↦ Ψ evalk) hx
    change x k = ∑' n : ℕ, (e n) k at heval
    have htsum : ∑' n : ℕ, (e n) k = 1 := by
      rw [tsum_eq_single k]
      · simp [e, lp.single_apply]
      · intro n hnk; simp [e, lp.single_apply, Ne.symm hnk]
    exact heval.trans htsum
  obtain ⟨g, hg_single, hg_one⟩ := exists_dual_vanish_single_one_eq_one 𝕜
  have hg := congr_arg
    (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)) ↦ Ψ g) hx
  change g x = ∑' n : ℕ, g (e n) at hg
  rw [hx_eq, hg_one] at hg
  have hzero : ∑' n : ℕ, g (e n) = 0 := by simp [e, hg_single]
  rw [hzero] at hg
  exact one_ne_zero hg

/-- **Corollary 3.8** (`Ren-Jos-Luc__2025_.tex:495-497`): If `(E, ‖·‖₁)` is an infinite-dimensional
reflexive Banach space with the cardinality of the continuum `𝔠`, then there exists a norm
`‖·‖₂` on `E` that is not equivalent to `‖·‖₁` and such that `(E, ‖·‖₂)` is not reflexive. -/
theorem reflexive_continuum_nonReflexive_norm {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] (ν₁ : VectorNorm 𝕜 E)
    (hc₁ : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E)
    (hcard : Cardinal.mk E = Cardinal.continuum.{v})
    (hrefl : IsReflexiveNorm 𝕜 E ν₁) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ ∧
      ¬ IsReflexiveNorm 𝕜 E ν₂ := by
  let E' := ULift.{u} Unit → E
  let F' := ULift.{v} Unit → lp (fun _ : ℕ ↦ 𝕜) ⊤
  let eE : E ≃ₗ[𝕜] E' :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f ⟨()⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext ⟨⟨⟩⟩; rfl }
  let eF : lp (fun _ : ℕ ↦ 𝕜) ⊤ ≃ₗ[𝕜] F' :=
    { toFun := fun y _ ↦ y, invFun := fun f ↦ f ⟨()⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext ⟨⟨⟩⟩; rfl }
  let ν₁' : VectorNorm 𝕜 E' :=
    @VectorNorm.induced 𝕜 _ E' _ _ E ν₁.toNormedAddCommGroup ν₁.toNormedSpace eE.symm
  let ν_F' : VectorNorm 𝕜 F' := VectorNorm.induced eF.symm
  have hcE' : @CompleteSpace E' ν₁'.toNormedAddCommGroup.toUniformSpace :=
    @lemma3_1_c 𝕜 _ E' _ _ E ν₁.toNormedAddCommGroup ν₁.toNormedSpace hc₁ eE.symm
  have hcF' : @CompleteSpace F' ν_F'.toNormedAddCommGroup.toUniformSpace := lemma3_1_c eF.symm
  have hinfE' : ¬ FiniteDimensional 𝕜 E' := fun _ ↦ hinf eE.symm.finiteDimensional
  have hinfF' : ¬ FiniteDimensional 𝕜 F' := fun _ ↦
    lp.not_finiteDimensional_top 𝕜 eF.symm.finiteDimensional
  have hcardE' : Cardinal.mk E' = Cardinal.continuum.{max u v} := by
    have h1 := Cardinal.lift_mk_eq'.mpr ⟨Equiv.funUnique (ULift.{u} Unit) E⟩
    rw [hcard, Cardinal.lift_continuum] at h1
    exact Cardinal.lift_inj.mp (h1.trans Cardinal.lift_continuum.symm)
  have hcardF' : Cardinal.mk F' = Cardinal.continuum.{max u v} := by
    have h1 := Cardinal.lift_mk_eq'.mpr
      ⟨Equiv.funUnique (ULift.{v} Unit) (lp (fun _ : ℕ ↦ 𝕜) ⊤)⟩
    rw [lp.card_top_eq_continuum 𝕜, Cardinal.lift_continuum] at h1
    exact Cardinal.lift_inj.mp (h1.trans Cardinal.lift_continuum.symm)
  have hreflE' : IsReflexiveNorm 𝕜 E' ν₁' :=
    isReflexiveNorm_of_linearEquiv_isometry ν₁ ν₁' eE
      (fun x ↦ by
        change ν₁ (eE.symm (eE x)) = ν₁ x
        rw [eE.symm_apply_apply])
      hrefl
  have hnotReflF' : ¬ IsReflexiveNorm 𝕜 F' ν_F' := by
    intro hreflF'
    apply lp_infty_not_reflexive 𝕜
    exact isReflexiveNorm_of_linearEquiv_isometry ν_F'
      (VectorNorm.ofNormedSpace 𝕜 _) eF.symm (fun _ ↦ rfl) hreflF'
  obtain ⟨ν₂', hc₂', hneq', hnotRefl₂'⟩ :=
    theorem1_5 ν₁' ν_F' hcE' hcF' hinfE' hinfF' (hcardE'.trans hcardF'.symm)
      (IsReflexiveNorm 𝕜)
      (isReflexiveNorm_preservedUnderEquivNorms 𝕜)
      (isReflexiveNorm_preservedUnderLinearIsometries 𝕜)
      hreflE' hnotReflF'
  let ν₂ : VectorNorm 𝕜 E :=
    @VectorNorm.induced 𝕜 _ E _ _ E' ν₂'.toNormedAddCommGroup ν₂'.toNormedSpace eE
  have hc₂ : @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace :=
    @lemma3_1_c 𝕜 _ E _ _ E' ν₂'.toNormedAddCommGroup ν₂'.toNormedSpace hc₂' eE
  have hneq : ¬ NormsEquivalent ν₁ ν₂ := by
    rw [normsEquivalent_iff]
    rintro ⟨c₁, c₂, hc₁_pos, hc₂_pos, hb⟩
    apply hneq'
    rw [normsEquivalent_iff]
    refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun u ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hb (eE.symm u)
    have hv1 : ν₁' u = ν₁ (eE.symm u) := rfl
    have hv2 : ν₂ (eE.symm u) = ν₂' u := by
      change ν₂' (eE (eE.symm u)) = ν₂' u
      rw [eE.apply_symm_apply]
    exact ⟨hv1.symm ▸ h1, hv2 ▸ h2⟩
  have hnotRefl₂ : ¬ IsReflexiveNorm 𝕜 E ν₂ := by
    intro hrefl₂
    exact hnotRefl₂'
      (isReflexiveNorm_of_linearEquiv_isometry ν₂ ν₂' eE (fun _ ↦ rfl) hrefl₂)
  exact ⟨ν₂, hc₂, hneq, hnotRefl₂⟩

end LpInftyAndCorollary3

section UniformConvexityRemark

private theorem euclidFin2Norm_eq_norm_toLp (x : Fin 2 → ℝ) :
    √(x 0 ^ 2 + x 1 ^ 2) = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Euclidean norm `‖x‖_e = √(x₀² + x₁²)` on `ℝ² = Fin 2 → ℝ`. -/
@[expose] noncomputable def euclidFin2Norm : VectorNorm ℝ (Fin 2 → ℝ) where
  toFun x := √(x 0 ^ 2 + x 1 ^ 2)
  map_zero' := by simp
  add_le' u v := by
    simp only [euclidFin2Norm_eq_norm_toLp]
    exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  neg' u := by simp
  eq_zero_of_map_eq_zero' u hu := by
    rw [euclidFin2Norm_eq_norm_toLp, norm_eq_zero] at hu
    exact congr_arg WithLp.ofLp hu
  map_smul' c u := by
    simp only [euclidFin2Norm_eq_norm_toLp]
    exact norm_smul c (WithLp.toLp 2 u)

@[simp]
theorem euclidFin2Norm_apply (x : Fin 2 → ℝ) :
    euclidFin2Norm x = √(x 0 ^ 2 + x 1 ^ 2) :=
  rfl

/-- The sum norm `‖x‖_s = |x₀| + |x₁|` on `ℝ² = Fin 2 → ℝ`. -/
@[expose] def sumFin2Norm : VectorNorm ℝ (Fin 2 → ℝ) where
  toFun x := |x 0| + |x 1|
  map_zero' := by simp
  add_le' u v := by
    simp only [Pi.add_apply]
    linarith [abs_add_le (u 0) (v 0), abs_add_le (u 1) (v 1)]
  neg' u := by simp [abs_neg]
  eq_zero_of_map_eq_zero' u hu := by
    ext i
    fin_cases i
    · have h0 : |u 0| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
      exact abs_eq_zero.mp h0
    · have h1 : |u 1| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
      exact abs_eq_zero.mp h1
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    ring

@[simp]
theorem sumFin2Norm_apply (x : Fin 2 → ℝ) :
    sumFin2Norm x = |x 0| + |x 1| :=
  rfl

/-- **Section 3 concluding remark** (`Ren-Jos-Luc__2025_.tex` line 502): on `ℝ²`, the Euclidean
norm `euclidFin2Norm` and the sum norm `sumFin2Norm` are equivalent. -/
theorem euclidFin2Norm_equiv_sumFin2Norm :
    NormsEquivalent euclidFin2Norm sumFin2Norm := by
  rw [normsEquivalent_iff]
  refine ⟨1, 2, zero_lt_one, zero_lt_two, fun u ↦ ?_⟩
  simp only [euclidFin2Norm_apply, sumFin2Norm_apply, one_mul]
  have h1 : √(u 0 ^ 2 + u 1 ^ 2) ≤ |u 0| + |u 1| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul : 0 ≤ 2 * |u 0| * |u 1| := by positivity
    nlinarith [sq_abs (u 0), sq_abs (u 1)]
  have h20 : |u 0| ≤ √(u 0 ^ 2 + u 1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (u 1)))
  have h21 : |u 1| ≤ √(u 0 ^ 2 + u 1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (u 0)))
  exact ⟨h1, by linarith⟩

/-- **Section 3 concluding remark** (`Ren-Jos-Luc__2025_.tex` line 502): on `ℝ²`, the Euclidean
norm `euclidFin2Norm` is uniformly convex. -/
theorem euclidFin2Norm_uniformConvex :
    @UniformConvexSpace (Fin 2 → ℝ)
      euclidFin2Norm.toNormedAddCommGroup.toSeminormedAddCommGroup := by
  let _ := euclidFin2Norm.toNormedAddCommGroup
  refine @UniformConvexSpace.mk (Fin 2 → ℝ)
    euclidFin2Norm.toNormedAddCommGroup.toSeminormedAddCommGroup ?_
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ :=
    UniformConvexSpace.uniform_convex (E := EuclideanSpace ℝ (Fin 2)) hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  change euclidFin2Norm (x + y) ≤ 2 - δ
  change euclidFin2Norm x = 1 at hx
  change euclidFin2Norm y = 1 at hy
  change ε ≤ euclidFin2Norm (x - y) at hxy
  rw [euclidFin2Norm_apply, euclidFin2Norm_eq_norm_toLp] at hx hy hxy ⊢
  exact hunif hx hy hxy

/-- **Section 3 concluding remark** (`Ren-Jos-Luc__2025_.tex` line 502): on `ℝ²`, the sum norm
`sumFin2Norm` is not uniformly convex, showing that uniform convexity is not preserved under
equivalent norms. -/
theorem sumFin2Norm_not_uniformConvex :
    ∀ _ : @UniformConvexSpace (Fin 2 → ℝ)
      sumFin2Norm.toNormedAddCommGroup.toSeminormedAddCommGroup, False := by
  intro inst
  let _ := sumFin2Norm.toNormedAddCommGroup
  obtain ⟨δ, hδ, hunif⟩ :=
    @UniformConvexSpace.uniform_convex (Fin 2 → ℝ)
      sumFin2Norm.toNormedAddCommGroup.toSeminormedAddCommGroup inst 2 zero_lt_two
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hx : @norm (Fin 2 → ℝ) sumFin2Norm.toNormedAddCommGroup.toNorm x = 1 := by
    change sumFin2Norm ![1, 0] = 1
    simp
  have hy : @norm (Fin 2 → ℝ) sumFin2Norm.toNormedAddCommGroup.toNorm y = 1 := by
    change sumFin2Norm ![0, 1] = 1
    simp
  have hxy : (2 : ℝ) ≤
      @norm (Fin 2 → ℝ) sumFin2Norm.toNormedAddCommGroup.toNorm (x - y) := by
    change (2 : ℝ) ≤ sumFin2Norm (![1, 0] - ![0, 1])
    simp [abs_neg]
    norm_num
  have hadd : @norm (Fin 2 → ℝ) sumFin2Norm.toNormedAddCommGroup.toNorm (x + y) ≤ 2 - δ :=
    hunif hx hy hxy
  have hadd2 : @norm (Fin 2 → ℝ) sumFin2Norm.toNormedAddCommGroup.toNorm (x + y) = 2 := by
    change sumFin2Norm (![1, 0] + ![0, 1]) = 2
    simp
    norm_num
  linarith

end UniformConvexityRemark

end Papers.arxiv_2508_15686
