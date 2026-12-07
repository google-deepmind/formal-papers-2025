module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07806.Convergence
public import Papers.arxiv_2509_07806.RidgeAndWitness

/-!
# Kernel-Family Instantiations and Proposition 3.1 Counterexample

Section 4 (lines 454–476) and Subsection 3.1 (lines 328–374,
Proposition 3.1) of `MainArXive.tex` (`arXiv:2509.07806v1`) under
standard Lean axioms:
1. Strict positive definiteness and regularity (`Continuous` / `ContDiff`) of `twoLayeredKernel` for
   the Gaussian (`gaussianRBF`), Matérn-$C^0$ (`maternC0Profile c`), and Matérn-$C^2$
   (`maternC2Profile c`) radial profiles.
2. Concrete 2L convergence instantiations on `unitCube d`, `rotatedWitnessWeight`, and the
   non-convex compact interior-cone domain `lShapeDomain` for Gaussian ($\gamma \ge 1$) and
   Matérn-$C^2$ ($\gamma = 1$) kernels.
3. Standing-assumption-compliant Gaussian counterexample on `unitCube 1` refuting the printed norm
   factor and error inequality of Proposition 3.1 (`exists_counterexample_printed_prop31_bound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806

open Matrix Set RadialBasis
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Two-Layered Kernel Family SPD and Regularity Theorems -/

section KernelFamilies

/-- Strict positive definiteness of `twoLayeredKernel gaussianRBF S` whenever `IsUnit S.det`. -/
theorem isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    Matrix.IsStrictlyPosDefKernel (twoLayeredKernel gaussianRBF S) :=
  isStrictlyPosDefKernel_iff_posDef.mpr (posDef_twoLayeredKernel_gaussianRBF hS)

/-- Unit-scale `isotropicKernel (maternC0Profile c) 1` equals `maternC0Kernel c`. -/
theorem isotropicKernel_maternC0Profile_one {d : ℕ} (c : ℝ) :
    isotropicKernel (maternC0Profile c) 1 = maternC0Kernel (E := EuclideanSpace ℝ (Fin d)) c := by
  ext x z; rw [isotropicKernel_one_apply, maternC0Kernel_def]

/-- Strict positive definiteness of `twoLayeredKernel (maternC0Profile c) S` for `0 < c` and
`IsUnit S.det`. -/
theorem isStrictlyPosDefKernel_twoLayeredKernel_maternC0 {d : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    Matrix.IsStrictlyPosDefKernel (twoLayeredKernel (maternC0Profile c) S) := by
  have heq : twoLayeredKernel (maternC0Profile c) S =
      fun x z ↦ maternC0Kernel c (Matrix.toEuclideanLin S x) (Matrix.toEuclideanLin S z) := by
    ext x z; rw [← pullbackKernel_isotropicKernel_one, pullbackKernel_def,
      isotropicKernel_maternC0Profile_one]
  rw [heq]; exact (isStrictlyPosDefKernel_maternC0Kernel hc).comp_injective fun u v huv ↦
    (S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)).injective
      (by simpa [Matrix.toEuclideanCLE_apply] using huv)

/-- Joint continuity of `Function.uncurry (twoLayeredKernel (maternC0Profile c) S)`. -/
theorem continuous_uncurry_twoLayeredKernel_maternC0 {d : ℕ} (c : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (Function.uncurry (twoLayeredKernel (maternC0Profile c) S)) := by
  let LS := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have heq : Function.uncurry (twoLayeredKernel (maternC0Profile c) S) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ maternC0Kernel c p.1 p.2) ∘
        fun p ↦ (LS p.1, LS p.2) := by
    ext ⟨x, z⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair, LS,
      Matrix.toEuclideanCLM_apply]
    rw [← pullbackKernel_isotropicKernel_one, pullbackKernel_def,
      isotropicKernel_maternC0Profile_one]
  rw [heq]; exact (continuous_maternC0Kernel c).comp
    ((LS.continuous.comp continuous_fst).prodMk (LS.continuous.comp continuous_snd))

/-- Unit-scale `isotropicKernel (maternC2Profile c) 1` equals `maternC2Kernel c`. -/
theorem isotropicKernel_maternC2Profile_one {d : ℕ} (c : ℝ) :
    isotropicKernel (maternC2Profile c) 1 = maternC2Kernel (E := EuclideanSpace ℝ (Fin d)) c := by
  ext x z; rw [isotropicKernel_one_apply, maternC2Kernel_def]

/-- Strict positive definiteness of `twoLayeredKernel (maternC2Profile c) S` for `0 < c` and
`IsUnit S.det`. -/
theorem isStrictlyPosDefKernel_twoLayeredKernel_maternC2 {d : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    Matrix.IsStrictlyPosDefKernel (twoLayeredKernel (maternC2Profile c) S) := by
  have heq : twoLayeredKernel (maternC2Profile c) S =
      fun x z ↦ maternC2Kernel c (Matrix.toEuclideanLin S x) (Matrix.toEuclideanLin S z) := by
    ext x z; rw [← pullbackKernel_isotropicKernel_one, pullbackKernel_def,
      isotropicKernel_maternC2Profile_one]
  rw [heq]; exact (isStrictlyPosDefKernel_maternC2Kernel hc).comp_injective fun u v huv ↦
    (S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)).injective
      (by simpa [Matrix.toEuclideanCLE_apply] using huv)

/-- Global $C^2$ regularity of `Function.uncurry (twoLayeredKernel (maternC2Profile c) S)`. -/
theorem contDiff_uncurry_twoLayeredKernel_maternC2 {d : ℕ} (c : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ 2 (Function.uncurry (twoLayeredKernel (maternC2Profile c) S)) := by
  let LS := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have heq : Function.uncurry (twoLayeredKernel (maternC2Profile c) S) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ maternC2Kernel c p.1 p.2) ∘
        fun p ↦ (LS p.1, LS p.2) := by
    ext ⟨x, z⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair, LS,
      Matrix.toEuclideanCLM_apply]
    rw [← pullbackKernel_isotropicKernel_one, pullbackKernel_def,
      isotropicKernel_maternC2Profile_one]
  rw [heq]; exact (contDiff_maternC2Kernel c).comp
    ((LS.contDiff.comp contDiff_fst).prodMk (LS.contDiff.comp contDiff_snd))

end KernelFamilies

/-! ### 2. Concrete 2L Convergence Instantiations on `unitCube` and `rotatedWitnessWeight` -/

section ConcreteInstantiations

/-- Concrete 2L convergence instantiation on `unitCube d` (`d ≥ 1`) with invertible `S` and
`twoLayeredKernel gaussianRBF S` for every smoothness order `γ ≥ 1`. -/
theorem exists_abs_sub_nodalInterpolant_gaussian_unitCube (d : ℕ) [NeZero d] {γ : ℕ} (hγ : 1 ≤ γ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    (let hk_tl := twoLayeredPosSemidef (unitCube d)
        (isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF hS)
    let : RKHS ℝ hk_tl.KolmogorovSpace (unitCube d) ℝ := hk_tl.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → unitCube d),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S (unitCube d)) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S (unitCube d)) ∧
        ∀ (f : hk_tl.KolmogorovSpace) (y : unitCube d),
          |f y - nodalInterpolant (twoLayeredKernel gaussianRBF S) (fun j ↦ (x j).1)
              (fun j ↦ f (x j)) y.1| ≤ twoLayeredPowerBound C C₂ γ S (unitCube d)
            (isotropicKernel gaussianRBF 1) x y * ‖f‖) := by
  obtain ⟨R, _, θ, _, hcone⟩ := Metric.exists_hasInteriorConeCondition_Icc_pi d
  have ⟨h₀, hh₀, C₂, hC₂, C, hC, hmain⟩ :=
    exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow hγ (isCompact_unitCube d)
      (by simpa only [unitCube_def] using hcone) hS
      ((isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF hS).comp_injective
        Subtype.val_injective) (((contDiff_twoLayeredKernel_gaussianRBF S).of_le le_top).contDiffOn)
  exact ⟨h₀, hh₀, C₂, hC₂, C, hC,
    fun x hx hh ↦ ⟨(hmain x hx hh).1, fun f y ↦ ((hmain x hx hh).2 f y).2⟩⟩

/-- Concrete 2L convergence instantiation on `unitCube d` (`d ≥ 1`) with invertible `S` and
`twoLayeredKernel (maternC2Profile c) S` (`0 < c`, smoothness order `γ = 1`). -/
theorem exists_abs_sub_nodalInterpolant_maternC2_unitCube (d : ℕ) [NeZero d] {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    (let hk_tl := twoLayeredPosSemidef (unitCube d)
        (isStrictlyPosDefKernel_twoLayeredKernel_maternC2 hc hS)
    let : RKHS ℝ hk_tl.KolmogorovSpace (unitCube d) ℝ := hk_tl.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → unitCube d),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S (unitCube d)) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S (unitCube d)) ∧
        ∀ (f : hk_tl.KolmogorovSpace) (y : unitCube d),
          |f y - nodalInterpolant (twoLayeredKernel (maternC2Profile c) S) (fun j ↦ (x j).1)
              (fun j ↦ f (x j)) y.1| ≤ twoLayeredPowerBound C C₂ 1 S (unitCube d)
            (maternC2Kernel c) x y * ‖f‖) := by
  obtain ⟨R, _, θ, _, hcone⟩ := Metric.exists_hasInteriorConeCondition_Icc_pi d
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hmain⟩ :=
    exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow le_rfl
      (isCompact_unitCube d) (by simpa only [unitCube_def] using hcone) hS
      ((isStrictlyPosDefKernel_twoLayeredKernel_maternC2 hc hS).comp_injective
        Subtype.val_injective) (contDiff_uncurry_twoLayeredKernel_maternC2 c S).contDiffOn
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun x hx hh ↦ ⟨(hmain x hx hh).1, fun f y ↦ ?_⟩⟩
  have hb := ((hmain x hx hh).2 f y).2
  rw [twoLayeredPowerBound_def, pow_one] at hb ⊢
  rw [isotropicKernel_maternC2Profile_one] at hb
  exact hb

/-- Non-diagonal 2D convergence witness on `unitCube 2` with `rotatedWitnessWeight` for both
`gaussianRBF` (`γ ≥ 1`) and `maternC2Profile c` (`0 < c`, `γ = 1`). -/
theorem rotatedWitness_convergence_gaussian_and_maternC2 {γ : ℕ} (hγ : 1 ≤ γ) {c : ℝ}
    (hc : 0 < c) :
    ¬ rotatedWitnessWeight.IsDiag ∧ ¬ (shapeMatrix rotatedWitnessWeight).IsDiag ∧
    (let hkG := twoLayeredPosSemidef (unitCube 2)
        (isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF isUnit_det_rotatedWitnessWeight)
    let : RKHS ℝ hkG.KolmogorovSpace (unitCube 2) ℝ := hkG.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → unitCube 2),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes rotatedWitnessWeight x))
          (mappedDomain rotatedWitnessWeight (unitCube 2)) ≤ h₀ →
        ∀ (f : hkG.KolmogorovSpace) (y : unitCube 2),
          |f y - nodalInterpolant (twoLayeredKernel gaussianRBF rotatedWitnessWeight)
              (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ rotatedWitnessWeight (unitCube 2)
              (isotropicKernel gaussianRBF 1) x y * ‖f‖) ∧
    (let hkM := twoLayeredPosSemidef (unitCube 2)
        (isStrictlyPosDefKernel_twoLayeredKernel_maternC2 hc isUnit_det_rotatedWitnessWeight)
    let : RKHS ℝ hkM.KolmogorovSpace (unitCube 2) ℝ := hkM.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → unitCube 2),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes rotatedWitnessWeight x))
          (mappedDomain rotatedWitnessWeight (unitCube 2)) ≤ h₀ →
        ∀ (f : hkM.KolmogorovSpace) (y : unitCube 2),
          |f y - nodalInterpolant (twoLayeredKernel (maternC2Profile c) rotatedWitnessWeight)
              (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ 1 rotatedWitnessWeight (unitCube 2)
              (maternC2Kernel c) x y * ‖f‖) := by
  refine ⟨not_isDiag_rotatedWitnessWeight, not_isDiag_shapeMatrix_rotatedWitnessWeight, ?_, ?_⟩
  · obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hG⟩ :=
      exists_abs_sub_nodalInterpolant_gaussian_unitCube 2 hγ isUnit_det_rotatedWitnessWeight
    exact ⟨h₀, hh₀, C₂, hC₂, C, hC, fun x hx hh f y ↦ (hG x hx hh).2 f y⟩
  · obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hM⟩ :=
      exists_abs_sub_nodalInterpolant_maternC2_unitCube 2 hc isUnit_det_rotatedWitnessWeight
    exact ⟨h₀, hh₀, C₂, hC₂, C, hC, fun x hx hh f y ↦ (hM x hx hh).2 f y⟩

/-- Non-convex compact L-shaped domain $([0, 2] \times [0, 1]) \cup ([0, 1] \times [0, 2])$ in
$\mathbb{R}^2$. -/
def lShapeDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (![2, 1] i)} ∪
    {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (![1, 2] i)}

theorem lShapeDomain_def :
    lShapeDomain =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (![2, 1] i)} ∪
        {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (![1, 2] i)} := by
  rfl

private lemma isCompact_box0_twoD (b : Fin 2 → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (b i)} := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (b i)} =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (b i)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma convex_box0_twoD (b : Fin 2 → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (b i)} := by
  intro x hx y hy a b' ha hb' hab i
  exact (convex_Icc (0 : ℝ) (b i)) (hx i) (hy i) ha hb' hab

private lemma nonempty_interior_box0_twoD {b : Fin 2 → ℝ} (hb : ∀ i : Fin 2, 0 < b i) :
    (interior
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (b i)}).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Set.Ioo (0 : ℝ) (b i))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hU_sub : U ⊆ {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) (b i)} :=
    fun x hx i ↦ Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  refine ⟨WithLp.toLp 2 (fun i ↦ b i / 2), interior_maximal hU_sub hU_open ?_⟩
  intro i _
  exact ⟨half_pos (hb i), half_lt_self (hb i)⟩

private lemma hasInteriorConeCondition_union {d : ℕ} {R₁ θ₁ R₂ θ₂ : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Metric.HasInteriorConeCondition R₁ θ₁ A)
    (hB : Metric.HasInteriorConeCondition R₂ θ₂ B) :
    Metric.HasInteriorConeCondition (min R₁ R₂) (min θ₁ θ₂) (A ∪ B) := by
  refine ⟨lt_min hA.1 hB.1, ⟨lt_min hA.2.1.1 hB.2.1.1,
    min_lt_of_left_lt hA.2.1.2⟩, fun x hx ↦ ?_⟩
  have hmono : ∀ {R θ R' θ' : ℝ} {ξ : EuclideanSpace ℝ (Fin d)},
      0 ≤ θ → θ ≤ θ' → θ' ≤ Real.pi / 2 → R ≤ R' →
      Metric.euclideanCone x ξ θ R ⊆ Metric.euclideanCone x ξ θ' R' := by
    intro R θ R' θ' ξ hθ0 hθle hθpi hRle y hy
    refine ⟨hy.1.trans hRle, le_trans ?_ hy.2⟩
    exact mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (hθpi.trans (by linarith [Real.pi_pos])) hθle)
      (norm_nonneg _)
  rcases hx with hxA | hxB
  · obtain ⟨ξ, hξ, hcone⟩ := hA.2.2 x hxA
    refine ⟨ξ, hξ, (hmono (le_min hA.2.1.1.le hB.2.1.1.le) (min_le_left _ _) hA.2.1.2.le
      (min_le_left _ _)).trans (hcone.trans Set.subset_union_left)⟩
  · obtain ⟨ξ, hξ, hcone⟩ := hB.2.2 x hxB
    refine ⟨ξ, hξ, (hmono (le_min hA.2.1.1.le hB.2.1.1.le) (min_le_right _ _) hB.2.1.2.le
      (min_le_right _ _)).trans (hcone.trans Set.subset_union_right)⟩

/-- `lShapeDomain` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_lShapeDomain : IsCompact lShapeDomain :=
  (isCompact_box0_twoD ![2, 1]).union (isCompact_box0_twoD ![1, 2])

/-- `lShapeDomain` is not convex. -/
theorem not_convex_lShapeDomain : ¬ Convex ℝ lShapeDomain := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  have hp : p ∈ lShapeDomain := Or.inl fun i ↦ by fin_cases i <;> simp [p]
  have hq : q ∈ lShapeDomain := Or.inr fun i ↦ by fin_cases i <;> simp [q]
  have hmid : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ lShapeDomain :=
    hconv hp hq (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with h1 | h2
  · have := (h1 1).2; simp [p, q] at this; norm_num at this
  · have := (h2 0).2; simp [p, q] at this; norm_num at this

/-- `lShapeDomain` satisfies the interior cone condition. -/
theorem exists_hasInteriorConeCondition_lShapeDomain :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Metric.HasInteriorConeCondition R θ lShapeDomain := by
  obtain ⟨R₁, _, θ₁, _, hcone1⟩ := (convex_box0_twoD ![2, 1]).exists_hasInteriorConeCondition
    (isCompact_box0_twoD ![2, 1]).isBounded
    (nonempty_interior_box0_twoD fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨R₂, _, θ₂, _, hcone2⟩ := (convex_box0_twoD ![1, 2]).exists_hasInteriorConeCondition
    (isCompact_box0_twoD ![1, 2]).isBounded
    (nonempty_interior_box0_twoD fun i ↦ by fin_cases i <;> norm_num)
  have hu := hasInteriorConeCondition_union hcone1 hcone2
  exact ⟨min R₁ R₂, hu.1, min θ₁ θ₂, hu.2.1, hu⟩

/-- Non-convex 2D convergence witness on `lShapeDomain` for any invertible `S` with both
`gaussianRBF` (`γ ≥ 1`) and `maternC2Profile c` (`0 < c`, `γ = 1`). -/
theorem lShape_nonConvex_convergence_gaussian_and_maternC2 {γ : ℕ} (hγ : 1 ≤ γ) {c : ℝ}
    (hc : 0 < c) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : IsUnit S.det) :
    IsCompact lShapeDomain ∧ ¬ Convex ℝ lShapeDomain ∧
    (let hkG := twoLayeredPosSemidef lShapeDomain
        (isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF hS)
    let : RKHS ℝ hkG.KolmogorovSpace lShapeDomain ℝ := hkG.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → lShapeDomain),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S lShapeDomain) ≤ h₀ →
        ∀ (f : hkG.KolmogorovSpace) (y : lShapeDomain),
          |f y - nodalInterpolant (twoLayeredKernel gaussianRBF S) (fun j ↦ (x j).1)
              (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S lShapeDomain (isotropicKernel gaussianRBF 1) x y *
              ‖f‖) ∧
    (let hkM := twoLayeredPosSemidef lShapeDomain
        (isStrictlyPosDefKernel_twoLayeredKernel_maternC2 hc hS)
    let : RKHS ℝ hkM.KolmogorovSpace lShapeDomain ℝ := hkM.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → lShapeDomain),
        Function.Injective x → Metric.fillDistance (Set.range (mappedNodes S x))
          (mappedDomain S lShapeDomain) ≤ h₀ →
        ∀ (f : hkM.KolmogorovSpace) (y : lShapeDomain),
          |f y - nodalInterpolant (twoLayeredKernel (maternC2Profile c) S) (fun j ↦ (x j).1)
              (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ 1 S lShapeDomain (maternC2Kernel c) x y * ‖f‖) := by
  obtain ⟨R, _, θ, _, hcone⟩ := exists_hasInteriorConeCondition_lShapeDomain
  refine ⟨isCompact_lShapeDomain, not_convex_lShapeDomain, ?_, ?_⟩
  · obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hG⟩ :=
      exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow hγ isCompact_lShapeDomain
        hcone hS ((isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF hS).comp_injective
          Subtype.val_injective)
        (((contDiff_twoLayeredKernel_gaussianRBF S).of_le le_top).contDiffOn)
    exact ⟨h₀, hh₀, C₂, hC₂, C, hC, fun x hx hh f y ↦ ((hG x hx hh).2 f y).2⟩
  · obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hM⟩ :=
      exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow le_rfl isCompact_lShapeDomain
        hcone hS ((isStrictlyPosDefKernel_twoLayeredKernel_maternC2 hc hS).comp_injective
          Subtype.val_injective) (contDiff_uncurry_twoLayeredKernel_maternC2 c S).contDiffOn
    refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun x hx hh f y ↦ ?_⟩
    have hb := ((hM x hx hh).2 f y).2
    rw [twoLayeredPowerBound_def, pow_one] at hb ⊢
    rw [isotropicKernel_maternC2Profile_one] at hb
    exact hb

end ConcreteInstantiations

/-! ### 3. Standing-Assumption-Compliant Counterexample to Printed Proposition 3.1 -/

section Counterexample

private lemma div_add_one_eq_mul_inv (a b : ℝ) (hb : b ≠ 0) : a / b + b⁻¹ = (a + 1) / b := by
  field_simp [hb]

/-- Uniform `(N + 1)`-point grid `{0, 1/N, ..., 1}` on `unitCube 1`. -/
def prop31Grid (N : ℕ) (hN : 1 ≤ N) : Fin (N + 1) → unitCube 1 := fun k ↦
  ⟨EuclideanSpace.single 0 ((k.1 : ℝ) / (N : ℝ)), by
    rw [mem_unitCube_iff]; intro i; fin_cases i
    simp only [EuclideanSpace.single, PiLp.single_apply, Set.mem_Icc]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩⟩

/-- Definitional formula for `prop31Grid`. -/
theorem prop31Grid_def (N : ℕ) (hN : 1 ≤ N) (k : Fin (N + 1)) :
    (prop31Grid N hN k).1 = EuclideanSpace.single 0 ((k.1 : ℝ) / (N : ℝ)) := by rfl

/-- Off-grid midpoint `(1 / (2 N)) e_0` in `unitCube 1`. -/
def prop31TestPoint (N : ℕ) (hN : 1 ≤ N) : unitCube 1 :=
  ⟨EuclideanSpace.single 0 (1 / (2 * (N : ℝ))), by
    rw [mem_unitCube_iff]; intro i; fin_cases i
    simp only [EuclideanSpace.single, PiLp.single_apply, Set.mem_Icc]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos hN_pos
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨div_nonneg zero_le_one h2N_pos.le, (div_le_one h2N_pos).mpr (by linarith)⟩⟩

/-- Definitional formula for `prop31TestPoint`. -/
theorem prop31TestPoint_def (N : ℕ) (hN : 1 ≤ N) :
    (prop31TestPoint N hN).1 = EuclideanSpace.single 0 (1 / (2 * (N : ℝ))) := by rfl

/-- Pairwise distinctness (`Function.Injective`) of `prop31Grid N hN`. -/
theorem injective_prop31Grid (N : ℕ) (hN : 1 ≤ N) : Function.Injective (prop31Grid N hN) := by
  intro j k hjk; have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h0 : (prop31Grid N hN j).1 0 = (prop31Grid N hN k).1 0 :=
    congrArg (fun p : unitCube 1 ↦ p.1 0) hjk
  simp only [prop31Grid_def, EuclideanSpace.single, PiLp.single_apply, ite_true] at h0
  rw [div_eq_div_iff hN_ne hN_ne] at h0
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hN_ne h0))

/-- `prop31TestPoint N hN` lies outside the range of `prop31Grid N hN`. -/
theorem prop31TestPoint_notMem_range (N : ℕ) (hN : 1 ≤ N) :
    prop31TestPoint N hN ∉ Set.range (prop31Grid N hN) := by
  rintro ⟨k, hk⟩; have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h0 : (prop31Grid N hN k).1 0 = (prop31TestPoint N hN).1 0 :=
    congrArg (fun p : unitCube 1 ↦ p.1 0) hk
  simp only [prop31Grid_def, prop31TestPoint_def, EuclideanSpace.single, PiLp.single_apply,
    ite_true] at h0
  have hmul := congrArg (· * (2 * (N : ℝ))) h0; field_simp [hN_ne] at hmul
  have hnat : k.1 * 2 = 1 := by exact_mod_cast hmul
  omega

/-- Fill distance bound `(N : ℝ)⁻¹` for `prop31Grid N hN` on `unitCube 1`. -/
theorem fillDistance_prop31Grid_le (N : ℕ) (hN : 1 ≤ N) :
    Metric.fillDistance (Set.range fun j ↦ (prop31Grid N hN j).1) (unitCube 1) ≤ (N : ℝ)⁻¹ := by
  rw [Metric.fillDistance_le_iff (nonempty_unitCube _) (isCompact_unitCube _).isBounded]
  intro y hy; have hy0 : y 0 ∈ Set.Icc (0 : ℝ) 1 := mem_unitCube_iff.mp hy 0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; let k : ℕ := Nat.floor ((N : ℝ) * y 0)
  have hk_lt : k < N + 1 := by
    rw [Nat.floor_lt (mul_nonneg hN_pos.le hy0.1)]; push_cast; nlinarith [hy0.2]
  have hk_le : (k : ℝ) ≤ y 0 * (N : ℝ) := by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN_pos.le hy0.1)
  have hdiff : |y 0 - (k : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
    rw [abs_le]; refine ⟨by linarith [(div_le_iff₀ hN_pos).mpr hk_le, inv_pos.mpr hN_pos], ?_⟩
    have hlt := (lt_div_iff₀ hN_pos).mpr
      (by rw [mul_comm]; exact Nat.lt_floor_add_one ((N : ℝ) * y 0))
    rw [← div_add_one_eq_mul_inv (k : ℝ) (N : ℝ) hN_pos.ne'] at hlt; linarith
  have hdist : dist y (prop31Grid N hN ⟨k, hk_lt⟩).1 ≤ (N : ℝ)⁻¹ := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 1, ‖(y - (prop31Grid N hN ⟨k, hk_lt⟩).1) i‖ ^ 2 =
        |y 0 - (k : ℝ) / (N : ℝ)| ^ 2 := by simp [prop31Grid_def, Real.norm_eq_abs]
    rw [hsq, Real.sqrt_sq (abs_nonneg _)]; exact hdiff
  exact (Metric.infDist_le_dist_of_mem
    (s := Set.range fun j ↦ (prop31Grid N hN j).1) ⟨⟨k, hk_lt⟩, rfl⟩).trans hdist

/-- **Counterexample to the printed norm identity and printed error bound on `unitCube 1`**:
for $\Omega = [0, 1]$, $\mathsf{\Sigma} = \mathsf{I}_1$, `twoLayeredKernel gaussianRBF 1`, and
**every** `h₀ > 0`, `C, C₂ : ℝ`, `γ : ℕ`, there exist injective `x : Fin (n + 1) → Ω` with
`0 < h_{\Sigma X} ≤ h₀`, `f`, and `z₀ ∈ Ω` satisfying $0 < \|f\|$,
$\sqrt{\boldsymbol{f}|_X^{\intercal} \mathsf{K}_{\mathsf{\Sigma}}^{-1} \boldsymbol{f}|_X} = 0$,
and $|f(z_0) - s_{\mathsf{\Sigma}}(z_0)| > C\, h_{\mathsf{\Sigma} X}^\gamma\,
\sqrt{C_\kappa(\mathsf{\Sigma} z_0)}\, \sqrt{\boldsymbol{f}|_X^{\intercal}
\mathsf{K}_{\mathsf{\Sigma}}^{-1} \boldsymbol{f}|_X}$. -/
theorem exists_counterexample_printed_prop31_bound (h₀ : ℝ) (hh₀ : 0 < h₀) (C C₂ : ℝ) (γ : ℕ) :
    (let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hk_tl := twoLayeredPosSemidef (unitCube 1)
      (isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF (S := S) (by simp [S]))
    let : RKHS ℝ hk_tl.KolmogorovSpace (unitCube 1) ℝ := hk_tl.rkhs
    ∃ (n : ℕ) (x : Fin (n + 1) → unitCube 1), Function.Injective x ∧
      0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S (unitCube 1)) ∧
      Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S (unitCube 1)) ≤ h₀ ∧
      ∃ (f : hk_tl.KolmogorovSpace) (z₀ : unitCube 1), 0 < ‖f‖ ∧
        Real.sqrt (dotProduct (fun i ↦ f (x i)) ((kernelCollocMatrix
          (twoLayeredKernel gaussianRBF S) (fun i ↦ (x i).1))⁻¹ *ᵥ fun i ↦ f (x i))) = 0 ∧
        ‖f‖ ≠ Real.sqrt (dotProduct (fun i ↦ f (x i)) ((kernelCollocMatrix
          (twoLayeredKernel gaussianRBF S) (fun i ↦ (x i).1))⁻¹ *ᵥ fun i ↦ f (x i))) ∧
        ¬ (|f z₀ - nodalInterpolant (twoLayeredKernel gaussianRBF S) (fun j ↦ (x j).1)
              (fun j ↦ f (x j)) z₀.1| ≤
            twoLayeredPowerBound C C₂ γ S (unitCube 1) (isotropicKernel gaussianRBF 1)
              x z₀ * Real.sqrt (dotProduct (fun i ↦ f (x i)) ((kernelCollocMatrix
                (twoLayeredKernel gaussianRBF S) (fun i ↦ (x i).1))⁻¹ *ᵥ
                  fun i ↦ f (x i))))) := by
  intro S hk_tl _; let Ω := unitCube 1; let Ψ := mappedDomain S Ω
  let N : ℕ := Nat.ceil h₀⁻¹ + 1; have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hN_inv : (N : ℝ)⁻¹ ≤ h₀ := (inv_le_comm₀ (Nat.cast_pos.mpr hN) hh₀).mpr
    ((Nat.le_ceil h₀⁻¹).trans (by exact_mod_cast Nat.le_add_right (Nat.ceil h₀⁻¹) 1))
  let x := prop31Grid N hN; let z₀ := prop31TestPoint N hN
  have hΨ_eq : Ψ = Ω := by
    rw [show Ψ = mappedDomain S Ω from rfl, mappedDomain_def]
    ext u; simp only [S, Matrix.toLpLin_one, LinearMap.id_apply, Set.mem_image, exists_eq_right]
  have hrange_eq : Set.range (mappedNodes S x) = Set.range fun j ↦ (x j).1 := by
    rw [mappedNodes_def]; ext u; simp [S, Matrix.toLpLin_one]
  obtain ⟨R, _, θ, _, hcone⟩ := (convex_unitCube 1).exists_hasInteriorConeCondition
    (isCompact_unitCube 1).isBounded (nonempty_interior_unitCube 1)
  have hh_pos : 0 < Metric.fillDistance (Set.range (mappedNodes S x)) Ψ := by
    rw [hrange_eq, hΨ_eq]; exact Metric.fillDistance_pos_of_hasInteriorConeCondition hcone
      (isCompact_unitCube 1).isBounded (nonempty_unitCube 1) fun j ↦ (x j).1
  have hh_le : Metric.fillDistance (Set.range (mappedNodes S x)) Ψ ≤ h₀ := by
    rw [hrange_eq, hΨ_eq]; exact (fillDistance_prop31Grid_le N hN).trans hN_inv
  have hκ_spd : Matrix.IsStrictlyPosDefKernel
      (fun a b : Ω ↦ twoLayeredKernel gaussianRBF S a.1 b.1) :=
    (isStrictlyPosDefKernel_twoLayeredKernel_gaussianRBF (by simp [S])).comp_injective
      Subtype.val_injective
  have hK_col : (RKHS.collocationMatrix hk_tl.KolmogorovSpace x).PosDef :=
    RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel hk_tl.KolmogorovSpace
      (by simpa only [fun a b ↦ hk_tl.rkhs_kernel_one a b] using hκ_spd)
      (injective_prop31Grid N hN)
  let kz := RKHS.kerFun hk_tl.KolmogorovSpace z₀ 1
  let s_kz := RKHS.kernelInterpolant hk_tl.KolmogorovSpace x
    (fun i ↦ RKHS.kernel hk_tl.KolmogorovSpace (x i) z₀ 1)
  let f : hk_tl.KolmogorovSpace := kz - s_kz
  have hf_vec : (fun i ↦ f (x i)) = 0 := funext fun i ↦ by
    rw [RKHS.coe_sub, Pi.sub_apply, show kz (x i) = RKHS.kernel hk_tl.KolmogorovSpace (x i) z₀ 1
      from by dsimp only [kz]; rw [RKHS.kerFun_apply],
      RKHS.kernelInterpolant_apply_node hK_col _ i, sub_self]; rfl
  have hnorm_f_pos : 0 < ‖f‖ := (RKHS.powerFunction_eq_norm_sub_kernelInterpolant hK_col z₀).symm ▸
    RKHS.powerFunction_pos_of_notMem_range hk_tl.KolmogorovSpace
      (by simpa only [fun a b ↦ hk_tl.rkhs_kernel_one a b] using hκ_spd)
      (injective_prop31Grid N hN) (prop31TestPoint_notMem_range N hN)
  have hsqrt_zero : Real.sqrt (dotProduct (fun i ↦ f (x i)) ((kernelCollocMatrix
      (twoLayeredKernel gaussianRBF S) (fun i ↦ (x i).1))⁻¹ *ᵥ fun i ↦ f (x i))) = 0 := by
    rw [hf_vec, zero_dotProduct, Real.sqrt_zero]
  have horth : ⟪f, s_kz⟫_ℝ = 0 := RKHS.inner_sub_eq_zero_of_mem_nodalSubspace
    (fun j ↦ by rw [RKHS.kernelInterpolant_apply_node hK_col _ j, RKHS.kerFun_apply])
    (RKHS.kernelInterpolant_mem_nodalSubspace hk_tl.KolmogorovSpace x _)
  have hfz : f z₀ = ‖f‖ ^ 2 := by
    calc f z₀ = ⟪f, kz⟫_ℝ := by dsimp only [kz]; simpa using (RKHS.inner_kerFun z₀ (1 : ℝ) f).symm
      _ = ⟪f, f + s_kz⟫_ℝ := by rw [show kz = f + s_kz by simp [f]]
      _ = ‖f‖ ^ 2 := by rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
  have herr_pos : 0 < |f z₀ - nodalInterpolant (twoLayeredKernel gaussianRBF S) (fun j ↦ (x j).1)
      (fun j ↦ f (x j)) z₀.1| := by
    rw [hf_vec, nodalInterpolant_zero, sub_zero, hfz, abs_of_pos (sq_pos_of_pos hnorm_f_pos)]
    exact sq_pos_of_pos hnorm_f_pos
  refine ⟨N, x, injective_prop31Grid N hN, hh_pos, hh_le, f, z₀, hnorm_f_pos, hsqrt_zero,
    by rw [hsqrt_zero]; exact hnorm_f_pos.ne', ?_⟩
  rw [hsqrt_zero, mul_zero]; exact not_le_of_gt herr_pos

end Counterexample

end Papers.arxiv_2509_07806
end
