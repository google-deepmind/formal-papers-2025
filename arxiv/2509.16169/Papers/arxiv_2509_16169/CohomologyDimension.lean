module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.CohomologyTrig

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Fourier `C^N`-Density and Classification of Continuous `2`-Cocycles on `DiffBorelLieAlg`

This module completes the `3`-dimensionality proof
`\dim H^2_{\mathrm{cont}}(\mathfrak{g}, \mathbb{R}) = 3` (`arXiv:2509.16169v2`, Section 3.0,
line 109) for `\mathfrak{g} = \mathfrak{X}(S^1) \ltimes Lb`:

* `Papers.arxiv_2509_16169.supNorm`, `cNSeminorm`, `algNorm`, `HasOrderBound`,
  `HasLinearOrderBound`: the `C^N` Fréchet seminorms on `SmoothCircleVect` and
  `DiffBorelLieAlg` and order-boundedness (continuity) of `1`-cochains and `2`-cocycles.
* `Papers.arxiv_2509_16169.exists_trigApprox_smoothCircleVect`: Fourier `C^M`-density of
  trigonometric polynomials `trigVectSpan` in `SmoothCircleVect`, obtained by integration by
  parts (`fourierCoeffOn_of_hasDerivAt`) and uniform Fourier series convergence
  (`has_pointwise_sum_fourier_series_of_summable`).
* `Papers.arxiv_2509_16169.diffBorel_continuous_twoCocycle_cohomologous_combinedCocycle` and
  `diffBorel_continuous_twoCocycle_basis`: every order-bounded `2`-cocycle on
  `DiffBorelLieAlg` is cohomologous (via an order-bounded `1`-cochain `\beta`) to a unique
  linear combination `\lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`, establishing both spanning
  and linear independence (`dim H^2_cont(𝔤, ℝ) = 3`).
-/

public section

open Filter Function LieAlgebra.Virasoro LieModule.Cohomology MeasureTheory Module
open intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_2509_16169

/-! ### 1. `C^N` Norms and Order Bounds on `SmoothCircleVect` and `DiffBorelLieAlg` -/

/-- Uniform supremum norm `‖f‖_\infty = \sup_{\theta \in [0, 2\pi]} |f(\theta)|` on
`SmoothCircleVect`. -/
noncomputable def supNorm (f : SmoothCircleVect) : ℝ :=
  sSup ((fun θ ↦ |f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi))

theorem supNorm_def (f : SmoothCircleVect) :
    supNorm f = sSup ((fun θ ↦ |f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  rfl

private theorem supNorm_image_bddAbove (f : SmoothCircleVect) :
    BddAbove ((fun θ ↦ |f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
  (isCompact_Icc.image f.continuous.abs).bddAbove

private theorem supNorm_image_nonempty (f : SmoothCircleVect) :
    ((fun θ ↦ |f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
  ⟨|f 0|, 0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩

theorem supNorm_nonneg (f : SmoothCircleVect) : 0 ≤ supNorm f :=
  le_csSup_of_le (supNorm_image_bddAbove f)
    ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩ (abs_nonneg (f 0))

theorem abs_le_supNorm (f : SmoothCircleVect) (θ : ℝ) : |f θ| ≤ supNorm f := by
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - k * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hk2 : θ / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  have hθ₀_ge : 0 ≤ θ₀ := by
    have : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp hk1
    linarith
  have hθ₀_le : θ₀ ≤ 2 * Real.pi := by
    have : θ < (k + 1 : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk2
    linarith
  have hper : f θ = f θ₀ := by
    have h : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by ring
    rw [h]
    exact f.periodic.int_mul k θ₀
  rw [hper]
  exact le_csSup (supNorm_image_bddAbove f) ⟨θ₀, ⟨hθ₀_ge, hθ₀_le⟩, rfl⟩

theorem supNorm_le {f : SmoothCircleVect} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |f θ| ≤ C) : supNorm f ≤ C := by
  let _ := hC
  exact csSup_le (supNorm_image_nonempty f) fun _ ⟨θ, hθ, hy⟩ ↦ hy ▸ h θ hθ

@[simp]
private theorem supNorm_zero : supNorm (0 : SmoothCircleVect) = 0 :=
  le_antisymm (supNorm_le le_rfl fun _ _ ↦ by simp) (supNorm_nonneg _)

theorem supNorm_add_le (f g : SmoothCircleVect) :
    supNorm (f + g) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun θ _ ↦
    (abs_add_le (f θ) (g θ)).trans (add_le_add (abs_le_supNorm f θ) (abs_le_supNorm g θ))

theorem supNorm_sub_le (f g : SmoothCircleVect) :
    supNorm (f - g) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun θ _ ↦
    (abs_sub (f θ) (g θ)).trans (add_le_add (abs_le_supNorm f θ) (abs_le_supNorm g θ))

theorem supNorm_smul_le (r : ℝ) (f : SmoothCircleVect) :
    supNorm (r • f) ≤ |r| * supNorm f :=
  supNorm_le (mul_nonneg (abs_nonneg r) (supNorm_nonneg f)) fun θ _ ↦ by
    rw [SmoothCircleVect.smul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm f θ) (abs_nonneg r)

theorem supNorm_mulVect_le (f g : SmoothCircleVect) :
    supNorm (SmoothCircleVect.mulVect f g) ≤ supNorm f * supNorm g :=
  supNorm_le (mul_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun θ _ ↦ by
    rw [SmoothCircleVect.mulVect_apply, abs_mul]
    exact mul_le_mul (abs_le_supNorm f θ) (abs_le_supNorm g θ)
      (abs_nonneg _) (supNorm_nonneg f)

theorem abs_circleIntegral_le (f : SmoothCircleVect) :
    |circleIntegral f| ≤ 2 * Real.pi * supNorm f := by
  rw [circleIntegral_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (C := supNorm f) fun θ _ ↦ by
      change ‖f θ‖ ≤ supNorm f
      rw [Real.norm_eq_abs]
      exact abs_le_supNorm f θ
  simpa [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, mul_comm] using h

/-- The `C^N` norm `∑_{k ≤ N} ‖f^{(k)}‖_\infty` on `SmoothCircleVect`. -/
noncomputable def cNSeminorm (N : ℕ) (f : SmoothCircleVect) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[k] f)

theorem cNSeminorm_def (N : ℕ) (f : SmoothCircleVect) :
    cNSeminorm N f = ∑ k ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[k] f) := by
  rfl

theorem cNSeminorm_nonneg (N : ℕ) (f : SmoothCircleVect) : 0 ≤ cNSeminorm N f :=
  Finset.sum_nonneg fun _ _ ↦ supNorm_nonneg _

theorem supNorm_iterate_derivVect_le {k N : ℕ} (hk : k ≤ N) (f : SmoothCircleVect) :
    supNorm (SmoothCircleVect.derivVect^[k] f) ≤ cNSeminorm N f :=
  Finset.single_le_sum (fun j _ ↦ supNorm_nonneg (SmoothCircleVect.derivVect^[j] f))
    (Finset.mem_range.mpr (by omega))

theorem cNSeminorm_mono {m n : ℕ} (hmn : m ≤ n) (f : SmoothCircleVect) :
    cNSeminorm m f ≤ cNSeminorm n f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ ↦ supNorm_nonneg _

private theorem iterate_derivVect_zero (k : ℕ) :
    SmoothCircleVect.derivVect^[k] (0 : SmoothCircleVect) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, derivVect_zero]

@[simp]
private theorem cNSeminorm_zero (N : ℕ) : cNSeminorm N (0 : SmoothCircleVect) = 0 := by
  simp only [cNSeminorm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [iterate_derivVect_zero, supNorm_zero]

private theorem iterate_derivVect_add (k : ℕ) (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect^[k] (f + g) =
      SmoothCircleVect.derivVect^[k] f + SmoothCircleVect.derivVect^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivVect_add, ih]

private theorem iterate_derivVect_sub (k : ℕ) (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect^[k] (f - g) =
      SmoothCircleVect.derivVect^[k] f - SmoothCircleVect.derivVect^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivVect_sub, ih]

private theorem iterate_derivVect_smul (k : ℕ) (r : ℝ) (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect^[k] (r • f) = r • SmoothCircleVect.derivVect^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivVect_smul, ih]

theorem cNSeminorm_add_le (N : ℕ) (f g : SmoothCircleVect) :
    cNSeminorm N (f + g) ≤ cNSeminorm N f + cNSeminorm N g := by
  simp only [cNSeminorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [iterate_derivVect_add]
  exact supNorm_add_le _ _

theorem cNSeminorm_sub_le (N : ℕ) (f g : SmoothCircleVect) :
    cNSeminorm N (f - g) ≤ cNSeminorm N f + cNSeminorm N g := by
  simp only [cNSeminorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [iterate_derivVect_sub]
  exact supNorm_sub_le _ _

theorem cNSeminorm_smul_le (N : ℕ) (r : ℝ) (f : SmoothCircleVect) :
    cNSeminorm N (r • f) ≤ |r| * cNSeminorm N f := by
  simp only [cNSeminorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [iterate_derivVect_smul]
  exact supNorm_smul_le r _

theorem cNSeminorm_derivVect_le (N : ℕ) (f : SmoothCircleVect) :
    cNSeminorm N (SmoothCircleVect.derivVect f) ≤ cNSeminorm (N + 1) f := by
  simp only [cNSeminorm]
  have hsub : ∀ k ∈ Finset.range (N + 1),
      supNorm (SmoothCircleVect.derivVect^[k] (SmoothCircleVect.derivVect f)) ≤
        supNorm (SmoothCircleVect.derivVect^[k + 1] f) := fun k _ ↦ by
    rw [← Function.iterate_succ_apply]
  calc ∑ k ∈ Finset.range (N + 1),
        supNorm (SmoothCircleVect.derivVect^[k] (SmoothCircleVect.derivVect f))
      ≤ ∑ k ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[k + 1] f) :=
        Finset.sum_le_sum hsub
    _ ≤ (∑ k ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[k + 1] f)) +
          supNorm f :=
        le_add_of_nonneg_right (supNorm_nonneg f)
    _ = ∑ k ∈ Finset.range (N + 2), supNorm (SmoothCircleVect.derivVect^[k] f) := by
        rw [Finset.sum_range_succ' (fun k ↦ supNorm (SmoothCircleVect.derivVect^[k] f)) (N + 1)]
        rfl

private theorem exists_supNorm_derivVect_mulVect_bound (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ f g : SmoothCircleVect,
      supNorm (SmoothCircleVect.derivVect^[k] (SmoothCircleVect.mulVect f g)) ≤
        C * cNSeminorm k f * cNSeminorm k g := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun f g ↦ ?_⟩
    simpa [cNSeminorm] using supNorm_mulVect_le f g
  | succ k ih =>
    rcases ih with ⟨C, hC0, hC⟩
    refine ⟨2 * C, by positivity, fun f g ↦ ?_⟩
    rw [Function.iterate_succ_apply, derivVect_mulVect, iterate_derivVect_add]
    have h1 := (supNorm_add_le _ _).trans (add_le_add
      (hC (SmoothCircleVect.derivVect f) g) (hC f (SmoothCircleVect.derivVect g)))
    have hf1 := cNSeminorm_derivVect_le k f
    have hg1 := cNSeminorm_derivVect_le k g
    have hf0 := cNSeminorm_mono (Nat.le_succ k) f
    have hg0 := cNSeminorm_mono (Nat.le_succ k) g
    have hterm1 : C * cNSeminorm k (SmoothCircleVect.derivVect f) * cNSeminorm k g ≤
        C * cNSeminorm (k + 1) f * cNSeminorm (k + 1) g :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf1 hC0) hg0 (cNSeminorm_nonneg k g)
        (mul_nonneg hC0 (cNSeminorm_nonneg (k + 1) f))
    have hterm2 : C * cNSeminorm k f * cNSeminorm k (SmoothCircleVect.derivVect g) ≤
        C * cNSeminorm (k + 1) f * cNSeminorm (k + 1) g :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf0 hC0) hg1 (cNSeminorm_nonneg _ _)
        (mul_nonneg hC0 (cNSeminorm_nonneg (k + 1) f))
    linarith

theorem exists_cNSeminorm_mulVect_bound (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ f g : SmoothCircleVect,
      cNSeminorm N (SmoothCircleVect.mulVect f g) ≤ C * cNSeminorm N f * cNSeminorm N g := by
  choose C hC0 hC using exists_supNorm_derivVect_mulVect_bound
  refine ⟨∑ k ∈ Finset.range (N + 1), C k,
    Finset.sum_nonneg fun k _ ↦ hC0 k, fun f g ↦ ?_⟩
  simp only [cNSeminorm]
  calc ∑ k ∈ Finset.range (N + 1),
        supNorm (SmoothCircleVect.derivVect^[k] (SmoothCircleVect.mulVect f g))
      ≤ ∑ k ∈ Finset.range (N + 1),
          (C k * (∑ j ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[j] f)) *
            (∑ j ∈ Finset.range (N + 1), supNorm (SmoothCircleVect.derivVect^[j] g))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (hC k f g).trans (mul_le_mul (mul_le_mul_of_nonneg_left (cNSeminorm_mono hkN f)
          (hC0 k)) (cNSeminorm_mono hkN g) (cNSeminorm_nonneg k g)
          (mul_nonneg (hC0 k) (cNSeminorm_nonneg N f)))
    _ = _ := by simp only [Finset.sum_mul]

/-- Total `C^N` norm on `DiffBorelLieAlg = Lb^{\mathrm{op}} \rtimes \mathfrak{X}(S^1)`. -/
noncomputable def algNorm (N : ℕ) (u : DiffBorelLieAlg) : ℝ :=
  cNSeminorm N (LoopBorelAlg.diag u.left.unop) +
    cNSeminorm N (LoopBorelAlg.upper u.left.unop) +
    cNSeminorm N u.right

theorem algNorm_def (N : ℕ) (u : DiffBorelLieAlg) :
    algNorm N u =
      cNSeminorm N (LoopBorelAlg.diag u.left.unop) +
        cNSeminorm N (LoopBorelAlg.upper u.left.unop) +
        cNSeminorm N u.right := by
  rfl

theorem algNorm_nonneg (N : ℕ) (u : DiffBorelLieAlg) : 0 ≤ algNorm N u :=
  add_nonneg (add_nonneg (cNSeminorm_nonneg N _) (cNSeminorm_nonneg N _))
    (cNSeminorm_nonneg N _)

theorem algNorm_mono {m n : ℕ} (hmn : m ≤ n) (u : DiffBorelLieAlg) :
    algNorm m u ≤ algNorm n u :=
  add_le_add (add_le_add (cNSeminorm_mono hmn _) (cNSeminorm_mono hmn _))
    (cNSeminorm_mono hmn _)

theorem algNorm_add_le (N : ℕ) (u v : DiffBorelLieAlg) :
    algNorm N (u + v) ≤ algNorm N u + algNorm N v := by
  have h1 := cNSeminorm_add_le N (LoopBorelAlg.diag u.left.unop) (LoopBorelAlg.diag v.left.unop)
  have h2 := cNSeminorm_add_le N (LoopBorelAlg.upper u.left.unop) (LoopBorelAlg.upper v.left.unop)
  have h3 := cNSeminorm_add_le N u.right v.right
  simp only [algNorm, LieAlgebra.SemiDirectSum.add_eq_mk, LoopBorelAlgOp.unop_add,
    LoopBorelAlg.diag_add, LoopBorelAlg.upper_add]
  linarith

theorem algNorm_sub_le (N : ℕ) (u v : DiffBorelLieAlg) :
    algNorm N (u - v) ≤ algNorm N u + algNorm N v := by
  have h1 := cNSeminorm_sub_le N (LoopBorelAlg.diag u.left.unop) (LoopBorelAlg.diag v.left.unop)
  have h2 := cNSeminorm_sub_le N (LoopBorelAlg.upper u.left.unop) (LoopBorelAlg.upper v.left.unop)
  have h3 := cNSeminorm_sub_le N u.right v.right
  simp only [algNorm, LieAlgebra.SemiDirectSum.sub_eq_mk, LoopBorelAlgOp.unop_sub,
    LoopBorelAlg.diag_sub, LoopBorelAlg.upper_sub]
  linarith

theorem algNorm_smul_le (N : ℕ) (r : ℝ) (u : DiffBorelLieAlg) :
    algNorm N (r • u) ≤ |r| * algNorm N u := by
  have h1 := cNSeminorm_smul_le N r (LoopBorelAlg.diag u.left.unop)
  have h2 := cNSeminorm_smul_le N r (LoopBorelAlg.upper u.left.unop)
  have h3 := cNSeminorm_smul_le N r u.right
  simp only [algNorm, LieAlgebra.SemiDirectSum.smul_eq_mk, LoopBorelAlgOp.unop_smul,
    LoopBorelAlg.diag_smul, LoopBorelAlg.upper_smul]
  linarith

theorem algNorm_upperProjAlg_le (N : ℕ) (u : DiffBorelLieAlg) :
    algNorm N (upperProjAlg u) ≤ algNorm N u := by
  simp only [algNorm, upperProjAlg_diag, upperProjAlg_upper, upperProjAlg_right,
    cNSeminorm_zero, zero_add, add_zero]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (cNSeminorm_nonneg N (LoopBorelAlg.diag u.left.unop)))
    (cNSeminorm_nonneg N u.right)

private theorem abs_meanVal_le (f : SmoothCircleVect) : |meanVal f| ≤ supNorm f := by
  rw [meanVal_def, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) * |circleIntegral f|
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * supNorm f) :=
        mul_le_mul_of_nonneg_left (abs_circleIntegral_le f) (by positivity)
    _ = supNorm f := by field_simp [Real.pi_ne_zero]

private theorem cNSeminorm_zeroMeanPart_le (N : ℕ) (f : SmoothCircleVect) :
    cNSeminorm N (zeroMeanPart f) ≤ 2 * cNSeminorm N f := by
  have hconst : ∀ r : ℝ, cNSeminorm N (constCircleVect r) = |r| := fun r ↦ by
    simp only [cNSeminorm, Finset.sum_range_succ']
    have hz : ∀ k : ℕ, SmoothCircleVect.derivVect^[k + 1] (constCircleVect r) = 0 := fun k ↦ by
      rw [Function.iterate_succ_apply, derivVect_constCircleVect, iterate_derivVect_zero]
    have hsum0 : ∑ k ∈ Finset.range N,
        supNorm (SmoothCircleVect.derivVect^[k + 1] (constCircleVect r)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hz k, supNorm_zero]
    rw [hsum0, zero_add]
    exact le_antisymm (supNorm_le (abs_nonneg r) fun _ _ ↦ by simp)
      (by simpa using abs_le_supNorm (constCircleVect r) 0)
  have hmean : cNSeminorm N (constCircleVect (meanVal f)) ≤ cNSeminorm N f := by
    rw [hconst]
    exact (abs_meanVal_le f).trans (supNorm_iterate_derivVect_le (Nat.zero_le N) f)
  have h0 := (cNSeminorm_sub_le N f (constCircleVect (meanVal f))).trans
    (add_le_add le_rfl hmean)
  rw [zeroMeanPart_eq]
  linarith

theorem exists_cNSeminorm_antiDerivZeroMean_bound (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ f : SmoothCircleVect,
      cNSeminorm N (antiDerivZeroMean f) ≤ C * cNSeminorm N f := by
  refine ⟨8 * Real.pi + 2, by positivity, fun f ↦ ?_⟩
  have had : supNorm (antiDeriv f) ≤ 4 * Real.pi * supNorm f := by
    have hsup0 : 0 ≤ supNorm f := supNorm_nonneg f
    refine supNorm_le (by positivity) fun θ hθ ↦ ?_
    have hzm_sup : supNorm (zeroMeanPart f) ≤ 2 * supNorm f := by
      simpa [cNSeminorm] using cNSeminorm_zeroMeanPart_le 0 f
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) θ, ‖zeroMeanPart f s‖ ≤ 2 * supNorm f := fun s _ ↦ by
      simpa [Real.norm_eq_abs] using (abs_le_supNorm (zeroMeanPart f) s).trans hzm_sup
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simp only [Real.norm_eq_abs] at hint
    have hlen : |θ - 0| ≤ 2 * Real.pi := by
      rw [sub_zero, abs_of_nonneg hθ.1]
      exact hθ.2
    calc |antiDeriv f θ| = |∫ s in (0 : ℝ)..θ, zeroMeanPart f s| := by rw [antiDeriv_apply]
      _ ≤ (2 * supNorm f) * |θ - 0| := hint
      _ ≤ (2 * supNorm f) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 4 * Real.pi * supNorm f := by ring
  have hzm_ad : supNorm (antiDerivZeroMean f) ≤ 8 * Real.pi * cNSeminorm N f := by
    have hzm0 : supNorm (zeroMeanPart (antiDeriv f)) ≤ 2 * supNorm (antiDeriv f) := by
      simpa [cNSeminorm] using cNSeminorm_zeroMeanPart_le 0 (antiDeriv f)
    have hsupN : supNorm f ≤ cNSeminorm N f := by
      simpa using supNorm_iterate_derivVect_le (Nat.zero_le N) f
    rw [antiDerivZeroMean_eq]
    calc supNorm (zeroMeanPart (antiDeriv f))
        ≤ 2 * supNorm (antiDeriv f) := hzm0
      _ ≤ 2 * (4 * Real.pi * supNorm f) := by linarith
      _ ≤ 2 * (4 * Real.pi * cNSeminorm N f) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsupN (by positivity)) (by norm_num)
      _ = 8 * Real.pi * cNSeminorm N f := by ring
  have htail : ∑ k ∈ Finset.range N,
      supNorm (SmoothCircleVect.derivVect^[k + 1] (antiDerivZeroMean f)) ≤
      2 * cNSeminorm N f := by
    have hrewrite : ∀ k : ℕ,
        SmoothCircleVect.derivVect^[k + 1] (antiDerivZeroMean f) =
          SmoothCircleVect.derivVect^[k] (zeroMeanPart f) := fun k ↦ by
      rw [Function.iterate_succ_apply, derivVect_antiDerivZeroMean]
    simp_rw [hrewrite]
    have hle : ∑ k ∈ Finset.range N, supNorm (SmoothCircleVect.derivVect^[k] (zeroMeanPart f)) ≤
        cNSeminorm N (zeroMeanPart f) := by
      rw [cNSeminorm, Finset.sum_range_succ]
      exact le_add_of_nonneg_right (supNorm_nonneg _)
    exact hle.trans (cNSeminorm_zeroMeanPart_le N f)
  calc cNSeminorm N (antiDerivZeroMean f)
      = ∑ k ∈ Finset.range N,
          supNorm (SmoothCircleVect.derivVect^[k + 1] (antiDerivZeroMean f)) +
          supNorm (antiDerivZeroMean f) := by
        rw [cNSeminorm, Finset.sum_range_succ']
        rfl
    _ ≤ 2 * cNSeminorm N f + 8 * Real.pi * cNSeminorm N f := add_le_add htail hzm_ad
    _ = (8 * Real.pi + 2) * cNSeminorm N f := by ring

theorem exists_algNorm_bracket_bound (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u v : DiffBorelLieAlg,
      algNorm N ⁅u, v⁆ ≤ C * algNorm (N + 1) u * algNorm (N + 1) v := by
  obtain ⟨Cm, hCm0, hCm⟩ := exists_cNSeminorm_mulVect_bound N
  refine ⟨10 * Cm, by positivity, fun u v ↦ ?_⟩
  set du := LoopBorelAlg.diag u.left.unop
  set uu := LoopBorelAlg.upper u.left.unop
  set ru := u.right
  set dv := LoopBorelAlg.diag v.left.unop
  set uv := LoopBorelAlg.upper v.left.unop
  set rv := v.right
  have hdu0 : cNSeminorm N du ≤ algNorm (N + 1) u :=
    (cNSeminorm_mono (Nat.le_succ N) du).trans (by
      simp only [algNorm, du]
      linarith [cNSeminorm_nonneg (N + 1) uu, cNSeminorm_nonneg (N + 1) ru])
  have huu0 : cNSeminorm N uu ≤ algNorm (N + 1) u :=
    (cNSeminorm_mono (Nat.le_succ N) uu).trans (by
      simp only [algNorm, uu]
      linarith [cNSeminorm_nonneg (N + 1) du, cNSeminorm_nonneg (N + 1) ru])
  have hru0 : cNSeminorm N ru ≤ algNorm (N + 1) u :=
    (cNSeminorm_mono (Nat.le_succ N) ru).trans (by
      simp only [algNorm, ru]
      linarith [cNSeminorm_nonneg (N + 1) du, cNSeminorm_nonneg (N + 1) uu])
  have hdu1 : cNSeminorm N (SmoothCircleVect.derivVect du) ≤ algNorm (N + 1) u :=
    (cNSeminorm_derivVect_le N du).trans (by
      simp only [algNorm, du]
      linarith [cNSeminorm_nonneg (N + 1) uu, cNSeminorm_nonneg (N + 1) ru])
  have huu1 : cNSeminorm N (SmoothCircleVect.derivVect uu) ≤ algNorm (N + 1) u :=
    (cNSeminorm_derivVect_le N uu).trans (by
      simp only [algNorm, uu]
      linarith [cNSeminorm_nonneg (N + 1) du, cNSeminorm_nonneg (N + 1) ru])
  have hru1 : cNSeminorm N (SmoothCircleVect.derivVect ru) ≤ algNorm (N + 1) u :=
    (cNSeminorm_derivVect_le N ru).trans (by
      simp only [algNorm, ru]
      linarith [cNSeminorm_nonneg (N + 1) du, cNSeminorm_nonneg (N + 1) uu])
  have hdv0 : cNSeminorm N dv ≤ algNorm (N + 1) v :=
    (cNSeminorm_mono (Nat.le_succ N) dv).trans (by
      simp only [algNorm, dv]
      linarith [cNSeminorm_nonneg (N + 1) uv, cNSeminorm_nonneg (N + 1) rv])
  have huv0 : cNSeminorm N uv ≤ algNorm (N + 1) v :=
    (cNSeminorm_mono (Nat.le_succ N) uv).trans (by
      simp only [algNorm, uv]
      linarith [cNSeminorm_nonneg (N + 1) dv, cNSeminorm_nonneg (N + 1) rv])
  have hrv0 : cNSeminorm N rv ≤ algNorm (N + 1) v :=
    (cNSeminorm_mono (Nat.le_succ N) rv).trans (by
      simp only [algNorm, rv]
      linarith [cNSeminorm_nonneg (N + 1) dv, cNSeminorm_nonneg (N + 1) uv])
  have hdv1 : cNSeminorm N (SmoothCircleVect.derivVect dv) ≤ algNorm (N + 1) v :=
    (cNSeminorm_derivVect_le N dv).trans (by
      simp only [algNorm, dv]
      linarith [cNSeminorm_nonneg (N + 1) uv, cNSeminorm_nonneg (N + 1) rv])
  have huv1 : cNSeminorm N (SmoothCircleVect.derivVect uv) ≤ algNorm (N + 1) v :=
    (cNSeminorm_derivVect_le N uv).trans (by
      simp only [algNorm, uv]
      linarith [cNSeminorm_nonneg (N + 1) dv, cNSeminorm_nonneg (N + 1) rv])
  have hrv1 : cNSeminorm N (SmoothCircleVect.derivVect rv) ≤ algNorm (N + 1) v :=
    (cNSeminorm_derivVect_le N rv).trans (by
      simp only [algNorm, rv]
      linarith [cNSeminorm_nonneg (N + 1) dv, cNSeminorm_nonneg (N + 1) uv])
  have hpair : ∀ f g, cNSeminorm N f ≤ algNorm (N + 1) u → cNSeminorm N g ≤ algNorm (N + 1) v →
      cNSeminorm N (SmoothCircleVect.mulVect f g) ≤
        Cm * algNorm (N + 1) u * algNorm (N + 1) v := fun f g hf hg ↦
    (hCm f g).trans (mul_le_mul (mul_le_mul_of_nonneg_left hf hCm0) hg (cNSeminorm_nonneg N g)
      (mul_nonneg hCm0 (algNorm_nonneg (N + 1) u)))
  have hpair_vu : ∀ f g, cNSeminorm N f ≤ algNorm (N + 1) v → cNSeminorm N g ≤ algNorm (N + 1) u →
      cNSeminorm N (SmoothCircleVect.mulVect f g) ≤
        Cm * algNorm (N + 1) u * algNorm (N + 1) v := fun f g hf hg ↦ by
    have h1 := (hCm f g).trans (mul_le_mul (mul_le_mul_of_nonneg_left hf hCm0) hg
      (cNSeminorm_nonneg N g) (mul_nonneg hCm0 (algNorm_nonneg (N + 1) v)))
    linarith [show Cm * algNorm (N + 1) v * algNorm (N + 1) u =
      Cm * algNorm (N + 1) u * algNorm (N + 1) v by ring]
  have hdiag : cNSeminorm N (LoopBorelAlg.diag ⁅u, v⁆.left.unop) ≤
      2 * Cm * algNorm (N + 1) u * algNorm (N + 1) v := by
    simp only [diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.diag_sub,
      LoopBorelAlg.diag_add, LoopBorelAlg.lie_diag, vectFieldDerivLoop_diag, zero_add]
    have hle := cNSeminorm_sub_le N (SmoothCircleVect.mulVect ru (SmoothCircleVect.derivVect dv))
      (SmoothCircleVect.mulVect rv (SmoothCircleVect.derivVect du))
    have ha := hpair ru (SmoothCircleVect.derivVect dv) hru0 hdv1
    have hb := hpair_vu rv (SmoothCircleVect.derivVect du) hrv0 hdu1
    dsimp only [du, ru, dv, rv] at hle ha hb
    linarith
  have hupper : cNSeminorm N (LoopBorelAlg.upper ⁅u, v⁆.left.unop) ≤
      6 * Cm * algNorm (N + 1) u * algNorm (N + 1) v := by
    simp only [diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.upper_sub,
      LoopBorelAlg.upper_add, LoopBorelAlg.lie_upper, vectFieldDerivLoop_upper]
    have h1 := cNSeminorm_sub_le N
      ((2 : ℝ) • (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv) +
        SmoothCircleVect.mulVect ru (SmoothCircleVect.derivVect uv))
      (SmoothCircleVect.mulVect rv (SmoothCircleVect.derivVect uu))
    have h2 := cNSeminorm_add_le N
      ((2 : ℝ) • (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv))
      (SmoothCircleVect.mulVect ru (SmoothCircleVect.derivVect uv))
    have h3_smul : cNSeminorm N
        ((2 : ℝ) • (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv)) ≤
        2 * cNSeminorm N (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv) := by
      have h := cNSeminorm_smul_le N (2 : ℝ)
        (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv)
      rwa [abs_of_pos two_pos] at h
    have h3 : cNSeminorm N
        ((2 : ℝ) • (SmoothCircleVect.mulVect dv uu - SmoothCircleVect.mulVect du uv)) ≤
        2 * (cNSeminorm N (SmoothCircleVect.mulVect dv uu) +
          cNSeminorm N (SmoothCircleVect.mulVect du uv)) :=
      h3_smul.trans (mul_le_mul_of_nonneg_left (cNSeminorm_sub_le N _ _) (by norm_num))
    have ha := hpair_vu dv uu hdv0 huu0
    have hb := hpair du uv hdu0 huv0
    have hc := hpair ru (SmoothCircleVect.derivVect uv) hru0 huv1
    have hd := hpair_vu rv (SmoothCircleVect.derivVect uu) hrv0 huu1
    dsimp only [du, uu, ru, dv, uv, rv] at h1 h2 h3 ha hb hc hd
    linarith
  have hright : cNSeminorm N (⁅u, v⁆.right) ≤
      2 * Cm * algNorm (N + 1) u * algNorm (N + 1) v := by
    rw [diffBorelLieAlg_bracket_right]
    have hbr : ⁅ru, rv⁆ =
        SmoothCircleVect.mulVect ru (SmoothCircleVect.derivVect rv) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ru) rv := by
      ext θ; simp [SmoothCircleVect.lie_apply]
    dsimp only [ru, rv] at hbr
    rw [hbr]
    have hle := cNSeminorm_sub_le N (SmoothCircleVect.mulVect ru (SmoothCircleVect.derivVect rv))
      (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ru) rv)
    have ha := hpair ru (SmoothCircleVect.derivVect rv) hru0 hrv1
    have hb := hpair (SmoothCircleVect.derivVect ru) rv hru1 hrv0
    dsimp only [ru, rv] at hle ha hb
    linarith
  rw [algNorm]
  linarith

/-- Continuity (order boundedness) of a bilinear form on `DiffBorelLieAlg`:
`|B u v| \le C \cdot \|u\|_{C^N} \cdot \|v\|_{C^N}`. -/
def HasOrderBound (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) (N : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u v : DiffBorelLieAlg, |B u v| ≤ C * algNorm N u * algNorm N v

theorem hasOrderBound_iff (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) (N : ℕ)
    (C : ℝ) :
    HasOrderBound B N C ↔
      0 ≤ C ∧ ∀ u v : DiffBorelLieAlg, |B u v| ≤ C * algNorm N u * algNorm N v := by
  exact Iff.rfl

/-- Continuity (order boundedness) of a linear functional `\beta \in \mathfrak{g}^*`. -/
def HasLinearOrderBound (β : Dual ℝ DiffBorelLieAlg) (N : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : DiffBorelLieAlg, |β u| ≤ C * algNorm N u

theorem hasLinearOrderBound_iff (β : Dual ℝ DiffBorelLieAlg) (N : ℕ) (C : ℝ) :
    HasLinearOrderBound β N C ↔ 0 ≤ C ∧ ∀ u : DiffBorelLieAlg, |β u| ≤ C * algNorm N u := by
  exact Iff.rfl

private theorem hasOrderBound_mono {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    {m n : ℕ} {C : ℝ} (hmn : m ≤ n) (h : HasOrderBound B m C) : HasOrderBound B n C :=
  ⟨h.1, fun u v ↦ (h.2 u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left (algNorm_mono hmn u) h.1)
    (algNorm_mono hmn v) (algNorm_nonneg m v) (mul_nonneg h.1 (algNorm_nonneg n u)))⟩

theorem combinedCocycle_hasOrderBound (l₁ l₂ l₃ : ℝ) :
    HasOrderBound (twoCocycleBilin (combinedCocycle l₁ l₂ l₃)) 2
      (2 * Real.pi * |l₁| + 4 * Real.pi * |l₂| + 4 * Real.pi * |l₃|) := by
  refine ⟨by positivity, fun u v ↦ ?_⟩
  set du := LoopBorelAlg.diag u.left.unop
  set dv := LoopBorelAlg.diag v.left.unop
  set ru := u.right
  set rv := v.right
  have hdu0 : supNorm du ≤ algNorm 2 u :=
    (supNorm_iterate_derivVect_le (by norm_num : 0 ≤ 2) du).trans (by
      simp only [algNorm, du]
      linarith [cNSeminorm_nonneg 2 (LoopBorelAlg.upper u.left.unop), cNSeminorm_nonneg 2 ru])
  have hdv0 : supNorm dv ≤ algNorm 2 v :=
    (supNorm_iterate_derivVect_le (by norm_num : 0 ≤ 2) dv).trans (by
      simp only [algNorm, dv]
      linarith [cNSeminorm_nonneg 2 (LoopBorelAlg.upper v.left.unop), cNSeminorm_nonneg 2 rv])
  have hdv1 : supNorm (SmoothCircleVect.derivVect dv) ≤ algNorm 2 v :=
    (supNorm_iterate_derivVect_le (by norm_num : 1 ≤ 2) dv).trans (by
      simp only [algNorm, dv]
      linarith [cNSeminorm_nonneg 2 (LoopBorelAlg.upper v.left.unop), cNSeminorm_nonneg 2 rv])
  have hru1 : supNorm (SmoothCircleVect.derivVect ru) ≤ algNorm 2 u :=
    (supNorm_iterate_derivVect_le (by norm_num : 1 ≤ 2) ru).trans (by
      simp only [algNorm, ru]
      linarith [cNSeminorm_nonneg 2 du, cNSeminorm_nonneg 2 (LoopBorelAlg.upper u.left.unop)])
  have hrv1 : supNorm (SmoothCircleVect.derivVect rv) ≤ algNorm 2 v :=
    (supNorm_iterate_derivVect_le (by norm_num : 1 ≤ 2) rv).trans (by
      simp only [algNorm, rv]
      linarith [cNSeminorm_nonneg 2 dv, cNSeminorm_nonneg 2 (LoopBorelAlg.upper v.left.unop)])
  have hru2 : supNorm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru)) ≤
      algNorm 2 u :=
    (supNorm_iterate_derivVect_le (by norm_num : 2 ≤ 2) ru).trans (by
      simp only [algNorm, ru]
      linarith [cNSeminorm_nonneg 2 du, cNSeminorm_nonneg 2 (LoopBorelAlg.upper u.left.unop)])
  have hrv2 : supNorm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv)) ≤
      algNorm 2 v :=
    (supNorm_iterate_derivVect_le (by norm_num : 2 ≤ 2) rv).trans (by
      simp only [algNorm, rv]
      linarith [cNSeminorm_nonneg 2 dv, cNSeminorm_nonneg 2 (LoopBorelAlg.upper v.left.unop)])
  have hc1 : |realTwoCochainEval cocycleC1.1 u v| ≤ 2 * Real.pi * algNorm 2 u * algNorm 2 v := by
    rw [realTwoCochainEval_cocycleC1]
    calc |circleIntegral (SmoothCircleVect.mulVect du (SmoothCircleVect.derivVect dv))|
        ≤ 2 * Real.pi * supNorm (SmoothCircleVect.mulVect du (SmoothCircleVect.derivVect dv)) :=
          abs_circleIntegral_le _
      _ ≤ 2 * Real.pi * (supNorm du * supNorm (SmoothCircleVect.derivVect dv)) :=
          mul_le_mul_of_nonneg_left (supNorm_mulVect_le _ _) (by positivity)
      _ ≤ 2 * Real.pi * (algNorm 2 u * algNorm 2 v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdu0 hdv1 (supNorm_nonneg _) (algNorm_nonneg 2 u))
            (by positivity)
      _ = 2 * Real.pi * algNorm 2 u * algNorm 2 v := by ring
  have hc2 : |realTwoCochainEval cocycleC2.1 u v| ≤ 4 * Real.pi * algNorm 2 u * algNorm 2 v := by
    rw [realTwoCochainEval_cocycleC2]
    have hmul1 : supNorm (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru)) dv) ≤
        algNorm 2 u * algNorm 2 v :=
      (supNorm_mulVect_le _ _).trans (mul_le_mul hru2 hdv0 (supNorm_nonneg _) (algNorm_nonneg 2 u))
    have hmul2 : supNorm (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv)) du) ≤
        algNorm 2 u * algNorm 2 v := by
      have h := (supNorm_mulVect_le _ _).trans
        (mul_le_mul hrv2 hdu0 (supNorm_nonneg _) (algNorm_nonneg 2 v))
      linarith [show algNorm 2 v * algNorm 2 u = algNorm 2 u * algNorm 2 v by ring]
    calc |circleIntegral
          (SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru)) dv -
            SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv)) du)|
        ≤ 2 * Real.pi * supNorm
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru)) dv -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv)) du) :=
          abs_circleIntegral_le _
      _ ≤ 2 * Real.pi * (algNorm 2 u * algNorm 2 v + algNorm 2 u * algNorm 2 v) :=
          mul_le_mul_of_nonneg_left
            ((supNorm_sub_le _ _).trans (add_le_add hmul1 hmul2)) (by positivity)
      _ = 4 * Real.pi * algNorm 2 u * algNorm 2 v := by ring
  have hc3 : |realTwoCochainEval gelfandFuchsCocycle.1 u v| ≤
      4 * Real.pi * algNorm 2 u * algNorm 2 v := by
    rw [realTwoCochainEval_gelfandFuchsCocycle]
    have hmul1 : supNorm (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru))
        (SmoothCircleVect.derivVect rv)) ≤ algNorm 2 u * algNorm 2 v :=
      (supNorm_mulVect_le _ _).trans (mul_le_mul hru2 hrv1 (supNorm_nonneg _) (algNorm_nonneg 2 u))
    have hmul2 : supNorm (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ru)
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv))) ≤
        algNorm 2 u * algNorm 2 v :=
      (supNorm_mulVect_le _ _).trans (mul_le_mul hru1 hrv2 (supNorm_nonneg _) (algNorm_nonneg 2 u))
    calc |circleIntegral
          (SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru))
              (SmoothCircleVect.derivVect rv) -
            SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ru)
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv)))|
        ≤ 2 * Real.pi * supNorm
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ru))
                (SmoothCircleVect.derivVect rv) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ru)
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect rv))) :=
          abs_circleIntegral_le _
      _ ≤ 2 * Real.pi * (algNorm 2 u * algNorm 2 v + algNorm 2 u * algNorm 2 v) :=
          mul_le_mul_of_nonneg_left
            ((supNorm_sub_le _ _).trans (add_le_add hmul1 hmul2)) (by positivity)
      _ = 4 * Real.pi * algNorm 2 u * algNorm 2 v := by ring
  rw [twoCocycleBilin_apply, realTwoCochainEval_combinedCocycle]
  calc |l₁ * realTwoCochainEval cocycleC1.1 u v + l₂ * realTwoCochainEval cocycleC2.1 u v +
        l₃ * realTwoCochainEval gelfandFuchsCocycle.1 u v|
      ≤ |l₁ * realTwoCochainEval cocycleC1.1 u v + l₂ * realTwoCochainEval cocycleC2.1 u v| +
          |l₃ * realTwoCochainEval gelfandFuchsCocycle.1 u v| := abs_add_le _ _
    _ ≤ (|l₁ * realTwoCochainEval cocycleC1.1 u v| +
          |l₂ * realTwoCochainEval cocycleC2.1 u v|) +
          |l₃ * realTwoCochainEval gelfandFuchsCocycle.1 u v| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |l₁| * |realTwoCochainEval cocycleC1.1 u v| +
          |l₂| * |realTwoCochainEval cocycleC2.1 u v| +
          |l₃| * |realTwoCochainEval gelfandFuchsCocycle.1 u v| := by
        simp only [abs_mul]
    _ ≤ |l₁| * (2 * Real.pi * algNorm 2 u * algNorm 2 v) +
          |l₂| * (4 * Real.pi * algNorm 2 u * algNorm 2 v) +
          |l₃| * (4 * Real.pi * algNorm 2 u * algNorm 2 v) := by
        refine add_le_add (add_le_add ?_ ?_) ?_ <;>
          exact mul_le_mul_of_nonneg_left (by assumption) (abs_nonneg _)
    _ = (2 * Real.pi * |l₁| + 4 * Real.pi * |l₂| + 4 * Real.pi * |l₃|) *
          algNorm 2 u * algNorm 2 v := by ring

/-- Order-boundedness of the shifting `1`-cochain `shiftBeta3 \alpha_1 \alpha_2` in `C^N`. -/
theorem hasLinearOrderBound_shiftBeta3 (α₁ α₂ : ℝ) (N : ℕ) :
    HasLinearOrderBound (shiftBeta3 α₁ α₂) N (|α₁| + |α₂|) := by
  refine ⟨by positivity, fun u ↦ ?_⟩
  rw [shiftBeta3_apply]
  have hmr : |meanVal u.right| ≤ algNorm N u := by
    calc |meanVal u.right| ≤ supNorm u.right := abs_meanVal_le u.right
      _ ≤ cNSeminorm N u.right := supNorm_iterate_derivVect_le (Nat.zero_le N) u.right
      _ ≤ algNorm N u := by
          simp only [algNorm]
          linarith [cNSeminorm_nonneg N (LoopBorelAlg.diag u.left.unop),
            cNSeminorm_nonneg N (LoopBorelAlg.upper u.left.unop)]
  have hmd : |meanVal (LoopBorelAlg.diag u.left.unop)| ≤ algNorm N u := by
    calc |meanVal (LoopBorelAlg.diag u.left.unop)|
        ≤ supNorm (LoopBorelAlg.diag u.left.unop) := abs_meanVal_le _
      _ ≤ cNSeminorm N (LoopBorelAlg.diag u.left.unop) :=
          supNorm_iterate_derivVect_le (Nat.zero_le N) _
      _ ≤ algNorm N u := by
          simp only [algNorm]
          linarith [cNSeminorm_nonneg N (LoopBorelAlg.upper u.left.unop),
            cNSeminorm_nonneg N u.right]
  calc |α₁ * meanVal u.right + α₂ * meanVal (LoopBorelAlg.diag u.left.unop)|
      ≤ |α₁ * meanVal u.right| + |α₂ * meanVal (LoopBorelAlg.diag u.left.unop)| :=
        abs_add_le _ _
    _ = |α₁| * |meanVal u.right| + |α₂| * |meanVal (LoopBorelAlg.diag u.left.unop)| := by
        simp only [abs_mul]
    _ ≤ |α₁| * algNorm N u + |α₂| * algNorm N u :=
        add_le_add (mul_le_mul_of_nonneg_left hmr (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hmd (abs_nonneg _))
    _ = (|α₁| + |α₂|) * algNorm N u := by ring

/-! ### 2. Fourier `C^M`-Density of Trigonometric Polynomials in `SmoothCircleVect` -/

private noncomputable def toAddCircleC (f : SmoothCircleVect) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun x := (toAddCircle f x : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp (show Continuous (toAddCircle f) from
      f.continuous.quotient_liftOn' _)

private theorem toAddCircleC_coe (f : SmoothCircleVect) (θ : ℝ) :
    toAddCircleC f (θ : AddCircle (2 * Real.pi)) = (f θ : ℂ) :=
  rfl

private theorem fourier_two_pi_coe_apply (n : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) =
      (Real.cos (n * θ) : ℂ) + (Real.sin (n * θ) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      ((n * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [hexp, Complex.exp_mul_I]
  push_cast
  rfl

private theorem norm_fourier_two_pi (n : ℤ) (θ : ℝ) :
    ‖fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))‖ = 1 := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      ((n * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I ((n : ℝ) * θ)

private theorem norm_fourierCoeff_toAddCircleC_le (f : SmoothCircleVect) (n : ℤ) :
    ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖ ≤
      supNorm f := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) •
        toAddCircleC f (θ : AddCircle (2 * Real.pi))‖ ≤ supNorm f := fun θ _ ↦ by
    rw [smul_eq_mul, norm_mul, norm_fourier_two_pi, one_mul, toAddCircleC_coe, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_le_supNorm f θ
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / (2 * Real.pi)))]
  calc (1 / (2 * Real.pi)) * ‖∫ x in (0 : ℝ)..(2 * Real.pi),
        fourier (-n) (x : AddCircle (2 * Real.pi)) •
          toAddCircleC f (x : AddCircle (2 * Real.pi))‖
      ≤ (1 / (2 * Real.pi)) * (supNorm f * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = supNorm f := by field_simp [Real.pi_ne_zero]

private theorem fourierCoeff_toAddCircleC_derivVect (f : SmoothCircleVect) (n : ℤ) :
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
        (toAddCircleC (SmoothCircleVect.derivVect f)) n =
      Complex.I * (n : ℂ) *
        @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul]
    rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add, neg_zero]
    have hint : (∫ x in (0 : ℝ)..(2 * Real.pi),
        fourier (T := 2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) •
          toAddCircleC (SmoothCircleVect.derivVect f) (x : AddCircle (2 * Real.pi))) = 0 := by
      have hfun : (fun x : ℝ ↦
          fourier (T := 2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) •
            toAddCircleC (SmoothCircleVect.derivVect f) (x : AddCircle (2 * Real.pi))) =
          fun x : ℝ ↦ ((SmoothCircleVect.derivVect f x : ℝ) : ℂ) := by
        ext x
        simp only [fourier_zero, one_smul, toAddCircleC_coe]
      rw [hfun, intervalIntegral.integral_ofReal, ← circleIntegral_def,
        circleIntegral_derivVect, Complex.ofReal_zero]
    rw [hint, smul_zero]
  · have hfc : ∀ g : SmoothCircleVect,
        fourierCoeff (T := 2 * Real.pi) (toAddCircleC g) n =
          fourierCoeffOn Real.two_pi_pos (fun θ ↦ (g θ : ℂ)) n := fun g ↦ by
      rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add,
        fourierCoeffOn_eq_integral _ n Real.two_pi_pos, sub_zero]
      rfl
    rw [hfc (SmoothCircleVect.derivVect f), hfc f]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun θ ↦ (f θ : ℂ)) ((SmoothCircleVect.derivVect f x : ℝ) : ℂ) x :=
      fun x _ ↦ by
        have hf := (f.differentiable x).hasDerivAt
        rw [← SmoothCircleVect.derivVect_apply] at hf
        exact hf.ofReal_comp
    have hintegrable : IntervalIntegrable
        (fun x : ℝ ↦ ((SmoothCircleVect.derivVect f x : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp
        (SmoothCircleVect.derivVect f).continuous).intervalIntegrable _ _
    have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn hderiv hintegrable
    have hper : (f (2 * Real.pi) : ℂ) - (f 0 : ℂ) = 0 := by
      have h := f.periodic 0
      rw [zero_add] at h
      rw [h, sub_self]
    rw [hper, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [hibp]
    push_cast
    field_simp [hpi, hnC]

private theorem fourierCoeff_toAddCircleC_iterate_derivVect (f : SmoothCircleVect) (k : ℕ)
    (n : ℤ) :
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
        (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n =
      (Complex.I * (n : ℂ)) ^ k *
        @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourierCoeff_toAddCircleC_derivVect, ih, pow_succ']
    ring

private theorem norm_fourierCoeff_iterate_derivVect_le (f : SmoothCircleVect) {k M : ℕ}
    (hk : k ≤ M) {n : ℤ} (hn : n ≠ 0) :
    ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
        (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n‖ ≤
      supNorm (SmoothCircleVect.derivVect^[M + 2] f) * (1 / (n : ℝ) ^ 2) := by
  have hn_pos : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h1 := fourierCoeff_toAddCircleC_iterate_derivVect f k n
  have h2 := fourierCoeff_toAddCircleC_iterate_derivVect f (M + 2) n
  have hnorm1 : ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
      (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n‖ =
      |(n : ℝ)| ^ k *
        ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖ := by
    rw [h1, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hnorm2 : |(n : ℝ)| ^ (M + 2) *
      ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖ =
      ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
        (toAddCircleC (SmoothCircleVect.derivVect^[M + 2] f)) n‖ := by
    rw [h2, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hpow : |(n : ℝ)| ^ k * |(n : ℝ)| ^ 2 ≤ |(n : ℝ)| ^ (M + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hn_pos (by omega)
  have hbound := norm_fourierCoeff_toAddCircleC_le (SmoothCircleVect.derivVect^[M + 2] f) n
  have hf_le : |(n : ℝ)| ^ 2 *
      (‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
        (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n‖) ≤
      supNorm (SmoothCircleVect.derivVect^[M + 2] f) := by
    rw [hnorm1]
    have hmul : |(n : ℝ)| ^ 2 * (|(n : ℝ)| ^ k *
        ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖) =
        (|(n : ℝ)| ^ k * |(n : ℝ)| ^ 2) *
          ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖ := by
      ring
    rw [hmul]
    calc (|(n : ℝ)| ^ k * |(n : ℝ)| ^ 2) *
          ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖
        ≤ |(n : ℝ)| ^ (M + 2) *
          ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
            (toAddCircleC (SmoothCircleVect.derivVect^[M + 2] f)) n‖ := hnorm2
      _ ≤ supNorm (SmoothCircleVect.derivVect^[M + 2] f) := hbound
  have hnsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs (n : ℝ)).symm
  rw [hnsq]
  have hpos : (0 : ℝ) < |(n : ℝ)| ^ 2 := sq_pos_of_pos (abs_pos.mpr hn0)
  calc ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
          (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n‖
      ≤ supNorm (SmoothCircleVect.derivVect^[M + 2] f) / |(n : ℝ)| ^ 2 :=
        (le_div_iff₀ hpos).mpr (by linarith)
    _ = supNorm (SmoothCircleVect.derivVect^[M + 2] f) * (1 / |(n : ℝ)| ^ 2) := by ring

private theorem summable_fourierCoeff_iterate_derivVect (f : SmoothCircleVect) {k M : ℕ}
    (hk : k ≤ M) :
    Summable (@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
      (toAddCircleC (SmoothCircleVect.derivVect^[k] f))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hp : Summable fun n : ℤ ↦ 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have hzero : Summable fun n : ℤ ↦
      if n = 0 then ‖fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) 0‖
      else 0 :=
    (hasSum_ite_eq (0 : ℤ)
      ‖fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) 0‖).summable
  have hbound : Summable fun n : ℤ ↦
      supNorm (SmoothCircleVect.derivVect^[M + 2] f) * (1 / (n : ℝ) ^ 2) +
        if n = 0 then ‖fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) 0‖
        else 0 :=
    (hp.mul_left _).add hzero
  refine Summable.of_norm_bounded hbound fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, mul_zero, ↓reduceIte, zero_add, le_refl]
  · simp only [hn, ↓reduceIte, add_zero]
    exact norm_fourierCoeff_iterate_derivVect_le f hk hn

private noncomputable def fourierModeTerm (c : ℂ) (n : ℤ) : SmoothCircleVect :=
  c.re • cosNVect n - c.im • sinNVect n

private theorem fourierModeTerm_mem_trigVectSpan (c : ℂ) (n : ℤ) :
    fourierModeTerm c n ∈ trigVectSpan :=
  sub_mem (Submodule.smul_mem _ _ (cosNVect_mem_trigVectSpan n))
    (Submodule.smul_mem _ _ (sinNVect_mem_trigVectSpan n))

private theorem derivVect_fourierModeTerm (c : ℂ) (n : ℤ) :
    SmoothCircleVect.derivVect (fourierModeTerm c n) =
      fourierModeTerm (Complex.I * (n : ℂ) * c) n := by
  simp only [fourierModeTerm, derivVect_sub, derivVect_smul, derivVect_cosNVect,
    derivVect_sinNVect]
  have hre : (Complex.I * (n : ℂ) * c).re = -((n : ℝ) * c.im) := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, one_mul, Complex.mul_im]
    ring
  have him : (Complex.I * (n : ℂ) * c).im = (n : ℝ) * c.re := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, one_mul, Complex.mul_re]
    ring
  rw [hre, him]
  ext θ
  simp only [SmoothCircleVect.sub_apply, SmoothCircleVect.smul_apply]
  ring

private theorem iterate_derivVect_fourierModeTerm (c : ℂ) (n : ℤ) (k : ℕ) :
    SmoothCircleVect.derivVect^[k] (fourierModeTerm c n) =
      fourierModeTerm ((Complex.I * (n : ℂ)) ^ k * c) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivVect_fourierModeTerm, pow_succ']
    ring_nf

private theorem fourierModeTerm_apply (c : ℂ) (n : ℤ) (θ : ℝ) :
    fourierModeTerm c n θ =
      (c * fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))).re := by
  rw [fourier_two_pi_coe_apply]
  simp only [fourierModeTerm, SmoothCircleVect.sub_apply, SmoothCircleVect.smul_apply,
    cosNVect_apply, sinNVect_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private noncomputable def fourierPartialSum (f : SmoothCircleVect) (N : ℕ) : SmoothCircleVect :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierModeTerm
      (@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _ (toAddCircleC f) n) n

private theorem fourierPartialSum_mem_trigVectSpan (f : SmoothCircleVect) (N : ℕ) :
    fourierPartialSum f N ∈ trigVectSpan :=
  Submodule.sum_mem _ fun n _ ↦ fourierModeTerm_mem_trigVectSpan _ n

private theorem iterate_derivVect_finset_sum (k : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → SmoothCircleVect) :
    SmoothCircleVect.derivVect^[k] (∑ i ∈ s, g i) =
      ∑ i ∈ s, SmoothCircleVect.derivVect^[k] (g i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply']

private theorem iterate_derivVect_fourierPartialSum_apply (f : SmoothCircleVect) (N k : ℕ)
    (θ : ℝ) :
    (SmoothCircleVect.derivVect^[k] (fourierPartialSum f N)) θ =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ _ _ _
            (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n *
          fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))).re := by
  rw [fourierPartialSum, iterate_derivVect_finset_sum]
  have heval : ∀ (g : ℤ → SmoothCircleVect) (s : Finset ℤ),
      (∑ n ∈ s, g n) θ = ∑ n ∈ s, g n θ := fun g s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
  rw [heval]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivVect_fourierModeTerm, ← fourierCoeff_toAddCircleC_iterate_derivVect,
    fourierModeTerm_apply]

private theorem norm_tsum_tail_le {g : ℤ → ℝ} {a : ℤ → ℝ} {L : ℝ} (s : Finset ℤ)
    (hg : HasSum g L) (ha : Summable a) (hle : ∀ n : ℤ, |g n| ≤ a n) :
    |L - ∑ n ∈ s, g n| ≤ (∑' n : ℤ, a n) - ∑ n ∈ s, a n := by
  let h : ℤ → ℝ := fun n ↦ if n ∈ s then 0 else g n
  let b : ℤ → ℝ := fun n ↦ if n ∈ s then 0 else a n
  have hs_g : HasSum (fun n ↦ if n ∈ s then g n else 0) (∑ n ∈ s, g n) := by
    have hsum_eq : ∑ n ∈ s, (if n ∈ s then g n else 0) = ∑ n ∈ s, g n :=
      Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
  have hh : HasSum h (L - ∑ n ∈ s, g n) := by
    have := hg.sub hs_g
    refine this.congr_fun fun n ↦ ?_
    by_cases hn : n ∈ s <;> simp [h, hn]
  have hs_a : HasSum (fun n ↦ if n ∈ s then a n else 0) (∑ n ∈ s, a n) := by
    have hsum_eq : ∑ n ∈ s, (if n ∈ s then a n else 0) = ∑ n ∈ s, a n :=
      Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
  have hb : HasSum b ((∑' n : ℤ, a n) - ∑ n ∈ s, a n) := by
    have := ha.hasSum.sub hs_a
    refine this.congr_fun fun n ↦ ?_
    by_cases hn : n ∈ s <;> simp [b, hn]
  have hle_b : ∀ n : ℤ, ‖h n‖ ≤ b n := fun n ↦ by
    by_cases hn : n ∈ s
    · simp [h, b, hn]
    · simp [h, b, hn, Real.norm_eq_abs, hle n]
  have hh_norm : Summable fun n : ℤ ↦ ‖h n‖ := (hb.summable.of_norm_bounded hle_b).norm
  rw [← hh.tsum_eq, ← Real.norm_eq_abs, ← hb.tsum_eq]
  exact (norm_tsum_le_tsum_norm hh_norm).trans (hh_norm.tsum_mono hb.summable hle_b)

private theorem tendsto_tsum_sub_Icc {a : ℤ → ℝ} (ha : Summable a) :
    Tendsto (fun N : ℕ ↦ (∑' n : ℤ, a n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n)
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun s : Finset ℤ ↦ ∑ n ∈ s, a n) atTop (𝓝 (∑' n : ℤ, a n)) := ha.hasSum
  have hco : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun n ↦ n.natAbs), fun N hN n hn ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hnat : n.natAbs ≤ N := (Finset.le_sup (f := fun n : ℤ ↦ n.natAbs) hn).trans hN
    omega
  have hsub := (tendsto_const_nhds (x := ∑' n : ℤ, a n)).sub (hsum.comp hco)
  simpa using hsub

/-- Fourier `C^M`-density of trigonometric polynomials in `SmoothCircleVect`. -/
theorem exists_trigApprox_smoothCircleVect (f : SmoothCircleVect) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : SmoothCircleVect, p ∈ trigVectSpan ∧ cNSeminorm M (f - p) < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let a : ℕ → ℤ → ℝ := fun k n ↦
    ‖fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n‖
  have ha_sum : ∀ k ∈ Finset.range (M + 1), Summable (a k) := fun k hk ↦
    (summable_fourierCoeff_iterate_derivVect f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).norm
  have htail : ∀ k ∈ Finset.range (M + 1), ∀ N : ℕ,
      supNorm (SmoothCircleVect.derivVect^[k] (f - fourierPartialSum f N)) ≤
        (∑' n : ℤ, a k n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k n := fun k hk N ↦ by
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine supNorm_le (sub_nonneg.mpr (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
      (ha_sum k hk))) fun θ _ ↦ ?_
    rw [iterate_derivVect_sub, SmoothCircleVect.sub_apply,
      iterate_derivVect_fourierPartialSum_apply]
    have hpt := has_pointwise_sum_fourier_series_of_summable
      (summable_fourierCoeff_iterate_derivVect f hkM) (θ : AddCircle (2 * Real.pi))
    have hre := Complex.reCLM.hasSum hpt
    simp only [Complex.reCLM_apply, smul_eq_mul, toAddCircleC_coe, Complex.ofReal_re] at hre
    exact norm_tsum_tail_le (Finset.Icc (-(N : ℤ)) (N : ℤ)) hre (ha_sum k hk) fun n ↦ by
      calc |(fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n *
              fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))).re|
          ≤ ‖fourierCoeff (toAddCircleC (SmoothCircleVect.derivVect^[k] f)) n *
              fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi))‖ :=
            Complex.abs_re_le_norm _
        _ = a k n := by
            rw [norm_mul, norm_fourier_two_pi, mul_one]
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (M + 1),
      ((∑' n : ℤ, a k n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k n)) atTop (𝓝 0) := by
    have hind : ∀ K : ℕ, (∀ k < K, Summable (a k)) →
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range K,
          ((∑' n : ℤ, a k n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k n)) atTop (𝓝 0) := by
      intro K
      induction K with
      | zero => intro _; simp
      | succ K ih =>
        intro hK
        simp only [Finset.sum_range_succ]
        simpa using (ih fun k hk ↦ hK k (by omega)).add
          (tendsto_tsum_sub_Icc (hK K (Nat.lt_succ_self K)))
    exact hind (M + 1) fun k hk ↦ ha_sum k (Finset.mem_range.mpr hk)
  obtain ⟨N, hN⟩ := ((htend_sum.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop (0 : ℕ))).exists
  refine ⟨fourierPartialSum f N, fourierPartialSum_mem_trigVectSpan f N, ?_⟩
  have hle : cNSeminorm M (f - fourierPartialSum f N) ≤
      ∑ k ∈ Finset.range (M + 1),
        ((∑' n : ℤ, a k n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k n) :=
    Finset.sum_le_sum fun k hk ↦ htail k hk N
  exact hle.trans_lt hN.1

private theorem exists_trigApprox_diffBorelLieAlg (u : DiffBorelLieAlg) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ uₜ : DiffBorelLieAlg, uₜ ∈ DiffBorelTrigLieAlg ∧ algNorm M (u - uₜ) < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨p₁, hp₁_mem, hp₁⟩ :=
    exists_trigApprox_smoothCircleVect (LoopBorelAlg.diag u.left.unop) M hε3
  obtain ⟨p₂, hp₂_mem, hp₂⟩ :=
    exists_trigApprox_smoothCircleVect (LoopBorelAlg.upper u.left.unop) M hε3
  obtain ⟨p₃, hp₃_mem, hp₃⟩ :=
    exists_trigApprox_smoothCircleVect u.right M hε3
  let uₜ : DiffBorelLieAlg :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel p₁ p₂⟩ +
      LieAlgebra.SemiDirectSum.inr vectFieldDerivation p₃
  have huₜ_diag : LoopBorelAlg.diag uₜ.left.unop = p₁ := by
    simp [uₜ, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.inr_eq_mk,
      LieAlgebra.SemiDirectSum.add_eq_mk]
  have huₜ_upper : LoopBorelAlg.upper uₜ.left.unop = p₂ := by
    simp [uₜ, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.inr_eq_mk,
      LieAlgebra.SemiDirectSum.add_eq_mk]
  have huₜ_right : uₜ.right = p₃ := by
    simp [uₜ, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.inr_eq_mk,
      LieAlgebra.SemiDirectSum.add_eq_mk]
  have huₜ_mem : uₜ ∈ DiffBorelTrigLieAlg := by
    rw [mem_diffBorelTrigLieAlg_iff, huₜ_diag, huₜ_upper, huₜ_right]
    exact ⟨hp₁_mem, hp₂_mem, hp₃_mem⟩
  refine ⟨uₜ, huₜ_mem, ?_⟩
  simp only [algNorm, LieAlgebra.SemiDirectSum.sub_eq_mk, LoopBorelAlgOp.unop_sub,
    LoopBorelAlg.diag_sub, LoopBorelAlg.upper_sub, huₜ_diag, huₜ_upper, huₜ_right]
  linarith

/-! ### 3. Classification of Continuous `2`-Cocycles on `DiffBorelLieAlg` -/

private theorem decompose_beta_hasOrderBound
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ} {N : ℕ} {C : ℝ}
    (hB : HasOrderBound B N C) :
    let d := decomposeCocycleData B
    ∃ Cβ : ℝ, HasLinearOrderBound d.2.2.2.1 N Cβ := by
  intro d
  obtain ⟨Cad, hCad0, hCad⟩ := exists_cNSeminorm_antiDerivZeroMean_bound N
  have halg_ad : ∀ u : DiffBorelLieAlg, algNorm N (antiDerivAlg u) ≤ Cad * algNorm N u := fun u ↦ by
    simp only [algNorm, antiDerivAlg_diag, antiDerivAlg_upper, antiDerivAlg_right]
    have h1 := hCad (LoopBorelAlg.diag u.left.unop)
    have h2 := hCad (LoopBorelAlg.upper u.left.unop)
    have h3 := hCad u.right
    linarith
  obtain ⟨α₁, α₂, hβ_eq⟩ := decomposeCocycleData_beta_eq B
  set β₁ := shiftBeta1 B
  set B₁ := subCoboundary B β₁
  set β₂ := shiftBeta2 B₁
  set β₃ := shiftBeta3 α₁ α₂
  set C₁ := C * algNorm N (modeLc 0) * Cad
  have hβ₁ : HasLinearOrderBound β₁ N C₁ := by
    refine ⟨mul_nonneg (mul_nonneg hB.1 (algNorm_nonneg N _)) hCad0, fun u ↦ ?_⟩
    rw [shiftBeta1_apply]
    calc |B (modeLc 0) (antiDerivAlg u)|
        ≤ C * algNorm N (modeLc 0) * algNorm N (antiDerivAlg u) := hB.2 _ _
      _ ≤ C * algNorm N (modeLc 0) * (Cad * algNorm N u) :=
          mul_le_mul_of_nonneg_left (halg_ad u) (mul_nonneg hB.1 (algNorm_nonneg N _))
      _ = C₁ * algNorm N u := by ring
  set C₂ := (1 / 2 : ℝ) * (C * algNorm N (modeHc 0) + 2 * C₁)
  have hβ₂ : HasLinearOrderBound β₂ N C₂ := by
    refine ⟨mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hB.1 (algNorm_nonneg N _))
      (mul_nonneg (by norm_num) hβ₁.1)), fun u ↦ ?_⟩
    rw [shiftBeta2_apply, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hB1 : B₁ (modeHc 0) (upperProjAlg u) =
        B (modeHc 0) (upperProjAlg u) + 2 * β₁ (upperProjAlg u) := by
      simp only [B₁, subCoboundary_apply, bracket_modeHc_zero_eq, upperProjAlg_idem, map_smul,
        smul_eq_mul]
      ring
    rw [hB1]
    have hup := algNorm_upperProjAlg_le N u
    have hterm1 : |B (modeHc 0) (upperProjAlg u)| ≤ C * algNorm N (modeHc 0) * algNorm N u :=
      (hB.2 _ _).trans (mul_le_mul_of_nonneg_left hup (mul_nonneg hB.1 (algNorm_nonneg N _)))
    have hterm2 : |2 * β₁ (upperProjAlg u)| ≤ 2 * C₁ * algNorm N u := by
      rw [abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left ((hβ₁.2 _).trans
        (mul_le_mul_of_nonneg_left hup hβ₁.1)) (by norm_num)).trans (le_of_eq (by ring))
    have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    calc (1 / 2 : ℝ) * |B (modeHc 0) (upperProjAlg u) + 2 * β₁ (upperProjAlg u)|
        ≤ (1 / 2 : ℝ) * (C * algNorm N (modeHc 0) * algNorm N u + 2 * C₁ * algNorm N u) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = C₂ * algNorm N u := by ring
  set C₃ := |α₁| + |α₂|
  have hβ₃ : HasLinearOrderBound β₃ N C₃ := hasLinearOrderBound_shiftBeta3 α₁ α₂ N
  refine ⟨C₁ + C₂ + C₃, by linarith [hβ₁.1, hβ₂.1, hβ₃.1], fun u ↦ ?_⟩
  rw [hβ_eq, LinearMap.add_apply, LinearMap.add_apply]
  have htri : |β₁ u + β₂ u + β₃ u| ≤ |β₁ u| + |β₂ u| + |β₃ u| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  dsimp only [β₁, B₁, β₂, β₃] at htri ⊢
  linarith [hβ₁.2 u, hβ₂.2 u, hβ₃.2 u]

/-- Every `C^N`-continuous (order-bounded) `2`-cocycle on `\mathfrak{g} =
\mathfrak{X}(S^1) \ltimes Lb` is cohomologous (via a continuous `1`-cochain `\beta`) to a
unique linear combination `\lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`. -/
theorem diffBorel_continuous_twoCocycle_cohomologous_combinedCocycle
    (c : twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ))
    {N : ℕ} {C : ℝ} (hc : HasOrderBound (twoCocycleBilin c) N C) :
    ∃! l : ℝ × ℝ × ℝ, ∃ (β : Dual ℝ DiffBorelLieAlg) (M : ℕ) (Cβ : ℝ),
      HasLinearOrderBound β M Cβ ∧
      ∀ u v : DiffBorelLieAlg,
        realTwoCochainEval c.1 u v =
          realTwoCochainEval (combinedCocycle l.1 l.2.1 l.2.2).1 u v + β ⁅u, v⁆ := by
  let B := twoCocycleBilin c
  have halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0 := fun x _ ↦ by
    simp only [B, twoCocycleBilin_apply]
    exact realTwoCochainEval_self c.1 x
  have hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆ := fun x _ y _ z _ ↦ by
    simp only [B, twoCocycleBilin_apply]
    exact realTwoCochainEval_cocycle c x y z
  have hd := decomposeCocycleData_props halt hcoc
  let d := decomposeCocycleData B
  let β := d.2.2.2.1
  let B₀ := d.2.2.2.2
  obtain ⟨Cβ, hβ⟩ := decompose_beta_hasOrderBound hc
  obtain ⟨Cbr, hCbr0, hCbr⟩ := exists_algNorm_bracket_bound N
  let Cc := 2 * Real.pi * |d.1| + 4 * Real.pi * |d.2.1| + 4 * Real.pi * |d.2.2.1|
  have hCc := combinedCocycle_hasOrderBound d.1 d.2.1 d.2.2.1
  let K := max (N + 1) 2
  let C₀ := C + Cc + Cβ * Cbr
  have hB₀_bound : HasOrderBound B₀ K C₀ := by
    have hC₀0 : 0 ≤ C₀ := add_nonneg (add_nonneg hc.1 hCc.1) (mul_nonneg hβ.1 hCbr0)
    refine ⟨hC₀0, fun u v ↦ ?_⟩
    have hB0_apply : B₀ u v =
        B u v - twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v - β ⁅u, v⁆ := by
      linarith [hd.1 u v]
    rw [hB0_apply]
    have huN : algNorm N u ≤ algNorm K u := algNorm_mono (by omega) u
    have hvN : algNorm N v ≤ algNorm K v := algNorm_mono (by omega) v
    have huN1 : algNorm (N + 1) u ≤ algNorm K u := algNorm_mono (le_max_left _ _) u
    have hvN1 : algNorm (N + 1) v ≤ algNorm K v := algNorm_mono (le_max_left _ _) v
    have hu2 : algNorm 2 u ≤ algNorm K u := algNorm_mono (le_max_right _ _) u
    have hv2 : algNorm 2 v ≤ algNorm K v := algNorm_mono (le_max_right _ _) v
    have h1 : |B u v| ≤ C * algNorm K u * algNorm K v :=
      (hc.2 u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left huN hc.1) hvN
        (algNorm_nonneg N v) (mul_nonneg hc.1 (algNorm_nonneg K u)))
    have h2 : |twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v| ≤
        Cc * algNorm K u * algNorm K v :=
      (hCc.2 u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu2 hCc.1) hv2
        (algNorm_nonneg 2 v) (mul_nonneg hCc.1 (algNorm_nonneg K u)))
    have h3 : |β ⁅u, v⁆| ≤ Cβ * Cbr * algNorm K u * algNorm K v := by
      calc |β ⁅u, v⁆| ≤ Cβ * algNorm N ⁅u, v⁆ := hβ.2 ⁅u, v⁆
        _ ≤ Cβ * (Cbr * algNorm (N + 1) u * algNorm (N + 1) v) :=
            mul_le_mul_of_nonneg_left (hCbr u v) hβ.1
        _ ≤ Cβ * (Cbr * algNorm K u * algNorm K v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left huN1 hCbr0)
              hvN1 (algNorm_nonneg (N + 1) v) (mul_nonneg hCbr0 (algNorm_nonneg K u))) hβ.1
        _ = Cβ * Cbr * algNorm K u * algNorm K v := by ring
    have htri : |B u v - twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v - β ⁅u, v⁆| ≤
        |B u v| + |twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v| + |β ⁅u, v⁆| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  have hB₀_zero : ∀ u v : DiffBorelLieAlg, B₀ u v = 0 := fun u v ↦ by
    by_contra hne
    have hpos : 0 < |B₀ u v| := abs_pos.mpr hne
    let Mden := C₀ * (algNorm K u + algNorm K v + 1) + 1
    have hMpos : 0 < Mden := by
      have hC₀0 := hB₀_bound.1
      have hu0 := algNorm_nonneg K u
      have hv0 := algNorm_nonneg K v
      dsimp only [Mden]
      positivity
    let η := min (1 : ℝ) (|B₀ u v| / (2 * Mden))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_bound : η ≤ |B₀ u v| / (2 * Mden) := min_le_right _ _
    obtain ⟨uₜ, huₜ_mem, huₜ⟩ := exists_trigApprox_diffBorelLieAlg u K hη_pos
    obtain ⟨vₜ, hvₜ_mem, hvₜ⟩ := exists_trigApprox_diffBorelLieAlg v K hη_pos
    have huₜ_norm : algNorm K uₜ ≤ algNorm K u + 1 := by
      have hsub : uₜ = u - (u - uₜ) := by abel
      rw [hsub]
      linarith [algNorm_sub_le K u (u - uₜ), huₜ]
    have hsplit : B₀ u v = B₀ (u - uₜ) v + B₀ uₜ (v - vₜ) := by
      have h0 := hd.2 uₜ huₜ_mem vₜ hvₜ_mem
      have h1 : B₀ u v = B₀ (u - uₜ) v + B₀ uₜ v := by
        rw [← LinearMap.add_apply, ← map_add, sub_add_cancel]
      have h2 : B₀ uₜ v = B₀ uₜ (v - vₜ) + B₀ uₜ vₜ := by
        rw [← map_add, sub_add_cancel]
      rw [h1, h2, h0, add_zero]
    have hbound1 : |B₀ (u - uₜ) v| ≤ C₀ * η * algNorm K v := by
      have := hB₀_bound.2 (u - uₜ) v
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left huₜ.le hB₀_bound.1) (algNorm_nonneg K v))
    have hbound2 : |B₀ uₜ (v - vₜ)| ≤ C₀ * (algNorm K u + 1) * η := by
      have := hB₀_bound.2 uₜ (v - vₜ)
      exact this.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left huₜ_norm hB₀_bound.1) hvₜ.le
        (algNorm_nonneg K (v - vₜ)) (mul_nonneg hB₀_bound.1 (by linarith [algNorm_nonneg K u])))
    have htotal : |B₀ u v| ≤ C₀ * (algNorm K u + algNorm K v + 1) * η := by
      rw [hsplit]
      calc |B₀ (u - uₜ) v + B₀ uₜ (v - vₜ)|
          ≤ |B₀ (u - uₜ) v| + |B₀ uₜ (v - vₜ)| := abs_add_le _ _
        _ ≤ C₀ * η * algNorm K v + C₀ * (algNorm K u + 1) * η := add_le_add hbound1 hbound2
        _ = C₀ * (algNorm K u + algNorm K v + 1) * η := by ring
    have hlt : C₀ * (algNorm K u + algNorm K v + 1) * η < |B₀ u v| := by
      calc C₀ * (algNorm K u + algNorm K v + 1) * η
          ≤ C₀ * (algNorm K u + algNorm K v + 1) * (|B₀ u v| / (2 * Mden)) :=
            mul_le_mul_of_nonneg_left hη_bound (mul_nonneg hB₀_bound.1
              (by linarith [algNorm_nonneg K u, algNorm_nonneg K v]))
        _ < Mden * (|B₀ u v| / (2 * Mden)) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            dsimp only [Mden]
            linarith
        _ = |B₀ u v| / 2 := by field_simp [hMpos.ne']
        _ < |B₀ u v| := by linarith
    linarith
  refine ⟨(d.1, d.2.1, d.2.2.1), ⟨β, N, Cβ, hβ, fun u v ↦ ?_⟩, ?_⟩
  · have h1 := hd.1 u v
    have h0 := hB₀_zero u v
    dsimp only [B, β, B₀, d] at h1 h0
    simp only [twoCocycleBilin_apply] at h1
    linarith
  · rintro ⟨l₁', l₂', l₃'⟩ ⟨β', _, _, _, hβ'⟩
    have huniv := combinedCocycle_unique_on_trig (l₁ := d.1) (l₂ := d.2.1) (l₃ := d.2.2.1)
      (l₁' := l₁') (l₂' := l₂') (l₃' := l₃') (β₁ := β) (β₂ := β') fun u _ v _ ↦ by
      have h1 := hd.1 u v
      have h0 := hB₀_zero u v
      have h3 := hβ' u v
      dsimp only [B, β, B₀, d] at h1 h0
      dsimp only at h3
      simp only [twoCocycleBilin_apply] at h1 ⊢
      linarith
    exact Prod.ext huniv.1.symm (Prod.ext huniv.2.1.symm huniv.2.2.symm)

/-- Basis theorem (`\dim H^2_{\mathrm{cont}}(\mathfrak{g}, \mathbb{R}) = 3`): the three classes
`[c_1], [c_2], [c_3]` are linearly independent (`combinedCocycle_coboundary_iff_zero`) and span
all order-bounded `2`-cocycles up to continuous coboundaries. -/
theorem diffBorel_continuous_twoCocycle_basis :
    ((∀ l₁ l₂ l₃ : ℝ,
      (∃ β : Dual ℝ DiffBorelLieAlg, ∀ u v : DiffBorelLieAlg,
        realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1 u v = β ⁅u, v⁆) ↔
        l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0)) ∧
    (∀ (c : twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ))
      {N : ℕ} {C : ℝ}, HasOrderBound (twoCocycleBilin c) N C →
      ∃! l : ℝ × ℝ × ℝ, ∃ (β : Dual ℝ DiffBorelLieAlg) (M : ℕ) (Cβ : ℝ),
        HasLinearOrderBound β M Cβ ∧
        ∀ u v : DiffBorelLieAlg,
          realTwoCochainEval c.1 u v =
            realTwoCochainEval (combinedCocycle l.1 l.2.1 l.2.2).1 u v + β ⁅u, v⁆) :=
  ⟨combinedCocycle_coboundary_iff_zero,
   fun c _ _ hc ↦ diffBorel_continuous_twoCocycle_cohomologous_combinedCocycle c hc⟩

end Papers.arxiv_2509_16169
