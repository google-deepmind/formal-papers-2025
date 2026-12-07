module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kulbatov, Jan Lang, Cornelia
   Schneider, Jan Vybíral, "Bases of Lebesgue spaces formed by neural networks",
   arXiv:2511.23179v1, https://arxiv.org/abs/2511.23179v1, DOI:
   https://doi.org/10.1007/s00041-026-10308-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23179.Defs
public import Papers.arxiv_2511_23179.SchauderDefs
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.HarmonicAnalysis.RectangularFourier
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multivariate Inner-Product Trigonometric Bases in $L^2$ and $L^q$

Formalization of the orthonormal and Pringsheim trigonometric inner-product basis results for
Kulbatov, Lang, Schneider, and Vybíral, *"Bases of Lebesgue spaces formed by neural networks"*,
establishing:

- Orthonormality and Hilbert-basis completeness in $L^2((0, 1)^n)$ of the real inner-product
  trigonometric system
  $\{1\} \cup \{\sqrt{2}\cos(2\pi \mathbf{k}\cdot x), \sqrt{2}\sin(2\pi \mathbf{k}\cdot x) :
  \mathbf{k} \in \mathbb{Z}^n,\, \mathbf{k} +> 0\}$.
- Rectangular Pringsheim index boxes `rnRectBox`, coordinate functionals `trigCoordCLM`, and
  Pringsheim $L^q((0, 1)^n)$ Schauder basis convergence (`prop_sincos`) for all $1 < q < \infty$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_23179

/-! ### 1. Torus Bridge and Orthonormal Inner-Product Trigonometric Basis in $L^2((0, 1)^n)$ -/

section TrigInnerHilbertBasis

private local instance instFactZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private def toUnitTorus (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i ↦ (x i : UnitAddCircle)

private lemma continuous_toUnitTorus (n : ℕ) : Continuous (toUnitTorus n) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ i)

private def fromUnitTorus (n : ℕ) (z : UnitAddTorus (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) z).1)

private lemma toUnitTorus_comp_fromUnitTorus (n : ℕ) :
    toUnitTorus n ∘ fromUnitTorus n = id := by
  ext z i
  change (((UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) z).1 i : ℝ) : UnitAddCircle) = z i
  exact congrFun ((UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm_apply_apply z) i

private lemma measurePreserving_toUnitTorus (n : ℕ) :
    MeasurePreserving (toUnitTorus n) (mvMeasure n)
      (volume : Measure (UnitAddTorus (Fin n))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm (mvMeasure n)
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    simpa only [zero_add, ← unitIooMeasure_eq_Ioc, unitIooMeasure_def] using
      SpectralBarron.measurePreserving_ofLp_unitOpenCube n
  have h2 : MeasurePreserving (fun (u : Fin n → ℝ) (i : Fin n) ↦ (u i : UnitAddCircle))
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioc (0 : ℝ) (0 + 1)))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure UnitAddCircle)) :=
    measurePreserving_pi _ _ fun _ ↦ AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
  rw [volume_pi]
  exact h2.comp h1

private lemma measurePreserving_fromUnitTorus (n : ℕ) :
    MeasurePreserving (fromUnitTorus n) (volume : Measure (UnitAddTorus (Fin n)))
      (mvMeasure n) := by
  have h1 : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ))
      (volume : Measure (UnitAddTorus (Fin n)))
      (Measure.comap (Subtype.val : {u : Fin n → ℝ // ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} → _)
        volume) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin n → ℝ)
  have hset : MeasurableSet {u : Fin n → ℝ | ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} := by
    rw [show {u : Fin n → ℝ | ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi fun _ ↦ Ioc (0 : ℝ) (0 + 1) by ext u; simp]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have h2 : MeasurePreserving
      (Subtype.val : {u : Fin n → ℝ // ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} → Fin n → ℝ)
      (Measure.comap Subtype.val volume)
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    have hmap := map_comap_subtype_coe hset (volume : Measure (Fin n → ℝ))
    change Measure.map
        (Subtype.val : {u : Fin n → ℝ // ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} → Fin n → ℝ)
        (Measure.comap Subtype.val (volume : Measure (Fin n → ℝ))) =
        (volume : Measure (Fin n → ℝ)).restrict
          {u : Fin n → ℝ | ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} at hmap
    rw [hmap, volume_pi,
      show {u : Fin n → ℝ | ∀ i, u i ∈ Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi fun _ ↦ Ioc (0 : ℝ) 1 by ext u; simp,
      Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ ↦ Ioc (0 : ℝ) 1)]
    congr 1; funext i; exact unitIooMeasure_eq_Ioc.symm
  exact ((SpectralBarron.measurePreserving_ofLp_unitOpenCube n).symm.comp h2).comp h1

private def torusToMvLIE (E : Type*) [NormedAddCommGroup E] (𝕜 : Type*) [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp E q (volume : Measure (UnitAddTorus (Fin n))) ≃ₗᵢ[𝕜] Lp E q (mvMeasure n) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_toUnitTorus n)
    (measurePreserving_fromUnitTorus n)
    (Eventually.of_forall <| congrFun (toUnitTorus_comp_fromUnitTorus n))

private lemma coeFn_torusToMvLIE (E : Type*) [NormedAddCommGroup E] (𝕜 : Type*) [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ)
    (g : Lp E q (volume : Measure (UnitAddTorus (Fin n)))) :
    ⇑(torusToMvLIE E 𝕜 q n g) =ᵐ[mvMeasure n] ⇑g ∘ toUnitTorus n :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_toUnitTorus n)
    (measurePreserving_fromUnitTorus n)
    (Eventually.of_forall <| congrFun (toUnitTorus_comp_fromUnitTorus n)) g

private def ofRealLp {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] : Lp ℝ q μ →ₗᵢ[ℝ] Lp ℂ q μ where
  toFun f := (Complex.ofRealCLM.comp_memLp f).toLp (Complex.ofRealCLM ∘ ⇑f)
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp (f + g)),
      Lp.coeFn_add ((Complex.ofRealCLM.comp_memLp f).toLp _)
        ((Complex.ofRealCLM.comp_memLp g).toLp _),
      MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp f),
      MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp g), Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h1 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp (c • f)),
      Lp.coeFn_smul c ((Complex.ofRealCLM.comp_memLp f).toLp _),
      MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp f), Lp.coeFn_smul c f] with x h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h1 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]
  norm_map' f := by
    change ‖(Complex.ofRealCLM.comp_memLp f).toLp (Complex.ofRealCLM ∘ ⇑f)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    congr 1
    exact eLpNorm_congr_norm_ae (Complex.ofRealCLM.comp_memLp f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun _ ↦ by simp)

private lemma coeFn_ofRealLp {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] (f : Lp ℝ q μ) :
    ⇑(ofRealLp μ q f) =ᵐ[μ] fun x ↦ (f x : ℂ) :=
  MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp f)

private lemma inner_ofRealLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) :
    ⟪ofRealLp μ 2 f, ofRealLp μ 2 g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : ∫ x, ⟪(ofRealLp μ 2 f) x, (ofRealLp μ 2 g) x⟫_ℂ ∂μ =
      ∫ x, ((⟪f x, g x⟫_ℝ : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ofRealLp μ 2 f, coeFn_ofRealLp μ 2 g] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, Real.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      mul_comm]
  rw [hcongr]
  exact integral_ofReal

private lemma mFourier_toUnitTorus_eq_cos_add_sin {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (toUnitTorus n x) =
      (Real.cos (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) : ℂ) +
        (Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) : ℂ) * Complex.I := by
  have hexp : UnitAddTorus.mFourier k (toUnitTorus n x) =
      Complex.exp (((2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I) := by
    rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    have hprod : (∏ i : Fin n, fourier (k i) (toUnitTorus n x i)) =
        ∏ i : Fin n, Complex.exp (((2 * Real.pi * ((k i : ℝ) * x i) : ℝ) : ℂ) * Complex.I) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [toUnitTorus, fourier_coe_apply]; congr 1; push_cast; ring
    rw [hprod, ← Complex.exp_sum]
    congr 1; push_cast; rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private def mvExpLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    Lp ℂ q (mvMeasure n) :=
  torusToMvLIE ℂ ℂ q n (ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier k))

private lemma coeFn_mvExpLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    ⇑(mvExpLp q k) =ᵐ[mvMeasure n] fun x ↦ UnitAddTorus.mFourier k (toUnitTorus n x) :=
  (coeFn_torusToMvLIE ℂ ℂ q n _).trans
    ((measurePreserving_toUnitTorus n).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp volume (UnitAddTorus.mFourier k)))

private lemma orthonormal_mvExpLp (n : ℕ) : Orthonormal ℂ (mvExpLp 2 (n := n)) := by
  have horth_vol : Orthonormal ℂ (fun k : Fin n → ℤ ↦
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
        (UnitAddTorus.mFourier k)) := by
    rw [orthonormal_iff_ite]; intro k l
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
    rw [ContinuousMap.inner_toLp, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      ← ContinuousMap.inner_toLp (Measure.pi fun _ ↦ AddCircle.haarAddCircle)
        (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier l)]
    exact (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin n))) k l
  exact horth_vol.comp_linearIsometry (torusToMvLIE ℂ ℂ 2 n).toLinearIsometry

private lemma two_pi_zDot_neg {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    2 * Real.pi * ∑ i : Fin n, ((-k) i : ℝ) * x i =
      -(2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) := by
  simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma complex_sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

private lemma complex_sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma ofRealLp_oneLpMV (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ofRealLp (mvMeasure n) q (oneLpMV q n) = mvExpLp q (0 : Fin n → ℤ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLp (mvMeasure n) q (oneLpMV q n), coeFn_oneLpMV q n,
    coeFn_mvExpLp q (0 : Fin n → ℤ)] with x h1 h2 h3
  rw [h1, h2, h3, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Complex.ofReal_one]

private lemma ofRealLp_mvInnerCosLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    ofRealLp (mvMeasure n) q (mvInnerCosLp q k) =
      (1 / (Real.sqrt 2 : ℂ)) • (mvExpLp q k + mvExpLp q (-k)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLp (mvMeasure n) q (mvInnerCosLp q k), coeFn_mvInnerCosLp q k,
    Lp.coeFn_smul (1 / (Real.sqrt 2 : ℂ)) (mvExpLp q k + mvExpLp q (-k)),
    Lp.coeFn_add (mvExpLp q k) (mvExpLp q (-k)),
    coeFn_mvExpLp q k, coeFn_mvExpLp q (-k)] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.add_apply, h5, h6, mFourier_toUnitTorus_eq_cos_add_sin,
    mFourier_toUnitTorus_eq_cos_add_sin, two_pi_zDot_neg, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, mvInnerCos_apply, smul_eq_mul, Complex.ofReal_mul]
  field_simp [complex_sqrt_two_ne_zero]
  linear_combination (Real.cos (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) : ℂ) *
    complex_sqrt_two_mul_self

private lemma ofRealLp_mvInnerSinLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    ofRealLp (mvMeasure n) q (mvInnerSinLp q k) =
      (-Complex.I / (Real.sqrt 2 : ℂ)) • (mvExpLp q k - mvExpLp q (-k)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLp (mvMeasure n) q (mvInnerSinLp q k), coeFn_mvInnerSinLp q k,
    Lp.coeFn_smul (-Complex.I / (Real.sqrt 2 : ℂ)) (mvExpLp q k - mvExpLp q (-k)),
    Lp.coeFn_sub (mvExpLp q k) (mvExpLp q (-k)),
    coeFn_mvExpLp q k, coeFn_mvExpLp q (-k)] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.sub_apply, h5, h6, mFourier_toUnitTorus_eq_cos_add_sin,
    mFourier_toUnitTorus_eq_cos_add_sin, two_pi_zDot_neg, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, mvInnerSin_apply, smul_eq_mul, Complex.ofReal_mul]
  field_simp [complex_sqrt_two_ne_zero]
  linear_combination (Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) : ℂ) *
      complex_sqrt_two_mul_self +
    2 * (Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) : ℂ) * Complex.I_sq

private lemma posLex_ne_neg {n : ℕ} {k l : Fin n → ℤ} (hk : PosLex k) (hl : PosLex l) :
    k ≠ -l := fun h ↦ not_posLex_and_posLex_neg l ⟨hl, h ▸ hk⟩

/-- The real inner-product trigonometric system
$\{1\} \cup \{\sqrt{2}\cos(2\pi \mathbf{k}\cdot x), \sqrt{2}\sin(2\pi \mathbf{k}\cdot x) :
\mathbf{k} +> 0\}$ is orthonormal in $L^2((0, 1)^n)$. -/
theorem orthonormal_trigInnerFamily (n : ℕ) : Orthonormal ℝ (trigInnerFamily 2 n) := by
  rw [orthonormal_iff_ite]; intro idx₁ idx₂
  have horth := orthonormal_iff_ite.mp (orthonormal_mvExpLp n)
  apply Complex.ofReal_injective
  rw [← inner_ofRealLp]
  rcases idx₁ with ⟨⟨⟩⟩ | ⟨k, b₁⟩ <;> rcases idx₂ with ⟨⟨⟩⟩ | ⟨l, b₂⟩
  · rw [trigInnerFamily_inl, ofRealLp_oneLpMV, horth]; simp
  · have h0k : (0 : Fin n → ℤ) ≠ l.1 := l.2.ne_zero.symm
    have h0nk : (0 : Fin n → ℤ) ≠ -l.1 := (neg_ne_zero.mpr l.2.ne_zero).symm
    rcases b₂ with _ | _
    · rw [trigInnerFamily_inl, trigInnerFamily_inr_false, ofRealLp_oneLpMV,
        ofRealLp_mvInnerCosLp, inner_smul_right, inner_add_right, horth, horth]
      simp [h0k, h0nk]
    · rw [trigInnerFamily_inl, trigInnerFamily_inr_true, ofRealLp_oneLpMV,
        ofRealLp_mvInnerSinLp, inner_smul_right, inner_sub_right, horth, horth]
      simp [h0k, h0nk]
  · have hk0 : k.1 ≠ 0 := k.2.ne_zero
    have hnk0 : -k.1 ≠ 0 := neg_ne_zero.mpr k.2.ne_zero
    rcases b₁ with _ | _
    · rw [trigInnerFamily_inr_false, trigInnerFamily_inl, ofRealLp_mvInnerCosLp,
        ofRealLp_oneLpMV, inner_smul_left, inner_add_left, horth, horth]
      simp [hk0, hnk0]
    · rw [trigInnerFamily_inr_true, trigInnerFamily_inl, ofRealLp_mvInnerSinLp,
        ofRealLp_oneLpMV, inner_smul_left, inner_sub_left, horth, horth]
      simp [hk0, hnk0]
  · have hknl : k.1 ≠ -l.1 := posLex_ne_neg k.2 l.2
    have hnk_l : -k.1 ≠ l.1 := fun h ↦ hknl (neg_eq_iff_eq_neg.mp h)
    have hneg_eq : (-k.1 = -l.1) ↔ (k = l) := by rw [neg_inj, Subtype.ext_iff]
    have hval_eq : (k.1 = l.1) ↔ (k = l) := Subtype.ext_iff.symm
    rcases b₁ with _ | _ <;> rcases b₂ with _ | _
    · rw [trigInnerFamily_inr_false, trigInnerFamily_inr_false, ofRealLp_mvInnerCosLp,
        ofRealLp_mvInnerCosLp, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_add_right, horth, horth, horth, horth]
      simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, hknl, hnk_l, ite_false, add_zero,
        zero_add, hneg_eq, hval_eq, map_div₀, map_one, Complex.conj_ofReal]
      split_ifs
      · push_cast; field_simp [complex_sqrt_two_ne_zero]
        linear_combination -complex_sqrt_two_mul_self
      · simp
    · rw [trigInnerFamily_inr_false, trigInnerFamily_inr_true, ofRealLp_mvInnerCosLp,
        ofRealLp_mvInnerSinLp, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, horth, horth, horth, horth]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, hknl,
        hnk_l, hneg_eq, hval_eq, map_div₀, map_one, Complex.conj_ofReal, Complex.ofReal_zero]
      split_ifs <;> ring
    · rw [trigInnerFamily_inr_true, trigInnerFamily_inr_false, ofRealLp_mvInnerSinLp,
        ofRealLp_mvInnerCosLp, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
        inner_add_right, horth, horth, horth, horth]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false, ite_false, hknl,
        hnk_l, hneg_eq, hval_eq, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_zero]
      split_ifs <;> ring
    · rw [trigInnerFamily_inr_true, trigInnerFamily_inr_true, ofRealLp_mvInnerSinLp,
        ofRealLp_mvInnerSinLp, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        inner_sub_right, horth, horth, horth, horth]
      simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, hknl, hnk_l, ite_false, sub_zero,
        zero_sub, hneg_eq, hval_eq, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal,
        neg_neg]
      split_ifs
      · push_cast; field_simp [complex_sqrt_two_ne_zero]
        linear_combination -2 * Complex.I_sq - complex_sqrt_two_mul_self
      · simp

/-- Complete orthonormal Hilbert basis of $L^2((0, 1)^n)$ formed by `trigInnerFamily 2 n`. -/
def trigInnerHilbertBasis (n : ℕ) : HilbertBasis (RnIndex n) ℝ (Lp ℝ 2 (mvMeasure n)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_trigInnerFamily n) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have horth_idx (idx : RnIndex n) : ⟪trigInnerFamily 2 n idx, f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨idx, rfl⟩)
    let fC : Lp ℂ 2 (mvMeasure n) := ofRealLp (mvMeasure n) 2 f
    have horth_exp (k : Fin n → ℤ) : ⟪mvExpLp 2 k, fC⟫_ℂ = 0 := by
      have hconj_symm (m : Fin n → ℤ) : ⟪mvExpLp 2 (-m), fC⟫_ℂ = conj ⟪mvExpLp 2 m, fC⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mvExpLp 2 (-m), coeFn_mvExpLp 2 m,
          coeFn_ofRealLp (mvMeasure n) 2 f] with x hnm hm hfx
        rw [hnm, RCLike.inner_apply, RCLike.inner_apply, hm, hfx, UnitAddTorus.mFourier_neg,
          RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, Complex.conj_ofReal]
      have h_pos {m : Fin n → ℤ} (hm : PosLex m) : ⟪mvExpLp 2 m, fC⟫_ℂ = 0 := by
        have hcos : ⟪ofRealLp (mvMeasure n) 2 (mvInnerCosLp 2 m), fC⟫_ℂ = 0 := by
          rw [inner_ofRealLp, ← trigInnerFamily_inr_false 2 ⟨m, hm⟩]
          exact_mod_cast horth_idx (Sum.inr (⟨m, hm⟩, false))
        have hsin : ⟪ofRealLp (mvMeasure n) 2 (mvInnerSinLp 2 m), fC⟫_ℂ = 0 := by
          rw [inner_ofRealLp, ← trigInnerFamily_inr_true 2 ⟨m, hm⟩]
          exact_mod_cast horth_idx (Sum.inr (⟨m, hm⟩, true))
        rw [ofRealLp_mvInnerCosLp, inner_smul_left, inner_add_left, map_div₀, map_one,
          Complex.conj_ofReal] at hcos
        rw [ofRealLp_mvInnerSinLp, inner_smul_left, inner_sub_left, map_div₀, map_neg,
          Complex.conj_I, Complex.conj_ofReal, neg_neg] at hsin
        have h1 : ⟪mvExpLp 2 m, fC⟫_ℂ + ⟪mvExpLp 2 (-m), fC⟫_ℂ = 0 :=
          (mul_eq_zero.mp hcos).resolve_left (one_div_ne_zero complex_sqrt_two_ne_zero)
        have h2 : ⟪mvExpLp 2 m, fC⟫_ℂ - ⟪mvExpLp 2 (-m), fC⟫_ℂ = 0 :=
          (mul_eq_zero.mp hsin).resolve_left
            (div_ne_zero Complex.I_ne_zero complex_sqrt_two_ne_zero)
        linear_combination (h1 + h2) / 2
      rcases posLex_trichotomy k with rfl | hk | hnk
      · rw [← ofRealLp_oneLpMV 2 n, inner_ofRealLp, ← trigInnerFamily_inl 2 n]
        exact_mod_cast horth_idx (Sum.inl ())
      · exact h_pos hk
      · rw [← neg_neg k, hconj_symm (-k), h_pos hnk, map_zero]
    let gTorus := (torusToMvLIE ℂ ℂ 2 n).symm fC
    have hcoeff_zero (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff gTorus k = 0 := by
      have htr : ⟪ContinuousMap.toLp (E := ℂ) 2
          (volume : Measure (UnitAddTorus (Fin n))) ℂ (UnitAddTorus.mFourier k), gTorus⟫_ℂ = 0 := by
        rw [← (torusToMvLIE ℂ ℂ 2 n).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        exact horth_exp k
      have : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
      rw [L2.inner_def] at htr
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← htr]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (E := ℂ)
        (volume : Measure (UnitAddTorus (Fin n))) (𝕜 := ℂ) (UnitAddTorus.mFourier k)] with z hz
      rw [RCLike.inner_apply, hz, ← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
    have hrect_zero (N : Fin n → ℕ) : UnitAddTorus.rectPartialSumLp 2 N gTorus = 0 := by
      apply Lp.ext
      filter_upwards [UnitAddTorus.coeFn_rectPartialSumLp 2 N gTorus,
        Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))] with z hz h0
      rw [hz, h0, Pi.zero_apply, UnitAddTorus.rectPartialSum_apply, UnitAddTorus.boxProjSum_apply]
      simp [hcoeff_zero]
    have hg_zero : gTorus = 0 := by
      have hlim := UnitAddTorus.tendsto_Lp_rectPartialSum
        (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) gTorus
      simp_rw [hrect_zero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hfC_zero : fC = 0 := by
      have hsymm : (torusToMvLIE ℂ ℂ 2 n) gTorus = fC := (torusToMvLIE ℂ ℂ 2 n).apply_symm_apply fC
      rw [← hsymm, hg_zero, map_zero]
    exact (ofRealLp (mvMeasure n) 2).injective (hfC_zero.trans (map_zero _).symm)

/-- Underlying family of `trigInnerHilbertBasis n`. -/
theorem coe_trigInnerHilbertBasis (n : ℕ) :
    ⇑(trigInnerHilbertBasis n) = trigInnerFamily 2 n := by simp [trigInnerHilbertBasis]

/-- Basis elements of `trigInnerHilbertBasis n` are `trigInnerFamily 2 n idx`. -/
@[simp]
theorem trigInnerHilbertBasis_apply (n : ℕ) (idx : RnIndex n) :
    trigInnerHilbertBasis n idx = trigInnerFamily 2 n idx := by simp [trigInnerHilbertBasis]

/-- The real inner-product trigonometric system is an orthonormal basis of $L^2((0, 1)^n)$. -/
theorem thm_sincos_inner (n : ℕ) :
    Orthonormal ℝ (trigInnerFamily 2 n) ∧
      ∃ b : HilbertBasis (RnIndex n) ℝ (Lp ℝ 2 (mvMeasure n)), ⇑b = trigInnerFamily 2 n :=
  ⟨orthonormal_trigInnerFamily n, trigInnerHilbertBasis n, coe_trigInnerHilbertBasis n⟩

end TrigInnerHilbertBasis

/-! ### 2. Pringsheim Rectangular Schauder Basis for the Trigonometric System in $L^q$ -/

section TrigInnerSchauderBasis

private local instance instFactZeroLtOneReal2 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Decidability of the first-nonzero-positive condition `PosLex` on `Fin n → ℤ`. -/
instance instDecidablePredPosLex {n : ℕ} : DecidablePred (@PosLex n) := fun k ↦
  decidable_of_iff (∃ i : Fin n, 0 < k i ∧ ∀ j : Fin n, j < i → k j = 0) posLex_iff.symm

/-- Rectangular Pringsheim index box in `RnIndex n` up to multi-degree `N : Fin n → ℕ`,
containing the constant index `Sum.inl ()` together with both cosine and sine modes for all
$\mathbf{k} +> 0$ satisfying $|k_i| \le N_i$ for every $i$. -/
def rnRectBox (n : ℕ) (N : Fin n → ℕ) : Finset (RnIndex n) :=
  ({()} : Finset Unit).disjSum
    (((Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)).subtype PosLex) ×ˢ
      ({false, true} : Finset Bool))

/-- Definitional expansion of `rnRectBox`. -/
theorem rnRectBox_def (n : ℕ) (N : Fin n → ℕ) :
    rnRectBox n N =
      ({()} : Finset Unit).disjSum
        (((Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)).subtype PosLex) ×ˢ
          ({false, true} : Finset Bool)) := by rfl

/-- The constant-mode index `Sum.inl ()` belongs to every rectangular box `rnRectBox n N`. -/
@[simp]
theorem inl_mem_rnRectBox (n : ℕ) (N : Fin n → ℕ) (u : Unit) :
    Sum.inl u ∈ rnRectBox n N := by simp [rnRectBox]

/-- A nonconstant mode index `Sum.inr (k, b)` belongs to `rnRectBox n N` iff
`∀ i, (k.1 i).natAbs ≤ N i`. -/
@[simp]
theorem inr_mem_rnRectBox_iff {n : ℕ} {N : Fin n → ℕ}
    {k : {k : Fin n → ℤ // PosLex k}} {b : Bool} :
    Sum.inr (k, b) ∈ rnRectBox n N ↔ ∀ i : Fin n, (k.1 i).natAbs ≤ N i := by
  rw [rnRectBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_subtype,
    Fintype.mem_piFinset]
  have hb : b ∈ ({false, true} : Finset Bool) := by rcases b <;> simp
  simp only [hb, and_true, Finset.mem_Icc]
  exact forall_congr' fun i ↦ by omega

/-- Complete membership characterization for `rnRectBox n N`. -/
theorem mem_rnRectBox_iff {n : ℕ} {N : Fin n → ℕ} {idx : RnIndex n} :
    idx ∈ rnRectBox n N ↔
      match idx with
      | Sum.inl _ => True
      | Sum.inr (k, _) => ∀ i : Fin n, (k.1 i).natAbs ≤ N i := by
  rcases idx with ⟨⟨⟩⟩ | ⟨k, b⟩
  · simp
  · exact inr_mem_rnRectBox_iff

private lemma sum_rnRectBox {M : Type*} [AddCommMonoid M] (n : ℕ) (N : Fin n → ℕ)
    (g : RnIndex n → M) :
    ∑ idx ∈ rnRectBox n N, g idx =
      g (Sum.inl ()) +
        ∑ k ∈ (Fintype.piFinset fun i : Fin n ↦
            Finset.Icc (-(N i : ℤ)) (N i : ℤ)).subtype PosLex,
          (g (Sum.inr (k, false)) + g (Sum.inr (k, true))) := by
  rw [rnRectBox, Finset.sum_disjSum, Finset.sum_singleton, Finset.sum_product]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma sum_piFinset_Icc_eq_zero_add_posLex {M : Type*} [AddCommMonoid M] {n : ℕ}
    (N : Fin n → ℕ) (H : (Fin n → ℤ) → M) :
    ∑ k ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)), H k =
      H 0 +
        ∑ k ∈ (Fintype.piFinset fun i : Fin n ↦
            Finset.Icc (-(N i : ℤ)) (N i : ℤ)).subtype PosLex,
          (H k.1 + H (-k.1)) := by
  classical
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)
  have h0B : (0 : Fin n → ℤ) ∈ B := by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
    exact fun i ↦ ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase B H h0B]; congr 1
  let P : Finset (Fin n → ℤ) := B.filter PosLex
  let Q : Finset (Fin n → ℤ) := B.filter fun k ↦ PosLex (-k)
  have hunion : B.erase 0 = P ∪ Q := by
    ext k; simp only [Finset.mem_erase, Finset.mem_union, P, Q, Finset.mem_filter]
    constructor
    · rintro ⟨hk0, hkB⟩
      rcases posLex_trichotomy k with rfl | hpos | hneg
      · exact (hk0 rfl).elim
      · exact Or.inl ⟨hkB, hpos⟩
      · exact Or.inr ⟨hkB, hneg⟩
    · rintro (⟨hkB, hpos⟩ | ⟨hkB, hneg⟩)
      · exact ⟨hpos.ne_zero, hkB⟩
      · exact ⟨fun h0 ↦ hneg.ne_zero (by simp [h0]), hkB⟩
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun k hkP hkQ ↦
    not_posLex_and_posLex_neg k ⟨(Finset.mem_filter.mp hkP).2, (Finset.mem_filter.mp hkQ).2⟩
  rw [hunion, Finset.sum_union hdisj]
  have hQ_eq : ∑ m ∈ Q, H m = ∑ k ∈ P, H (-k) := by
    refine (Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
      (fun _ _ ↦ rfl)).symm
    · intro k hkP; obtain ⟨hkB, hpos⟩ := Finset.mem_filter.mp hkP
      refine Finset.mem_filter.mpr ⟨?_, by simpa using hpos⟩
      simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hkB ⊢
      exact fun i ↦ ⟨by linarith [(hkB i).2], by linarith [(hkB i).1]⟩
    · intro m hmQ; obtain ⟨hmB, hneg⟩ := Finset.mem_filter.mp hmQ
      refine ⟨-m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hneg⟩), neg_neg m⟩
      simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hmB ⊢
      exact fun i ↦ ⟨by linarith [(hmB i).2], by linarith [(hmB i).1]⟩
  rw [hQ_eq, ← Finset.sum_add_distrib]
  refine (Finset.sum_nbij (Subtype.val : {k : Fin n → ℤ // PosLex k} → Fin n → ℤ)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hk, k.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)).symm
  intro m hmP; obtain ⟨hmB, hpos⟩ := Finset.mem_filter.mp hmP
  exact ⟨⟨m, hpos⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hmB), rfl⟩

/-- Continuous pointwise representative of `trigInnerFamily q n idx`. -/
def trigInnerFun (n : ℕ) (idx : RnIndex n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match idx with
  | Sum.inl () => 1
  | Sum.inr (k, false) => mvInnerCos k.1 x
  | Sum.inr (k, true) => mvInnerSin k.1 x

/-- Evaluation of `trigInnerFun` at the constant index. -/
@[simp]
theorem trigInnerFun_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    trigInnerFun n (Sum.inl ()) x = 1 := by rfl

/-- Evaluation of `trigInnerFun` at a cosine index. -/
@[simp]
theorem trigInnerFun_inr_false {n : ℕ} (k : {k : Fin n → ℤ // PosLex k})
    (x : EuclideanSpace ℝ (Fin n)) :
    trigInnerFun n (Sum.inr (k, false)) x = mvInnerCos k.1 x := by rfl

/-- Evaluation of `trigInnerFun` at a sine index. -/
@[simp]
theorem trigInnerFun_inr_true {n : ℕ} (k : {k : Fin n → ℤ // PosLex k})
    (x : EuclideanSpace ℝ (Fin n)) :
    trigInnerFun n (Sum.inr (k, true)) x = mvInnerSin k.1 x := by rfl

private lemma continuous_trigInnerFun (n : ℕ) (idx : RnIndex n) :
    Continuous (trigInnerFun n idx) := by
  rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
  · exact continuous_const
  · exact continuous_mvInnerCos k.1
  · exact continuous_mvInnerSin k.1

/-- Uniform sup bound $|g_{\mathrm{idx}}(x)| \le \sqrt{2}$ for every inner-product trigonometric
basis function. -/
theorem abs_trigInnerFun_le_sqrt_two (n : ℕ) (idx : RnIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |trigInnerFun n idx x| ≤ Real.sqrt 2 := by
  rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
  · simp only [trigInnerFun_inl, abs_one]
    exact Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)
  · exact abs_mvInnerCos_le_sqrt_two k.1 x
  · exact abs_mvInnerSin_le_sqrt_two k.1 x

/-- Almost-everywhere representative of `trigInnerFamily q n idx` equals `trigInnerFun n idx`. -/
theorem coeFn_trigInnerFamily (q : ℝ≥0∞) (n : ℕ) (idx : RnIndex n) :
    ⇑(trigInnerFamily q n idx) =ᵐ[mvMeasure n] trigInnerFun n idx := by
  rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
  · rw [trigInnerFamily_inl]; exact coeFn_oneLpMV q n
  · rw [trigInnerFamily_inr_false]; exact coeFn_mvInnerCosLp q k.1
  · rw [trigInnerFamily_inr_true]; exact coeFn_mvInnerSinLp q k.1

private lemma integrable_mul_trigInnerFun {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (f : Lp ℝ q (mvMeasure n)) (idx : RnIndex n) :
    Integrable (fun x ↦ f x * trigInnerFun n idx x) (mvMeasure n) := by
  simpa [mul_comm] using ((Lp.memLp f).integrable Fact.out).bdd_mul
    (continuous_trigInnerFun n idx).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_trigInnerFun_le_sqrt_two n idx x)

/-- Continuous coordinate functional $f \mapsto \int_{(0,1)^n} f(x)\,g_{\mathrm{idx}}(x)\,dx$
for the inner-product trigonometric basis on $L^q((0, 1)^n)$ ($1 \le q \le \infty$). -/
def trigCoordCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (idx : RnIndex n) :
    Lp ℝ q (mvMeasure n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x * trigInnerFun n idx x ∂mvMeasure n
      map_add' := fun f g ↦ by
        rw [show ∫ x, (f + g) x * trigInnerFun n idx x ∂mvMeasure n =
            ∫ x, (f x * trigInnerFun n idx x + g x * trigInnerFun n idx x) ∂mvMeasure n from
          integral_congr_ae (by
            filter_upwards [Lp.coeFn_add f g] with x hx; rw [hx, Pi.add_apply, add_mul]),
          integral_add (integrable_mul_trigInnerFun f idx) (integrable_mul_trigInnerFun g idx)]
      map_smul' := fun c f ↦ by
        rw [show ∫ x, (c • f) x * trigInnerFun n idx x ∂mvMeasure n =
            ∫ x, c * (f x * trigInnerFun n idx x) ∂mvMeasure n from
          integral_congr_ae (by
            filter_upwards [Lp.coeFn_smul c f] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]),
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (Real.sqrt 2) fun f ↦ by
      have h1 : ‖∫ x, f x * trigInnerFun n idx x ∂mvMeasure n‖ ≤
          Real.sqrt 2 * ∫ x, ‖f x‖ ∂mvMeasure n := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_ae (integrable_mul_trigInnerFun f idx).norm
          (((Lp.memLp f).integrable Fact.out).norm.const_mul (Real.sqrt 2))
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [norm_mul, mul_comm, Real.norm_eq_abs (trigInnerFun n idx x)]
        exact mul_le_mul_of_nonneg_right (abs_trigInnerFun_le_sqrt_two n idx x) (norm_nonneg _)
      have h2 : ∫ x, ‖f x‖ ∂mvMeasure n ≤ ‖f‖ := by
        rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ q))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2))

/-- Pointwise evaluation formula for `trigCoordCLM`. -/
theorem trigCoordCLM_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ} (idx : RnIndex n)
    (f : Lp ℝ q (mvMeasure n)) :
    trigCoordCLM q n idx f = ∫ x, f x * trigInnerFun n idx x ∂mvMeasure n := by rfl

/-- Operator norm bound `‖trigCoordCLM q n idx‖ ≤ √2`. -/
theorem norm_trigCoordCLM_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (idx : RnIndex n) :
    ‖trigCoordCLM q n idx‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _

/-- Biorthogonality of `trigCoordCLM` and `trigInnerFamily`:
`trigCoordCLM q n idx₁ (trigInnerFamily q n idx₂) = if idx₁ = idx₂ then 1 else 0`. -/
theorem trigCoordCLM_trigInnerFamily (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ)
    (idx₁ idx₂ : RnIndex n) :
    trigCoordCLM q n idx₁ (trigInnerFamily q n idx₂) = if idx₁ = idx₂ then 1 else 0 := by
  rw [trigCoordCLM_apply, ← orthonormal_iff_ite.mp (orthonormal_trigInnerFamily n) idx₁ idx₂,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_trigInnerFamily q n idx₂, coeFn_trigInnerFamily 2 n idx₁,
    coeFn_trigInnerFamily 2 n idx₂] with x hq2 h21 h22
  rw [hq2, h21, h22, Real.inner_apply, mul_comm]

/-- The `Sum.inl ()` coordinate functional equals integration against `mvMeasure n`. -/
theorem trigCoordCLM_inl_eq_integral {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (g : Lp ℝ q (mvMeasure n)) :
    trigCoordCLM q n (Sum.inl ()) g = ∫ x, g x ∂mvMeasure n := by
  simp [trigCoordCLM_apply, trigInnerFun_inl]

private lemma mFourierCoeff_torusSymm_ofRealLp {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (f : Lp ℝ q (mvMeasure n)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff
      ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) k =
      ∫ x, UnitAddTorus.mFourier (-k) (toUnitTorus n x) * (f x : ℂ) ∂mvMeasure n := by
  let fTorus := (torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)
  change UnitAddTorus.mFourierCoeff fTorus k = _
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hmp := measurePreserving_toUnitTorus n
  have haesm : AEStronglyMeasurable
      (fun z : UnitAddTorus (Fin n) ↦ UnitAddTorus.mFourier (-k) z • fTorus z)
      (Measure.map (toUnitTorus n) (mvMeasure n)) := by
    rw [hmp.map_eq]
    exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable fTorus)
  have hmap_int := integral_map hmp.aemeasurable haesm
  rw [hmp.map_eq] at hmap_int; rw [hmap_int]
  have hcomp : ⇑fTorus ∘ toUnitTorus n =ᵐ[mvMeasure n] fun x ↦ (f x : ℂ) := by
    have h2 : torusToMvLIE ℂ ℂ q n fTorus = ofRealLp (mvMeasure n) q f :=
      (torusToMvLIE ℂ ℂ q n).apply_symm_apply _
    exact (coeFn_torusToMvLIE ℂ ℂ q n fTorus).symm.trans (h2 ▸ coeFn_ofRealLp (mvMeasure n) q f)
  refine integral_congr_ae ?_
  filter_upwards [hcomp] with x hx
  dsimp only [Function.comp_apply] at hx; rw [smul_eq_mul, hx]

private lemma mFourierCoeff_torusSymm_zero {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (f : Lp ℝ q (mvMeasure n)) :
    UnitAddTorus.mFourierCoeff
      ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) 0 =
      (trigCoordCLM q n (Sum.inl ()) f : ℂ) := by
  rw [mFourierCoeff_torusSymm_ofRealLp, trigCoordCLM_apply]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦
      UnitAddTorus.mFourier (-(0 : Fin n → ℤ)) (toUnitTorus n x) * (f x : ℂ)) =
      fun x ↦ ((f x * trigInnerFun n (Sum.inl ()) x : ℝ) : ℂ) := by
    ext x; simp [trigInnerFun_inl, UnitAddTorus.mFourier_zero]
  rw [hcongr]; exact integral_ofReal

private lemma mFourierCoeff_torusSymm_posLex {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (f : Lp ℝ q (mvMeasure n)) (k : {k : Fin n → ℤ // PosLex k}) :
    UnitAddTorus.mFourierCoeff
      ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) k.1 =
      ((trigCoordCLM q n (Sum.inr (k, false)) f : ℂ) -
        Complex.I * (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ)) / (Real.sqrt 2 : ℂ) := by
  rw [mFourierCoeff_torusSymm_ofRealLp, trigCoordCLM_apply, trigCoordCLM_apply]
  have hint_c : Integrable (fun x ↦ ((f x * trigInnerFun n (Sum.inr (k, false)) x : ℝ) : ℂ))
      (mvMeasure n) :=
    Complex.ofRealCLM.integrable_comp (integrable_mul_trigInnerFun f (Sum.inr (k, false)))
  have hint_s : Integrable (fun x ↦ ((f x * trigInnerFun n (Sum.inr (k, true)) x : ℝ) : ℂ))
      (mvMeasure n) :=
    Complex.ofRealCLM.integrable_comp (integrable_mul_trigInnerFun f (Sum.inr (k, true)))
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      UnitAddTorus.mFourier (-k.1) (toUnitTorus n x) * (f x : ℂ) =
        (1 / (Real.sqrt 2 : ℂ)) * ((f x * trigInnerFun n (Sum.inr (k, false)) x : ℝ) : ℂ) -
          (Complex.I / (Real.sqrt 2 : ℂ)) *
            ((f x * trigInnerFun n (Sum.inr (k, true)) x : ℝ) : ℂ) := by
    rw [mFourier_toUnitTorus_eq_cos_add_sin, two_pi_zDot_neg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    simp only [trigInnerFun_inr_false, trigInnerFun_inr_true, mvInnerCos_apply, mvInnerSin_apply,
      Complex.ofReal_mul]
    field_simp [complex_sqrt_two_ne_zero]; ring
  simp_rw [hpt]
  rw [integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
    integral_const_mul, integral_const_mul]
  have hc_eq : ∫ a, ((f a * trigInnerFun n (Sum.inr (k, false)) a : ℝ) : ℂ) ∂mvMeasure n =
      ((∫ x, f x * trigInnerFun n (Sum.inr (k, false)) x ∂mvMeasure n : ℝ) : ℂ) := integral_ofReal
  have hs_eq : ∫ a, ((f a * trigInnerFun n (Sum.inr (k, true)) a : ℝ) : ℂ) ∂mvMeasure n =
      ((∫ x, f x * trigInnerFun n (Sum.inr (k, true)) x ∂mvMeasure n : ℝ) : ℂ) := integral_ofReal
  rw [hc_eq, hs_eq]; ring

private lemma mFourierCoeff_torusSymm_neg_posLex {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (f : Lp ℝ q (mvMeasure n)) (k : {k : Fin n → ℤ // PosLex k}) :
    UnitAddTorus.mFourierCoeff
      ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) (-k.1) =
      ((trigCoordCLM q n (Sum.inr (k, false)) f : ℂ) +
        Complex.I * (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ)) / (Real.sqrt 2 : ℂ) := by
  have hneg : UnitAddTorus.mFourierCoeff
      ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) (-k.1) =
      conj (UnitAddTorus.mFourierCoeff
        ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)) k.1) := by
    rw [mFourierCoeff_torusSymm_ofRealLp, mFourierCoeff_torusSymm_ofRealLp, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [neg_neg, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_neg]
  rw [hneg, mFourierCoeff_torusSymm_posLex]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul,
    sub_neg_eq_add]

private lemma coeFn_finset_sum_toLp_mFourier {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    [IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin n)))]
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    ⇑(∑ k ∈ s, c k • ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin n))) ℂ
        (UnitAddTorus.mFourier k)) =ᵐ[volume]
      fun z : UnitAddTorus (Fin n) ↦ ∑ k ∈ s, c k * UnitAddTorus.mFourier k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℂ q (volume : Measure (UnitAddTorus (Fin n)))).trans
      (Eventually.of_forall fun _ ↦ by simp)
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add
        (c k • ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier k))
        (∑ m ∈ s, c m • ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier m)),
      Lp.coeFn_smul (c k) (ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier k)),
      ContinuousMap.coeFn_toLp (p := q) (E := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
        (𝕜 := ℂ) (UnitAddTorus.mFourier k), ih] with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hk]

private lemma torusToMvLIE_rectPartialSumLp {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (N : Fin n → ℕ) (f : Lp ℝ q (mvMeasure n)) :
    torusToMvLIE ℂ ℂ q n
      (UnitAddTorus.rectPartialSumLp q N
        ((torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f))) =
      ofRealLp (mvMeasure n) q
        (∑ idx ∈ rnRectBox n N, trigCoordCLM q n idx f • trigInnerFamily q n idx) := by
  have : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let fTorus := (torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)
  have hrect_sum : UnitAddTorus.rectPartialSumLp q N fTorus =
      ∑ k ∈ B, UnitAddTorus.mFourierCoeff fTorus k •
        ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier k) := by
    apply Lp.ext
    filter_upwards [UnitAddTorus.coeFn_rectPartialSumLp q N fTorus,
      coeFn_finset_sum_toLp_mFourier (q := q) B (UnitAddTorus.mFourierCoeff fTorus)] with z hz hsum
    rw [hz, hsum, UnitAddTorus.rectPartialSum_apply, UnitAddTorus.boxProjSum_apply]
  change torusToMvLIE ℂ ℂ q n (UnitAddTorus.rectPartialSumLp q N fTorus) = _
  rw [hrect_sum, map_sum]
  have hmap_term : ∑ k ∈ B, torusToMvLIE ℂ ℂ q n
      (UnitAddTorus.mFourierCoeff fTorus k •
        ContinuousMap.toLp q volume ℂ (UnitAddTorus.mFourier k)) =
      ∑ k ∈ B, UnitAddTorus.mFourierCoeff fTorus k • mvExpLp q k :=
    Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  rw [hmap_term, sum_piFinset_Icc_eq_zero_add_posLex N
    (fun k ↦ UnitAddTorus.mFourierCoeff fTorus k • mvExpLp q k),
    sum_rnRectBox, map_add, map_sum]
  congr 1
  · rw [mFourierCoeff_torusSymm_zero (q := q) f, trigInnerFamily_inl, map_smul, ofRealLp_oneLpMV,
      ← algebraMap_smul ℂ]; rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourierCoeff_torusSymm_posLex f k, mFourierCoeff_torusSymm_neg_posLex f k,
      map_add, map_smul, map_smul, trigInnerFamily_inr_false, trigInnerFamily_inr_true,
      ofRealLp_mvInnerCosLp, ofRealLp_mvInnerSinLp, ← algebraMap_smul ℂ, ← algebraMap_smul ℂ]
    change (((trigCoordCLM q n (Sum.inr (k, false)) f : ℂ) -
          Complex.I * (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ)) / (Real.sqrt 2 : ℂ)) •
          mvExpLp q k.1 +
        (((trigCoordCLM q n (Sum.inr (k, false)) f : ℂ) +
          Complex.I * (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ)) / (Real.sqrt 2 : ℂ)) •
          mvExpLp q (-k.1) =
      (trigCoordCLM q n (Sum.inr (k, false)) f : ℂ) •
          ((1 / (Real.sqrt 2 : ℂ)) • (mvExpLp q k.1 + mvExpLp q (-k.1))) +
        (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ) •
          ((-Complex.I / (Real.sqrt 2 : ℂ)) • (mvExpLp q k.1 - mvExpLp q (-k.1)))
    rw [smul_smul, smul_smul]
    set cC : ℂ := (trigCoordCLM q n (Sum.inr (k, false)) f : ℂ)
    set cS : ℂ := (trigCoordCLM q n (Sum.inr (k, true)) f : ℂ)
    rw [show (cC - Complex.I * cS) / (Real.sqrt 2 : ℂ) =
          cC * (1 / (Real.sqrt 2 : ℂ)) + cS * (-Complex.I / (Real.sqrt 2 : ℂ)) by ring,
      show (cC + Complex.I * cS) / (Real.sqrt 2 : ℂ) =
          cC * (1 / (Real.sqrt 2 : ℂ)) - cS * (-Complex.I / (Real.sqrt 2 : ℂ)) by ring]
    module

/-- Rectangular Pringsheim $L^q((0, 1)^n)$ partial-sum convergence for the real inner-product
trigonometric system when $1 < q < \infty$. -/
theorem tendsto_trigInner_rectPartialSum (n : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) (f : Lp ℝ q (mvMeasure n)) :
    Tendsto (fun N : Fin n → ℕ ↦
      ∑ idx ∈ rnRectBox n N, trigCoordCLM q n idx f • trigInnerFamily q n idx)
      atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let fTorus := (torusToMvLIE ℂ ℂ q n).symm (ofRealLp (mvMeasure n) q f)
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
    (UnitAddTorus.tendsto_Lp_rectPartialSum hq hq_top fTorus)
  refine hlim.congr fun N ↦ ?_
  symm
  rw [← (ofRealLp (mvMeasure n) q).norm_map, map_sub, ← torusToMvLIE_rectPartialSumLp N f]
  change ‖torusToMvLIE ℂ ℂ q n (UnitAddTorus.rectPartialSumLp q N fTorus) -
      ofRealLp (mvMeasure n) q f‖ = _
  rw [← (torusToMvLIE ℂ ℂ q n).apply_symm_apply (ofRealLp (mvMeasure n) q f)]
  change ‖torusToMvLIE ℂ ℂ q n (UnitAddTorus.rectPartialSumLp q N fTorus) -
      torusToMvLIE ℂ ℂ q n fTorus‖ = _
  rw [← map_sub, (torusToMvLIE ℂ ℂ q n).norm_map]

/-- For all $n \in \mathbb{N}$ and $1 < q < \infty$, the real inner-product trigonometric system
is an exhaustion Schauder sequence in $L^q((0, 1)^n)$ with respect to `rnRectBox n`. -/
theorem isExhaustionSchauderSeq_trigInnerFamily (n : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsExhaustionSchauderSeq ℝ (rnRectBox n) (trigInnerFamily q n) := by
  rw [isExhaustionSchauderSeq_iff]; intro f
  refine ⟨fun idx ↦ trigCoordCLM q n idx f, tendsto_trigInner_rectPartialSum n hq hq_top f,
    fun α hα ↦ ?_⟩
  ext idx₀
  have hfunc : Tendsto (fun N : Fin n → ℕ ↦
      trigCoordCLM q n idx₀ (∑ idx ∈ rnRectBox n N, α idx • trigInnerFamily q n idx))
      atTop (𝓝 (trigCoordCLM q n idx₀ f)) :=
    ((trigCoordCLM q n idx₀).continuous.tendsto f).comp hα
  let N₀ : Fin n → ℕ := match idx₀ with
    | Sum.inl () => 0
    | Sum.inr (k, _) => fun i ↦ (k.1 i).natAbs
  have hev : (fun N : Fin n → ℕ ↦
      trigCoordCLM q n idx₀ (∑ idx ∈ rnRectBox n N, α idx • trigInnerFamily q n idx)) =ᶠ[atTop]
        fun _ ↦ α idx₀ := by
    refine Filter.eventually_of_mem (Filter.Ici_mem_atTop N₀) fun N hN ↦ ?_
    dsimp only
    have hmem : idx₀ ∈ rnRectBox n N := by
      rcases idx₀ with ⟨⟨⟩⟩ | ⟨k, b⟩
      · exact inl_mem_rnRectBox n N ()
      · exact inr_mem_rnRectBox_iff.mpr fun i ↦ hN i
    rw [map_sum]; simp_rw [map_smul, trigCoordCLM_trigInnerFamily, smul_eq_mul]
    rw [Finset.sum_eq_single idx₀]
    · simp
    · intro idx _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot hmem).elim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hfunc

/-- For all $n \in \mathbb{N}$ (in particular $n \ge 1$) and $1 < q < \infty$, the real
inner-product trigonometric system forms a Pringsheim rectangular Schauder basis of
$L^q((0, 1)^n)$. -/
theorem prop_sincos (n : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsExhaustionSchauderSeq ℝ (rnRectBox n) (trigInnerFamily q n) :=
  isExhaustionSchauderSeq_trigInnerFamily n hq hq_top

end TrigInnerSchauderBasis

end Papers.arxiv_2511_23179
