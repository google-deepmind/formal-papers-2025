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
public import Papers.arxiv_2511_23179.UnivariateBases

import PaperLib.Analysis.HarmonicAnalysis.RectangularFourier
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Tensor-Product Sine and Hat Schauder Bases

Multivariate Pringsheim Schauder basis results for Kulbatov, Lang, Schneider, and Vybíral,
*"Bases of Lebesgue spaces formed by neural networks"*: orthonormality, $L^2((0, 1)^n)$ Hilbert
basis completeness, and Pringsheim $L^q((0, 1)^n)$ basis convergence of $(e_{\mathbf{m}})$,
coordinatewise odd-periodic dilations and synthesis operator $T$, and the Pringsheim basis
property of $(S_{\mathbf{k}})$ for $n \in \{1, 2, 3\}$ with failure of odd-tail Neumann
dominance for all $n \ge 4$, proved under standard Lean axioms.
-/

public noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace Papers.arxiv_2511_23179

/-! ### 1. Multivariate Sine Fourier Coefficients, Orthonormality, and Pringsheim Basis -/
section MultivariateSineBasis
private lemma integrable_mul_mvSineFun {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (mvMeasure n)) (k : Fin n → ℕ+) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ f x * mvSineFun k x) (mvMeasure n) := by
  simpa [mul_comm] using ((Lp.memLp f).integrable Fact.out).bdd_mul
    (continuous_mvSineFun k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_mvSineFun_le k x)
/-- Multivariate Fourier sine coefficient $\hat{f}(\mathbf{k}) = \int_{(0, 1)^n} f(x)
e_{\mathbf{k}}(x)\,dx$ for $f \in L^q((0, 1)^n)$. -/
def mvSineCoeff {n : ℕ} {q : ℝ≥0∞} (f : Lp ℝ q (mvMeasure n))
    (k : Fin n → ℕ+) : ℝ := ∫ x, f x * mvSineFun k x ∂mvMeasure n
/-- Function-level definitional formula for `mvSineCoeff`. -/
theorem mvSineCoeff_def {n : ℕ} {q : ℝ≥0∞} : mvSineCoeff (n := n) (q := q) =
    fun (f : Lp ℝ q (mvMeasure n)) (k : Fin n → ℕ+) ↦ ∫ x, f x * mvSineFun k x ∂mvMeasure n := by
  rfl
/-- Pointwise evaluation formula for `mvSineCoeff`. -/
@[simp, grind =] theorem mvSineCoeff_apply {n : ℕ} {q : ℝ≥0∞}
    (f : Lp ℝ q (mvMeasure n)) (k : Fin n → ℕ+) :
    mvSineCoeff f k = ∫ x, f x * mvSineFun k x ∂mvMeasure n := by rfl
/-- Additivity of `mvSineCoeff` in $f \in L^q((0, 1)^n)$. -/
theorem mvSineCoeff_add {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (f g : Lp ℝ q (mvMeasure n))
    (k : Fin n → ℕ+) : mvSineCoeff (f + g) k = mvSineCoeff f k + mvSineCoeff g k := by
  rw [mvSineCoeff_apply, mvSineCoeff_apply, mvSineCoeff_apply,
    show ∫ x, (f + g) x * mvSineFun k x ∂mvMeasure n =
        ∫ x, (f x * mvSineFun k x + g x * mvSineFun k x) ∂mvMeasure n from by
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, add_mul],
    integral_add (integrable_mul_mvSineFun f k) (integrable_mul_mvSineFun g k)]
/-- Scalar homogeneity of `mvSineCoeff` in $f \in L^q((0, 1)^n)$. -/
theorem mvSineCoeff_smul {n : ℕ} {q : ℝ≥0∞} (c : ℝ) (f : Lp ℝ q (mvMeasure n))
    (k : Fin n → ℕ+) : mvSineCoeff (c • f) k = c * mvSineCoeff f k := by
  rw [mvSineCoeff_apply, mvSineCoeff_apply,
    show ∫ x, (c • f) x * mvSineFun k x ∂mvMeasure n =
        ∫ x, c * (f x * mvSineFun k x) ∂mvMeasure n from by
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc], integral_const_mul]
/-- Uniform $L^q$ bound $|\hat{f}(\mathbf{k})| \le (\sqrt{2})^n \|f\|_{L^q((0, 1)^n)}$. -/
theorem norm_mvSineCoeff_le {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (f : Lp ℝ q (mvMeasure n))
    (k : Fin n → ℕ+) : ‖mvSineCoeff f k‖ ≤ (Real.sqrt 2) ^ n * ‖f‖ := by
  rw [mvSineCoeff_apply]
  have h1 : ‖∫ x, f x * mvSineFun k x ∂mvMeasure n‖ ≤
      (Real.sqrt 2) ^ n * ∫ x, ‖f x‖ ∂mvMeasure n := by
    refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
    refine integral_mono_ae (integrable_mul_mvSineFun f k).norm
      (((Lp.memLp f).integrable Fact.out).norm.const_mul ((Real.sqrt 2) ^ n))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [norm_mul, mul_comm, Real.norm_eq_abs (mvSineFun k x)]
    exact mul_le_mul_of_nonneg_right (abs_mvSineFun_le k x) (norm_nonneg _)
  have h2 : ∫ x, ‖f x‖ ∂mvMeasure n ≤ ‖f‖ := by
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ q))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Real.sqrt_nonneg 2) n))
private def mvSineCoordCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℕ+) :
    Lp ℝ q (mvMeasure n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mvSineCoeff f k, map_add' := fun f g ↦ mvSineCoeff_add f g k,
      map_smul' := fun c f ↦ by rw [mvSineCoeff_smul, RingHom.id_apply, smul_eq_mul] }
    ((Real.sqrt 2) ^ n) (fun f ↦ norm_mvSineCoeff_le f k)
/-- Biorthogonality $\widehat{e_{\mathbf{m}}}(\mathbf{k}) = \delta_{\mathbf{m}, \mathbf{k}}$. -/
theorem mvSineCoeff_mvSineLp {n : ℕ} {q : ℝ≥0∞} (m k : Fin n → ℕ+) :
    mvSineCoeff (mvSineLp q m) k = if m = k then 1 else 0 := by
  rw [mvSineCoeff_apply]
  have hae : ∫ x, mvSineLp q m x * mvSineFun k x ∂mvMeasure n =
      ∫ x in SpectralBarron.unitOpenCube n,
        ∏ i : Fin n, (sineMode (m i) (x i) * sineMode (k i) (x i)) := by
    refine integral_congr_ae ?_; filter_upwards [coeFn_mvSineLp q m] with x hx
    rw [hx, mvSineFun_apply, mvSineFun_apply, Finset.prod_mul_distrib]
  rw [hae, SpectralBarron.setIntegral_unitOpenCube_prod
    (fun i t ↦ sineMode (m i) t * sineMode (k i) t)]
  have h1d (i : Fin n) : ∫ t in Ioo (0 : ℝ) 1, sineMode (m i) t * sineMode (k i) t =
      if m i = k i then 1 else 0 := by rw [← unitIooMeasure_def, integral_sineMode_mul_sineMode]
  simp_rw [h1d]; split_ifs with hmk
  · subst hmk; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hmk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
/-- Orthonormality of $(e_{\mathbf{m}})_{\mathbf{m} \in (\mathbb{N}^+)^n}$ in $L^2((0, 1)^n)$. -/
theorem orthonormal_mvSineLp (n : ℕ) : Orthonormal ℝ (mvSineLp 2 (n := n)) := by
  rw [orthonormal_iff_ite]; intro m k
  rw [L2.inner_def, ← mvSineCoeff_mvSineLp (q := 2) m k, mvSineCoeff_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mvSineLp 2 k] with x hx; rw [hx, Real.inner_apply, mul_comm]

/-! #### Torus Odd-Reflection Lift for Multivariate Pringsheim Sine Convergence -/
private abbrev piUnitIoo (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ unitIooMeasure
private lemma volume_restrict_pi_Ioc_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict
      {v : Fin n → ℝ | ∀ i, v i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      piUnitIoo n := by
  rw [show {v : Fin n → ℝ | ∀ i, v i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      Set.univ.pi (fun _ : Fin n ↦ Ioc (0 : ℝ) 1) by ext v; simp,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))
      from rfl, Measure.restrict_pi_pi]
  simp_rw [← unitIooMeasure_eq_Ioc]
private lemma measure_pi_smul_real {ι : Type*} [Fintype ι] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i ↦ c • ν i) = c ^ Fintype.card ι • Measure.pi ν := by
  let _ : ∀ i, IsFiniteMeasure (c • ν i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top (ν i) _)⟩
  refine Measure.pi_eq fun s _ ↦ ?_; rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
private lemma measurePreserving_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hf : MeasurePreserving f μ ν) (c : ℝ≥0∞) :
    MeasurePreserving f (c • μ) (c • ν) :=
  ⟨hf.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hf.measurable hs, smul_apply, smul_apply,
      ← Measure.map_apply hf.measurable hs, hf.map_eq]⟩
private def torusRep {n : ℕ} (z : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) z).1
private lemma measurable_torusRep (n : ℕ) : Measurable (torusRep (n := n)) :=
  measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).measurable
private lemma torusRep_coe {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Ioc (0 : ℝ) 1) :
    torusRep (fun i : Fin n ↦ (v i : UnitAddCircle)) = v := by
  let y : {x : Fin n → ℝ // ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} :=
    ⟨v, fun i ↦ by simpa using hv i⟩
  have hsymm : (fun i : Fin n ↦ (v i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm y := by
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
  rw [torusRep, hsymm, (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).apply_symm_apply]
private lemma measurePreserving_mkTorus (n : ℕ) :
    MeasurePreserving (fun v : Fin n → ℝ ↦ (fun i : Fin n ↦ (v i : UnitAddCircle)))
      (piUnitIoo n) (volume : Measure (UnitAddTorus (Fin n))) := by
  have h1d : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
      unitIooMeasure AddCircle.haarAddCircle := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hmk := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add, ← unitIooMeasure_eq_Ioc,
      AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul] at hmk
    exact hmk
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h1d
private lemma measurePreserving_torusRep (n : ℕ) :
    MeasurePreserving (torusRep (n := n)) volume (piUnitIoo n) := by
  refine ⟨measurable_torusRep n, Measure.ext fun s hs ↦ ?_⟩
  have hm := (measurePreserving_mkTorus n).measurable
  rw [Measure.map_apply (measurable_torusRep n) hs, ← (measurePreserving_mkTorus n).map_eq,
    Measure.map_apply hm ((measurable_torusRep n) hs), ← volume_restrict_pi_Ioc_zero n,
    Measure.restrict_apply (hm ((measurable_torusRep n) hs)), Measure.restrict_apply hs]
  congr 1; ext v; simp only [mem_inter_iff, mem_preimage]
  exact and_congr_left fun hvb ↦ by rw [torusRep_coe fun i ↦ by simpa using hvb i]
private def foldTorus {n : ℕ} (z : UnitAddTorus (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ fold1D (2 * torusRep z i)
private lemma measurable_foldTorus (n : ℕ) : Measurable (foldTorus (n := n)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp <| Measurable.of_eval fun i ↦
    continuous_fold1D.measurable.comp
      (measurable_const.mul ((measurable_pi_apply i).comp (measurable_torusRep n)))
private lemma measurePreserving_foldTorus (n : ℕ) :
    MeasurePreserving (foldTorus (n := n)) volume (mvMeasure n) := by
  have h2 : ((2 : ℕ+) : ℝ) = 2 := by norm_num
  have hfold_pi : MeasurePreserving (fun (v : Fin n → ℝ) (i : Fin n) ↦ fold1D (2 * v i))
      (piUnitIoo n) (piUnitIoo n) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h2 ▸ measurePreserving_fold1D_mul 2
  exact ((SpectralBarron.measurePreserving_ofLp_unitOpenCube n).symm.comp hfold_pi).comp
    (measurePreserving_torusRep n)
private lemma measurable_floor_real' : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable' fun k ↦ by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {k} = Ico (k : ℝ) ((k : ℝ) + 1) by ext x; simp]
    exact measurableSet_Ico
private def torusSign {n : ℕ} (z : UnitAddTorus (Fin n)) : ℝ :=
  ∏ i : Fin n, (-1 : ℝ) ^ ⌊2 * torusRep z i⌋
private lemma measurable_torusSign (n : ℕ) : Measurable (torusSign (n := n)) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_of_countable _).comp (measurable_floor_real'.comp
    (measurable_const.mul ((measurable_pi_apply i).comp (measurable_torusRep n))))
private lemma abs_torusSign {n : ℕ} (z : UnitAddTorus (Fin n)) : |torusSign z| = 1 := by
  simp [torusSign, Finset.abs_prod, abs_zpow]
private def oddTorusLift {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : UnitAddTorus (Fin n)) : ℂ := ((torusSign z * g (foldTorus z) : ℝ) : ℂ)
private lemma stronglyMeasurable_oddTorusLift {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : StronglyMeasurable g) : StronglyMeasurable (oddTorusLift g) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable <|
    (measurable_torusSign n).stronglyMeasurable.mul (hg.comp_measurable (measurable_foldTorus n))
private lemma memLp_oddTorusLift {n : ℕ} {q : ℝ≥0∞} (f : Lp ℝ q (mvMeasure n)) :
    MemLp (oddTorusLift f) q (volume : Measure (UnitAddTorus (Fin n))) := by
  rw [MemLp]; have hsm := stronglyMeasurable_oddTorusLift (Lp.stronglyMeasurable f)
  have hcomp : MemLp (fun z : UnitAddTorus (Fin n) ↦ f (foldTorus z)) q volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_foldTorus n)
  rw [eLpNorm_congr_norm_ae hsm.aestronglyMeasurable hcomp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by simp [oddTorusLift, abs_torusSign])]
  exact hcomp.eLpNorm_lt_top
private lemma volume_preimage_affine' {a : ℝ} (ha : a ≠ 0) (b : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    volume ((fun t : ℝ ↦ a * t + b) ⁻¹' E) = ENNReal.ofReal |a⁻¹| * volume E := by
  have hm_shift : MeasurableSet ((fun y : ℝ ↦ y + b) ⁻¹' E) := (measurable_id.add_const b) hE
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ ((fun y : ℝ ↦ y + b) ⁻¹' E))
    (Real.map_volume_mul_left ha)
  rw [Measure.map_apply (by fun_prop) hm_shift] at hmap
  simp only [smul_apply, smul_eq_mul] at hmap
  exact hmap.trans (by rw [measure_preimage_add_right])
private def half1D (b : Bool) (t : ℝ) : ℝ := if b then t / 2 else 1 - t / 2
private def halfSet1D (b : Bool) : Set ℝ := if b then Ioo (0 : ℝ) (1 / 2) else Ioo (1 / 2 : ℝ) 1
private lemma measurableSet_halfSet1D (b : Bool) : MeasurableSet (halfSet1D b) := by
  cases b <;> exact measurableSet_Ioo
private lemma halfSet1D_subset_Ioo (b : Bool) : halfSet1D b ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht; cases b <;> simp only [halfSet1D] at ht
  · exact ⟨by linarith [ht.1], ht.2⟩
  · exact ⟨ht.1, by linarith [ht.2]⟩
private lemma measurePreserving_half1D (b : Bool) :
    MeasurePreserving (half1D b) ((2⁻¹ : ℝ≥0∞) • unitIooMeasure)
      (volume.restrict (halfSet1D b)) := by
  have hm : Measurable (half1D b) := by
    cases b
    · change Measurable fun t : ℝ ↦ 1 - t / 2; fun_prop
    · change Measurable fun t : ℝ ↦ t / 2; fun_prop
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul, unitIooMeasure_def,
    Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hhalf : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal 2 = 1 := by
    rw [ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  cases b
  · have hpre : half1D false ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
        (fun t : ℝ ↦ -(1 / 2 : ℝ) * t + 1) ⁻¹' (s ∩ Ioo (1 / 2 : ℝ) 1) := by
      ext t; simp only [half1D, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_preimage,
        mem_Ioo]; rw [show 1 - t / 2 = -(1 / 2 : ℝ) * t + 1 by ring]
      exact ⟨fun ⟨hts, _, _⟩ ↦ ⟨hts, by linarith, by linarith⟩,
        fun ⟨hts, _, _⟩ ↦ ⟨hts, by linarith, by linarith⟩⟩
    rw [hpre, volume_preimage_affine' (by norm_num) 1 (hs.inter measurableSet_Ioo),
      show |(-(1 / 2 : ℝ))⁻¹| = 2 by norm_num, ← mul_assoc, hhalf, one_mul]; rfl
  · have hpre : half1D true ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 0) ⁻¹' (s ∩ Ioo (0 : ℝ) (1 / 2)) := by
      ext t; simp only [half1D, ↓reduceIte, mem_inter_iff, mem_preimage, mem_Ioo, add_zero]
      rw [show t / 2 = (1 / 2 : ℝ) * t by ring]
      exact ⟨fun ⟨hts, _, _⟩ ↦ ⟨hts, by linarith, by linarith⟩,
        fun ⟨hts, _, _⟩ ↦ ⟨hts, by linarith, by linarith⟩⟩
    rw [hpre, volume_preimage_affine' (by norm_num) 0 (hs.inter measurableSet_Ioo),
      show |(1 / 2 : ℝ)⁻¹| = 2 by norm_num, ← mul_assoc, hhalf, one_mul]; rfl
private def cubeHalfMap {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ := half1D (ε i) (x i)
private def cubeHalfSet {n : ℕ} (ε : Fin n → Bool) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ halfSet1D (ε i)
private lemma measurable_cubeHalfMap {n : ℕ} (ε : Fin n → Bool) : Measurable (cubeHalfMap ε) :=
  Measurable.of_eval fun i ↦ (measurePreserving_half1D (ε i)).measurable.comp
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
private lemma measurableSet_cubeHalfSet {n : ℕ} (ε : Fin n → Bool) :
    MeasurableSet (cubeHalfSet ε) := MeasurableSet.univ_pi fun i ↦ measurableSet_halfSet1D (ε i)
private lemma measurePreserving_cubeHalfMap {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (cubeHalfMap ε) (((2⁻¹ : ℝ≥0∞) ^ n) • mvMeasure n)
      ((piUnitIoo n).restrict (cubeHalfSet ε)) := by
  have h1 := measurePreserving_smul (SpectralBarron.measurePreserving_ofLp_unitOpenCube n)
    ((2⁻¹ : ℝ≥0∞) ^ n)
  have h2 : MeasurePreserving (fun (v : Fin n → ℝ) (i : Fin n) ↦ half1D (ε i) (v i))
      (((2⁻¹ : ℝ≥0∞) ^ n) • piUnitIoo n) ((piUnitIoo n).restrict (cubeHalfSet ε)) := by
    have hdom : (((2⁻¹ : ℝ≥0∞) ^ n) • piUnitIoo n) =
        Measure.pi (fun _ : Fin n ↦ (2⁻¹ : ℝ≥0∞) • unitIooMeasure) := by
      simpa using (measure_pi_smul_real (2⁻¹ : ℝ≥0∞) (by simp)
        (fun _ : Fin n ↦ unitIooMeasure)).symm
    have hcod : (piUnitIoo n).restrict (cubeHalfSet ε) =
        Measure.pi (fun i : Fin n ↦ volume.restrict (halfSet1D (ε i))) := by
      rw [cubeHalfSet, Measure.restrict_pi_pi]; congr 1; ext i
      rw [unitIooMeasure_def, Measure.restrict_restrict_of_subset (halfSet1D_subset_Ioo (ε i))]
    rw [hdom, hcod]
    exact MeasureTheory.measurePreserving_pi _ _ fun i ↦ measurePreserving_half1D (ε i)
  exact h2.comp h1
private lemma piUnitIoo_restrict_iUnion_cubeHalfSet (n : ℕ) :
    (piUnitIoo n).restrict (⋃ ε : Fin n → Bool, cubeHalfSet ε) = piUnitIoo n := by
  have hunion : (⋃ ε : Fin n → Bool, cubeHalfSet ε) =
      Set.univ.pi (fun _ : Fin n ↦ halfSet1D true ∪ halfSet1D false) := by
    ext v; simp only [mem_iUnion, cubeHalfSet, Set.mem_pi]
    refine ⟨fun ⟨ε, hε⟩ i _ ↦ ?_, fun hv ↦ ⟨fun i ↦ decide (v i < 1 / 2), fun i _ ↦ ?_⟩⟩
    · have hi : v i ∈ halfSet1D (ε i) := hε i (mem_univ i); cases h : ε i
      · exact Or.inr (h ▸ hi)
      · exact Or.inl (h ▸ hi)
    · rcases hv i (mem_univ i) with h1 | h2
      · have hd : decide (v i < 1 / 2) = true := decide_eq_true h1.2
        change v i ∈ halfSet1D (decide (v i < 1 / 2)); rw [hd]; exact h1
      · have hd : decide (v i < 1 / 2) = false := decide_eq_false (not_lt.mpr h2.1.le)
        change v i ∈ halfSet1D (decide (v i < 1 / 2)); rw [hd]; exact h2
  have h1d : unitIooMeasure.restrict (halfSet1D true ∪ halfSet1D false) = unitIooMeasure := by
    have hsub := union_subset (halfSet1D_subset_Ioo true) (halfSet1D_subset_Ioo false)
    rw [unitIooMeasure_def, Measure.restrict_restrict_of_subset hsub]
    refine Measure.restrict_congr_set ?_
    have hdiff : Ioo (0 : ℝ) 1 \ (halfSet1D true ∪ halfSet1D false) ⊆ {(1 / 2 : ℝ)} := by
      intro t ⟨ht, hnot⟩; rw [mem_union] at hnot; push Not at hnot; rcases hnot with ⟨h1, h2⟩
      change t ∉ Ioo (0 : ℝ) (1 / 2) at h1; change t ∉ Ioo (1 / 2 : ℝ) 1 at h2
      rw [mem_Ioo, not_and, not_lt] at h1 h2; rw [mem_singleton_iff]; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [h1 ht.1]
      · linarith [ht.2, h2 hgt]
    rw [ae_eq_set]; exact ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hdiff (measure_singleton _)⟩
  rw [hunion, Measure.restrict_pi_pi]; simp_rw [h1d]
private lemma pairwiseDisjoint_cubeHalfSet (n : ℕ) :
    (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint (cubeHalfSet (n := n)) := by
  intro ε₁ _ ε₂ _ hne; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have h1 : v i ∈ halfSet1D (ε₁ i) := hv₁ i (mem_univ i)
  have h2 : v i ∈ halfSet1D (ε₂ i) := hv₂ i (mem_univ i)
  cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
  · exact hi (hε₁.trans hε₂.symm)
  · rw [hε₁, halfSet1D] at h1; rw [hε₂, halfSet1D] at h2; linarith [h1.1, h2.2]
  · rw [hε₁, halfSet1D] at h1; rw [hε₂, halfSet1D] at h2; linarith [h1.2, h2.1]
  · exact hi (hε₁.trans hε₂.symm)
private lemma prod_add_eq_sum_bool {n : ℕ} {R : Type*} [CommSemiring R] (A B : Fin n → R) :
    (∏ i : Fin n, (A i + B i)) = ∑ ε : Fin n → Bool, ∏ i : Fin n, if ε i then A i else B i := by
  have hsum (i : Fin n) : A i + B i = ∑ b : Bool, (if b then A i else B i) := by simp
  simp_rw [hsum]; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
private lemma fold1D_two_mul_half1D (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    fold1D (2 * half1D b t) = t := by
  cases b
  · simp only [half1D, Bool.false_eq_true, ↓reduceIte]
    rw [show 2 * (1 - t / 2) = 2 - t by ring, fold1D_apply, show (2 - t) / 2 = 1 - t / 2 by ring,
      Int.fract_eq_self.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      show 1 - 2 * (1 - t / 2) = -(1 - t) by ring, abs_neg, abs_of_nonneg (by linarith [ht.2])]
    ring
  · simp only [half1D, ↓reduceIte]; rw [show 2 * (t / 2) = t by ring, fold1D_apply,
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      abs_of_nonneg (by linarith [ht.2])]; ring
private lemma floor_two_mul_half1D (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (-1 : ℝ) ^ ⌊2 * half1D b t⌋ = if b then 1 else -1 := by
  cases b
  · have hfl : ⌊2 * half1D false t⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by simp [half1D]; linarith [ht.2], by simp [half1D]; linarith [ht.1]⟩
    simp [hfl]
  · have hfl : ⌊2 * half1D true t⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simp [half1D]; linarith [ht.1], by simp [half1D]; linarith [ht.2]⟩
    simp [hfl]
private lemma fourier_half_diff (m : ℤ) (t : ℝ) :
    (fourier (-m) ((t / 2 : ℝ) : UnitAddCircle) : ℂ) - fourier m ((t / 2 : ℝ) : UnitAddCircle) =
      -2 * Complex.I * (Real.sin ((m : ℝ) * Real.pi * t) : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_sin, Complex.sin]
  set z : ℂ := (((m : ℝ) * Real.pi * t : ℝ) : ℂ)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((t / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      -z * Complex.I by simp only [z]; push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      z * Complex.I by simp only [z]; push_cast; ring]
  ring_nf; rw [Complex.I_sq]; ring
private lemma mFourierCoeff_oddTorusLift {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (mvMeasure n)) (l : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (oddTorusLift f) l = (-Complex.I) ^ n *
      ((∫ x, f x * (∏ i, Real.sin ((l i : ℝ) * Real.pi * x i)) ∂mvMeasure n : ℝ) : ℂ) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (oddTorusLift f) l (0 : Fin n → ℝ)]
  change ∫ v, _ ∂(volume.restrict _) = _; rw [volume_restrict_pi_Ioc_zero]
  let H : UnitAddTorus (Fin n) → ℂ := fun z ↦ UnitAddTorus.mFourier (-l) z * oddTorusLift f z
  let G : (Fin n → ℝ) → ℂ := fun v ↦ H (fun i ↦ (v i : UnitAddCircle))
  have hH_int : Integrable H volume := ((memLp_oddTorusLift f).integrable Fact.out).bdd_mul
    (c := 1) (UnitAddTorus.mFourier (-l)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))
  have hG_int : Integrable G (piUnitIoo n) :=
    (measurePreserving_mkTorus n).integrable_comp_of_integrable hH_int
  simp only [smul_eq_mul]; change ∫ v, G v ∂(piUnitIoo n) = _
  rw [← piUnitIoo_restrict_iUnion_cubeHalfSet n,
    show (⋃ ε : Fin n → Bool, cubeHalfSet ε) =
        ⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)), cubeHalfSet ε by simp,
    integral_biUnion_finset Finset.univ (fun ε _ ↦ measurableSet_cubeHalfSet ε)
      (fun ε₁ _ ε₂ _ hne ↦ pairwiseDisjoint_cubeHalfSet n (mem_univ _) (mem_univ _) hne)
      (fun _ _ ↦ hG_int.integrableOn)]
  have hpiece (ε : Fin n → Bool) : ∫ v in cubeHalfSet ε, G v ∂(piUnitIoo n) =
      ((2⁻¹ : ℝ) ^ n : ℂ) * ∫ x, G (cubeHalfMap ε x) ∂mvMeasure n := by
    have hmp := measurePreserving_cubeHalfMap ε
    rw [← hmp.map_eq, integral_map (measurable_cubeHalfMap ε).aemeasurable
        (hmp.map_eq.symm ▸ hG_int.integrableOn.aestronglyMeasurable),
      integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp_rw [hpiece, ← Finset.mul_sum]
  have hcx_int (ε : Fin n → Bool) : Integrable (fun x ↦ G (cubeHalfMap ε x)) (mvMeasure n) := by
    have hs := (measurePreserving_cubeHalfMap ε).integrable_comp_of_integrable hG_int.integrableOn
    rwa [integrable_smul_measure (pow_ne_zero n (by simp)) (ENNReal.pow_ne_top (by simp))] at hs
  rw [← integral_finsetSum Finset.univ (fun ε _ ↦ hcx_int ε)]
  have hae_sum : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ ε : Fin n → Bool, G (cubeHalfMap ε x))
      =ᵐ[mvMeasure n] fun x ↦ (-2 * Complex.I) ^ n *
        ((f x * ∏ i : Fin n, Real.sin ((l i : ℝ) * Real.pi * x i) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube n).measurableSet]
      with x hx
    have hxI := SpectralBarron.mem_unitOpenCube_iff.mp hx
    have hG_eval (ε : Fin n → Bool) : G (cubeHalfMap ε x) =
        (f x : ℂ) * ∏ i : Fin n, (if ε i then (fourier (-l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ)
          else -(fourier (l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ)) := by
      have hv_mem (i : Fin n) : cubeHalfMap ε x i ∈ Ioc (0 : ℝ) 1 :=
        Ioo_subset_Ioc_self (halfSet1D_subset_Ioo (ε i) <| by
          cases hε : ε i <;> simp only [cubeHalfMap, half1D, halfSet1D, hε,
            Bool.false_eq_true, ↓reduceIte, mem_Ioo]
          · exact ⟨by linarith [(hxI i).2], by linarith [(hxI i).1]⟩
          · exact ⟨by linarith [(hxI i).1], by linarith [(hxI i).2]⟩)
      have hrep := torusRep_coe hv_mem
      have hfold : foldTorus (fun i ↦ (cubeHalfMap ε x i : UnitAddCircle)) = x := by
        ext i; rw [foldTorus, PiLp.toLp_apply, hrep]; exact fold1D_two_mul_half1D (ε i) (hxI i)
      have hsign : torusSign (fun i ↦ (cubeHalfMap ε x i : UnitAddCircle)) =
          ∏ i : Fin n, if ε i then (1 : ℝ) else -1 := by
        rw [torusSign, hrep]
        exact Finset.prod_congr rfl fun i _ ↦ floor_two_mul_half1D (ε i) (hxI i)
      have hmf (i : Fin n) :
          fourier (-l i) ((cubeHalfMap ε x i : ℝ) : UnitAddCircle) *
            ((if ε i then (1 : ℝ) else -1 : ℝ) : ℂ) =
          if ε i then (fourier (-l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ)
          else -(fourier (l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ) := by
        have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
        cases hε : ε i
        · simp only [cubeHalfMap, half1D, hε, Bool.false_eq_true, ↓reduceIte,
            Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]; congr 1
          have hc : ((1 - x i / 2 : ℝ) : UnitAddCircle) = -((x i / 2 : ℝ) : UnitAddCircle) := by
            rw [show (1 - x i / 2 : ℝ) = -(x i / 2) + (1 : ℝ) by ring,
              AddCircle.coe_add_period, QuotientAddGroup.mk_neg]
          rw [hc, ← QuotientAddGroup.mk_neg, fourier_coe_apply, fourier_coe_apply]
          congr 1; push_cast; ring
        · simp [cubeHalfMap, half1D, hε]
      simp only [G, H, oddTorusLift, hfold, hsign, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
        Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_prod]
      rw [show (∏ i : Fin n, fourier (-l i) (cubeHalfMap ε x i)) *
            ((∏ i : Fin n, ((if ε i then (1 : ℝ) else -1 : ℝ) : ℂ)) * (f x : ℂ)) =
          (f x : ℂ) * ∏ i : Fin n,
            (fourier (-l i) (cubeHalfMap ε x i) * ((if ε i then (1 : ℝ) else -1 : ℝ) : ℂ)) by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]; ring]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ hmf i
    simp_rw [hG_eval, ← Finset.mul_sum, ← prod_add_eq_sum_bool]
    have hprod : (∏ i : Fin n, ((fourier (-l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ) +
          -(fourier (l i) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ))) =
        (-2 * Complex.I) ^ n * ((∏ i : Fin n, Real.sin ((l i : ℝ) * Real.pi * x i) : ℝ) : ℂ) := by
      simp_rw [← sub_eq_add_neg, fourier_half_diff, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_prod]
      rw [← mul_pow]
    rw [hprod, Complex.ofReal_mul]; ring
  rw [integral_congr_ae hae_sum, integral_const_mul,
    integral_complex_ofReal (f := fun x : EuclideanSpace ℝ (Fin n) ↦
      f x * ∏ i : Fin n, Real.sin ((l i : ℝ) * Real.pi * x i)), ← mul_assoc, ← mul_pow]
  congr 2; push_cast; ring
private def embedHalf {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i ↦ ((x i / 2 : ℝ) : UnitAddCircle)
private lemma measurable_embedHalf (n : ℕ) : Measurable (embedHalf (n := n)) :=
  Measurable.of_eval fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).div_const 2).measurable

private lemma map_embedHalf_mvMeasure_le (n : ℕ) :
    Measure.map (embedHalf (n := n)) (mvMeasure n) ≤
      ((2 : ℝ≥0∞) ^ n) • (volume : Measure (UnitAddTorus (Fin n))) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  let mkTorus : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun v i ↦ (v i : UnitAddCircle)
  have hm_mk : Measurable mkTorus := (measurePreserving_mkTorus n).measurable
  have h1 := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ (mkTorus ⁻¹' s))
    (measurePreserving_cubeHalfMap (fun _ : Fin n ↦ true)).map_eq
  rw [Measure.map_apply (measurable_cubeHalfMap _) (hm_mk hs), smul_apply, smul_eq_mul] at h1
  have hle_half : (2⁻¹ : ℝ≥0∞) ^ n * (mvMeasure n) ((embedHalf (n := n)) ⁻¹' s) ≤ volume s := by
    rw [show (embedHalf (n := n)) ⁻¹' s = cubeHalfMap (fun _ ↦ true) ⁻¹' (mkTorus ⁻¹' s) from rfl,
      h1]; exact (Measure.restrict_le_self _).trans_eq <| by
      rw [← Measure.map_apply hm_mk hs, (measurePreserving_mkTorus n).map_eq]
  rw [Measure.map_apply (measurable_embedHalf n) hs, smul_apply, smul_eq_mul]
  calc (mvMeasure n) ((embedHalf (n := n)) ⁻¹' s)
      = ((2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n) * (mvMeasure n) ((embedHalf (n := n)) ⁻¹' s) := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    _ = (2 : ℝ≥0∞) ^ n * ((2⁻¹ : ℝ≥0∞) ^ n * (mvMeasure n) ((embedHalf (n := n)) ⁻¹' s)) :=
        mul_assoc _ _ _
    _ ≤ (2 : ℝ≥0∞) ^ n * volume s := mul_le_mul_right hle_half _
private def signedMultiIdx {n : ℕ} (ε : Fin n → Bool) (k : Fin n → ℕ+) (i : Fin n) : ℤ :=
  if ε i then (k i : ℤ) else -(k i : ℤ)
private lemma rectPartialSum_oddTorusLift_embedHalf {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (mvMeasure n)) (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.rectPartialSum (fun i ↦ (m i : ℕ)) (oddTorusLift f) (embedHalf x) =
      ((∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)),
        mvSineCoeff f k * mvSineFun k x : ℝ) : ℂ) := by
  rw [UnitAddTorus.rectPartialSum_apply, UnitAddTorus.boxProjSum_apply]
  let fullBox : Finset (Fin n → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-(m i : ℤ)) (m i : ℤ)
  let nzBox : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun i ↦ (Finset.Icc (-(m i : ℤ)) (m i : ℤ)).erase 0
  let pnatBox : Finset (Fin n → ℕ+) := Fintype.piFinset fun i ↦ Finset.Icc (1 : ℕ+) (m i)
  have hsub : nzBox ⊆ fullBox := fun l hl ↦ by
    simp only [nzBox, fullBox, Fintype.mem_piFinset] at hl ⊢
    exact fun i ↦ Finset.mem_of_mem_erase (hl i)
  have hzero : ∀ l ∈ fullBox, l ∉ nzBox → UnitAddTorus.mFourierCoeff (oddTorusLift f) l *
      UnitAddTorus.mFourier l (embedHalf x) = 0 := by
    intro l hl hnot; simp only [fullBox, nzBox, Fintype.mem_piFinset] at hl hnot
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    have hl0 : l i₀ = 0 := by by_contra hne; exact hi₀ (Finset.mem_erase.mpr ⟨hne, hl i₀⟩)
    have hcoeff : UnitAddTorus.mFourierCoeff (oddTorusLift f) l = 0 := by
      rw [mFourierCoeff_oddTorusLift]
      have hprod0 (y : EuclideanSpace ℝ (Fin n)) :
          (∏ i : Fin n, Real.sin ((l i : ℝ) * Real.pi * y i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hl0])
      simp [hprod0]
    rw [hcoeff, zero_mul]
  change ∑ l ∈ fullBox, _ = _; rw [← Finset.sum_subset hsub hzero]
  have hbij : ∑ l ∈ nzBox,
        UnitAddTorus.mFourierCoeff (oddTorusLift f) l * UnitAddTorus.mFourier l (embedHalf x) =
      ∑ p ∈ pnatBox ×ˢ (Finset.univ : Finset (Fin n → Bool)),
        UnitAddTorus.mFourierCoeff (oddTorusLift f) (signedMultiIdx p.2 p.1) *
          UnitAddTorus.mFourier (signedMultiIdx p.2 p.1) (embedHalf x) := by
    refine (Finset.sum_nbij (fun p : (Fin n → ℕ+) × (Fin n → Bool) ↦ signedMultiIdx p.2 p.1)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rcases Finset.mem_product.mp hp with ⟨hk, _⟩
      simp only [pnatBox, nzBox, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_erase] at hk ⊢
      intro i; have h1 : (1 : ℤ) ≤ (p.1 i : ℤ) := by exact_mod_cast (hk i).1
      have h2 : (p.1 i : ℤ) ≤ (m i : ℤ) := by exact_mod_cast (hk i).2
      cases hε : p.2 i <;>
        simp only [signedMultiIdx, hε, Bool.false_eq_true, ↓reduceIte] <;> omega
    · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · have hi := congrArg Int.natAbs (congrFun heq i); dsimp only [signedMultiIdx] at hi
        cases h1 : p₁.2 i <;> cases h2 : p₂.2 i <;> simpa [h1, h2] using hi
      · have hi := congrFun heq i; dsimp only [signedMultiIdx] at hi
        have hp1 : (0 : ℤ) < (p₁.1 i : ℤ) := by exact_mod_cast (p₁.1 i).pos
        have hp2 : (0 : ℤ) < (p₂.1 i : ℤ) := by exact_mod_cast (p₂.1 i).pos
        cases h1 : p₁.2 i <;> cases h2 : p₂.2 i
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi; omega
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi; omega
        · rfl
    · simp only [Finset.mem_coe, nzBox, Fintype.mem_piFinset, Finset.mem_erase,
        Finset.mem_Icc] at hl
      let k : Fin n → ℕ+ := fun i ↦ ⟨(l i).natAbs, Int.natAbs_pos.mpr (hl i).1⟩
      refine ⟨(k, fun i ↦ decide (0 < l i)), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · simp only [pnatBox, Fintype.mem_piFinset, Finset.mem_Icc]; intro i; refine ⟨one_le, ?_⟩
        change (l i).natAbs ≤ (m i : ℕ); have hli := (hl i).2; omega
      · ext i; simp only [signedMultiIdx, k, PNat.mk_coe]; by_cases hpos : 0 < l i
        · simp [hpos, Int.natAbs_of_nonneg hpos.le]
        · simp [hpos, Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos)]
  rw [hbij, Finset.sum_product, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2c_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hs2_ne
  have hfc (ε : Fin n → Bool) :
      UnitAddTorus.mFourierCoeff (oddTorusLift f) (signedMultiIdx ε k) =
        (-Complex.I / Real.sqrt 2) ^ n *
          (∏ i : Fin n, if ε i then (1 : ℂ) else -1) * (mvSineCoeff f k : ℂ) := by
    rw [mFourierCoeff_oddTorusLift]
    have hsin (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
        Real.sin (((signedMultiIdx ε k i : ℤ) : ℝ) * Real.pi * y i) =
          (if ε i then (1 : ℝ) else -1) * ((Real.sqrt 2)⁻¹ * sineMode (k i) (y i)) := by
      have hk_cast : ((k i : ℤ) : ℝ) = (k i : ℝ) := Int.cast_natCast (k i : ℕ)
      rw [sineMode_apply]; cases hε : ε i <;> simp only [signedMultiIdx, hε, Bool.false_eq_true,
        ↓reduceIte, Int.cast_neg, hk_cast, neg_mul, Real.sin_neg] <;> field_simp [hs2_ne]
    have hint_eq : ∫ y, f y * (∏ i : Fin n,
          Real.sin (((signedMultiIdx ε k i : ℤ) : ℝ) * Real.pi * y i)) ∂mvMeasure n =
        (∏ i : Fin n, if ε i then (1 : ℝ) else -1) * ((Real.sqrt 2)⁻¹ ^ n * mvSineCoeff f k) := by
      simp_rw [hsin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [mvSineCoeff_apply, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [mvSineFun_apply]; ring
    rw [hint_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_inv]
    have hcast_prod : (∏ i : Fin n, ((if ε i then (1 : ℝ) else -1 : ℝ) : ℂ)) =
        ∏ i : Fin n, if ε i then (1 : ℂ) else -1 :=
      Finset.prod_congr rfl fun i _ ↦ by cases ε i <;> simp
    rw [hcast_prod, show (-Complex.I / (Real.sqrt 2 : ℂ)) ^ n =
        (-Complex.I) ^ n * ((Real.sqrt 2 : ℂ)⁻¹) ^ n by rw [div_eq_mul_inv, mul_pow]]; ring
  have hterm (ε : Fin n → Bool) :
      UnitAddTorus.mFourierCoeff (oddTorusLift f) (signedMultiIdx ε k) *
        UnitAddTorus.mFourier (signedMultiIdx ε k) (embedHalf x) =
      (mvSineCoeff f k : ℂ) * (-Complex.I / Real.sqrt 2) ^ n *
        ∏ i : Fin n, (if ε i then (fourier (k i : ℤ) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ)
          else -(fourier (-(k i : ℤ)) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ)) := by
    rw [hfc, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    have hrearr :
        ((-Complex.I / (Real.sqrt 2 : ℂ)) ^ n * (∏ i : Fin n, if ε i then (1 : ℂ) else -1)) *
          (mvSineCoeff f k : ℂ) * (∏ i : Fin n, fourier (signedMultiIdx ε k i) (embedHalf x i)) =
          (mvSineCoeff f k : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ)) ^ n * ∏ i : Fin n,
            ((if ε i then (1 : ℂ) else -1) * fourier (signedMultiIdx ε k i) (embedHalf x i)) := by
      symm; rw [Finset.prod_mul_distrib]; ring
    rw [hrearr]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hε : ε i <;> simp [signedMultiIdx, embedHalf, hε]
  simp_rw [hterm, ← Finset.mul_sum, ← prod_add_eq_sum_bool]
  have hdiff (i : Fin n) :
      (fourier (k i : ℤ) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ) +
        -(fourier (-(k i : ℤ)) ((x i / 2 : ℝ) : UnitAddCircle) : ℂ) =
      2 * Complex.I * (Real.sin ((k i : ℝ) * Real.pi * x i) : ℂ) := by
    have h := fourier_half_diff (-(k i : ℤ)) (x i)
    have hk_cast : ((k i : ℤ) : ℝ) = (k i : ℝ) := Int.cast_natCast (k i : ℕ)
    rw [neg_neg, Int.cast_neg, hk_cast,
      show -(k i : ℝ) * Real.pi * x i = -((k i : ℝ) * Real.pi * x i) by ring,
      Real.sin_neg, Complex.ofReal_neg] at h; rw [← sub_eq_add_neg]; linear_combination h
  simp_rw [hdiff]
  have hprod_const : (-Complex.I / (Real.sqrt 2 : ℂ)) ^ n *
        (∏ i : Fin n, 2 * Complex.I * (Real.sin ((k i : ℝ) * Real.pi * x i) : ℂ)) =
      ∏ i : Fin n, ((-Complex.I / (Real.sqrt 2 : ℂ)) *
        (2 * Complex.I * (Real.sin ((k i : ℝ) * Real.pi * x i) : ℂ))) := by
    symm; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, hprod_const, Complex.ofReal_mul, mvSineFun_apply, Complex.ofReal_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sineMode_apply, Complex.ofReal_mul]
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hs2c_ne]
  linear_combination (-(Real.sin ((k i : ℝ) * Real.pi * x i) : ℂ) * 2) * Complex.I_sq -
    (Real.sin ((k i : ℝ) * Real.pi * x i) : ℂ) * hs2_sq
private lemma coeFn_finset_sum_smul_mvSineLp {ι : Type*} {n : ℕ} (q : ℝ≥0∞) (c : ι → ℝ)
    (σ : ι → (Fin n → ℕ+)) (s : Finset ι) :
    ⇑(∑ k ∈ s, c k • mvSineLp q (σ k)) =ᵐ[mvMeasure n]
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ s, c k * mvSineFun (σ k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ q (mvMeasure n)).trans (Filter.Eventually.of_forall fun _ ↦ by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • mvSineLp q (σ a)) (∑ k ∈ s, c k • mvSineLp q (σ k)),
      Lp.coeFn_smul (c a) (mvSineLp q (σ a)), coeFn_mvSineLp q (σ a), ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
/-- **Pringsheim $L^q$ convergence of multivariate Fourier sine partial sums**: for every
$n \in \mathbb{N}$, $1 < q < \infty$, and $f \in L^q((0, 1)^n)$, the rectangular sine partial
sums converge to $f$ in $L^q((0, 1)^n)$. -/
theorem tendsto_pringsheim_mvSineLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ∞) (f : Lp ℝ q (mvMeasure n)) :
    Filter.Tendsto (fun m : Fin n → ℕ+ ↦
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), mvSineCoeff f k • mvSineLp q k)
      Filter.atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hidx : Tendsto (fun (m : Fin n → ℕ+) (i : Fin n) ↦ (m i : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N₀ ↦
      ⟨fun i ↦ (N₀ i).succPNat, fun m hm i ↦ Nat.le_of_succ_le (hm i)⟩
  have hrect := (UnitAddTorus.tendsto_eLpNorm_rectPartialSum hq hq_top (memLp_oddTorusLift f))
    |>.comp hidx
  let c : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n) ^ (1 / q).toReal
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (by simp))
  have hlim : Tendsto (fun m : Fin n → ℕ+ ↦
      c * eLpNorm (fun z ↦ UnitAddTorus.rectPartialSum (fun i ↦ (m i : ℕ)) (oddTorusLift f) z -
        oddTorusLift f z) q volume) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul hrect (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun m ↦ ?_
  let G : UnitAddTorus (Fin n) → ℂ := fun z ↦
    UnitAddTorus.rectPartialSum (fun i ↦ (m i : ℕ)) (oddTorusLift f) z - oddTorusLift f z
  have hG_sm : StronglyMeasurable G :=
    (UnitAddTorus.continuous_rectPartialSum _ (oddTorusLift f)).stronglyMeasurable.sub
      (stronglyMeasurable_oddTorusLift (Lp.stronglyMeasurable f))
  have hae_norm : eLpNorm (⇑(∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)),
        mvSineCoeff f k • mvSineLp q k) - ⇑f) q (mvMeasure n) =
      eLpNorm (G ∘ embedHalf) q (mvMeasure n) := by
    refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable f))
      (hG_sm.comp_measurable (measurable_embedHalf n)).aestronglyMeasurable ?_
    filter_upwards [coeFn_finset_sum_smul_mvSineLp q (mvSineCoeff f) id
        (Fintype.piFinset fun i ↦ Finset.Icc (1 : ℕ+) (m i)),
      ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube n).measurableSet] with x hsum hx
    dsimp only [id_eq] at hsum; have hxI := SpectralBarron.mem_unitOpenCube_iff.mp hx
    have hlift : oddTorusLift f (embedHalf x) = (f x : ℂ) := by
      have hv_mem (i : Fin n) : x i / 2 ∈ Ioc (0 : ℝ) 1 :=
        ⟨by linarith [(hxI i).1], by linarith [(hxI i).2]⟩
      have hrep : torusRep (embedHalf x) = fun i ↦ x i / 2 := torusRep_coe hv_mem
      have hfold : foldTorus (embedHalf x) = x := by
        ext i; simp only [foldTorus, hrep, PiLp.toLp_apply]
        exact fold1D_two_mul_half1D true (hxI i)
      have hsign : torusSign (embedHalf x) = 1 := by
        simp only [torusSign, hrep]
        exact Finset.prod_eq_one fun i _ ↦ floor_two_mul_half1D true (hxI i)
      simp [oddTorusLift, hfold, hsign]
    rw [Pi.sub_apply, hsum, Function.comp_apply]
    simp only [G, rectPartialSum_oddTorusLift_embedHalf, hlift, ← Complex.ofReal_sub,
      Complex.norm_real]
  have hG_map : AEStronglyMeasurable G (Measure.map (embedHalf (n := n)) (mvMeasure n)) :=
    hG_sm.aestronglyMeasurable
  rw [hae_norm, ← MeasureTheory.eLpNorm_map_measure hG_map (measurable_embedHalf n).aemeasurable]
  refine (eLpNorm_mono_measure G (map_embedHalf_mvMeasure_le n)).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (pow_ne_zero n (by norm_num)), smul_eq_mul]
/-- Pringsheim $L^q((0, 1)^n)$ Fourier sine expansion for $n \in \mathbb{N}$ (in particular
$n \ge 1$) and $1 < q < \infty$. -/
theorem prop_1_3 {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ∞) (f : Lp ℝ q (mvMeasure n)) :
    Filter.Tendsto (fun m : Fin n → ℕ+ ↦
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), mvSineCoeff f k • mvSineLp q k)
      Filter.atTop (𝓝 f) := tendsto_pringsheim_mvSineLp hq hq_top f
/-- The multivariate sine family $(e_{\mathbf{m}})_{\mathbf{m} \in (\mathbb{N}^+)^n}$ forms a
Pringsheim Schauder sequence in $L^q((0, 1)^n)$ for $1 < q < \infty$. -/
theorem isPringsheimSchauderSeq_mvSineLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ∞) : IsPringsheimSchauderSeq ℝ (mvSineLp q (n := n)) := by
  rw [isPringsheimSchauderSeq_iff]; intro f
  refine ⟨mvSineCoeff f, tendsto_pringsheim_mvSineLp hq hq_top f, fun α hα ↦ ?_⟩; ext k₀
  have hlim := ((mvSineCoordCLM q k₀).continuous.tendsto f).comp hα
  have hev : (fun m : Fin n → ℕ+ ↦ mvSineCoordCLM q k₀
        (∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), α k • mvSineLp q k))
      =ᶠ[atTop] fun _ ↦ α k₀ := by
    refine Filter.eventually_atTop.mpr ⟨k₀, fun m hm ↦ ?_⟩; dsimp only; rw [map_sum]
    have hk₀_mem : k₀ ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)) := by
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]; exact fun i ↦ ⟨one_le, hm i⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
        rw [map_smul, smul_eq_mul]; change α k * mvSineCoeff (mvSineLp q k) k₀ = 0
        rw [mvSineCoeff_mvSineLp, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero])
      (fun hnot ↦ (hnot hk₀_mem).elim), map_smul, smul_eq_mul]
    change α k₀ * mvSineCoeff (mvSineLp q k₀) k₀ = α k₀; rw [mvSineCoeff_mvSineLp]; simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
private lemma top_le_mvSineLp_closure (n : ℕ) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (mvSineLp 2 (n := n)))).topologicalClosure := fun f _ ↦
  mem_closure_of_tendsto
    (tendsto_pringsheim_mvSineLp (q := 2) (by norm_num) ENNReal.ofNat_ne_top f)
    (Filter.Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
/-- Complete orthonormal Hilbert basis $(e_{\mathbf{m}})$ of $L^2((0, 1)^n)$. -/
def mvSineHilbertBasis (n : ℕ) : HilbertBasis (Fin n → ℕ+) ℝ (Lp ℝ 2 (mvMeasure n)) :=
  HilbertBasis.mk (orthonormal_mvSineLp n) (top_le_mvSineLp_closure n)
/-- Underlying family of `mvSineHilbertBasis n`. -/
theorem coe_mvSineHilbertBasis (n : ℕ) : ⇑(mvSineHilbertBasis n) = mvSineLp 2 (n := n) :=
  HilbertBasis.coe_mk (orthonormal_mvSineLp n) (top_le_mvSineLp_closure n)
/-- Basis elements of `mvSineHilbertBasis n` are `mvSineLp 2 m`. -/
@[simp] theorem mvSineHilbertBasis_apply {n : ℕ} (m : Fin n → ℕ+) :
    mvSineHilbertBasis n m = mvSineLp 2 m := congrFun (coe_mvSineHilbertBasis n) m
end MultivariateSineBasis

/-! ### 2. Multivariate Odd-Periodic Dilation and Synthesis Operator $T$ -/
section MultivariateSynthesis
/-- Sine coefficients $\widehat{S_{\mathbf{1}}}(\mathbf{m}) = \tau_{\mathbf{m}}$. -/
theorem mvSineCoeff_mvHatLp_one {n : ℕ} {q : ℝ≥0∞} (m : Fin n → ℕ+) :
    mvSineCoeff (mvHatLp q (1 : Fin n → ℕ+)) m = mvTau m := by
  rw [mvSineCoeff_apply, mvTau_apply]
  have hae : ∫ x, mvHatLp q (1 : Fin n → ℕ+) x * mvSineFun m x ∂mvMeasure n =
      ∫ x in SpectralBarron.unitOpenCube n,
        ∏ i : Fin n, (hatFun (x i) * sineMode (m i) (x i)) := by
    refine integral_congr_ae ?_; filter_upwards [coeFn_mvHatLp q (1 : Fin n → ℕ+)] with x hx
    rw [hx, mvHatFun_apply, mvSineFun_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hae, SpectralBarron.setIntegral_unitOpenCube_prod (fun i t ↦ hatFun t * sineMode (m i) t)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← unitIooMeasure_def, ← tau_eq_integral_unitIoo]
/-- Vanishing of $\tau_{\mathbf{m}}$ whenever at least one coordinate $m_i$ is even. -/
theorem mvTau_eq_zero_of_exists_even {n : ℕ} {m : Fin n → ℕ+}
    (hm : ∃ i : Fin n, Even (m i : ℕ)) : mvTau m = 0 := by
  obtain ⟨i, k, hk⟩ := hm; let kp : ℕ+ := ⟨k, by have := (m i).pos; omega⟩
  have hmi : m i = 2 * kp := Subtype.ext (by change (m i : ℕ) = 2 * k; omega)
  rw [mvTau_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hmi, tau_even])
private def mvFold {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ fold1D ((m i : ℝ) * x i)
private lemma measurePreserving_mvFold {n : ℕ} (m : Fin n → ℕ+) :
    MeasurePreserving (mvFold m) (mvMeasure n) (mvMeasure n) := by
  have hpi : MeasurePreserving (fun (v : Fin n → ℝ) (i : Fin n) ↦ fold1D ((m i : ℝ) * v i))
      (Measure.pi fun _ : Fin n ↦ unitIooMeasure) (Measure.pi fun _ : Fin n ↦ unitIooMeasure) :=
    MeasureTheory.measurePreserving_pi _ _ fun i ↦ measurePreserving_fold1D_mul (m i)
  exact ((SpectralBarron.measurePreserving_ofLp_unitOpenCube n).symm.comp hpi).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube n)
private def mvDilateSign {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, (-1 : ℝ) ^ ⌊(m i : ℝ) * x i⌋
private lemma measurable_mvDilateSign {n : ℕ} (m : Fin n → ℕ+) : Measurable (mvDilateSign m) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_of_countable _).comp (measurable_floor_real'.comp
    (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable))
private lemma abs_mvDilateSign {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    |mvDilateSign m x| = 1 := by simp [mvDilateSign, Finset.abs_prod, abs_zpow]
private lemma memLp_mvDilateSign_mul {n : ℕ} {q : ℝ≥0∞} (m : Fin n → ℕ+)
    (g : Lp ℝ q (mvMeasure n)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ mvDilateSign m x * g x) q (mvMeasure n) := by
  rw [MemLp]
  have hsm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ mvDilateSign m x * g x) (mvMeasure n) :=
    (measurable_mvDilateSign m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  rw [eLpNorm_congr_norm_ae hsm (Lp.aestronglyMeasurable g)
    (Filter.Eventually.of_forall fun x ↦ by simp [abs_mvDilateSign])]
  exact Lp.eLpNorm_lt_top g
private def mulMvDilateSignLI (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : Fin n → ℕ+) :
    Lp ℝ q (mvMeasure n) →ₗᵢ[ℝ] Lp ℝ q (mvMeasure n) where
  toFun g := (memLp_mvDilateSign_mul m g).toLp (fun x ↦ mvDilateSign m x * g x)
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_mvDilateSign_mul m (f + g)),
      Lp.coeFn_add ((memLp_mvDilateSign_mul m f).toLp _) ((memLp_mvDilateSign_mul m g).toLp _),
      MemLp.coeFn_toLp (memLp_mvDilateSign_mul m f),
      MemLp.coeFn_toLp (memLp_mvDilateSign_mul m g), Lp.coeFn_add f g] with x hfg hadd hf hg hfg0
    rw [hfg, hadd, Pi.add_apply, hf, hg, hfg0, Pi.add_apply, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_mvDilateSign_mul m (c • f)),
      Lp.coeFn_smul c ((memLp_mvDilateSign_mul m f).toLp _),
      MemLp.coeFn_toLp (memLp_mvDilateSign_mul m f), Lp.coeFn_smul c f] with x hcf hsmul hf hcf0
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, hcf0, Pi.smul_apply,
      smul_eq_mul]; ring
  norm_map' g := by
    change ‖(memLp_mvDilateSign_mul m g).toLp (fun x ↦ mvDilateSign m x * g x)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1; rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_congr_norm_ae
      ((measurable_mvDilateSign m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Lp.aestronglyMeasurable g) (Filter.Eventually.of_forall fun x ↦ by simp [abs_mvDilateSign])
/-- Coordinatewise odd-$2$-periodic dilation linear isometry on $L^q((0, 1)^n)$. -/
def mvOddDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : Fin n → ℕ+) :
    Lp ℝ q (mvMeasure n) →ₗᵢ[ℝ] Lp ℝ q (mvMeasure n) :=
  (mulMvDilateSignLI q m).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (mvFold m) (measurePreserving_mvFold m))
/-- Almost-everywhere pointwise formula for `mvOddDilate q m g`. -/
theorem coeFn_mvOddDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : Fin n → ℕ+)
    (g : Lp ℝ q (mvMeasure n)) :
    ⇑(mvOddDilate q m g) =ᵐ[mvMeasure n] fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ i : Fin n, (-1 : ℝ) ^ ⌊(m i : ℝ) * x i⌋) *
        g (WithLp.toLp 2 fun i ↦ fold1D ((m i : ℝ) * x i)) := by
  let h := Lp.compMeasurePreserving (mvFold m) (measurePreserving_mvFold m) g
  rw [show mvOddDilate q m g = mulMvDilateSignLI q m h from rfl]
  filter_upwards [MemLp.coeFn_toLp (memLp_mvDilateSign_mul m h),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_mvFold m)] with x hx1 hx2
  change ⇑((memLp_mvDilateSign_mul m h).toLp _) x = _
  rw [hx1, mvDilateSign, hx2, Function.comp_apply, mvFold]
/-- At $\mathbf{m} = \mathbf{1}$, `mvOddDilate q 1` is the identity linear isometry. -/
theorem mvOddDilate_one (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    mvOddDilate q (1 : Fin n → ℕ+) = LinearIsometry.id := by
  ext g : 1; refine Lp.ext ?_
  filter_upwards [coeFn_mvOddDilate q (1 : Fin n → ℕ+) g,
    ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube n).measurableSet] with x hx hxI
  have hx01 := SpectralBarron.mem_unitOpenCube_iff.mp hxI
  have hsign : (∏ i : Fin n, (-1 : ℝ) ^ ⌊((1 : Fin n → ℕ+) i : ℝ) * x i⌋) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hfl : ⌊x i⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using (hx01 i).1.le, by simpa using (hx01 i).2⟩
      simp [hfl]
  have hfold : (WithLp.toLp 2 fun i : Fin n ↦ fold1D (((1 : Fin n → ℕ+) i : ℝ) * x i)) = x := by
    ext i; change fold1D (((1 : Fin n → ℕ+) i : ℝ) * x i) = x i
    simp only [Pi.one_apply, PNat.one_coe, Nat.cast_one, one_mul, fold1D_apply]
    rw [Int.fract_eq_self.mpr ⟨by linarith [(hx01 i).1], by linarith [(hx01 i).2]⟩,
      abs_of_nonneg (by linarith [(hx01 i).2])]; ring
  rw [hx, hsign, one_mul, hfold, LinearIsometry.id_apply]
/-- Simp lemma for `mvOddDilate q 1` applied to a function. -/
@[simp] theorem mvOddDilate_one_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ}
    (g : Lp ℝ q (mvMeasure n)) : mvOddDilate q (1 : Fin n → ℕ+) g = g := by
  rw [mvOddDilate_one, LinearIsometry.id_apply]
/-- Action of `mvOddDilate` on sine modes:
$e_{\mathbf{k}}(\mathbf{m} \cdot) = e_{\mathbf{k}\mathbf{m}}$. -/
theorem mvOddDilate_mvSineLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m k : Fin n → ℕ+) :
    mvOddDilate q m (mvSineLp q k) = mvSineLp q (k * m) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvOddDilate q m (mvSineLp q k),
    (measurePreserving_mvFold m).quasiMeasurePreserving.ae_eq_comp (coeFn_mvSineLp q k),
    coeFn_mvSineLp q (k * m)] with x hodd hsin hkm
  dsimp only [Function.comp_apply, mvFold] at hsin
  rw [hodd, hsin, mvSineFun_apply, ← Finset.prod_mul_distrib, hkm, mvSineFun_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PiLp.toLp_apply, odd_periodic_two_fold1D (sineMode_neg (k i))
      (sineMode_periodic_two (k i)), sineMode_dilate, Pi.mul_apply]

/-! #### Product Series Summation Helpers and Multivariate $\ell^1$ Norm of $\tau_{\mathbf{m}}$ -/
private lemma summable_mul_of_nonneg {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) := by
  classical
  refine summable_of_sum_le (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))
    (c := (∑' a, f a) * (∑' b, g b)) fun s ↦ ?_
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ mul_nonneg (hf0 p.1) (hg0 p.2)
    _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ fun a _ ↦ hf0 a) (hg.sum_le_tsum _ fun b _ ↦ hg0 b)
          (Finset.sum_nonneg fun b _ ↦ hg0 b) (tsum_nonneg hf0)
private lemma hasSum_pi_prod {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) (S : Fin n → ℝ)
    (hf : ∀ i, HasSum (f i) (S i)) (habs : ∀ i, Summable (fun a ↦ |f i a|)) :
    HasSum (fun m : Fin n → α ↦ ∏ i : Fin n, f i (m i)) (∏ i : Fin n, S i) := by
  induction n with
  | zero => have h1 := hasSum_fintype (fun m : Fin 0 → α ↦ ∏ i : Fin 0, f i (m i)); simp at h1 ⊢
  | succ n ih =>
    let g : (Fin n → α) → ℝ := fun m ↦ ∏ i : Fin n, f i.succ (m i)
    let gAbs : (Fin n → α) → ℝ := fun m ↦ ∏ i : Fin n, |f i.succ (m i)|
    have ih_val :=
      ih (fun i ↦ f i.succ) (fun i ↦ S i.succ) (fun i ↦ hf i.succ) fun i ↦ habs i.succ
    have ih_abs : HasSum gAbs (∏ i : Fin n, ∑' a, |f i.succ a|) :=
      ih (fun i a ↦ |f i.succ a|) (fun i ↦ ∑' a, |f i.succ a|)
        (fun i ↦ (habs i.succ).hasSum) (fun i ↦ by simpa [abs_abs] using habs i.succ)
    have hprod_abs := summable_mul_of_nonneg (fun a ↦ |f 0 a|) gAbs (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (habs 0) ih_abs.summable
    have hprod_sum : Summable (fun p : α × (Fin n → α) ↦ f 0 p.1 * g p.2) :=
      Summable.of_norm_bounded hprod_abs fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hmul := (hf 0).mul ih_val hprod_sum; rw [Fin.prod_univ_succ]
    let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    exact e.hasSum_iff.mp (hmul.congr_fun fun p ↦ by
      change (∏ i : Fin (n + 1), f i (e p i)) = _; rw [Fin.prod_univ_succ]; rfl)
private lemma hasSum_abs_mvTau (n : ℕ) :
    HasSum (fun m : Fin n → ℕ+ ↦ |mvTau m|) ((1 / Real.sqrt 2) ^ n) := by
  have h1 : HasSum (fun k : ℕ+ ↦ |tau k|) (1 / Real.sqrt 2) :=
    tsum_abs_tau ▸ summable_abs_tau.hasSum
  have hp := hasSum_pi_prod (fun _ : Fin n ↦ fun k : ℕ+ ↦ |tau k|)
    (fun _ : Fin n ↦ 1 / Real.sqrt 2) (fun _ ↦ h1) (fun _ ↦ by simpa [abs_abs] using h1.summable)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  exact hp.congr_fun fun m ↦ by rw [mvTau_apply, Finset.abs_prod]
/-- Absolute summability of $(\tau_{\mathbf{m}})_{\mathbf{m} \in (\mathbb{N}^+)^n}$. -/
theorem summable_abs_mvTau (n : ℕ) : Summable (fun m : Fin n → ℕ+ ↦ |mvTau m|) :=
  (hasSum_abs_mvTau n).summable
/-- Exact $\ell^1$ sum $\sum_{\mathbf{m}} |\tau_{\mathbf{m}}| = (1 / \sqrt{2})^n$. -/
theorem tsum_abs_mvTau (n : ℕ) : (∑' m : Fin n → ℕ+, |mvTau m|) = (1 / Real.sqrt 2) ^ n :=
  (hasSum_abs_mvTau n).tsum_eq
private lemma summable_norm_mvHatTransferOp_term (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Summable (fun m : Fin n → ℕ+ ↦ ‖mvTau m • (mvOddDilate q m).toContinuousLinearMap‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (mvOddDilate q m).norm_toContinuousLinearMap_le)
    (summable_abs_mvTau n)
private lemma summable_mvHatTransferOp_term (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Summable (fun m : Fin n → ℕ+ ↦ mvTau m • (mvOddDilate q m).toContinuousLinearMap) :=
  .of_norm (summable_norm_mvHatTransferOp_term q n)
/-- Bounded multivariate synthesis operator $T g = \sum_{\mathbf{m}} \tau_{\mathbf{m}}
g(\mathbf{m} \cdot)$ on $L^q((0, 1)^n)$. -/
def mvHatTransferOp (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) :=
  ∑' m : Fin n → ℕ+, mvTau m • (mvOddDilate q m).toContinuousLinearMap
/-- Definitional formula for `mvHatTransferOp`. -/
theorem mvHatTransferOp_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) : mvHatTransferOp q n =
    ∑' m : Fin n → ℕ+, mvTau m • (mvOddDilate q m).toContinuousLinearMap := by rfl
private lemma tendsto_piFinset_Icc_atTop (n : ℕ) :
    Tendsto (fun M : Fin n → ℕ+ ↦ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (M i)))
      atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun s ↦ ⟨fun i ↦ ⟨max 1 (s.sup fun k ↦ (k i : ℕ)), by omega⟩,
    fun M hM k hk ↦ ?_⟩
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]; intro i; refine ⟨one_le, ?_⟩
  have hsup : (k i : ℕ) ≤ s.sup (fun m ↦ (m i : ℕ)) := Finset.le_sup (f := fun m ↦ (m i : ℕ)) hk
  have hMi : max 1 (s.sup fun m ↦ (m i : ℕ)) ≤ (M i : ℕ) := hM i
  change (k i : ℕ) ≤ (M i : ℕ); omega
/-- Pringsheim $L^q((0, 1)^n)$ convergence of the rectangular partial sums of
$\sum_{\mathbf{m}} \tau_{\mathbf{m}} g(\mathbf{m} \cdot)$ to `mvHatTransferOp q n g`. -/
theorem tendsto_pringsheim_mvHatTransferOp {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (g : Lp ℝ q (mvMeasure n)) :
    Filter.Tendsto (fun M : Fin n → ℕ+ ↦
      ∑ m ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (M i)), mvTau m • mvOddDilate q m g)
      Filter.atTop (𝓝 (mvHatTransferOp q n g)) := by
  have hhs : HasSum (fun m : Fin n → ℕ+ ↦ mvTau m • mvOddDilate q m g) (mvHatTransferOp q n g) :=
    (mvHatTransferOp_def q n ▸ (ContinuousLinearMap.apply ℝ (Lp ℝ q (mvMeasure n)) g).hasSum
      (summable_mvHatTransferOp_term q n).hasSum).congr_fun fun _ ↦ rfl
  rw [HasSum, SummationFilter.unconditional_filter] at hhs
  exact hhs.comp (tendsto_piFinset_Icc_atTop n)
/-- Operator norm bound $\|T\|_{L^q \to L^q} \le (\sqrt{2})^{-n}$ for `mvHatTransferOp q n`. -/
theorem norm_mvHatTransferOp_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (n : ℕ) :
    ‖mvHatTransferOp q n‖ ≤ (Real.sqrt 2)⁻¹ ^ n := by
  rw [mvHatTransferOp_def, ← one_div]; have hns := summable_norm_mvHatTransferOp_term q n
  refine (norm_tsum_le_tsum_norm hns).trans ((Summable.tsum_le_tsum (fun m ↦ ?_) hns
    (summable_abs_mvTau n)).trans_eq (tsum_abs_mvTau n))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mvOddDilate q m).norm_toContinuousLinearMap_le
private lemma hasSum_mvSineLp_of_pointwise {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (σ : (Fin n → ℕ+) → (Fin n → ℕ+)) {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F)
    (hpt : ∀ x, HasSum (fun l : Fin n → ℕ+ ↦ mvTau l * mvSineFun (σ l) x) (F x)) :
    HasSum (fun l : Fin n → ℕ+ ↦ mvTau l • mvSineLp q (σ l)) (memLp_toLp_mvMeasure q F hF) := by
  have hMaj := (summable_abs_mvTau n).mul_right ((Real.sqrt 2) ^ n)
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    (tendsto_tsum_compl_atTop_zero (fun l : Fin n → ℕ+ ↦ |mvTau l| * (Real.sqrt 2) ^ n))
  have hsub_Maj := hMaj.subtype (· ∉ s)
  have hC_nn : 0 ≤ ∑' l : {x : Fin n → ℕ+ // x ∉ s}, |mvTau l.1| * (Real.sqrt 2) ^ n :=
    tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg 2) n)
  have hae : ∀ᵐ x ∂mvMeasure n,
      ‖((∑ l ∈ s, mvTau l • mvSineLp q (σ l)) - memLp_toLp_mvMeasure q F hF) x‖ ≤
        ∑' l : {x : Fin n → ℕ+ // x ∉ s}, |mvTau l.1| * (Real.sqrt 2) ^ n := by
    filter_upwards [Lp.coeFn_sub (∑ l ∈ s, mvTau l • mvSineLp q (σ l))
        (memLp_toLp_mvMeasure q F hF), coeFn_finset_sum_smul_mvSineLp q mvTau σ s,
      coeFn_memLp_toLp_mvMeasure q F hF] with x hsub hsum hFx
    rw [hsub, Pi.sub_apply, hsum, hFx]
    let e : (↑((s : Set (Fin n → ℕ+))ᶜ) : Type) ≃ {y : Fin n → ℕ+ // y ∉ s} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    have hts : (∑ l ∈ s, mvTau l * mvSineFun (σ l) x) +
        ∑' l : {y : Fin n → ℕ+ // y ∉ s}, mvTau l.1 * mvSineFun (σ l.1) x = F x := by
      rw [← e.tsum_eq (fun l : {y : Fin n → ℕ+ // y ∉ s} ↦ mvTau l.1 * mvSineFun (σ l.1) x)]
      exact ((hpt x).summable.sum_add_tsum_compl (s := s)).trans (hpt x).tsum_eq
    rw [show (∑ l ∈ s, mvTau l * mvSineFun (σ l) x) - F x =
        -(∑' l : {y : Fin n → ℕ+ // y ∉ s}, mvTau l.1 * mvSineFun (σ l.1) x) by linarith,
      norm_neg]
    have hbd (l : {y : Fin n → ℕ+ // y ∉ s}) :
        ‖mvTau l.1 * mvSineFun (σ l.1) x‖ ≤ |mvTau l.1| * (Real.sqrt 2) ^ n := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mvSineFun_le _ _) (abs_nonneg _)
    have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsub_Maj
    exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hbd hns hsub_Maj)
  have hmu : (measureUnivNNReal (mvMeasure n) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [hmu] using Lp.norm_le_of_ae_bound hC_nn hae
/-- The multivariate synthesis operator $T$ maps $e_{\mathbf{m}}$ to $S_{\mathbf{m}}$. -/
theorem mvHatTransferOp_mvSineLp {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ} (m : Fin n → ℕ+) :
    mvHatTransferOp q n (mvSineLp q m) = mvHatLp q m := by
  have hclm := (ContinuousLinearMap.apply ℝ (Lp ℝ q (mvMeasure n)) (mvSineLp q m)).hasSum
    (summable_mvHatTransferOp_term q n).hasSum
  have heval : HasSum (fun l : Fin n → ℕ+ ↦ mvTau l • mvSineLp q (m * l))
      (mvHatTransferOp q n (mvSineLp q m)) :=
    (mvHatTransferOp_def q n ▸ hclm).congr_fun fun l ↦ by simp [mvOddDilate_mvSineLp]
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      HasSum (fun l : Fin n → ℕ+ ↦ mvTau l * mvSineFun (m * l) x) (mvHatFun m x) := by
    rw [mvHatFun_eq_prod_hatDilate]
    have h1d (i : Fin n) :
        HasSum (fun k : ℕ+ ↦ tau k * sineMode (m i * k) (x i)) (hatDilate (m i) (x i)) :=
      (hatDilate_apply (m i) (x i) ▸ hasSum_hatFun_sineMode ((m i : ℝ) * x i)).congr_fun
        fun k ↦ by rw [sineMode_dilate k (m i) (x i), mul_comm k (m i)]
    have habs (i : Fin n) : Summable (fun k : ℕ+ ↦ |tau k * sineMode (m i * k) (x i)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sineMode_le_sqrt_two _ _) (abs_nonneg _))
        (summable_abs_tau.mul_right (Real.sqrt 2))
    refine (hasSum_pi_prod (fun i k ↦ tau k * sineMode (m i * k) (x i))
      (fun i ↦ hatDilate (m i) (x i)) h1d habs).congr_fun fun l ↦ ?_
    rw [mvTau_apply, mvSineFun_apply, ← Finset.prod_mul_distrib]; rfl
  exact heval.unique
    (mvHatLp_def q m ▸ hasSum_mvSineLp_of_pointwise q (fun l ↦ m * l) (continuous_mvHatFun m) hpt)
/-- Odd multi-index map $\mathbf{k} \mapsto 2\mathbf{k} - \mathbf{1}$ on $(\mathbb{N}^+)^n$. -/
def oddMultiIndex {n : ℕ} (k : Fin n → ℕ+) : Fin n → ℕ+ :=
  fun i ↦ ⟨2 * (k i : ℕ) - 1, by have := (k i).pos; omega⟩
/-- Function-level definitional formula for `oddMultiIndex`. -/
theorem oddMultiIndex_def {n : ℕ} : oddMultiIndex (n := n) =
    fun (k : Fin n → ℕ+) (i : Fin n) ↦ ⟨2 * (k i : ℕ) - 1, by have := (k i).pos; omega⟩ := by
  rfl
/-- Coordinatewise evaluation formula for `oddMultiIndex`. -/
@[simp, grind =] theorem oddMultiIndex_apply {n : ℕ} (k : Fin n → ℕ+) (i : Fin n) :
    oddMultiIndex k i = ⟨2 * (k i : ℕ) - 1, by have := (k i).pos; omega⟩ := by rfl
private lemma oddMultiIndex_injective {n : ℕ} : Function.Injective (oddMultiIndex (n := n)) := by
  intro k₁ k₂ h; funext i; apply Subtype.ext
  have hi : 2 * (k₁ i).1 - 1 = 2 * (k₂ i).1 - 1 := congrArg PNat.val (congrFun h i)
  have hp1 : 0 < (k₁ i).1 := (k₁ i).2; have hp2 : 0 < (k₂ i).1 := (k₂ i).2; omega
private lemma oddMultiIndex_one (n : ℕ) : oddMultiIndex (1 : Fin n → ℕ+) = 1 := by funext i; rfl
private lemma mvTau_eq_zero_of_notMem_range_oddMultiIndex {n : ℕ} {m : Fin n → ℕ+}
    (hm : m ∉ Set.range (oddMultiIndex (n := n))) : mvTau m = 0 := by
  refine mvTau_eq_zero_of_exists_even ?_; by_contra hnone; push Not at hnone
  choose b hb using hnone
  refine hm ⟨fun i ↦ ⟨b i + 1, by omega⟩, ?_⟩
  funext i; apply Subtype.ext; change 2 * (b i + 1) - 1 = (m i : ℕ); have := hb i; omega
/-- Closed-form value $\tau_{\mathbf{1}} = (4\sqrt{2} / \pi^2)^n$. -/
theorem mvTau_one (n : ℕ) : mvTau (1 : Fin n → ℕ+) = (4 * Real.sqrt 2 / Real.pi ^ 2) ^ n := by
  simp [mvTau_apply, tau_one, ← div_pow]
private lemma mvTau_one_pos (n : ℕ) : 0 < mvTau (1 : Fin n → ℕ+) := by rw [mvTau_one]; positivity
private lemma hasSum_compl_one {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {f : (Fin n → ℕ+) → E} {S : E} (hf : HasSum f S) :
    f 1 + ∑' k : {k : Fin n → ℕ+ // k ≠ 1}, f k.1 = S := by
  classical
  have hsplit := (hf.summable.sum_add_tsum_compl (s := {(1 : Fin n → ℕ+)})).trans hf.tsum_eq
  let e : (↑(({(1 : Fin n → ℕ+)} : Finset (Fin n → ℕ+)) : Set (Fin n → ℕ+))ᶜ : Type) ≃
      {k : Fin n → ℕ+ // k ≠ 1} := Equiv.subtypeEquivRight fun _ ↦ by simp
  rwa [Finset.sum_singleton, ← e.symm.tsum_eq (fun x ↦ f x.1)] at hsplit
private def mvHatTransferTailOp (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) :=
  -(∑' k : {k : Fin n → ℕ+ // k ≠ 1},
      mvTau (oddMultiIndex k.1) • (mvOddDilate q (oddMultiIndex k.1)).toContinuousLinearMap)
private lemma mvHatTransferOp_eq_sub_tail (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    mvHatTransferOp q n =
      mvTau (1 : Fin n → ℕ+) • (1 : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) -
        mvHatTransferTailOp q n := by
  let F : (Fin n → ℕ+) → (Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) :=
    fun k ↦ mvTau (oddMultiIndex k) • (mvOddDilate q (oddMultiIndex k)).toContinuousLinearMap
  have hodd : HasSum F (mvHatTransferOp q n) :=
    (oddMultiIndex_injective.hasSum_iff fun m hm ↦ by
      rw [mvTau_eq_zero_of_notMem_range_oddMultiIndex hm, zero_smul]).mpr
      (mvHatTransferOp_def q n ▸ (summable_mvHatTransferOp_term q n).hasSum)
  have hsplit := hasSum_compl_one hodd
  have hF1 : F 1 =
      mvTau (1 : Fin n → ℕ+) • (1 : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) := by
    simp only [F, oddMultiIndex_one, mvOddDilate_one]; rfl
  rw [hF1] at hsplit; rw [← hsplit, mvHatTransferTailOp, sub_neg_eq_add]
private lemma norm_mvHatTransferTailOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ‖mvHatTransferTailOp q n‖ ≤
      ∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)| := by
  rw [mvHatTransferTailOp, norm_neg]
  have hinj : Function.Injective (fun k : {k : Fin n → ℕ+ // k ≠ 1} ↦ oddMultiIndex k.1) :=
    fun _ _ h ↦ Subtype.ext (oddMultiIndex_injective h)
  have hns := (summable_norm_mvHatTransferOp_term q n).comp_injective hinj
  refine (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum (fun k ↦ ?_) hns
    ((summable_abs_mvTau n).comp_injective hinj))
  dsimp only [Function.comp_apply]; rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mvOddDilate q _).norm_toContinuousLinearMap_le
/-- Neumann-series continuous linear equivalence $T : L^q((0, 1)^n) \simeq_L L^q((0, 1)^n)$ under
$\sum_{\mathbf{k} \ne \mathbf{1}} |\tau_{2\mathbf{k} - \mathbf{1}}| < |\tau_{\mathbf{1}}|$. -/
def mvHatTransferCLE_of_tail_lt (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ}
    (h : (∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
      |mvTau (1 : Fin n → ℕ+)|) : Lp ℝ q (mvMeasure n) ≃L[ℝ] Lp ℝ q (mvMeasure n) :=
  neumannSubCLE (mvTau (1 : Fin n → ℕ+)) (mvTau_one_pos n) (mvHatTransferTailOp q n) <|
    (norm_mvHatTransferTailOp_le q n).trans_lt (by rwa [abs_of_pos (mvTau_one_pos n)] at h)
/-- Underlying continuous linear map of `mvHatTransferCLE_of_tail_lt` equals `mvHatTransferOp`. -/
theorem coe_mvHatTransferCLE_of_tail_lt (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ}
    (h : (∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
      |mvTau (1 : Fin n → ℕ+)|) :
    (mvHatTransferCLE_of_tail_lt q h : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) =
      mvHatTransferOp q n :=
  (coe_neumannSubCLE _ _ _ _).trans (mvHatTransferOp_eq_sub_tail q n).symm
/-- Pointwise action of `mvHatTransferCLE_of_tail_lt` agrees with `mvHatTransferOp q n`. -/
@[simp] theorem mvHatTransferCLE_of_tail_lt_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ}
    (h : (∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
      |mvTau (1 : Fin n → ℕ+)|) (g : Lp ℝ q (mvMeasure n)) :
    mvHatTransferCLE_of_tail_lt q h g = mvHatTransferOp q n g :=
  congrArg (fun L : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) ↦ L g)
    (coe_mvHatTransferCLE_of_tail_lt q h)
/-- Boundedness, sine-to-hat mode transfer, and conditional Neumann-series invertibility of $T$. -/
theorem lemma_2_2_6_prime (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ‖mvHatTransferOp q n‖ ≤ (Real.sqrt 2)⁻¹ ^ n ∧
    (∀ m : Fin n → ℕ+, mvHatTransferOp q n (mvSineLp q m) = mvHatLp q m) ∧
    ((∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
        |mvTau (1 : Fin n → ℕ+)| →
      ∃ S : Lp ℝ q (mvMeasure n) ≃L[ℝ] Lp ℝ q (mvMeasure n),
        (S : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) = mvHatTransferOp q n) :=
  ⟨norm_mvHatTransferOp_le n, mvHatTransferOp_mvSineLp,
    fun h ↦ ⟨mvHatTransferCLE_of_tail_lt q h, coe_mvHatTransferCLE_of_tail_lt q h⟩⟩
end MultivariateSynthesis

/-! ### 3. Tensor-Product Hat Basis in Dimensions $1, 2, 3$ and Dimension-$4$ Threshold -/
section DimensionThreeBasis
private lemma hasSum_abs_mvTau_oddMultiIndex (n : ℕ) :
    HasSum (fun k : Fin n → ℕ+ ↦ |mvTau (oddMultiIndex k)|)
      ((4 * Real.sqrt 2 / Real.pi ^ 2) ^ n * (Real.pi ^ 2 / 8) ^ n) := by
  have h1d : HasSum (fun k : ℕ+ ↦ |tau ⟨2 * (k : ℕ) - 1, by have := k.pos; omega⟩|)
      ((4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8)) := by
    have hnat : HasSum (fun m : ℕ ↦ |tau ⟨2 * m + 1, by omega⟩|)
        ((4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8)) :=
      (hasSum_inv_odd_sq.mul_left (4 * Real.sqrt 2 / Real.pi ^ 2)).congr_fun fun m ↦ by
        rw [tau_two_mul_add_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt 2 / Real.pi ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ) + 1) ^ 2)]; ring
    refine ((Equiv.pnatEquivNat.hasSum_iff (f := fun m : ℕ ↦ |tau ⟨2 * m + 1, by omega⟩|)
      (a := (4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8))).mpr hnat).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    refine congrArg (fun m : ℕ+ ↦ |tau m|) (Subtype.ext ?_)
    dsimp only [Equiv.pnatEquivNat, Equiv.coe_fn_mk, PNat.natPred]
    have := k.pos; omega
  have hp := hasSum_pi_prod
    (fun _ : Fin n ↦ fun k : ℕ+ ↦ |tau ⟨2 * (k : ℕ) - 1, by have := k.pos; omega⟩|)
    (fun _ : Fin n ↦ (4 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8))
    (fun _ ↦ h1d) (fun _ ↦ by simpa [abs_abs] using h1d.summable)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hp
  exact hp.congr_fun fun k ↦ by simp [mvTau_apply, Finset.abs_prod]
/-- Closed-form odd-tail $\ell^1$ sum $(4\sqrt{2}/\pi^2)^n ((\pi^2/8)^n - 1)$. -/
theorem tsum_abs_mvTau_odd_ne_one (n : ℕ) :
    (∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) =
      (4 * Real.sqrt 2 / Real.pi ^ 2) ^ n * ((Real.pi ^ 2 / 8) ^ n - 1) := by
  have hsplit := hasSum_compl_one (hasSum_abs_mvTau_oddMultiIndex n)
  rw [oddMultiIndex_one, abs_of_pos (mvTau_one_pos n), mvTau_one] at hsplit; linarith
/-- Strict Neumann dominance $\sum_{\mathbf{k} \ne \mathbf{1}} |\tau_{2\mathbf{k} - \mathbf{1}}|
< |\tau_{\mathbf{1}}|$ holds for $n \in \{1, 2, 3\}$. -/
theorem tail_lt_mvTau_one_of_mem_123 {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) :
    (∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
      |mvTau (1 : Fin n → ℕ+)| := by
  rw [tsum_abs_mvTau_odd_ne_one, abs_of_pos (mvTau_one_pos n), mvTau_one]
  have hpi : Real.pi ^ 2 / 8 < 5 / 4 := by
    have := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2; linarith
  have hnn : 0 ≤ Real.pi ^ 2 / 8 := by positivity
  have hpow : (Real.pi ^ 2 / 8) ^ n < 2 := by
    rcases hn with rfl | rfl | rfl
    · linarith
    · exact (pow_lt_pow_left₀ hpi hnn (by norm_num)).trans (by norm_num)
    · exact (pow_lt_pow_left₀ hpi hnn (by norm_num)).trans (by norm_num)
  have hc_pos : 0 < (4 * Real.sqrt 2 / Real.pi ^ 2) ^ n := by positivity
  nlinarith
/-- For $n \in \{1, 2, 3\}$ and $1 < q < \infty$, $(S_{\mathbf{k}})_{\mathbf{k} \in
(\mathbb{N}^+)^n}$ forms a Pringsheim Schauder basis of $L^q((0, 1)^n)$. -/
theorem thm_123 {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) : IsPringsheimSchauderSeq ℝ (mvHatLp q (n := n)) := by
  let S := mvHatTransferCLE_of_tail_lt q (tail_lt_mvTau_one_of_mem_123 hn)
  have hmap := (isPringsheimSchauderSeq_mvSineLp (n := n) hq hq_top).map_cle S
  have heq : (S ∘ mvSineLp q (n := n)) = mvHatLp q (n := n) := by
    ext m : 1; simp [S, mvHatTransferOp_mvSineLp]
  rwa [heq] at hmap
/-- Failure of the odd-tail Neumann dominance condition for all dimensions $n \ge 4$. -/
theorem not_tail_lt_mvTau_one_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ ((∑' k : {k : Fin n → ℕ+ // k ≠ 1}, |mvTau (oddMultiIndex k.1)|) <
      |mvTau (1 : Fin n → ℕ+)|) := by
  rw [tsum_abs_mvTau_odd_ne_one, abs_of_pos (mvTau_one_pos n), mvTau_one, not_lt]
  have hpi : (6 / 5 : ℝ) < Real.pi ^ 2 / 8 := by
    have := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_gt_d4; linarith
  have hpow4 : (2 : ℝ) < (Real.pi ^ 2 / 8) ^ 4 :=
    lt_trans (by norm_num : (2 : ℝ) < (6 / 5 : ℝ) ^ 4)
      (pow_lt_pow_left₀ hpi (by norm_num) (by norm_num))
  have hpow : (2 : ℝ) ≤ (Real.pi ^ 2 / 8) ^ n :=
    hpow4.le.trans (pow_le_pow_right₀ (by linarith : 1 ≤ Real.pi ^ 2 / 8) hn)
  have hc_nn : 0 ≤ (4 * Real.sqrt 2 / Real.pi ^ 2) ^ n := by positivity
  nlinarith
end DimensionThreeBasis
end Papers.arxiv_2511_23179
