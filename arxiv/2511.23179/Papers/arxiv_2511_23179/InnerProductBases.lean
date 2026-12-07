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
public import Papers.arxiv_2511_23179.TrigInnerBases
public import Papers.arxiv_2511_23179.UnivariateBases

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor

/-!
# Multivariate Inner-Product Neural-Network Schauder and Riesz Bases

Formalization of the multivariate neural-network sawtooth basis results for Kulbatov, Lang,
Schneider, and Vybíral, *"Bases of Lebesgue spaces formed by neural networks"*, establishing:

- Measure-preserving $1$-periodic integer dilations, boundedness, mode transfer, and Neumann-series
  invertibility of the multivariate synthesis operator $T$ on $L^q((0, 1)^n)$, showing that the
  neural-network sawtooth system $\mathcal{R}_n$ is a Pringsheim Schauder basis of $L^q((0, 1)^n)$
  for all $1 < q < \infty$ (`thm_Rn`), together with the classical sequential Schauder basis for
  $\mathcal{R}_1$ in $L^q(0, 1)$ (`isSchauderSeq_r1Seq`).
- Sharp dimension-free Riesz basis bounds for $\mathcal{R}_n$ in $L^2((0, 1)^n)$ (`thm_Riesz_n`)
  and $\mathcal{R}_1$ in $L^2(0, 1)$ (`isRieszBasis_r1Family`) with lower Riesz constant
  `rieszLowerConst` ($> 0.5787$) and upper Riesz constant $3 / 2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_23179

/-! ### 1. Periodic Dilations, Synthesis Operator $T$, and the $\mathcal{R}_n$ Schauder Basis -/

section RnSchauderBasis

private local instance instFactZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The $1$-periodic integer dilation $t \mapsto \{m t\}$ on $(0, 1)$ for $m \in \mathbb{N}^+$. -/
def fractMul1D (m : ℕ+) (t : ℝ) : ℝ := Int.fract ((m : ℝ) * t)

/-- Definitional expansion of `fractMul1D`. -/
theorem fractMul1D_def (m : ℕ+) : fractMul1D m = fun t : ℝ ↦ Int.fract ((m : ℝ) * t) := by rfl

/-- Pointwise evaluation of `fractMul1D`. -/
@[simp, grind =]
theorem fractMul1D_apply (m : ℕ+) (t : ℝ) : fractMul1D m t = Int.fract ((m : ℝ) * t) := by rfl

/-- The reflected $1$-periodic integer dilation $t \mapsto \{m(1 - t)\}$ on $(0, 1)$. -/
def fractReflectMul1D (m : ℕ+) (t : ℝ) : ℝ := Int.fract ((m : ℝ) * (1 - t))

/-- Definitional expansion of `fractReflectMul1D`. -/
theorem fractReflectMul1D_def (m : ℕ+) :
    fractReflectMul1D m = fun t : ℝ ↦ Int.fract ((m : ℝ) * (1 - t)) := by rfl

/-- Pointwise evaluation of `fractReflectMul1D`. -/
@[simp, grind =]
theorem fractReflectMul1D_apply (m : ℕ+) (t : ℝ) :
    fractReflectMul1D m t = Int.fract ((m : ℝ) * (1 - t)) := by rfl

private lemma volume_preimage_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    volume ((fun t : ℝ ↦ a * t + b) ⁻¹' E) = ENNReal.ofReal |a⁻¹| * volume E := by
  have hm_shift : MeasurableSet ((fun y : ℝ ↦ y + b) ⁻¹' E) := (measurable_id.add_const b) hE
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ ((fun y : ℝ ↦ y + b) ⁻¹' E))
    (Real.map_volume_mul_left ha)
  rw [Measure.map_apply (by fun_prop) hm_shift] at hmap
  simp only [smul_apply, smul_eq_mul] at hmap
  exact hmap.trans (by rw [measure_preimage_add_right])

/-- For every $m \in \mathbb{N}^+$, $t \mapsto \{m t\}$ preserves `unitIooMeasure`. -/
theorem measurePreserving_fractMul1D (m : ℕ+) :
    MeasurePreserving (fractMul1D m) unitIooMeasure unitIooMeasure := by
  have hφ_meas : Measurable (fractMul1D m) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  refine ⟨hφ_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs, unitIooMeasure_def,
    Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let J : ℕ → Set ℝ := fun k ↦ Ioo ((k : ℝ) / (m : ℝ)) (((k : ℝ) + 1) / (m : ℝ))
  let U : Set ℝ := ⋃ k ∈ Finset.range (m : ℕ), J k
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    simp only [U, mem_iUnion, Finset.mem_range] at ht
    obtain ⟨k, hk, htJ⟩ := ht
    exact ⟨(div_nonneg (Nat.cast_nonneg k) hm_pos.le).trans_lt htJ.1,
      htJ.2.trans_le ((div_le_one hm_pos).mpr (by exact_mod_cast hk))⟩
  have hdiff_sub : Ioo (0 : ℝ) 1 \ U ⊆
      ((Finset.range ((m : ℕ) + 1)).image fun k : ℕ ↦ (k : ℝ) / (m : ℝ)) := by
    intro t ⟨htI, htU⟩
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
    let k : ℕ := ⌊(m : ℝ) * t⌋.toNat
    have hfl_nn : 0 ≤ ⌊(m : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_pos hm_pos htI.1).le
    have hfl_lt : ⌊(m : ℝ) * t⌋ < (m : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast (by simpa using mul_lt_mul_of_pos_left htI.2 hm_pos))
    have hk_lt_m : k < (m : ℕ) := by simp only [k]; omega
    have hk_cast : (k : ℝ) = (⌊(m : ℝ) * t⌋ : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hfl_nn : (k : ℤ) = ⌊(m : ℝ) * t⌋)
    have hk_le_mt : (k : ℝ) ≤ (m : ℝ) * t := hk_cast ▸ Int.floor_le _
    have hmt_lt_succ : (m : ℝ) * t < (k : ℝ) + 1 := hk_cast ▸ Int.lt_floor_add_one _
    rcases hk_le_mt.eq_or_lt with heq | hgt
    · exact ⟨k, by omega, by rw [heq, mul_div_cancel_left₀ _ hm_ne]⟩
    · exact (htU <| by simp only [U, mem_iUnion, Finset.mem_range]; exact ⟨k, hk_lt_m,
        (div_lt_iff₀ hm_pos).mpr (by linarith), (lt_div_iff₀ hm_pos).mpr (by linarith)⟩).elim
  have hdiff_zero : volume ((fractMul1D m ⁻¹' s ∩ Ioo (0 : ℝ) 1) \
      (fractMul1D m ⁻¹' s ∩ U)) = 0 :=
    measure_mono_null (fun _ ⟨ht1, ht2⟩ ↦ hdiff_sub ⟨ht1.2, fun h ↦ ht2 ⟨ht1.1, h⟩⟩)
      ((Finset.finite_toSet _).measure_zero volume)
  have hunion_eq : volume (fractMul1D m ⁻¹' s ∩ Ioo (0 : ℝ) 1) =
      volume (fractMul1D m ⁻¹' s ∩ U) :=
    (measure_eq_measure_of_null_sdiff (inter_subset_inter_right _ hU_sub) hdiff_zero).symm
  have hdisj : (Finset.range (m : ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ fractMul1D m ⁻¹' s ∩ J k) :=
    fun i _ j _ hij ↦ Disjoint.mono inter_subset_right inter_subset_right <|
      Set.disjoint_left.mpr fun t hti htj ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · linarith [hti.2, htj.1, div_le_div_of_nonneg_right
            (show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast hlt) hm_pos.le]
        · exact hij rfl
        · linarith [htj.2, hti.1, div_le_div_of_nonneg_right
            (show (j : ℝ) + 1 ≤ (i : ℝ) by exact_mod_cast hgt) hm_pos.le]
  rw [hunion_eq, show fractMul1D m ⁻¹' s ∩ U =
      ⋃ k ∈ Finset.range (m : ℕ), (fractMul1D m ⁻¹' s ∩ J k) by simp only [U, inter_iUnion],
    measure_biUnion_finset hdisj fun k _ ↦ (hφ_meas hs).inter measurableSet_Ioo]
  have hpiece : ∀ k ∈ Finset.range (m : ℕ),
      volume (fractMul1D m ⁻¹' s ∩ J k) =
        ENNReal.ofReal (m : ℝ)⁻¹ * volume (s ∩ Ioo (0 : ℝ) 1) := by
    intro k _
    have hb (t : ℝ) : t ∈ J k ↔ (m : ℝ) * t + -(k : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      simp only [J, mem_Ioo, div_lt_iff₀ hm_pos, lt_div_iff₀ hm_pos]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hfl {t : ℝ} (htJ : t ∈ J k) : fractMul1D m t = (m : ℝ) * t + -(k : ℝ) := by
      have hmt := (hb t).mp htJ
      have hfloor : ⌊(m : ℝ) * t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hmt.1], by push_cast; linarith [hmt.2]⟩
      rw [fractMul1D_apply, Int.fract, hfloor]; push_cast; ring
    have hset_eq : fractMul1D m ⁻¹' s ∩ J k =
        (fun t : ℝ ↦ (m : ℝ) * t + -(k : ℝ)) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
      ext t; simp only [mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨hts, htJ⟩ ↦ ⟨hfl htJ ▸ hts, (hb t).mp htJ⟩, fun ⟨hts, htB⟩ ↦ ?_⟩
      have htJ := (hb t).mpr htB; exact ⟨(hfl htJ).symm ▸ hts, htJ⟩
    rw [hset_eq, volume_preimage_affine hm_ne (-(k : ℝ)) (hs.inter measurableSet_Ioo),
      abs_of_pos (inv_pos.mpr hm_pos)]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm_ne,
    ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_one_sub :
    MeasurePreserving (fun t : ℝ ↦ 1 - t) unitIooMeasure unitIooMeasure := by
  have hm : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, unitIooMeasure_def, Measure.restrict_apply (hm hs),
    Measure.restrict_apply hs]
  have hset : (fun t : ℝ ↦ 1 - t) ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
      (fun t : ℝ ↦ (-1 : ℝ) * t + 1) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo, neg_one_mul]
    exact ⟨fun ⟨hts, ht⟩ ↦ ⟨by simpa [sub_eq_neg_add] using hts, by linarith, by linarith⟩,
      fun ⟨hts, ht⟩ ↦ ⟨by simpa [sub_eq_neg_add] using hts, by linarith, by linarith⟩⟩
  rw [hset, volume_preimage_affine (by norm_num) 1 (hs.inter measurableSet_Ioo)]; norm_num

/-- For every $m \in \mathbb{N}^+$, $t \mapsto \{m(1 - t)\}$ preserves `unitIooMeasure`. -/
theorem measurePreserving_fractReflectMul1D (m : ℕ+) :
    MeasurePreserving (fractReflectMul1D m) unitIooMeasure unitIooMeasure :=
  (measurePreserving_fractMul1D m).comp measurePreserving_one_sub

private def mvFractMul (n : ℕ) (m : ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ fractMul1D m (x i)

private def mvFractReflectMul (n : ℕ) (m : ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ fractReflectMul1D m (x i)

private lemma measurePreserving_mvFractMul (n : ℕ) (m : ℕ+) :
    MeasurePreserving (mvFractMul n m) (mvMeasure n) (mvMeasure n) :=
  ((SpectralBarron.measurePreserving_ofLp_unitOpenCube n).symm.comp
    (measurePreserving_pi _ _ fun _ ↦ measurePreserving_fractMul1D m)).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube n)

private lemma measurePreserving_mvFractReflectMul (n : ℕ) (m : ℕ+) :
    MeasurePreserving (mvFractReflectMul n m) (mvMeasure n) (mvMeasure n) :=
  ((SpectralBarron.measurePreserving_ofLp_unitOpenCube n).symm.comp
    (measurePreserving_pi _ _ fun _ ↦ measurePreserving_fractReflectMul1D m)).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube n)

/-- Coordinatewise $1$-periodic dilation isometry $g \mapsto g(\{m \cdot\})$ on
$L^q((0, 1)^n)$. -/
def mvPerDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+) :
    Lp ℝ q (mvMeasure n) →ₗᵢ[ℝ] Lp ℝ q (mvMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (mvFractMul n m) (measurePreserving_mvFractMul n m)

/-- Almost-everywhere representative of `mvPerDilate q n m g`. -/
theorem coeFn_mvPerDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+)
    (g : Lp ℝ q (mvMeasure n)) :
    ⇑(mvPerDilate q n m g) =ᵐ[mvMeasure n]
      fun x ↦ g (WithLp.toLp 2 fun i ↦ fractMul1D m (x i)) := by
  change ⇑(Lp.compMeasurePreservingₗᵢ ℝ (mvFractMul n m)
    (measurePreserving_mvFractMul n m) g) =ᵐ[_] _
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving g (measurePreserving_mvFractMul n m)

/-- At $m = 1$, `mvPerDilate q n 1` is the identity isometry on $L^q((0, 1)^n)$. -/
theorem mvPerDilate_one (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    mvPerDilate q n 1 = LinearIsometry.id := by
  ext g : 1; refine Lp.ext ?_
  filter_upwards [coeFn_mvPerDilate q n 1 g,
    ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube n).measurableSet] with x hx hxCube
  have hpt : (WithLp.toLp 2 fun i ↦ fractMul1D 1 (x i)) = x := by
    ext i; have hxi := (SpectralBarron.mem_unitOpenCube_iff.mp hxCube) i
    simp [fractMul1D_apply, Int.fract_eq_self.mpr ⟨hxi.1.le, hxi.2⟩]
  rw [hx, hpt, LinearIsometry.id_apply]

/-- Simp evaluation of `mvPerDilate q n 1`. -/
@[simp]
theorem mvPerDilate_one_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (g : Lp ℝ q (mvMeasure n)) :
    mvPerDilate q n 1 g = g := by rw [mvPerDilate_one, LinearIsometry.id_apply]

/-- Coordinatewise reflected $1$-periodic dilation isometry $g \mapsto g(\{m(1 - \cdot)\})$ on
$L^q((0, 1)^n)$. -/
def mvPerReflectDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+) :
    Lp ℝ q (mvMeasure n) →ₗᵢ[ℝ] Lp ℝ q (mvMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (mvFractReflectMul n m) (measurePreserving_mvFractReflectMul n m)

/-- Almost-everywhere representative of `mvPerReflectDilate q n m g`. -/
theorem coeFn_mvPerReflectDilate (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+)
    (g : Lp ℝ q (mvMeasure n)) :
    ⇑(mvPerReflectDilate q n m g) =ᵐ[mvMeasure n]
      fun x ↦ g (WithLp.toLp 2 fun i ↦ fractReflectMul1D m (x i)) := by
  change ⇑(Lp.compMeasurePreservingₗᵢ ℝ (mvFractReflectMul n m)
    (measurePreserving_mvFractReflectMul n m) g) =ᵐ[_] _
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving g (measurePreserving_mvFractReflectMul n m)

private lemma mvPerDilate_oneLpMV (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+) :
    mvPerDilate q n m (oneLpMV q n) = oneLpMV q n := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerDilate q n m (oneLpMV q n),
    (measurePreserving_mvFractMul n m).quasiMeasurePreserving.ae_eq_comp (coeFn_oneLpMV q n),
    coeFn_oneLpMV q n] with x h1 h2 h3
  dsimp only [Function.comp_apply, mvFractMul] at h2; rw [h1, h2, h3]

private lemma mvPerReflectDilate_oneLpMV (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (m : ℕ+) :
    mvPerReflectDilate q n m (oneLpMV q n) = oneLpMV q n := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerReflectDilate q n m (oneLpMV q n),
    (measurePreserving_mvFractReflectMul n m).quasiMeasurePreserving.ae_eq_comp
      (coeFn_oneLpMV q n), coeFn_oneLpMV q n] with x h1 h2 h3
  dsimp only [Function.comp_apply, mvFractReflectMul] at h2; rw [h1, h2, h3]

private lemma zDot_mvFractMul {n : ℕ} (k : Fin n → ℤ) (m : ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (k i : ℝ) * (mvFractMul n m x) i) =
      (∑ i : Fin n, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((-∑ i : Fin n, k i * ⌊(m : ℝ) * x i⌋ : ℤ) : ℝ) := by
  push_cast; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mvFractMul, PiLp.toLp_apply, fractMul1D_apply, Int.fract]; ring

private lemma zDot_mvFractReflectMul {n : ℕ} (k : Fin n → ℤ) (m : ℕ+)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (k i : ℝ) * (mvFractReflectMul n m x) i) =
      -(∑ i : Fin n, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((∑ i : Fin n, k i * ((m : ℤ) - ⌊(m : ℝ) * (1 - x i)⌋) : ℤ) : ℝ) := by
  push_cast; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mvFractReflectMul, PiLp.toLp_apply, fractReflectMul1D_apply, Int.fract]; ring

private lemma mvPerDilate_mvInnerCosLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : ℕ+)
    (k : Fin n → ℤ) :
    mvPerDilate q n m (mvInnerCosLp q k) = mvInnerCosLp q (fun i ↦ (m : ℤ) * k i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerDilate q n m (mvInnerCosLp q k),
    (measurePreserving_mvFractMul n m).quasiMeasurePreserving.ae_eq_comp (coeFn_mvInnerCosLp q k),
    coeFn_mvInnerCosLp q (fun i ↦ (m : ℤ) * k i)] with x h1 h2 h3
  dsimp only [Function.comp_apply, mvFractMul] at h2
  rw [h1, h2, h3, mvInnerCos_apply, mvInnerCos_apply]
  change Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ i, (k i : ℝ) * (mvFractMul n m x) i) = _
  rw [zDot_mvFractMul]; congr 1
  rw [show 2 * Real.pi * ((∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((-∑ i, k i * ⌊(m : ℝ) * x i⌋ : ℤ) : ℝ)) =
      2 * Real.pi * (∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((-∑ i, k i * ⌊(m : ℝ) * x i⌋ : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma mvPerReflectDilate_mvInnerCosLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : ℕ+)
    (k : Fin n → ℤ) :
    mvPerReflectDilate q n m (mvInnerCosLp q k) = mvInnerCosLp q (fun i ↦ (m : ℤ) * k i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerReflectDilate q n m (mvInnerCosLp q k),
    (measurePreserving_mvFractReflectMul n m).quasiMeasurePreserving.ae_eq_comp
      (coeFn_mvInnerCosLp q k),
    coeFn_mvInnerCosLp q (fun i ↦ (m : ℤ) * k i)] with x h1 h2 h3
  dsimp only [Function.comp_apply, mvFractReflectMul] at h2
  rw [h1, h2, h3, mvInnerCos_apply, mvInnerCos_apply]
  change Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ i, (k i : ℝ) * (mvFractReflectMul n m x) i) = _
  rw [zDot_mvFractReflectMul]; congr 1
  rw [show 2 * Real.pi * (-(∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((∑ i, k i * ((m : ℤ) - ⌊(m : ℝ) * (1 - x i)⌋) : ℤ) : ℝ)) =
      -(2 * Real.pi * (∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i)) +
        ((∑ i, k i * ((m : ℤ) - ⌊(m : ℝ) * (1 - x i)⌋) : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma mvPerDilate_mvInnerSinLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : ℕ+)
    (k : Fin n → ℤ) :
    mvPerDilate q n m (mvInnerSinLp q k) = mvInnerSinLp q (fun i ↦ (m : ℤ) * k i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerDilate q n m (mvInnerSinLp q k),
    (measurePreserving_mvFractMul n m).quasiMeasurePreserving.ae_eq_comp (coeFn_mvInnerSinLp q k),
    coeFn_mvInnerSinLp q (fun i ↦ (m : ℤ) * k i)] with x h1 h2 h3
  dsimp only [Function.comp_apply, mvFractMul] at h2
  rw [h1, h2, h3, mvInnerSin_apply, mvInnerSin_apply]
  change Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ i, (k i : ℝ) * (mvFractMul n m x) i) = _
  rw [zDot_mvFractMul]; congr 1
  rw [show 2 * Real.pi * ((∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((-∑ i, k i * ⌊(m : ℝ) * x i⌋ : ℤ) : ℝ)) =
      2 * Real.pi * (∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((-∑ i, k i * ⌊(m : ℝ) * x i⌋ : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

private lemma mvPerReflectDilate_mvInnerSinLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (m : ℕ+)
    (k : Fin n → ℤ) :
    mvPerReflectDilate q n m (mvInnerSinLp q k) = -mvInnerSinLp q (fun i ↦ (m : ℤ) * k i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mvPerReflectDilate q n m (mvInnerSinLp q k),
    (measurePreserving_mvFractReflectMul n m).quasiMeasurePreserving.ae_eq_comp
      (coeFn_mvInnerSinLp q k),
    Lp.coeFn_neg (mvInnerSinLp q (fun i ↦ (m : ℤ) * k i)),
    coeFn_mvInnerSinLp q (fun i ↦ (m : ℤ) * k i)] with x h1 h2 hneg h3
  dsimp only [Function.comp_apply, mvFractReflectMul] at h2
  rw [h1, h2, hneg, Pi.neg_apply, h3, mvInnerSin_apply, mvInnerSin_apply]
  change Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ i, (k i : ℝ) * (mvFractReflectMul n m x) i) = _
  rw [zDot_mvFractReflectMul,
    show 2 * Real.pi * (-(∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i) +
        ((∑ i, k i * ((m : ℤ) - ⌊(m : ℝ) * (1 - x i)⌋) : ℤ) : ℝ)) =
      -(2 * Real.pi * (∑ i, (((m : ℤ) * k i : ℤ) : ℝ) * x i)) +
        ((∑ i, k i * ((m : ℤ) - ⌊(m : ℝ) * (1 - x i)⌋) : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg, mul_neg]

private lemma summable_inv_four_mul_add_one_sq :
    Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹) :=
  (hasSum_inv_odd_sq.summable.comp_injective
    fun a b (h : 2 * a = 2 * b) ↦ by omega).congr fun j ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring

private lemma summable_inv_four_mul_add_three_sq :
    Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 3) ^ 2)⁻¹) :=
  (hasSum_inv_odd_sq.summable.comp_injective
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega).congr fun j ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring

private lemma tsum_inv_four_add_one_add_three :
    (∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹) + (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹) =
      Real.pi ^ 2 / 8 := by
  have heven : HasSum (fun j : ℕ ↦ (1 : ℝ) / (2 * ((2 * j : ℕ) : ℝ) + 1) ^ 2)
      (∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹) :=
    summable_inv_four_mul_add_one_sq.hasSum.congr_fun fun j ↦ by push_cast; ring
  have hodd : HasSum (fun j : ℕ ↦ (1 : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2)
      (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹) :=
    summable_inv_four_mul_add_three_sq.hasSum.congr_fun fun j ↦ by push_cast; ring
  exact (HasSum.even_add_odd heven hodd).unique hasSum_inv_odd_sq

private lemma summable_norm_smul_isometry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (U : ℕ → X →ₗᵢ[ℝ] X) :
    Summable (fun j : ℕ ↦ ‖w j • (U j).toContinuousLinearMap‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn j)]
      exact mul_le_of_le_one_right (hw_nn j) (U j).norm_toContinuousLinearMap_le) hw_sum

private lemma norm_tsum_smul_isometry_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (U : ℕ → X →ₗᵢ[ℝ] X) :
    ‖∑' j : ℕ, w j • (U j).toContinuousLinearMap‖ ≤ ∑' j : ℕ, w j :=
  (norm_tsum_le_tsum_norm (summable_norm_smul_isometry hw_nn hw_sum U)).trans <|
    Summable.tsum_le_tsum (fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn j)]
      exact mul_le_of_le_one_right (hw_nn j) (U j).norm_toContinuousLinearMap_le)
      (summable_norm_smul_isometry hw_nn hw_sum U) hw_sum

/-- The multivariate periodic-dilation synthesis operator $T$ on $L^q((0, 1)^n)$, splitting odd
frequencies into $4j+1$ (direct dilation) and $4j+3$ (reflected dilation). -/
def rnRawTransferOp (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) :=
  (8 / Real.pi ^ 2) •
      (∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
        (mvPerDilate q n (4 * j).succPNat).toContinuousLinearMap) +
    (8 / Real.pi ^ 2) •
      (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
        (mvPerReflectDilate q n (4 * j + 2).succPNat).toContinuousLinearMap)

/-- Definitional expansion of `rnRawTransferOp`. -/
theorem rnRawTransferOp_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    rnRawTransferOp q n =
      (8 / Real.pi ^ 2) •
          (∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
            (mvPerDilate q n (4 * j).succPNat).toContinuousLinearMap) +
        (8 / Real.pi ^ 2) •
          (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
            (mvPerReflectDilate q n (4 * j + 2).succPNat).toContinuousLinearMap) := by rfl

/-- Contraction bound $\|T\|_{L^q \to L^q} \le 1$. -/
theorem norm_rnRawTransferOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ‖rnRawTransferOp q n‖ ≤ 1 := by
  rw [rnRawTransferOp_def]
  have hc_pos : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  have h1 := norm_tsum_smul_isometry_le (fun j ↦ by positivity)
    summable_inv_four_mul_add_one_sq (fun j ↦ mvPerDilate q n (4 * j).succPNat)
  have h3 := norm_tsum_smul_isometry_le (fun j ↦ by positivity)
    summable_inv_four_mul_add_three_sq (fun j ↦ mvPerReflectDilate q n (4 * j + 2).succPNat)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  calc (8 / Real.pi ^ 2) * ‖∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
          (mvPerDilate q n (4 * j).succPNat).toContinuousLinearMap‖ +
        (8 / Real.pi ^ 2) * ‖∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
          (mvPerReflectDilate q n (4 * j + 2).succPNat).toContinuousLinearMap‖
      ≤ (8 / Real.pi ^ 2) * ((∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹) +
          (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hc_pos.le,
          mul_le_mul_of_nonneg_left h3 hc_pos.le]
    _ = 1 := by rw [tsum_inv_four_add_one_add_three]; field_simp [Real.pi_ne_zero]

private lemma rnRawTransferOp_apply_eq_tsum (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ)
    (g : Lp ℝ q (mvMeasure n)) :
    rnRawTransferOp q n g =
      (8 / Real.pi ^ 2) •
          (∑' j : ℕ, ((4 * (j : ℝ) + 1) ^ 2)⁻¹ • mvPerDilate q n (4 * j).succPNat g) +
        (8 / Real.pi ^ 2) •
          (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
            mvPerReflectDilate q n (4 * j + 2).succPNat g) := by
  have hs1 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
      (mvPerDilate q n (4 * j).succPNat).toContinuousLinearMap) :=
    .of_norm (summable_norm_smul_isometry (fun _ ↦ by positivity)
      summable_inv_four_mul_add_one_sq _)
  have hs3 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
      (mvPerReflectDilate q n (4 * j + 2).succPNat).toContinuousLinearMap) :=
    .of_norm (summable_norm_smul_isometry (fun _ ↦ by positivity)
      summable_inv_four_mul_add_three_sq _)
  rw [rnRawTransferOp_def, add_apply, smul_apply, smul_apply]
  have hev1 := ((ContinuousLinearMap.apply ℝ (Lp ℝ q (mvMeasure n)) g).hasSum hs1.hasSum).tsum_eq
  have hev3 := ((ContinuousLinearMap.apply ℝ (Lp ℝ q (mvMeasure n)) g).hasSum hs3.hasSum).tsum_eq
  dsimp only [ContinuousLinearMap.apply_apply] at hev1 hev3
  simp_rw [smul_apply, LinearIsometry.coe_toContinuousLinearMap] at hev1 hev3
  rw [hev1, hev3]

/-- The synthesis operator $T$ fixes the constant function $1 \in L^q((0, 1)^n)$. -/
theorem rnRawTransferOp_oneLpMV (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    rnRawTransferOp q n (oneLpMV q n) = oneLpMV q n := by
  rw [rnRawTransferOp_apply_eq_tsum]
  simp_rw [mvPerDilate_oneLpMV, mvPerReflectDilate_oneLpMV]
  rw [(summable_inv_four_mul_add_one_sq.hasSum.smul_const (oneLpMV q n)).tsum_eq,
    (summable_inv_four_mul_add_three_sq.hasSum.smul_const (oneLpMV q n)).tsum_eq,
    smul_smul, smul_smul, ← add_smul, ← mul_add, tsum_inv_four_add_one_add_three,
    show (8 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) = (1 : ℝ) by field_simp [Real.pi_ne_zero],
    one_smul]

private lemma measureUnivNNReal_mvMeasure (n : ℕ) :
    (measureUnivNNReal (mvMeasure n) : ℝ) = 1 := by
  simp [measureUnivNNReal]

private lemma coeFn_finset_sum_mvMeasure_toLp (q : ℝ≥0∞) {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, Continuous (u m)) (s : Finset ℕ) :
    ⇑(∑ m ∈ s, memLp_toLp_mvMeasure q (u m) (hu m)) =ᵐ[mvMeasure n]
      fun x ↦ ∑ m ∈ s, u m x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ q (mvMeasure n)).trans (Eventually.of_forall fun _ ↦ by simp)
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    filter_upwards [Lp.coeFn_add (memLp_toLp_mvMeasure q (u m) (hu m))
        (∑ r ∈ s, memLp_toLp_mvMeasure q (u r) (hu r)),
      coeFn_memLp_toLp_mvMeasure q (u m) (hu m), ih] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hm]

private lemma hasSum_mvMeasure_toLp_of_pointwise (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, Continuous (u m))
    {M : ℕ → ℝ} (hM_sum : Summable M) (hM_nn : ∀ m, 0 ≤ M m)
    (hbd : ∀ m x, |u m x| ≤ M m)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F)
    (hpt : ∀ x, HasSum (fun m ↦ u m x) (F x)) :
    HasSum (fun m ↦ memLp_toLp_mvMeasure q (u m) (hu m))
      (memLp_toLp_mvMeasure q F hF) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have htail : Tendsto (fun s : Finset ℕ ↦ ∑' m : {x : ℕ // x ∉ s}, M m.1) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hM_sum.hasSum).congr fun s ↦ ?_
    let e : (↑((s : Set ℕ)ᶜ) : Type) ≃ {x : ℕ // x ∉ s} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    have hts : (∑ m ∈ s, M m) + ∑' m : {x : ℕ // x ∉ s}, M m.1 = ∑' m : ℕ, M m := by
      rw [← e.tsum_eq (fun m : {x : ℕ // x ∉ s} ↦ M m.1)]; exact hM_sum.sum_add_tsum_compl
    have hnn : 0 ≤ ∑' m : {x : ℕ // x ∉ s}, M m.1 := tsum_nonneg fun m ↦ hM_nn m.1
    rw [Real.norm_eq_abs, show (∑ m ∈ s, M m) - ∑' m, M m = -(∑' m : {x : ℕ // x ∉ s}, M m.1) by
      linarith, abs_neg, abs_of_nonneg hnn]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) htail
  have hsub_M : Summable (fun m : {x : ℕ // x ∉ s} ↦ M m.1) :=
    hM_sum.comp_injective Subtype.val_injective
  have hC_nn : 0 ≤ ∑' m : {x : ℕ // x ∉ s}, M m.1 := tsum_nonneg fun m ↦ hM_nn m.1
  have hae : ∀ᵐ x ∂mvMeasure n,
      ‖((∑ m ∈ s, memLp_toLp_mvMeasure q (u m) (hu m)) -
          memLp_toLp_mvMeasure q F hF) x‖ ≤ ∑' m : {x : ℕ // x ∉ s}, M m.1 := by
    filter_upwards [Lp.coeFn_sub (∑ m ∈ s, memLp_toLp_mvMeasure q (u m) (hu m))
        (memLp_toLp_mvMeasure q F hF),
      coeFn_finset_sum_mvMeasure_toLp q hu s,
      coeFn_memLp_toLp_mvMeasure q F hF] with x hsub hsum hFx
    rw [hsub, Pi.sub_apply, hsum, hFx]
    let e : (↑((s : Set ℕ)ᶜ) : Type) ≃ {x : ℕ // x ∉ s} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    have hts : (∑ m ∈ s, u m x) + ∑' m : {y : ℕ // y ∉ s}, u m.1 x = F x := by
      rw [← e.tsum_eq (fun m : {y : ℕ // y ∉ s} ↦ u m.1 x)]
      exact (hpt x).summable.sum_add_tsum_compl.trans (hpt x).tsum_eq
    rw [show (∑ m ∈ s, u m x) - F x = -(∑' m : {y : ℕ // y ∉ s}, u m.1 x) by linarith, norm_neg]
    have hbd' (m : {y : ℕ // y ∉ s}) : ‖u m.1 x‖ ≤ M m.1 := by rw [Real.norm_eq_abs]; exact hbd _ _
    have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd' hsub_M
    exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hbd' hns hsub_M)
  simpa [measureUnivNNReal_mvMeasure n] using Lp.norm_le_of_ae_bound hC_nn hae

private lemma smul_memLp_toLp_mvMeasure (q : ℝ≥0∞) {n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) :
    c • memLp_toLp_mvMeasure q f hf =
      memLp_toLp_mvMeasure q (fun x ↦ c * f x) (continuous_const.mul hf) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (memLp_toLp_mvMeasure q f hf),
    coeFn_memLp_toLp_mvMeasure q f hf,
    coeFn_memLp_toLp_mvMeasure q (fun x ↦ c * f x) (continuous_const.mul hf)] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]

/-- Action of $T$ on cosine modes: $T(\sqrt{2}\cos(2\pi \mathbf{k}\cdot x)) =
\sqrt{2}\,\mathcal{C}_{\mathbf{k}}$. -/
theorem rnRawTransferOp_mvInnerCosLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    rnRawTransferOp q n (mvInnerCosLp q k) = Real.sqrt 2 • mvCalCLp q k := by
  let cTerm : ℕ → Lp ℝ q (mvMeasure n) := fun m ↦
    ((8 / Real.pi ^ 2) * (1 / (2 * (m : ℝ) + 1) ^ 2)) •
      mvInnerCosLp q (fun i ↦ ((2 * m + 1 : ℕ) : ℤ) * k i)
  have hhasSum : HasSum cTerm (Real.sqrt 2 • mvCalCLp q k) := by
    have hconv := hasSum_mvMeasure_toLp_of_pointwise q
      (u := fun m x ↦ ((8 / Real.pi ^ 2) * (1 / (2 * (m : ℝ) + 1) ^ 2)) *
        mvInnerCos (fun i ↦ ((2 * m + 1 : ℕ) : ℤ) * k i) x)
      (fun m ↦ continuous_const.mul (continuous_mvInnerCos _))
      (M := fun m ↦ (8 * Real.sqrt 2 / Real.pi ^ 2) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2))
      (hasSum_inv_odd_sq.summable.mul_left _) (fun _ ↦ by positivity)
      (fun m x ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc (8 / Real.pi ^ 2 * (1 / (2 * (m : ℝ) + 1) ^ 2)) * |mvInnerCos _ x|
            ≤ (8 / Real.pi ^ 2 * (1 / (2 * (m : ℝ) + 1) ^ 2)) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left (abs_mvInnerCos_le_sqrt_two _ x) (by positivity)
          _ = (8 * Real.sqrt 2 / Real.pi ^ 2) * (1 / (2 * (m : ℝ) + 1) ^ 2) := by ring)
      (F := fun x ↦ Real.sqrt 2 * mvCalC k x) (continuous_const.mul (continuous_mvCalC k))
      (fun x ↦ by
        refine (mvCalC_apply k x ▸
          (hasSum_calC_cos2Pi (∑ i, (k i : ℝ) * x i)).mul_left (Real.sqrt 2)).congr_fun fun m ↦ ?_
        rw [mvInnerCos_apply]
        have hdot : (2 * Real.pi * ∑ i : Fin n, (((2 * m + 1 : ℕ) : ℤ) * k i : ℝ) * x i) =
            2 * Real.pi * (2 * (m : ℝ) + 1) * (∑ i : Fin n, (k i : ℝ) * x i) := by
          push_cast; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        push_cast at hdot ⊢; rw [hdot]; ring)
    rw [mvCalCLp_def, smul_memLp_toLp_mvMeasure]
    exact hconv.congr_fun fun m ↦ by simp only [cTerm, mvInnerCosLp_def, smul_memLp_toLp_mvMeasure]
  have heven : Summable (fun j : ℕ ↦ cTerm (2 * j)) :=
    hhasSum.summable.comp_injective fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hodd : Summable (fun j : ℕ ↦ cTerm (2 * j + 1)) :=
    hhasSum.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hsplit := (HasSum.even_add_odd heven.hasSum hodd.hasSum).unique hhasSum
  rw [rnRawTransferOp_apply_eq_tsum, ← hsplit]
  have hs1 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
      mvPerDilate q n (4 * j).succPNat (mvInnerCosLp q k)) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_one_sq.mul_right ‖mvInnerCosLp q k‖)
      fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), (mvPerDilate q n _).norm_map]
  have hs3 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
      mvPerReflectDilate q n (4 * j + 2).succPNat (mvInnerCosLp q k)) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_three_sq.mul_right ‖mvInnerCosLp q k‖)
      fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          (mvPerReflectDilate q n _).norm_map]
  rw [← hs1.tsum_const_smul (8 / Real.pi ^ 2), ← hs3.tsum_const_smul (8 / Real.pi ^ 2)]
  congr 1
  · refine tsum_congr fun j ↦ ?_
    rw [smul_smul, mvPerDilate_mvInnerCosLp]
    dsimp only [cTerm]
    congr 1
    · push_cast; ring
    · congr 1; funext i; simp only [Nat.succPNat_coe]; push_cast; ring
  · refine tsum_congr fun j ↦ ?_
    rw [smul_smul, mvPerReflectDilate_mvInnerCosLp]
    dsimp only [cTerm]
    congr 1
    · push_cast; ring
    · congr 1; funext i; simp only [Nat.succPNat_coe]; push_cast; ring

/-- Action of $T$ on sine modes: $T(\sqrt{2}\sin(2\pi \mathbf{k}\cdot x)) =
\sqrt{2}\,\mathcal{S}_{\mathbf{k}}$. -/
theorem rnRawTransferOp_mvInnerSinLp (q : ℝ≥0∞) [Fact (1 ≤ q)] {n : ℕ} (k : Fin n → ℤ) :
    rnRawTransferOp q n (mvInnerSinLp q k) = Real.sqrt 2 • mvCalSLp q k := by
  let sTerm : ℕ → Lp ℝ q (mvMeasure n) := fun m ↦
    ((8 / Real.pi ^ 2) * ((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2)) •
      mvInnerSinLp q (fun i ↦ ((2 * m + 1 : ℕ) : ℤ) * k i)
  have hhasSum : HasSum sTerm (Real.sqrt 2 • mvCalSLp q k) := by
    have hconv := hasSum_mvMeasure_toLp_of_pointwise q
      (u := fun m x ↦ ((8 / Real.pi ^ 2) * ((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2)) *
        mvInnerSin (fun i ↦ ((2 * m + 1 : ℕ) : ℤ) * k i) x)
      (fun m ↦ continuous_const.mul (continuous_mvInnerSin _))
      (M := fun m ↦ (8 * Real.sqrt 2 / Real.pi ^ 2) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2))
      (hasSum_inv_odd_sq.summable.mul_left _) (fun _ ↦ by positivity)
      (fun m x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / Real.pi ^ 2),
          abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2)]
        calc (8 / Real.pi ^ 2 * (1 / (2 * (m : ℝ) + 1) ^ 2)) * |mvInnerSin _ x|
            ≤ (8 / Real.pi ^ 2 * (1 / (2 * (m : ℝ) + 1) ^ 2)) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left (abs_mvInnerSin_le_sqrt_two _ x) (by positivity)
          _ = (8 * Real.sqrt 2 / Real.pi ^ 2) * (1 / (2 * (m : ℝ) + 1) ^ 2) := by ring)
      (F := fun x ↦ Real.sqrt 2 * mvCalS k x) (continuous_const.mul (continuous_mvCalS k))
      (fun x ↦ by
        refine (mvCalS_apply k x ▸
          (hasSum_calS_sin2Pi (∑ i, (k i : ℝ) * x i)).mul_left (Real.sqrt 2)).congr_fun fun m ↦ ?_
        rw [mvInnerSin_apply]
        have hdot : (2 * Real.pi * ∑ i : Fin n, (((2 * m + 1 : ℕ) : ℤ) * k i : ℝ) * x i) =
            2 * Real.pi * (2 * (m : ℝ) + 1) * (∑ i : Fin n, (k i : ℝ) * x i) := by
          push_cast; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        push_cast at hdot ⊢; rw [hdot]; ring)
    rw [mvCalSLp_def, smul_memLp_toLp_mvMeasure]
    exact hconv.congr_fun fun m ↦ by simp only [sTerm, mvInnerSinLp_def, smul_memLp_toLp_mvMeasure]
  have heven : Summable (fun j : ℕ ↦ sTerm (2 * j)) :=
    hhasSum.summable.comp_injective fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hodd : Summable (fun j : ℕ ↦ sTerm (2 * j + 1)) :=
    hhasSum.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hsplit := (HasSum.even_add_odd heven.hasSum hodd.hasSum).unique hhasSum
  rw [rnRawTransferOp_apply_eq_tsum, ← hsplit]
  have hs1 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
      mvPerDilate q n (4 * j).succPNat (mvInnerSinLp q k)) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_one_sq.mul_right ‖mvInnerSinLp q k‖)
      fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), (mvPerDilate q n _).norm_map]
  have hs3 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
      mvPerReflectDilate q n (4 * j + 2).succPNat (mvInnerSinLp q k)) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_three_sq.mul_right ‖mvInnerSinLp q k‖)
      fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          (mvPerReflectDilate q n _).norm_map]
  rw [← hs1.tsum_const_smul (8 / Real.pi ^ 2), ← hs3.tsum_const_smul (8 / Real.pi ^ 2)]
  congr 1
  · refine tsum_congr fun j ↦ ?_
    have hp : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [smul_smul, mvPerDilate_mvInnerSinLp]
    dsimp only [sTerm]; rw [hp]
    congr 1
    · push_cast; ring
    · congr 1; funext i; simp only [Nat.succPNat_coe]; push_cast; ring
  · refine tsum_congr fun j ↦ ?_
    have hp : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [smul_smul, mvPerReflectDilate_mvInnerSinLp, smul_neg, ← neg_smul]
    dsimp only [sTerm]; rw [hp]
    congr 1
    · push_cast; ring
    · congr 1; funext i; simp only [Nat.succPNat_coe]; push_cast; ring

private lemma integral_compMeasurePreserving_mvMeasure {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : MeasurePreserving φ (mvMeasure n) (mvMeasure n)) (g : Lp ℝ q (mvMeasure n)) :
    ∫ x, (Lp.compMeasurePreservingₗᵢ ℝ φ hφ g) x ∂mvMeasure n = ∫ x, g x ∂mvMeasure n := by
  rw [Lp.compMeasurePreservingₗᵢ_apply, integral_congr_ae (Lp.coeFn_compMeasurePreserving g hφ)]
  have haesm : AEStronglyMeasurable (⇑g) (Measure.map φ (mvMeasure n)) := by
    rw [hφ.map_eq]; exact Lp.aestronglyMeasurable g
  have hmap := integral_map hφ.aemeasurable haesm
  rw [hφ.map_eq] at hmap; exact hmap.symm

private lemma mean_rnRawTransferOp {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (g : Lp ℝ q (mvMeasure n)) :
    trigCoordCLM q n (Sum.inl ()) (rnRawTransferOp q n g) =
      trigCoordCLM q n (Sum.inl ()) g := by
  let L := trigCoordCLM q n (Sum.inl ())
  have h1 (m : ℕ+) : L (mvPerDilate q n m g) = L g := by
    simp only [L, trigCoordCLM_inl_eq_integral]
    exact integral_compMeasurePreserving_mvMeasure (measurePreserving_mvFractMul n m) g
  have h3 (m : ℕ+) : L (mvPerReflectDilate q n m g) = L g := by
    simp only [L, trigCoordCLM_inl_eq_integral]
    exact integral_compMeasurePreserving_mvMeasure (measurePreserving_mvFractReflectMul n m) g
  have hs1 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
      mvPerDilate q n (4 * j).succPNat g) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_one_sq.mul_right ‖g‖) fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), (mvPerDilate q n _).norm_map]
  have hs3 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
      mvPerReflectDilate q n (4 * j + 2).succPNat g) :=
    Summable.of_norm_bounded (summable_inv_four_mul_add_three_sq.mul_right ‖g‖) fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        (mvPerReflectDilate q n _).norm_map]
  change L (rnRawTransferOp q n g) = L g
  rw [rnRawTransferOp_apply_eq_tsum, map_add, map_smul, map_smul,
    (L.hasSum hs1.hasSum).tsum_eq.symm, (L.hasSum hs3.hasSum).tsum_eq.symm]
  simp_rw [map_smul, h1, h3, smul_eq_mul]
  rw [(summable_inv_four_mul_add_one_sq.hasSum.mul_right (L g)).tsum_eq,
    (summable_inv_four_mul_add_three_sq.hasSum.mul_right (L g)).tsum_eq,
    ← mul_assoc, ← mul_assoc, ← add_mul, ← mul_add, tsum_inv_four_add_one_add_three]
  field_simp [Real.pi_ne_zero]

private def rnRawTransferTailOp (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) :=
  -((8 / Real.pi ^ 2) •
      (∑' j : ℕ, ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ •
        (mvPerDilate q n (4 * (j + 1)).succPNat).toContinuousLinearMap) +
    (8 / Real.pi ^ 2) •
      (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹ •
        (mvPerReflectDilate q n (4 * j + 2).succPNat).toContinuousLinearMap))

private lemma rnRawTransferOp_eq_sub_tail (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    rnRawTransferOp q n =
      (8 / Real.pi ^ 2) • (1 : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) -
        rnRawTransferTailOp q n := by
  have hs1 : Summable (fun j : ℕ ↦ ((4 * (j : ℝ) + 1) ^ 2)⁻¹ •
      (mvPerDilate q n (4 * j).succPNat).toContinuousLinearMap) :=
    .of_norm (summable_norm_smul_isometry (fun _ ↦ by positivity)
      summable_inv_four_mul_add_one_sq _)
  have h0 : ((4 * ((0 : ℕ) : ℝ) + 1) ^ 2)⁻¹ •
      (mvPerDilate q n (4 * (0 : ℕ)).succPNat).toContinuousLinearMap =
      (1 : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) := by
    rw [show (4 * (0 : ℕ)).succPNat = (1 : ℕ+) from rfl, mvPerDilate_one]; norm_num; rfl
  rw [rnRawTransferOp_def, hs1.tsum_eq_zero_add, h0, smul_add, add_assoc, rnRawTransferTailOp,
    sub_neg_eq_add]

private lemma norm_rnRawTransferTailOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ‖rnRawTransferTailOp q n‖ ≤ (8 / Real.pi ^ 2) * (Real.pi ^ 2 / 8 - 1) := by
  rw [rnRawTransferTailOp, norm_neg]
  have hc_pos : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  have hs1_tail : Summable (fun j : ℕ ↦ ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
    (summable_inv_four_mul_add_one_sq.comp_injective Nat.succ_injective).congr fun _ ↦ rfl
  have h1 := norm_tsum_smul_isometry_le (fun _ ↦ by positivity) hs1_tail
    (fun j ↦ mvPerDilate q n (4 * (j + 1)).succPNat)
  have h3 := norm_tsum_smul_isometry_le (fun _ ↦ by positivity)
    summable_inv_four_mul_add_three_sq (fun j ↦ mvPerReflectDilate q n (4 * j + 2).succPNat)
  have htail_sum : (∑' j : ℕ, ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) +
      (∑' j : ℕ, ((4 * (j : ℝ) + 3) ^ 2)⁻¹) = Real.pi ^ 2 / 8 - 1 := by
    have hsp := summable_inv_four_mul_add_one_sq.tsum_eq_zero_add
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, inv_one] at hsp
    linarith [tsum_inv_four_add_one_add_three]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc_pos.le, mul_le_mul_of_nonneg_left h3 hc_pos.le,
    htail_sum]

private lemma norm_rnRawTransferTailOp_lt (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    ‖rnRawTransferTailOp q n‖ < 8 / Real.pi ^ 2 := by
  refine (norm_rnRawTransferTailOp_le q n).trans_lt ?_
  have hfac : Real.pi ^ 2 / 8 - 1 < 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith [show (0 : ℝ) < 8 / Real.pi ^ 2 by positivity]

/-- Continuous linear equivalence $T : L^q((0, 1)^n) \simeq_L L^q((0, 1)^n)$ obtained via
Neumann-series perturbation around $(8/\pi^2)\,\mathrm{Id}$. -/
def rnRawTransferCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) ≃L[ℝ] Lp ℝ q (mvMeasure n) :=
  neumannSubCLE (8 / Real.pi ^ 2) (by positivity) (rnRawTransferTailOp q n)
    (norm_rnRawTransferTailOp_lt q n)

/-- Underlying continuous linear map of `rnRawTransferCLE q n` equals `rnRawTransferOp q n`. -/
theorem coe_rnRawTransferCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    (rnRawTransferCLE q n : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n)) =
      rnRawTransferOp q n :=
  (coe_neumannSubCLE (8 / Real.pi ^ 2) (by positivity) (rnRawTransferTailOp q n)
    (norm_rnRawTransferTailOp_lt q n)).trans (rnRawTransferOp_eq_sub_tail q n).symm

/-- Pointwise evaluation of `rnRawTransferCLE q n`. -/
@[simp]
theorem rnRawTransferCLE_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (g : Lp ℝ q (mvMeasure n)) :
    rnRawTransferCLE q n g = rnRawTransferOp q n g :=
  congrArg (fun L : Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) ↦ L g)
    (coe_rnRawTransferCLE q n)

private def meanZeroScaleCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (c : ℝ) :
    Lp ℝ q (mvMeasure n) →L[ℝ] Lp ℝ q (mvMeasure n) :=
  let P := (trigCoordCLM q n (Sum.inl ())).smulRight (oneLpMV q n)
  P + c • (ContinuousLinearMap.id ℝ (Lp ℝ q (mvMeasure n)) - P)

private lemma meanZeroScaleCLM_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (c : ℝ)
    (f : Lp ℝ q (mvMeasure n)) :
    meanZeroScaleCLM q n c f =
      trigCoordCLM q n (Sum.inl ()) f • oneLpMV q n +
        c • (f - trigCoordCLM q n (Sum.inl ()) f • oneLpMV q n) := rfl

private lemma meanZeroScaleCLM_comp_inv (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) {c d : ℝ}
    (hcd : c * d = 1) (f : Lp ℝ q (mvMeasure n)) :
    meanZeroScaleCLM q n c (meanZeroScaleCLM q n d f) = f := by
  have hone : trigCoordCLM q n (Sum.inl ()) (oneLpMV q n) = 1 := by
    simpa [trigInnerFamily_inl] using trigCoordCLM_trigInnerFamily q n (Sum.inl ()) (Sum.inl ())
  have hmean : trigCoordCLM q n (Sum.inl ()) (meanZeroScaleCLM q n d f) =
      trigCoordCLM q n (Sum.inl ()) f := by
    rw [meanZeroScaleCLM_apply, map_add, map_smul, map_smul, map_sub, map_smul, hone]
    simp [smul_eq_mul]
  rw [meanZeroScaleCLM_apply, hmean, meanZeroScaleCLM_apply, add_sub_cancel_left, smul_smul, hcd,
    one_smul, add_sub_cancel]

/-- Continuous linear equivalence on $L^q((0, 1)^n)$ fixing constant functions and scaling the
zero-mean subspace by $c \ne 0$. -/
def meanZeroScaleCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Lp ℝ q (mvMeasure n) ≃L[ℝ] Lp ℝ q (mvMeasure n) :=
  ContinuousLinearEquiv.equivOfInverse (meanZeroScaleCLM q n c) (meanZeroScaleCLM q n c⁻¹)
    (meanZeroScaleCLM_comp_inv q n (inv_mul_cancel₀ hc))
    (meanZeroScaleCLM_comp_inv q n (mul_inv_cancel₀ hc))

/-- Pointwise formula for `meanZeroScaleCLE`. -/
@[simp]
theorem meanZeroScaleCLE_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℝ q (mvMeasure n)) :
    meanZeroScaleCLE q n hc f =
      (∫ x, f x ∂mvMeasure n) • oneLpMV q n +
        c • (f - (∫ x, f x ∂mvMeasure n) • oneLpMV q n) := by
  change meanZeroScaleCLM q n c f = _
  rw [meanZeroScaleCLM_apply, trigCoordCLM_inl_eq_integral]

/-- Normalized transfer equivalence `rnTransferCLE` mapping the inner-product trigonometric
system `trigInnerFamily q n` identically onto `rnFamily q n`. -/
def rnTransferCLE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    Lp ℝ q (mvMeasure n) ≃L[ℝ] Lp ℝ q (mvMeasure n) :=
  (rnRawTransferCLE q n).trans
    (meanZeroScaleCLE q n (c := Real.sqrt 3 / Real.sqrt 2) (by positivity))

/-- Definitional expansion of `rnTransferCLE`. -/
theorem rnTransferCLE_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    rnTransferCLE q n =
      (rnRawTransferCLE q n).trans
        (meanZeroScaleCLE q n (c := Real.sqrt 3 / Real.sqrt 2) (by positivity)) := by rfl

/-- Exact mode-by-mode correspondence `rnTransferCLE q n (trigInnerFamily q n idx) =
rnFamily q n idx` for all indices `idx : RnIndex n`. -/
@[simp]
theorem rnTransferCLE_trigInnerFamily (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) (idx : RnIndex n) :
    rnTransferCLE q n (trigInnerFamily q n idx) = rnFamily q n idx := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [rnTransferCLE_def, ContinuousLinearEquiv.trans_apply, rnRawTransferCLE_apply,
    meanZeroScaleCLE_apply, ← trigCoordCLM_inl_eq_integral, mean_rnRawTransferOp]
  rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
  · have h1 : trigCoordCLM q n (Sum.inl ()) (trigInnerFamily q n (Sum.inl ())) = 1 := by
      simpa using trigCoordCLM_trigInnerFamily q n (Sum.inl ()) (Sum.inl ())
    rw [h1, trigInnerFamily_inl, rnRawTransferOp_oneLpMV, rnFamily_inl, one_smul, sub_self,
      smul_zero, add_zero]
  · have h0 : trigCoordCLM q n (Sum.inl ()) (trigInnerFamily q n (Sum.inr (k, false))) = 0 := by
      simpa using trigCoordCLM_trigInnerFamily q n (Sum.inl ()) (Sum.inr (k, false))
    rw [h0, trigInnerFamily_inr_false, rnRawTransferOp_mvInnerCosLp, rnFamily_inr_false,
      zero_smul, zero_add, sub_zero, smul_smul, div_mul_cancel₀ _ hs2_ne]
  · have h0 : trigCoordCLM q n (Sum.inl ()) (trigInnerFamily q n (Sum.inr (k, true))) = 0 := by
      simpa using trigCoordCLM_trigInnerFamily q n (Sum.inl ()) (Sum.inr (k, true))
    rw [h0, trigInnerFamily_inr_true, rnRawTransferOp_mvInnerSinLp, rnFamily_inr_true,
      zero_smul, zero_add, sub_zero, smul_smul, div_mul_cancel₀ _ hs2_ne]

/-- For all $n \in \mathbb{N}$ and $1 < q < \infty$, the multivariate sawtooth system
$\mathcal{R}_n$ is a Pringsheim exhaustion Schauder sequence in $L^q((0, 1)^n)$ with respect to
`rnRectBox n`. -/
theorem isExhaustionSchauderSeq_rnFamily (n : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsExhaustionSchauderSeq ℝ (rnRectBox n) (rnFamily q n) := by
  have hcomp : rnFamily q n = rnTransferCLE q n ∘ trigInnerFamily q n :=
    funext fun idx ↦ (rnTransferCLE_trigInnerFamily q n idx).symm
  rw [hcomp]
  exact (isExhaustionSchauderSeq_trigInnerFamily n hq hq_top).map_cle (rnTransferCLE q n)

/-- For all $n \in \mathbb{N}$ (in particular $n \ge 1$) and $1 < q < \infty$, the neural-network
sawtooth system $\mathcal{R}_n$ forms a Pringsheim rectangular Schauder basis of $L^q((0, 1)^n)$.
-/
theorem thm_Rn (n : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsExhaustionSchauderSeq ℝ (rnRectBox n) (rnFamily q n) :=
  isExhaustionSchauderSeq_rnFamily n hq hq_top

end RnSchauderBasis

/-! ### 2. Univariate $\mathcal{R}_1$ Sequential Schauder Basis and $\mathcal{R}_n$ Riesz Bases -/

section R1AndRieszBases

private def euclid1ToReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ)

private lemma measurePreserving_euclid1ToReal :
    MeasurePreserving euclid1ToReal (mvMeasure 1) unitIooMeasure :=
  (measurePreserving_piUnique fun _ : Fin 1 ↦ unitIooMeasure).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube 1)

/-- Canonical linear isometry equivalence identifying $L^q((0, 1)^1)$ with $L^q(0, 1)$. -/
def mvOneToUnitIooLIE (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (mvMeasure 1) ≃ₗᵢ[ℝ] Lp ℝ q unitIooMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_euclid1ToReal.symm euclid1ToReal)
    measurePreserving_euclid1ToReal (Eventually.of_forall euclid1ToReal.symm_apply_apply)

private lemma coeFn_mvOneToUnitIooLIE (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : Lp ℝ q (mvMeasure 1)) :
    ⇑(mvOneToUnitIooLIE q g) =ᵐ[unitIooMeasure] ⇑g ∘ euclid1ToReal.symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_euclid1ToReal.symm euclid1ToReal)
    measurePreserving_euclid1ToReal (Eventually.of_forall euclid1ToReal.symm_apply_apply) g

private def posLexOne (k : ℕ+) : {v : Fin 1 → ℤ // PosLex v} :=
  ⟨fun _ ↦ (k : ℤ), (posLex_fin_one_iff _).mpr (Nat.cast_pos.mpr k.pos)⟩

private def rnIndexOneEquivR1Index : RnIndex 1 ≃ R1Index where
  toFun
    | Sum.inl () => Sum.inl ()
    | Sum.inr (k, b) => Sum.inr (⟨(k.1 0).toNat, by
        have hk : 0 < k.1 0 := (posLex_fin_one_iff k.1).mp k.2; omega⟩, b)
  invFun
    | Sum.inl () => Sum.inl ()
    | Sum.inr (k, b) => Sum.inr (posLexOne k, b)
  left_inv idx := by
    rcases idx with ⟨⟨⟩⟩ | ⟨k, b⟩
    · rfl
    · refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
      funext i; rw [Fin.eq_zero i]
      have hk : 0 < k.1 0 := (posLex_fin_one_iff k.1).mp k.2
      simp only [posLexOne, PNat.mk_coe]; omega
  right_inv idx := by
    rcases idx with ⟨⟨⟩⟩ | ⟨k, b⟩
    · rfl
    · refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
      dsimp only [posLexOne]; exact Int.toNat_natCast (k : ℕ)

private lemma mvOneToUnitIooLIE_rnFamily (q : ℝ≥0∞) [Fact (1 ≤ q)] (idx : R1Index) :
    mvOneToUnitIooLIE q (rnFamily q 1 (rnIndexOneEquivR1Index.symm idx)) = r1Family q idx := by
  have hmp := (measurePreserving_euclid1ToReal.symm euclid1ToReal).quasiMeasurePreserving
  rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
  · dsimp only [rnIndexOneEquivR1Index, Equiv.coe_fn_symm_mk]
    rw [rnFamily_inl, r1Family_inl]
    refine Lp.ext ?_
    filter_upwards [coeFn_mvOneToUnitIooLIE q (oneLpMV q 1), hmp.ae_eq_comp (coeFn_oneLpMV q 1),
      coeFn_oneLp1D q] with t h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2, h3]
  · dsimp only [rnIndexOneEquivR1Index, Equiv.coe_fn_symm_mk]
    rw [rnFamily_inr_false, r1Family_inr_false, map_smul]; congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_mvOneToUnitIooLIE q (mvCalCLp q (posLexOne k).1),
      hmp.ae_eq_comp (coeFn_mvCalCLp q (posLexOne k).1), coeFn_calCLp q k] with t h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2, h3, mvCalC_apply, calCDilate_apply, Fin.sum_univ_one]
    rfl
  · dsimp only [rnIndexOneEquivR1Index, Equiv.coe_fn_symm_mk]
    rw [rnFamily_inr_true, r1Family_inr_true, map_smul]; congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_mvOneToUnitIooLIE q (mvCalSLp q (posLexOne k).1),
      hmp.ae_eq_comp (coeFn_mvCalSLp q (posLexOne k).1), coeFn_calSLp q k] with t h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2, h3, mvCalS_apply, calSDilate_apply, Fin.sum_univ_one]
    rfl

/-- Canonical enumeration of `R1Index`: `0 ↦ 1`, `2k+1 ↦ √3 C_{k+1}`, `2k+2 ↦ √3 S_{k+1}`. -/
def natEquivR1Index : ℕ ≃ R1Index where
  toFun
    | 0 => Sum.inl ()
    | n + 1 => Sum.inr ((n / 2).succPNat, decide (n % 2 = 1))
  invFun
    | Sum.inl () => 0
    | Sum.inr (k, false) => 2 * k.natPred + 1
    | Sum.inr (k, true) => 2 * k.natPred + 2
  left_inv n := by
    rcases n with _ | n
    · rfl
    · dsimp only
      by_cases h : n % 2 = 1
      · simp [h, Nat.natPred_succPNat]; omega
      · simp [h, Nat.natPred_succPNat]; omega
  right_inv idx := by
    rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
    · rfl
    · dsimp only
      rw [show (2 * k.natPred) % 2 = 0 by omega, show (2 * k.natPred) / 2 = k.natPred by omega]
      simp [PNat.succPNat_natPred]
    · dsimp only
      rw [show (2 * k.natPred + 1) % 2 = 1 by omega,
        show (2 * k.natPred + 1) / 2 = k.natPred by omega]
      simp [PNat.succPNat_natPred]

/-- Sequential enumeration of $\mathcal{R}_1$ in $L^q(0, 1)$ ordered as
$1, \sqrt{3}\mathcal{C}_1, \sqrt{3}\mathcal{S}_1, \sqrt{3}\mathcal{C}_2,
\sqrt{3}\mathcal{S}_2, \dots$. -/
def r1Seq (q : ℝ≥0∞) (n : ℕ) : Lp ℝ q unitIooMeasure :=
  r1Family q (natEquivR1Index n)

/-- Definitional expansion of `r1Seq`. -/
theorem r1Seq_def (q : ℝ≥0∞) : r1Seq q = fun n : ℕ ↦ r1Family q (natEquivR1Index n) := by rfl

/-- Pointwise evaluation of `r1Seq`. -/
@[simp]
theorem r1Seq_apply (q : ℝ≥0∞) (n : ℕ) : r1Seq q n = r1Family q (natEquivR1Index n) := by rfl

private def natEquivRnIndexOne : ℕ ≃ RnIndex 1 :=
  natEquivR1Index.trans rnIndexOneEquivR1Index.symm

private lemma map_range_odd_natEquivRnIndexOne (K : ℕ) :
    (Finset.range (2 * K + 1)).map natEquivRnIndexOne.toEmbedding =
      rnRectBox 1 (fun _ ↦ K) := by
  ext idx
  rw [Finset.mem_map, mem_rnRectBox_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rcases j with _ | j
    · trivial
    · dsimp only [natEquivRnIndexOne, Equiv.trans_apply, natEquivR1Index,
        rnIndexOneEquivR1Index, posLexOne]
      intro i; rw [Fin.eq_zero i]
      have : ((j / 2).succPNat : ℕ) = j / 2 + 1 := Nat.succPNat_coe _
      change ((j / 2).succPNat : ℤ).natAbs ≤ K; omega
  · intro hidx
    refine ⟨natEquivRnIndexOne.symm idx, Finset.mem_range.mpr ?_,
      natEquivRnIndexOne.apply_symm_apply idx⟩
    rcases idx with ⟨⟨⟩⟩ | ⟨k, _ | _⟩
    · simp [natEquivRnIndexOne, rnIndexOneEquivR1Index, natEquivR1Index]
    · have hk_pos : 0 < k.1 0 := (posLex_fin_one_iff k.1).mp k.2
      have hk_le : (k.1 0).natAbs ≤ K := hidx 0
      simp only [natEquivRnIndexOne, Equiv.symm_trans_apply, Equiv.symm_symm,
        rnIndexOneEquivR1Index, natEquivR1Index, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        PNat.natPred, PNat.mk_coe]
      omega
    · have hk_pos : 0 < k.1 0 := (posLex_fin_one_iff k.1).mp k.2
      have hk_le : (k.1 0).natAbs ≤ K := hidx 0
      simp only [natEquivRnIndexOne, Equiv.symm_trans_apply, Equiv.symm_symm,
        rnIndexOneEquivR1Index, natEquivR1Index, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        PNat.natPred, PNat.mk_coe]
      omega

private lemma norm_trigInnerFamily_le_sqrt_two (q : ℝ≥0∞) (n : ℕ)
    (idx : RnIndex n) : ‖trigInnerFamily q n idx‖ ≤ Real.sqrt 2 := by
  have hae : ∀ᵐ x ∂mvMeasure n, ‖(trigInnerFamily q n idx) x‖ ≤ Real.sqrt 2 := by
    filter_upwards [coeFn_trigInnerFamily q n idx] with x hx
    rw [hx, Real.norm_eq_abs]; exact abs_trigInnerFun_le_sqrt_two n idx x
  simpa [measureUnivNNReal_mvMeasure n] using Lp.norm_le_of_ae_bound (Real.sqrt_nonneg 2) hae

/-- Classical sequential `SchauderBasis` of $L^q((0, 1)^1)$ ($1 < q < \infty$) formed by the
univariate trigonometric inner-product system ordered as `1, √2 cos(2π k x), √2 sin(2π k x)`. -/
def trig1SchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    SchauderBasis ℝ (Lp ℝ q (mvMeasure 1)) where
  basis n := trigInnerFamily q 1 (natEquivRnIndexOne n)
  coord n := trigCoordCLM q 1 (natEquivRnIndexOne n)
  ortho i j := by
    rw [trigCoordCLM_trigInnerFamily]
    simp [Pi.single_apply, natEquivRnIndexOne.injective.eq_iff]
  expansion f := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    let S : ℕ → Lp ℝ q (mvMeasure 1) := fun N ↦
      ∑ j ∈ Finset.range N, trigCoordCLM q 1 (natEquivRnIndexOne j) f •
        trigInnerFamily q 1 (natEquivRnIndexOne j)
    let P : ℕ → Lp ℝ q (mvMeasure 1) := fun K ↦
      ∑ idx ∈ rnRectBox 1 (fun _ ↦ K), trigCoordCLM q 1 idx f • trigInnerFamily q 1 idx
    have hS_odd (K : ℕ) : S (2 * K + 1) = P K := by
      simp only [S, P, ← map_range_odd_natEquivRnIndexOne K, Finset.sum_map]; rfl
    have hP_lim : Tendsto P atTop (𝓝 f) := by
      have hrect := tendsto_trigInner_rectPartialSum 1 hq hq_top f
      exact hrect.comp (tendsto_atTop_atTop.mpr fun N₀ ↦ ⟨N₀ 0, fun K hK i ↦ by
        rw [Fin.eq_zero i]; exact hK⟩)
    have hdiff_zero : Tendsto (fun K : ℕ ↦ P (K + 1) - P K) atTop (𝓝 0) := by
      simpa using (hP_lim.comp (tendsto_add_atTop_nat 1)).sub hP_lim
    have hterm_zero : Tendsto (fun K : ℕ ↦
        trigCoordCLM q 1 (natEquivRnIndexOne (2 * K + 1)) f •
          trigInnerFamily q 1 (natEquivRnIndexOne (2 * K + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
        (((tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero).const_mul 2).trans_eq (by simp))
      let j₀ := 2 * K + 1
      have hj₀_eq : trigCoordCLM q 1 (natEquivRnIndexOne j₀) (P (K + 1) - P K) =
          trigCoordCLM q 1 (natEquivRnIndexOne j₀) f := by
        rw [← hS_odd (K + 1), ← hS_odd K, map_sub, map_sum, map_sum]
        have heval (M : ℕ) :
            ∑ j ∈ Finset.range M, trigCoordCLM q 1 (natEquivRnIndexOne j₀)
              (trigCoordCLM q 1 (natEquivRnIndexOne j) f •
                trigInnerFamily q 1 (natEquivRnIndexOne j)) =
            if j₀ < M then trigCoordCLM q 1 (natEquivRnIndexOne j₀) f else 0 := by
          simp_rw [map_smul, trigCoordCLM_trigInnerFamily, smul_eq_mul,
            natEquivRnIndexOne.injective.eq_iff]
          by_cases hM : j₀ < M
          · simp only [hM, ↓reduceIte]
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro hn; exact (hn (Finset.mem_range.mpr hM)).elim
          · simp only [hM, ↓reduceIte]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hne : j₀ ≠ j := by
                have := Finset.mem_range.mp hj; omega
              simp [hne]
        rw [heval, heval]
        simp [show j₀ < 2 * (K + 1) + 1 by omega, show ¬(j₀ < 2 * K + 1) by omega]
      have hc_le : ‖trigCoordCLM q 1 (natEquivRnIndexOne j₀) f‖ ≤
          Real.sqrt 2 * ‖P (K + 1) - P K‖ := by
        rw [← hj₀_eq]
        exact ((trigCoordCLM q 1 _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_trigCoordCLM_le q 1 _) (norm_nonneg _))
      rw [norm_smul]
      calc ‖trigCoordCLM q 1 (natEquivRnIndexOne j₀) f‖ *
              ‖trigInnerFamily q 1 (natEquivRnIndexOne j₀)‖
          ≤ (Real.sqrt 2 * ‖P (K + 1) - P K‖) * Real.sqrt 2 :=
            mul_le_mul hc_le (norm_trigInnerFamily_le_sqrt_two q 1 _) (norm_nonneg _)
              (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt 2) * ‖P (K + 1) - P K‖ := by ring
        _ = 2 * ‖P (K + 1) - P K‖ := by rw [Real.mul_self_sqrt (by norm_num)]
    have hS_even : Tendsto (fun K : ℕ ↦ S (2 * K + 2)) atTop (𝓝 f) := by
      have hsum : Tendsto (fun K : ℕ ↦ P K +
          trigCoordCLM q 1 (natEquivRnIndexOne (2 * K + 1)) f •
            trigInnerFamily q 1 (natEquivRnIndexOne (2 * K + 1))) atTop (𝓝 (f + 0)) :=
        hP_lim.add hterm_zero
      rw [add_zero] at hsum
      exact hsum.congr fun K ↦ by simp only [S, Finset.sum_range_succ, ← hS_odd K]
    change Tendsto S atTop (𝓝 f)
    rw [Metric.tendsto_atTop] at hP_lim hS_even ⊢
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hP_lim ε hε
    obtain ⟨K₂, hK₂⟩ := hS_even ε hε
    refine ⟨2 * max K₁ K₂ + 2, fun N hN ↦ ?_⟩
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hK : K₂ ≤ m - 1 := by omega
      have hN_eq : N = 2 * (m - 1) + 2 := by omega
      rw [hN_eq]; exact hK₂ (m - 1) hK
    · have hK : K₁ ≤ m := by omega
      rw [hm, hS_odd m]; exact hK₁ m hK

/-- Classical sequential `SchauderBasis` of $L^q(0, 1)$ ($1 < q < \infty$) formed by
$\mathcal{R}_1$ ordered as `r1Seq q`. -/
def r1SchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    SchauderBasis ℝ (Lp ℝ q unitIooMeasure) :=
  schauderBasisMapCLE (trig1SchauderBasis q hq hq_top)
    ((rnTransferCLE q 1).trans (mvOneToUnitIooLIE q).toContinuousLinearEquiv)

/-- Definitional expansion of `r1SchauderBasis`. -/
theorem r1SchauderBasis_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    r1SchauderBasis q hq hq_top =
      schauderBasisMapCLE (trig1SchauderBasis q hq hq_top)
        ((rnTransferCLE q 1).trans (mvOneToUnitIooLIE q).toContinuousLinearEquiv) := by rfl

/-- Basis elements of `r1SchauderBasis` are `r1Seq q n`. -/
@[simp]
theorem r1SchauderBasis_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) : r1SchauderBasis q hq hq_top n = r1Seq q n := by
  rw [r1SchauderBasis_def, schauderBasisMapCLE_apply, ContinuousLinearEquiv.trans_apply]
  change mvOneToUnitIooLIE q (rnTransferCLE q 1 (trigInnerFamily q 1 (natEquivRnIndexOne n))) = _
  rw [rnTransferCLE_trigInnerFamily]
  exact mvOneToUnitIooLIE_rnFamily q (natEquivR1Index n)

/-- Underlying sequence of `r1SchauderBasis`. -/
theorem coe_r1SchauderBasis (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    ⇑(r1SchauderBasis q hq hq_top) = r1Seq q :=
  funext (r1SchauderBasis_apply q hq hq_top)

/-- For every $1 < q < \infty$, the univariate system $\mathcal{R}_1$ ordered as `r1Seq q` is a
classical Schauder sequence in $L^q(0, 1)$. -/
theorem isSchauderSeq_r1Seq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeq ℝ (r1Seq q) :=
  coe_r1SchauderBasis q hq hq_top ▸ SchauderBasis.isSchauderSeq (r1SchauderBasis q hq hq_top)

private lemma inner_oneLpMV_eq_mean (n : ℕ) (z : Lp ℝ 2 (mvMeasure n)) :
    ⟪oneLpMV 2 n, z⟫_ℝ = trigCoordCLM 2 n (Sum.inl ()) z := by
  rw [L2.inner_def, trigCoordCLM_inl_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_oneLpMV 2 n] with x hx
  rw [hx, Real.inner_apply, one_mul]

/-- For every $n \in \mathbb{N}$, the multivariate sawtooth family $\mathcal{R}_n$ is a Riesz
basis of $L^2((0, 1)^n)$ with dimension-free Riesz constants `rieszLowerConst` and $3 / 2$. -/
theorem isRieszBasis_rnFamily (n : ℕ) :
    InnerProductSpace.IsRieszBasis ℝ (rnFamily 2 n) rieszLowerConst (3 / 2) := by
  have hA_pos : (0 : ℝ) < rieszLowerConst := lt_trans (by norm_num) half_lt_rieszLowerConst
  have hA_lt_one : rieszLowerConst < 1 := rieszLowerConst_decimal_bounds.2.trans (by norm_num)
  have hAB : rieszLowerConst ≤ 3 / 2 := (hA_lt_one.trans (by norm_num)).le
  have h1_norm : ‖oneLpMV 2 n‖ = 1 := by
    rw [← trigInnerFamily_inl 2 n]; exact (orthonormal_trigInnerFamily n).1 (Sum.inl ())
  have h1_inner : ⟪oneLpMV 2 n, oneLpMV 2 n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, h1_norm, one_pow]
  have hs32_sq : (Real.sqrt 3 / Real.sqrt 2) ^ 2 = 3 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have hpyth (y : Lp ℝ 2 (mvMeasure n)) :
      let μ := trigCoordCLM 2 n (Sum.inl ()) y
      let y₀ := y - μ • oneLpMV 2 n
      ‖y‖ ^ 2 = μ ^ 2 + ‖y₀‖ ^ 2 ∧
      ‖rnTransferCLE 2 n y‖ ^ 2 = μ ^ 2 + (3 / 2) * ‖rnRawTransferOp 2 n y₀‖ ^ 2 := by
    intro μ y₀
    have hy₀_orth : ⟪oneLpMV 2 n, y₀⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, h1_inner, mul_one, inner_oneLpMV_eq_mean, sub_self]
    have hy_norm : ‖y‖ ^ 2 = μ ^ 2 + ‖y₀‖ ^ 2 := by
      have hdecomp : y = μ • oneLpMV 2 n + y₀ := (add_sub_cancel _ _).symm
      have horth : ⟪μ • oneLpMV 2 n, y₀⟫_ℝ = 0 := by
        rw [inner_smul_left, hy₀_orth, mul_zero]
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, h1_norm,
        mul_one, sq_abs]
    have hTy₀_mean : trigCoordCLM 2 n (Sum.inl ()) (rnRawTransferOp 2 n y₀) = 0 := by
      rw [mean_rnRawTransferOp, ← inner_oneLpMV_eq_mean, hy₀_orth]
    have hTy_eq : rnRawTransferOp 2 n y = μ • oneLpMV 2 n + rnRawTransferOp 2 n y₀ := by
      have hdecomp : y = μ • oneLpMV 2 n + y₀ := (add_sub_cancel _ _).symm
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, rnRawTransferOp_oneLpMV]
    have hRy_eq : rnTransferCLE 2 n y =
        μ • oneLpMV 2 n + (Real.sqrt 3 / Real.sqrt 2) • rnRawTransferOp 2 n y₀ := by
      rw [rnTransferCLE_def, ContinuousLinearEquiv.trans_apply, rnRawTransferCLE_apply,
        meanZeroScaleCLE_apply, ← trigCoordCLM_inl_eq_integral, mean_rnRawTransferOp, hTy_eq,
        add_sub_cancel_left]
    have hRy_orth : ⟪μ • oneLpMV 2 n, (Real.sqrt 3 / Real.sqrt 2) • rnRawTransferOp 2 n y₀⟫_ℝ =
        0 := by
      rw [inner_smul_left, inner_smul_right, inner_oneLpMV_eq_mean, hTy₀_mean, mul_zero, mul_zero]
    refine ⟨hy_norm, ?_⟩
    rw [hRy_eq, norm_add_sq_real, hRy_orth, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, h1_norm, mul_one, sq_abs, mul_pow, sq_abs, hs32_sq]
  have hrb := isRieszBasis_of_hilbertBasis_cle (trigInnerHilbertBasis n) (rnTransferCLE 2 n)
    hA_pos hAB (fun y ↦ ?_) (fun y ↦ ?_)
  · refine Eq.mp ?_ hrb
    congr 1; funext idx
    rw [trigInnerHilbertBasis_apply, rnTransferCLE_trigInnerFamily]
  · obtain ⟨hy_sq, hRy_sq⟩ := hpyth y
    set μ := trigCoordCLM 2 n (Sum.inl ()) y
    set y₀ := y - μ • oneLpMV 2 n
    have hlow_raw := mul_norm_sq_le_neumannSubCLE (8 / Real.pi ^ 2) (by positivity)
      (rnRawTransferTailOp 2 n) (norm_rnRawTransferTailOp_lt 2 n) y₀
    rw [show neumannSubCLE (8 / Real.pi ^ 2) (by positivity) (rnRawTransferTailOp 2 n)
        (norm_rnRawTransferTailOp_lt 2 n) y₀ = rnRawTransferOp 2 n y₀ from
      rnRawTransferCLE_apply 2 n y₀] at hlow_raw
    have hcoeff_le : (8 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8) ≤
        8 / Real.pi ^ 2 - ‖rnRawTransferTailOp 2 n‖ := by
      have hM := norm_rnRawTransferTailOp_le 2 n; linarith
    have hcoeff_nn : 0 ≤ (8 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8) :=
      mul_nonneg (by positivity) (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
    have hA_eq : rieszLowerConst = (3 / 2) * ((8 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2 := by
      rw [rieszLowerConst_def]
      calc ((4 * Real.sqrt 6 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2
          = 16 * (Real.sqrt 6) ^ 2 * ((2 - Real.pi ^ 2 / 8) / Real.pi ^ 2) ^ 2 := by ring
        _ = 16 * 6 * ((2 - Real.pi ^ 2 / 8) / Real.pi ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]
        _ = (3 / 2) * ((8 / Real.pi ^ 2) * (2 - Real.pi ^ 2 / 8)) ^ 2 := by ring
    have hy₀_low : rieszLowerConst * ‖y₀‖ ^ 2 ≤ (3 / 2) * ‖rnRawTransferOp 2 n y₀‖ ^ 2 := by
      rw [hA_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcoeff_nn hcoeff_le 2)
        (sq_nonneg _)).trans hlow_raw
    rw [hy_sq, hRy_sq, mul_add]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hA_lt_one.le) hy₀_low
  · obtain ⟨hy_sq, hRy_sq⟩ := hpyth y
    set μ := trigCoordCLM 2 n (Sum.inl ()) y
    set y₀ := y - μ • oneLpMV 2 n
    have hy₀_up : ‖rnRawTransferOp 2 n y₀‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
      have h1 : ‖rnRawTransferOp 2 n y₀‖ ≤ ‖y₀‖ :=
        ((rnRawTransferOp 2 n).le_opNorm y₀).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_rnRawTransferOp_le 2 n))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hy_sq, hRy_sq]
    nlinarith [sq_nonneg μ]

/-- For all $n \in \mathbb{N}$ (in particular $n \ge 1$), the multivariate neural-network sawtooth
system $\mathcal{R}_n$ forms a Riesz basis of $L^2((0, 1)^n)$ with Riesz constants
`rieszLowerConst` ($> 0.5787$) and $3 / 2$. -/
theorem thm_Riesz_n (n : ℕ) :
    InnerProductSpace.IsRieszBasis ℝ (rnFamily 2 n) rieszLowerConst (3 / 2) :=
  isRieszBasis_rnFamily n

/-- Univariate corollary: the sawtooth system $\mathcal{R}_1$ forms a Riesz basis of $L^2(0, 1)$
with Riesz constants `rieszLowerConst` ($> 0.5787$) and $3 / 2$. -/
theorem isRieszBasis_r1Family :
    InnerProductSpace.IsRieszBasis ℝ (r1Family 2) rieszLowerConst (3 / 2) := by
  have h1 := (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff
    (mvOneToUnitIooLIE 2)).mpr (isRieszBasis_rnFamily 1)
  have h2 := (InnerProductSpace.isRieszBasis_comp_equiv_iff rnIndexOneEquivR1Index.symm).mpr h1
  refine Eq.mp ?_ h2
  congr 1; funext idx
  exact mvOneToUnitIooLIE_rnFamily 2 idx

end R1AndRieszBases

end Papers.arxiv_2511_23179
