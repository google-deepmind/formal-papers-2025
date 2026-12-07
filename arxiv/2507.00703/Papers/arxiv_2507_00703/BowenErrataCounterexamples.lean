module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_00703.ShiftSpace
public import Papers.arxiv_2507_00703.PackingBS

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UnitInterval

/-!
# Counterexamples for Bowen's Equations and Fixed-Scale Katok Equivalence

Constructs concrete dynamical systems on genuine compact metric shift spaces satisfying every
standing assumption of Zhongxuan Yang, *Variational principles for BS dimension under amenable
group actions* (`1.tex`, `arXiv:2507.00703v2`), proving under
standard Lean axioms that the unrepaired statements documented in
`README.md#formalization-notes` fail without their missing hypotheses:

1. **`Theorem \ref{bowen}` and `Theorem \ref{packing}`**: fail when `H = ∅` (pressure is `⊥`) and
   when the BS or BS packing dimension is infinite (`ShiftSeq unitInterval`).
2. **`Remark \ref{rem2.8}(2)`**: fails at fixed scale `ε = 3 / 4` on
   `ShiftSeq Bool × unitInterval` with a positive continuous potential.

## Main declarations

- `empty_bsDim_and_pesinPitskelPressure`, `empty_bsPackingDim_and_packingPressure`,
  `shiftSeq_unitInterval_bsDim_eq_top`, `shiftSeq_unitInterval_bsPackingDim_eq_top`:
  counterexamples to `Theorem \ref{bowen}` and `Theorem \ref{packing}`.
- `instMulActionProdShiftUnit`, `instContinuousConstSMulProdShiftUnit`: continuous product shift
  action on `ShiftSeq Bool × unitInterval`.
- `exists_fixedScale_counterexample_rem28`: counterexample to `Remark \ref{rem2.8}(2)` at fixed
  scale `ε = 3 / 4`.
- `katokBSDim_eq_iSup_altKatokBSScaleThreshold`: sharp global-scale (`ε → 0`) repair of
  `Remark \ref{rem2.8}(2)`.

## Source correspondence

Supports the verified statement discrepancies in `README.md#formalization-notes`
(`arXiv:2507.00703v2`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Dynamics ENNReal Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2507_00703

open scoped NNReal Papers.arxiv_2507_00703

section BowenAndPackingCounterexamples

private lemma orbitPotentialSum_one {G X : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (x : X) : orbitPotentialSum F (1 : C(X, ℝ)) x = (F.card : ℝ) := by
  rw [orbitPotentialSum_apply]; simp

private lemma sInf_ereal_eq_bot_of_all_zero {P : ℝ → Prop} (hP : ∀ s, P s) :
    sInf {r : EReal | ∃ s : ℝ, r = (s : EReal) ∧ P s} = ⊥ :=
  sInf_eq_bot.mpr fun b hb ↦ by
    cases b using EReal.rec with
    | bot => exact absurd hb (not_lt_bot)
    | top => exact ⟨((0 : ℝ) : EReal), ⟨0, rfl, hP 0⟩, EReal.coe_lt_top 0⟩
    | coe r => exact ⟨((r - 1 : ℝ) : EReal), ⟨r - 1, rfl, hP (r - 1)⟩,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma le_of_altBSDim_cover {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
    (F : ℕ → Finset (Multiplicative ℤ)) (H : Set X) (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hb : 0 < b)
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ s : ℝ≥0, (s : ℝ) < b →
      ENNReal.ofReal c ≤ altBSPremeasure F (1 : C(X, ℝ)) H (s : ℝ) 0 ε) :
    ENNReal.ofReal b ≤ bsDim F (1 : C(X, ℝ)) H := by
  rw [bsDim_eq_altBSDim F (fun _ ↦ zero_lt_one) H, altBSDim_def]
  refine le_trans ?_ (le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSScaleDim F 1 H e) ε hε)
  rw [altBSScaleDim_def]; refine le_iInf₂ fun s hs0 ↦ ?_; by_contra! hlt
  have hs_lt : (s : ℝ) < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp (ENNReal.ofReal_coe_nnreal ▸ hlt)
  rw [altBSMeasure_def] at hs0
  exact (ENNReal.ofReal_pos.mpr hc |>.trans_le
    ((hcov s hs_lt).trans (le_iSup (fun N ↦ altBSPremeasure F 1 H (s : ℝ) N ε) 0))).ne' hs0

private lemma coverPre_empty_zero {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    ⨅ (u : ℕ → Option (X × ℕ)) (_ : ∀ i p, u i = some p → N ≤ p.2)
      (_ : (∅ : Set X) ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
      ∑' i, (match u i with | none => 0 | some p => w p) = 0 :=
  nonpos_iff_eq_zero.mp ((iInf_le_of_le (fun _ ↦ none)
    (iInf₂_le (fun _ _ h ↦ by simp at h) (empty_subset _))).trans_eq (by simp))

private noncomputable def cePackPre {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (U : Set X) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (u : ℕ → Option (X × ℕ)) (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ U)
    (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
      Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
        (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
    ∑' i : ℕ, match u i with | none => 0 | some p => w p

private lemma cePackPre_empty_outer {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    ⨅ (U : ℕ → Set X) (_ : (∅ : Set X) ⊆ ⋃ i, U i),
      ∑' i, ⨅ N : ℕ, cePackPre F (U i) N ε w = 0 := by
  have h0 : ⨅ N : ℕ, cePackPre F (∅ : Set X) N ε w = 0 := nonpos_iff_eq_zero.mp
    ((iInf_le _ 0).trans (iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun _ ↦ by
      have hnone : ∀ i, u i = none := fun i ↦ by
        cases h : u i with | none => rfl | some p => exact (Set.notMem_empty p.1 (hu i p h).2).elim
      simp [hnone]))
  exact nonpos_iff_eq_zero.mp ((iInf₂_le (fun _ : ℕ ↦ (∅ : Set X)) (empty_subset _)).trans_eq
    (by simp_rw [h0, tsum_zero]))

/-- On `(Multiplicative ℤ, ShiftSeq Bool)` with `stdFolner` and `Φ = 1`, the empty subset `H = ∅`
has BS dimension `0`, while `pesinPitskelPressure stdFolner (-(t • 1)) ∅ = ⊥ ≠ 0` for every
`t : ℝ`, so Bowen's equation has no real root. -/
theorem empty_bsDim_and_pesinPitskelPressure :
    bsDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) (∅ : Set (ShiftSeq Bool)) = 0 ∧
      ∀ t : ℝ, pesinPitskelPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ))))
        (∅ : Set (ShiftSeq Bool)) = ⊥ ∧
        pesinPitskelPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ))))
          (∅ : Set (ShiftSeq Bool)) ≠ 0 := by
  refine ⟨by rw [bsDim_def]; exact nonpos_iff_eq_zero.mp (iSup₂_le fun ε _ ↦ by
    rw [bsScaleDim_def]; refine (iInf₂_le (0 : ℝ≥0) ?_).trans_eq (by simp)
    rw [bsMeasure_def, ENNReal.iSup_eq_zero]; intro N; rw [bsPremeasure_def]
    exact coverPre_empty_zero stdFolner N ε _), fun t ↦ ?_⟩
  have hbot : pesinPitskelPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ)))) ∅ = ⊥ := by
    rw [pesinPitskelPressure_def]; refine eq_bot_iff.mpr (iSup₂_le fun ε _ ↦ ?_)
    rw [pesinPitskelScalePressure_def, le_bot_iff]
    refine sInf_ereal_eq_bot_of_all_zero fun s ↦ ?_
    rw [pesinPitskelMeasure_def, ENNReal.iSup_eq_zero]; intro N; rw [pesinPitskelPremeasure_def]
    exact coverPre_empty_zero stdFolner N ε _
  exact ⟨hbot, hbot ▸ EReal.bot_ne_zero⟩

/-- On `(Multiplicative ℤ, ShiftSeq Bool)` with `stdFolner` and `Φ = 1`, the empty subset `H = ∅`
has BS packing dimension `0`, while `packingPressure stdFolner (-(t • 1)) ∅ = ⊥ ≠ 0` for every
`t : ℝ`, so Bowen's packing pressure equation has no real root. -/
theorem empty_bsPackingDim_and_packingPressure :
    bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) (∅ : Set (ShiftSeq Bool)) = 0 ∧
      ∀ t : ℝ, packingPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ))))
        (∅ : Set (ShiftSeq Bool)) = ⊥ ∧
        packingPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ))))
          (∅ : Set (ShiftSeq Bool)) ≠ 0 := by
  refine ⟨by rw [bsPackingDim_def]; exact nonpos_iff_eq_zero.mp (iSup₂_le fun ε _ ↦ by
    rw [bsPackingScaleDim_def]; refine (iInf₂_le (0 : ℝ≥0) ?_).trans_eq (by simp)
    rw [bsPackingOuterMeasure_def]; simp_rw [bsPackingMeasure_def, bsPackingPremeasure_def]
    exact cePackPre_empty_outer stdFolner ε _), fun t ↦ ?_⟩
  have hbot : packingPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ)))) ∅ = ⊥ := by
    rw [packingPressure_def]; refine eq_bot_iff.mpr (iSup₂_le fun ε _ ↦ ?_)
    rw [packingScalePressure_def, le_bot_iff]
    refine sInf_ereal_eq_bot_of_all_zero fun s ↦ ?_
    rw [packingOuterMeasure_def]; simp_rw [packingMeasure_def, packingPremeasure_def]
    exact cePackPre_empty_outer stdFolner ε _
  exact ⟨hbot, hbot ▸ EReal.bot_ne_zero⟩

private noncomputable def gridPt {M : ℕ} (hM : 2 ≤ M) (k : Fin M) : unitInterval :=
  ⟨(k.1 : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity : (0 : ℝ) < M)).mpr (by exact_mod_cast k.2.le)⟩

private noncomputable def gridAtomMeasure {M : ℕ} (hM : 2 ≤ M) : Measure unitInterval :=
  Measure.sum fun k : Fin M ↦ (M : ℝ≥0∞)⁻¹ • Measure.dirac (gridPt hM k)

private lemma isProbabilityMeasure_gridAtomMeasure {M : ℕ} (hM : 2 ≤ M) :
    IsProbabilityMeasure (gridAtomMeasure hM) where
  measure_univ := by
    rw [gridAtomMeasure, Measure.sum_apply_of_countable, tsum_fintype]
    simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M)

private noncomputable def gridShiftMeasure {M : ℕ} (hM : 2 ≤ M) :
    Measure (ShiftSeq unitInterval) :=
  let _ := isProbabilityMeasure_gridAtomMeasure hM
  (Measure.infinitePi fun _ : ℤ ↦ gridAtomMeasure hM).map (shiftSeqHomeomorph unitInterval).symm

private lemma isProbabilityMeasure_gridShiftMeasure {M : ℕ} (hM : 2 ≤ M) :
    IsProbabilityMeasure (gridShiftMeasure hM) :=
  let _ := isProbabilityMeasure_gridAtomMeasure hM
  (Measure.isProbabilityMeasure_map_iff
    (shiftSeqHomeomorph unitInterval).symm.measurable.aemeasurable).mpr inferInstance

private lemma gridShiftMeasure_actionBowenBall_le {M : ℕ} (hM : 2 ≤ M)
    (x : ShiftSeq unitInterval) (n : ℕ) :
    gridShiftMeasure hM
        (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x (1 / (4 * (M : ℝ)))) ≤
      ENNReal.ofReal (Real.exp (-Real.log (M : ℝ) * ((n : ℝ) + 1))) := by
  classical
  have _ := isProbabilityMeasure_gridAtomMeasure hM; have hM_pos : (0 : ℝ) < M := by positivity
  let I_n : Finset ℤ := Finset.Ico (0 : ℤ) ((n : ℤ) + 1)
  let t : ℤ → Set unitInterval := fun j ↦ Metric.ball (x.val j) (1 / (4 * (M : ℝ)))
  have hsub : (shiftSeqHomeomorph unitInterval).symm ⁻¹'
      actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x (1 / (4 * (M : ℝ))) ⊆
      (I_n : Set ℤ).pi t := fun f hf j hj ↦ by
    have hd := (dist_zero_le_dist_shiftSeq _ _).trans_lt (mem_actionBowenBall_iff.mp hf _
      ((stdFolner_def n).symm ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
    simp only [shiftSeqHomeomorph_symm_apply, shiftSeq_smul_val, toAdd_ofAdd, zero_add] at hd
    exact Metric.mem_ball.mpr hd
  rw [gridShiftMeasure, Measure.map_apply (shiftSeqHomeomorph unitInterval).symm.measurable
    (isOpen_actionBowenBall (stdFolner n).finite_toSet x (1 / (4 * (M : ℝ)))).measurableSet]
  refine (measure_mono hsub).trans ((by
    rw [Measure.infinitePi_pi _ fun _ _ ↦ Metric.isOpen_ball.measurableSet]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    rw [gridAtomMeasure, Measure.sum_apply_of_countable, tsum_fintype]
    let P : Finset (Fin M) := Finset.univ.filter (gridPt hM · ∈ t j)
    have hcard : P.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
      have hd12 : dist (gridPt hM k₁) (gridPt hM k₂) < 1 / (2 * (M : ℝ)) :=
        (dist_triangle _ (x.val j) _).trans_lt ((add_lt_add
          (Metric.mem_ball.mp (Finset.mem_filter.mp hk₁).2)
          (by rw [dist_comm]; exact Metric.mem_ball.mp (Finset.mem_filter.mp hk₂).2)).trans_eq
          (by field_simp [hM_pos.ne']; ring))
      rw [Subtype.dist_eq, Real.dist_eq] at hd12; dsimp only [gridPt] at hd12
      rw [← sub_div, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos] at hd12
      have hdiff : |(k₁.1 : ℝ) - (k₂.1 : ℝ)| < 1 / 2 := by
        linarith [show 1 / (2 * (M : ℝ)) * (M : ℝ) = 1 / 2 by field_simp [hM_pos.ne']]
      ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)] at hdiff; linarith
      · have : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)] at hdiff; linarith
    have hterm : ∀ k : Fin M, ((M : ℝ≥0∞)⁻¹ • Measure.dirac (gridPt hM k)) (t j) =
        if k ∈ P then (M : ℝ≥0∞)⁻¹ else 0 := fun k ↦ by
      rw [smul_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, smul_eq_mul]
      split_ifs with hk
      · rw [Set.indicator_of_mem (Finset.mem_filter.mp hk).2, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem
          (fun hmem ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)), mul_zero]
    change ∑ k : Fin M, ((M : ℝ≥0∞)⁻¹ • Measure.dirac (gridPt hM k)) (t j) ≤ _
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le).trans_eq (one_mul _) :
    _ ≤ ∏ _j ∈ I_n, (M : ℝ≥0∞)⁻¹).trans_eq ?_)
  rw [Finset.prod_const, show I_n.card = n + 1 by dsimp only [I_n]; rw [Int.card_Ico]; omega,
    show (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp (-Real.log (M : ℝ))) by
      rw [Real.exp_neg, Real.exp_log hM_pos, ENNReal.ofReal_inv_of_pos hM_pos,
        ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- On `(Multiplicative ℤ, ShiftSeq unitInterval)` with `stdFolner` and `Φ = 1`, the full space
`H = Set.univ` is nonempty and compact, has infinite BS dimension `bsDim = ⊤`, and satisfies
`pesinPitskelPressure stdFolner (-(t • 1)) Set.univ ≠ 0` for every `t : ℝ`. -/
theorem shiftSeq_unitInterval_bsDim_eq_top :
    bsDim stdFolner (1 : C(ShiftSeq unitInterval, ℝ))
        (Set.univ : Set (ShiftSeq unitInterval)) = ⊤ ∧
      ∀ t : ℝ, pesinPitskelPressure stdFolner (-(t • (1 : C(ShiftSeq unitInterval, ℝ))))
        (Set.univ : Set (ShiftSeq unitInterval)) ≠ 0 := by
  have htop : bsDim stdFolner (1 : C(ShiftSeq unitInterval, ℝ)) Set.univ = ⊤ := by
    rw [eq_top_iff]
    refine le_of_tendsto' (x := atTop)
      (f := fun M : ℕ ↦ ENNReal.ofReal (Real.log ((M + 2 : ℕ) : ℝ)))
      (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))) fun M ↦ ?_
    have hK : 2 ≤ M + 2 := by omega
    have _ := isProbabilityMeasure_gridShiftMeasure hK
    refine le_of_altBSDim_cover stdFolner Set.univ (1 / (4 * ((M + 2 : ℕ) : ℝ))) (by positivity)
      (Real.log ((M + 2 : ℕ) : ℝ)) (Real.log_pos (by exact_mod_cast (by omega : 1 < M + 2)))
      1 zero_lt_one fun s hs_lt ↦ ?_
    rw [ENNReal.ofReal_one, altBSPremeasure_def]
    refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    refine (measure_univ.symm.trans_le ((measure_mono (μ := gridShiftMeasure hK) hcov).trans
      (measure_iUnion_le _))).trans (tsum_le_tsum fun i ↦ ?_)
    cases u i with
    | none => simp
    | some p =>
      rw [show (⋃ q ∈ (some p : Option (ShiftSeq unitInterval × ℕ)),
          actionBowenBall (stdFolner q.2 : Set (Multiplicative ℤ)) q.1
            (1 / (4 * ((M + 2 : ℕ) : ℝ)))) =
          actionBowenBall (stdFolner p.2 : Set (Multiplicative ℤ)) p.1
            (1 / (4 * ((M + 2 : ℕ) : ℝ))) by ext; simp]
      refine (gridShiftMeasure_actionBowenBall_le hK p.1 p.2).trans ?_
      dsimp only
      rw [orbitPotentialSum_one, card_stdFolner]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hn1 : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
      push_cast at hs_lt ⊢; nlinarith
  refine ⟨htop, fun t ht0 ↦ ?_⟩
  have hdim := bsDim_eq_ofReal_of_pesinPitskelPressure_eq_zero stdFolner
    (fun _ ↦ zero_lt_one) Set.univ_nonempty ht0
  rw [htop] at hdim; exact ENNReal.ofReal_ne_top hdim.symm

private lemma finset_sum_le_cePackPre {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (U : Set X) (n N : ℕ) (hn : N ≤ n) (ε : ℝ) (w : X × ℕ → ℝ≥0∞)
    (J : Finset U) (hJdisj : (J : Set U).Pairwise (fun x y ↦
      Disjoint (actionBowenClosedBall (F n : Set G) x.1 ε)
        (actionBowenClosedBall (F n : Set G) y.1 ε))) :
    ∑ x ∈ J, w (x.1, n) ≤ cePackPre F U N ε w := by
  classical
  let e : Fin J.card ≃ J := (Finset.equivFin J).symm
  let u : ℕ → Option (X × ℕ) := fun k ↦ if hk : k < J.card then some ((e ⟨k, hk⟩).1.1, n) else none
  have hu1 : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ U := fun i p hi ↦ by
    dsimp only [u] at hi; split_ifs at hi with hk; cases hi; exact ⟨hn, (e ⟨i, hk⟩).1.2⟩
  have hu2 : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
      Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
        (actionBowenClosedBall (F q.2 : Set G) q.1 ε) := fun i j hij p hp q hq ↦ by
    dsimp only [u] at hp hq; split_ifs at hp with hi
    · split_ifs at hq with hj
      · rw [Option.mem_def, Option.some.injEq] at hp hq; subst hp hq
        exact hJdisj (e ⟨i, hi⟩).2 (e ⟨j, hj⟩).2
          (Subtype.coe_injective.ne (e.injective.ne fun h ↦ hij (congrArg Fin.val h)))
      · simp at hq
    · simp at hp
  rw [cePackPre]; refine (le_iSup_of_le u (le_iSup₂_of_le hu1 hu2 le_rfl)).trans_eq' ?_
  dsimp only [u]; rw [tsum_eq_sum (s := Finset.range J.card)]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun k _ ↦ by simp [k.2]).trans
      ((e.sum_comp (fun x : J ↦ w (x.1.1, n))).trans
        (Finset.sum_coe_sort J (fun x : U ↦ w (x.1, n))))
  · intro k hk; rw [Finset.mem_range] at hk; rw [dite_eq_right (fun h ↦ False.elim (hk h))]

private lemma closedSupOrbitPotentialSum_one {G X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (F : Finset G) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    closedSupOrbitPotentialSum F (1 : C(X, ℝ)) x ε = (F.card : ℝ) := by
  refine le_antisymm ?_ (by
    simpa [orbitPotentialSum_one] using
      orbitPotentialSum_le_closedSupOrbitPotentialSum_self F (1 : C(X, ℝ)) x hε.le)
  have hosc0 : potOsc (1 : C(X, ℝ)) ε = 0 := le_antisymm (by
    rw [potOsc_def]; refine csSup_le ⟨0, x, x, by linarith [dist_self x], by simp⟩ ?_
    rintro _ ⟨a, b, _, rfl⟩; simp) (potOsc_nonneg _ _)
  simpa [orbitPotentialSum_one, hosc0] using closedSupOrbitPotentialSum_le_add_osc F 1 x hε

private lemma gridShiftMeasure_packOuter_ge_one {M : ℕ} (hM : 2 ≤ M)
    (w : ShiftSeq unitInterval × ℕ → ℝ≥0∞)
    (hw : ∀ (x : ShiftSeq unitInterval) (N : ℕ),
      ENNReal.ofReal (Real.exp (-Real.log (M : ℝ) * ((N : ℝ) + 1))) ≤ w (x, N)) :
    (1 : ℝ≥0∞) ≤ ⨅ (U : ℕ → Set (ShiftSeq unitInterval)) (_ : Set.univ ⊆ ⋃ i, U i),
      ∑' i, ⨅ N : ℕ, cePackPre stdFolner (U i) N (1 / (24 * (M : ℝ))) w := by
  have _ := isProbabilityMeasure_gridShiftMeasure hM
  have hε : (0 : ℝ) < 1 / (24 * (M : ℝ)) := by positivity
  refine le_iInf fun U ↦ le_iInf fun hcov ↦ (measure_univ.symm.trans_le
    ((measure_mono (μ := gridShiftMeasure hM) hcov).trans (measure_iUnion_le U))).trans
    (tsum_le_tsum fun i ↦ le_iInf fun N ↦ ?_)
  obtain ⟨J, hJpair, hcov5⟩ := exists_finset_actionBowenClosedBall_five_cover
    (stdFolner N) (fun x : U i ↦ x.1) hε
  have hJdisj : (J : Set (U i)).Pairwise (fun x y ↦
      Disjoint (actionBowenClosedBall (stdFolner N : Set (Multiplicative ℤ)) x.1
          (1 / (24 * (M : ℝ))))
        (actionBowenClosedBall (stdFolner N : Set (Multiplicative ℤ)) y.1
          (1 / (24 * (M : ℝ))))) := fun x hx y hy hxy ↦ by
    dsimp only
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun ⟨z, hzx, hzy⟩ ↦ Set.disjoint_left.mp (hJpair hx hy hxy) ⟨z, hzy, hzx⟩
      ⟨y.1, mem_actionBowenClosedBall_self _ y.1 hε.le, mem_actionBowenClosedBall_self _ y.1 hε.le⟩
  have hUcov : U i ⊆ ⋃ x ∈ J, actionBowenBall (stdFolner N : Set (Multiplicative ℤ)) x.1
      (1 / (4 * (M : ℝ))) := fun y hy ↦ by
    have h5lt : 5 * (1 / (24 * (M : ℝ))) < 1 / (4 * (M : ℝ)) := by
      have hM0 : (0 : ℝ) < M := by positivity
      calc 5 * (1 / (24 * (M : ℝ))) = (5 / 24) / (M : ℝ) := by ring
        _ < (1 / 4) / (M : ℝ) := div_lt_div_of_pos_right (by norm_num) hM0
        _ = 1 / (4 * (M : ℝ)) := by ring
    rcases mem_iUnion₂.mp (hcov5 (mem_iUnion.mpr
      ⟨⟨y, hy⟩, mem_actionBowenClosedBall_self _ y hε.le⟩)) with ⟨x, hxJ, hyx⟩
    exact mem_biUnion hxJ (mem_actionBowenBall_iff.mpr fun g hg ↦
      (mem_actionBowenClosedBall_iff.mp hyx g hg).trans_lt h5lt)
  exact ((measure_mono hUcov).trans ((measure_biUnion_finset_le J _).trans
    (Finset.sum_le_sum fun x _ ↦
      (gridShiftMeasure_actionBowenBall_le hM x.1 N).trans (hw x.1 N)))).trans
    (finset_sum_le_cePackPre stdFolner (U i) N N le_rfl (1 / (24 * (M : ℝ))) w J hJdisj)

/-- On `(Multiplicative ℤ, ShiftSeq unitInterval)` with `stdFolner` and `Φ = 1`, the full space
`H = Set.univ` has infinite BS packing dimension `bsPackingDim = ⊤`, and satisfies
`packingPressure stdFolner (-(t • 1)) Set.univ ≠ 0` (in fact `= ⊤`) for every `t : ℝ`. -/
theorem shiftSeq_unitInterval_bsPackingDim_eq_top :
    bsPackingDim stdFolner (1 : C(ShiftSeq unitInterval, ℝ))
        (Set.univ : Set (ShiftSeq unitInterval)) = ⊤ ∧
      ∀ t : ℝ, packingPressure stdFolner (-(t • (1 : C(ShiftSeq unitInterval, ℝ))))
        (Set.univ : Set (ShiftSeq unitInterval)) ≠ 0 := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [eq_top_iff]
    refine le_of_tendsto' (x := atTop)
      (f := fun M : ℕ ↦ ENNReal.ofReal (Real.log ((M + 2 : ℕ) : ℝ)))
      (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))) fun M ↦ ?_
    have hK : 2 ≤ M + 2 := by omega
    have hε : (0 : ℝ) < 1 / (24 * ((M + 2 : ℕ) : ℝ)) := by positivity
    have hlog_pos : 0 < Real.log ((M + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M + 2))
    rw [bsPackingDim_def]; refine le_trans ?_ (le_iSup₂ (f := fun e (_ : 0 < e) ↦
      bsPackingScaleDim stdFolner 1 Set.univ e) (1 / (24 * ((M + 2 : ℕ) : ℝ))) hε)
    rw [bsPackingScaleDim_def]; refine le_iInf₂ fun s hs0 ↦ ?_; by_contra! hlt
    have hs_lt : (s : ℝ) < Real.log ((M + 2 : ℕ) : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hlog_pos).mp (ENNReal.ofReal_coe_nnreal ▸ hlt)
    have hone : (1 : ℝ≥0∞) ≤ bsPackingOuterMeasure stdFolner
        (1 : C(ShiftSeq unitInterval, ℝ)) Set.univ (s : ℝ)
        (1 / (24 * ((M + 2 : ℕ) : ℝ))) := by
      rw [bsPackingOuterMeasure_def]; simp_rw [bsPackingMeasure_def, bsPackingPremeasure_def]
      refine gridShiftMeasure_packOuter_ge_one hK _ fun x N ↦ ?_
      rw [closedSupOrbitPotentialSum_one (stdFolner N) x hε, card_stdFolner]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      push_cast at hs_lt ⊢; nlinarith
    exact zero_lt_one.trans_le hone |>.ne' hs0
  · suffices htop : packingPressure stdFolner (-(t • (1 : C(ShiftSeq unitInterval, ℝ))))
        (Set.univ : Set (ShiftSeq unitInterval)) = ⊤ by rw [htop]; exact EReal.top_ne_zero
    have hge_real : ∀ r : ℝ, ((r + 1 : ℝ) : EReal) ≤
        packingPressure stdFolner (-(t • (1 : C(ShiftSeq unitInterval, ℝ)))) Set.univ := fun r ↦ by
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.exp (|r| + |t| + 2))
      have hK2 : 2 ≤ max M 2 := le_max_right M 2
      have hlog_gt : |r| + |t| + 2 < Real.log ((max M 2 : ℕ) : ℝ) := by
        rw [← Real.log_exp (|r| + |t| + 2)]
        exact Real.log_lt_log (Real.exp_pos _) (hM_gt.trans_le (by exact_mod_cast le_max_left M 2))
      have hε : (0 : ℝ) < 1 / (24 * ((max M 2 : ℕ) : ℝ)) := by positivity
      rw [packingPressure_def]
      refine le_trans ?_ (le_iSup₂ (f := fun e (_ : 0 < e) ↦
        packingScalePressure stdFolner (-(t • 1)) Set.univ e) (1 / (24 * ((max M 2 : ℕ) : ℝ))) hε)
      rw [packingScalePressure_def]; refine le_sInf ?_; rintro _ ⟨s, rfl, hs0⟩
      by_contra! hs_lt; have hs_lt' : s < r + 1 := EReal.coe_lt_coe_iff.mp hs_lt
      have hone : (1 : ℝ≥0∞) ≤ packingOuterMeasure stdFolner
          (-(t • (1 : C(ShiftSeq unitInterval, ℝ)))) Set.univ s
          (1 / (24 * ((max M 2 : ℕ) : ℝ))) := by
        rw [packingOuterMeasure_def]; simp_rw [packingMeasure_def, packingPremeasure_def]
        refine gridShiftMeasure_packOuter_ge_one hK2 _ fun x N ↦ ?_
        rw [orbitPotentialSum_neg, orbitPotentialSum_smul, orbitPotentialSum_one, card_stdFolner]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hts : t + s ≤ Real.log ((max M 2 : ℕ) : ℝ) := by
          linarith [le_abs_self r, le_abs_self t]
        rw [Nat.cast_add, Nat.cast_one]; nlinarith
      exact zero_lt_one.trans_le hone |>.ne' hs0
    rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
    cases b using EReal.rec with
    | top => exact absurd hb (lt_irrefl _)
    | bot => exact (EReal.bot_lt_coe 1).trans_le (by simpa using hge_real 0)
    | coe r => exact (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).trans_le (hge_real r)

end BowenAndPackingCounterexamples

section FixedScaleRem28

/-- Product shift action of `Multiplicative ℤ` on `ShiftSeq Bool × unitInterval`. -/
noncomputable instance instMulActionProdShiftUnit :
    MulAction (Multiplicative ℤ) (ShiftSeq Bool × unitInterval) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

/-- Continuity of the product shift action on `ShiftSeq Bool × unitInterval`. -/
instance instContinuousConstSMulProdShiftUnit :
    ContinuousConstSMul (Multiplicative ℤ) (ShiftSeq Bool × unitInterval) where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd

private noncomputable def remPot : C(ShiftSeq Bool × unitInterval, ℝ) where
  toFun p := 1 + 4 * max ((p.2 : ℝ) - 3 / 4) 0
  continuous_toFun := continuous_const.add (continuous_const.mul
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).max continuous_const))

private lemma remPot_pos (p : ShiftSeq Bool × unitInterval) : 0 < remPot p := by
  have hmax : 0 ≤ max ((p.2 : ℝ) - 3 / 4) 0 := le_max_right _ _
  change 0 < 1 + 4 * max ((p.2 : ℝ) - 3 / 4) 0; linarith

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def fairShiftMeas : Measure (ShiftSeq Bool) :=
  let _ : IsProbabilityMeasure (bernoulliMeasure true false halfUnit) := inferInstance
  (Measure.infinitePi fun _ : ℤ ↦ bernoulliMeasure true false halfUnit).map
    (shiftSeqHomeomorph Bool).symm

private lemma isProbabilityMeasure_fairShiftMeas : IsProbabilityMeasure fairShiftMeas :=
  let _ : IsProbabilityMeasure (bernoulliMeasure true false halfUnit) := inferInstance
  (Measure.isProbabilityMeasure_map_iff
    (shiftSeqHomeomorph Bool).symm.measurable.aemeasurable).mpr inferInstance

private noncomputable def remMeas : Measure (ShiftSeq Bool × unitInterval) :=
  fairShiftMeas.prod (Measure.dirac (0 : unitInterval))

private lemma isProbabilityMeasure_remMeas : IsProbabilityMeasure remMeas :=
  have _ := isProbabilityMeasure_fairShiftMeas
  ⟨by rw [remMeas, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, one_mul]⟩

private lemma remMeas_ball_le (p : ShiftSeq Bool × unitInterval) (n : ℕ) :
    remMeas (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) p (3 / 4)) ≤
      ENNReal.ofReal (Real.exp (-Real.log 2 * ((n : ℝ) + 1))) := by
  have _ := isProbabilityMeasure_fairShiftMeas
  let _ : IsProbabilityMeasure (bernoulliMeasure true false halfUnit) := inferInstance
  let I_n := Finset.Ico (0 : ℤ) ((n : ℤ) + 1)
  let B₁ : Set (ShiftSeq Bool) :=
    {x : ShiftSeq Bool | ∀ j ∈ I_n, x.val j ∈ ({p.1.val j} : Set Bool)}
  have hsub : actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) p (3 / 4) ⊆ B₁ ×ˢ Set.univ :=
    fun q hq ↦ ⟨fun j hj ↦ by
      have hlt := ((dist_zero_le_dist_shiftSeq _ _).trans (le_max_left _ _)).trans_lt
        (mem_actionBowenBall_iff.mp hq _
          ((stdFolner_def n).symm ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
      simp only [HSMul.hSMul, SMul.smul, toAdd_ofAdd, zero_add, dist_bool_eq_ite] at hlt
      by_contra hne; rw [Set.mem_singleton_iff] at hne
      rw [ite_eq_right (fun h ↦ False.elim (hne h))] at hlt; linarith, Set.mem_univ _⟩
  refine (measure_mono hsub).trans ?_; rw [remMeas, Measure.prod_prod, measure_univ, mul_one]
  rw [fairShiftMeas, shiftSeq_bool_infinitePi_map_pi_eq _ I_n _]
  have hterm : ∀ j ∈ I_n, (bernoulliMeasure true false halfUnit) {p.1.val j} =
      ENNReal.ofReal (Real.exp (-Real.log 2)) := fun j _ ↦ by
    have hval : (bernoulliMeasure true false halfUnit) {p.1.val j} =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      cases p.1.val j
      · rw [bernoulliMeasure_apply_of_notMem_of_mem _ MeasurableSet.of_discrete (by simp) rfl]
        congr 1; apply Subtype.ext; change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num
      · rw [bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete rfl (by simp)]
        rfl
    rw [hval, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    norm_num [ENNReal.coe_div, ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const,
    show I_n.card = n + 1 by dsimp only [I_n]; rw [Int.card_Ico]; omega,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine le_of_eq (congrArg ENNReal.ofReal (congrArg Real.exp ?_)); push_cast; ring

/-- Counterexample to `Remark \ref{rem2.8}(2)` at fixed scale `ε = 3 / 4`: on
`ShiftSeq Bool × unitInterval` with `stdFolner`, positive continuous potential `remPot`, and Borel
probability measure `remMeas`, the center-evaluated Katok dimension at scale `3 / 4` satisfies
`katokBSScaleDim ≥ log 2`, whereas the supremum-evaluated threshold satisfies
`⨆ δ ∈ Ioo 0 1, altKatokBSScaleThreshold ≤ log 2 / 2 < log 2`. -/
theorem exists_fixedScale_counterexample_rem28 :
    ∃ (F : ℕ → Finset (Multiplicative ℤ)) (Φ : C(ShiftSeq Bool × unitInterval, ℝ))
      (μ : Measure (ShiftSeq Bool × unitInterval)) (ε : ℝ),
      IsFolnerSeq F ∧ (∀ p, 0 < Φ p) ∧ IsProbabilityMeasure μ ∧ 0 < ε ∧
      katokBSScaleDim F Φ μ ε ≠
        ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1), altKatokBSScaleThreshold F Φ μ ε δ := by
  have _ := isProbabilityMeasure_remMeas
  let S₀ : Set (ShiftSeq Bool × unitInterval) := Set.univ ×ˢ {(0 : unitInterval)}
  have hS_meas : MeasurableSet S₀ := (isClosed_univ.prod isClosed_singleton).measurableSet
  have hS : remMeas S₀ = 1 := by
    rw [remMeas, Measure.prod_prod]; have _ := isProbabilityMeasure_fairShiftMeas
    rw [measure_univ, Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, mul_one]
  have hlower : ENNReal.ofReal (Real.log 2) ≤ katokBSScaleDim stdFolner remPot remMeas (3 / 4) := by
    rw [katokBSScaleDim_def]
    refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Ioo 0 1) ↦
      katokBSScaleThreshold stdFolner remPot remMeas (3 / 4) δ) (1 / 2 : ℝ) (by norm_num))
    rw [katokBSScaleThreshold_def]; refine le_iInf₂ fun s hs0 ↦ ?_; by_contra! hlt
    have hs_lt : (s : ℝ) < Real.log 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mp (ENNReal.ofReal_coe_nnreal ▸ hlt)
    have hpre : ENNReal.ofReal (1 / 2) ≤
        katokBSPremeasure stdFolner remPot remMeas (s : ℝ) 0 (3 / 4) (1 / 2) := by
      rw [katokBSPremeasure_def]; refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
      let B : ℕ → Set (ShiftSeq Bool × unitInterval) := fun i ↦
        ⋃ p ∈ u i, actionBowenBall (stdFolner p.2 : Set (Multiplicative ℤ)) p.1 (3 / 4)
      have hsub_compl : remMeas (⋃ i, B i) ≤ remMeas ((⋃ i, B i) ∩ S₀) := by
        have hc : remMeas S₀ᶜ = 0 := by
          have h := measure_compl hS_meas (measure_ne_top remMeas _)
          rw [hS, measure_univ, tsub_self] at h; exact h
        exact ((measure_mono fun y hy ↦ by
          by_cases hys : y ∈ S₀
          · exact Or.inl ⟨hy, hys⟩
          · exact Or.inr hys).trans (measure_union_le ((⋃ i, B i) ∩ S₀) S₀ᶜ)).trans_eq
          (by rw [hc, add_zero])
      have hterm : ∀ i, remMeas (B i ∩ S₀) ≤ match u i with
          | none => 0
          | some p => ENNReal.ofReal
              (Real.exp (-(s : ℝ) * orbitPotentialSum (stdFolner p.2) remPot p.1)) := fun i ↦ by
        cases h : u i with
        | none => simp [B, h]
        | some p =>
          by_cases hne : (actionBowenBall (stdFolner p.2 : Set (Multiplicative ℤ)) p.1 (3 / 4) ∩
              S₀).Nonempty
          · obtain ⟨⟨z, t₀⟩, hzb, hzt⟩ := hne
            have ht₀ : t₀ = 0 := by simpa [S₀] using hzt.2
            subst ht₀
            have hp_lt : (p.1.2 : ℝ) < 3 / 4 := by
              have h0 : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) ((p.2 : ℤ) + 1) :=
                Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
              have hd := (le_max_right _ _).trans_lt (mem_actionBowenBall_iff.mp hzb
                (Multiplicative.ofAdd 0) ((stdFolner_def p.2).symm ▸
                  Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0, rfl⟩)))
              simp only [HSMul.hSMul, SMul.smul, Subtype.dist_eq, Real.dist_eq] at hd
              change |(0 : ℝ) - (p.1.2 : ℝ)| < 3 / 4 at hd
              rw [zero_sub, abs_neg, abs_of_nonneg p.1.2.2.1] at hd; exact hd
            have horb : orbitPotentialSum (stdFolner p.2) remPot p.1 = (p.2 : ℝ) + 1 := by
              rw [orbitPotentialSum_apply, Finset.sum_congr rfl fun g _ ↦ by
                change 1 + 4 * max ((p.1.2 : ℝ) - 3 / 4) 0 = 1
                rw [max_eq_right (by linarith)]; ring,
                Finset.sum_const, card_stdFolner, nsmul_eq_mul, mul_one]; push_cast; rfl
            refine ((measure_mono (Set.inter_subset_left.trans (by simp [B, h]))).trans
              (remMeas_ball_le p.1 p.2)).trans ?_
            dsimp only; rw [horb]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (neg_le_neg hs_lt.le) (by positivity)))
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            rw [show B i ∩ S₀ = ∅ by simpa [B, h] using hne, measure_empty]; exact bot_le
      have hcov' : ENNReal.ofReal (1 / 2) ≤ remMeas (⋃ i, B i) := by
        have hlt' : ENNReal.ofReal (1 - 1 / 2) < remMeas (⋃ i, B i) := by simpa [B] using hcov
        rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]; exact hlt'.le
      refine (hcov'.trans (hsub_compl.trans (by
        rw [Set.iUnion_inter]; exact measure_iUnion_le _))).trans
        (tsum_le_tsum fun i ↦ (hterm i).trans_eq ?_); cases u i <;> rfl
    rw [katokBSMeasure_def] at hs0
    exact ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
      (hpre.trans (le_iSup (fun N ↦ katokBSPremeasure stdFolner remPot remMeas
        (s : ℝ) N (3 / 4) (1 / 2)) 0))).ne' hs0
  have hupper : (⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
      altKatokBSScaleThreshold stdFolner remPot remMeas (3 / 4) δ) ≤
      ENNReal.ofReal (Real.log 2 / 2) := by
    refine iSup₂_le fun δ hδ ↦ ?_; rw [altKatokBSScaleThreshold_def]
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    by_cases hrtop : r = ⊤
    · exact hrtop ▸ le_top
    lift r to ℝ≥0 using hrtop
    have hr_gt : Real.log 2 / 2 < (r : ℝ) := by
      by_contra! hle
      have h1 : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal (Real.log 2 / 2) :=
        ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_coe_nnreal] at h1; exact not_lt_of_ge h1 hr
    refine iInf₂_le r ?_; rw [altKatokBSMeasure_def, ENNReal.iSup_eq_zero]; intro N
    refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_ofReal_exp_neg_mul_add (by linarith : 0 < 2 * (r : ℝ) - Real.log 2) 1).eventually
        (gt_mem_nhds (ENNReal.div_pos hη.ne' (by norm_num : (2 ^ 6 : ℝ≥0∞) ≠ ⊤))))
    let n := max N N₁
    let wordToSeq : (Fin (n + 7) → Bool) → ShiftSeq Bool := fun w ↦
      ⟨fun j ↦ if hj : -3 ≤ j ∧ j < (n : ℤ) + 4 then w ⟨(j + 3).toNat, by omega⟩ else false⟩
    let ctr : (Fin (n + 7) → Bool) → ShiftSeq Bool × unitInterval := fun w ↦ (wordToSeq w, halfUnit)
    have hcov_S₀ : S₀ ⊆ ⋃ w : Fin (n + 7) → Bool,
        actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) (ctr w) (3 / 4) := by
      rintro ⟨x, t₀⟩ hx0; have ht₀ : t₀ = 0 := by simpa [S₀] using hx0.2
      subst ht₀
      refine mem_iUnion.mpr ⟨fun k ↦ x.val ((k.1 : ℤ) - 3),
        mem_actionBowenBall_iff.mpr fun g hg ↦ ?_⟩
      rw [stdFolner_def] at hg
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨a, ha, rfl⟩
      rw [Finset.mem_Ico] at ha
      refine max_lt ?_ (by
        simp only [HSMul.hSMul, SMul.smul, Subtype.dist_eq, Real.dist_eq, ctr, halfUnit]
        change |(0 : ℝ) - (1 / 2 : ℝ)| < 3 / 4; norm_num)
      exact (dist_shiftSeq_bool_le_of_eq_on_Icc 3 fun k hk ↦ by
        have hka : -3 ≤ k + a ∧ k + a < (n : ℤ) + 4 := by
          have : -(3 : ℤ) ≤ k ∧ k ≤ 3 := by omega
          omega
        change x.val (k + a) = (wordToSeq fun k ↦ x.val ((k.1 : ℤ) - 3)).val (k + a)
        dsimp only [wordToSeq]; rw [dite_eq_left hka]; congr 1; omega).trans_lt (by norm_num)
    have hsup_ge : ∀ w : Fin (n + 7) → Bool,
        2 * ((n : ℝ) + 1) ≤ supOrbitPotentialSum (stdFolner n) remPot (ctr w) (3 / 4) := fun w ↦ by
      let y : ShiftSeq Bool × unitInterval := (wordToSeq w, 1)
      have hyB : y ∈ actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) (ctr w) (3 / 4) :=
        mem_actionBowenBall_iff.mpr fun g _ ↦ max_lt
          (by change dist (g • wordToSeq w) (g • wordToSeq w) < 3 / 4; rw [dist_self]; norm_num)
          (by simp only [HSMul.hSMul, SMul.smul, Subtype.dist_eq, Real.dist_eq]
              change |(1 : ℝ) - (halfUnit : ℝ)| < 3 / 4; dsimp [halfUnit]; norm_num)
      have hy_sum : orbitPotentialSum (stdFolner n) remPot y = 2 * ((n : ℝ) + 1) := by
        rw [orbitPotentialSum_apply, Finset.sum_congr rfl fun g _ ↦ by
          change 1 + 4 * max ((1 : ℝ) - 3 / 4) 0 = 2
          rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)]; ring,
          Finset.sum_const, card_stdFolner, nsmul_eq_mul]; push_cast; ring
      exact hy_sum ▸ orbitPotentialSum_le_supOrbitPotentialSum (stdFolner n) remPot hyB
    have hcard_eq : Fintype.card (Fin (n + 7) → Bool) = 2 ^ (n + 7) := by simp
    let e : Fin (2 ^ (n + 7)) ≃ (Fin (n + 7) → Bool) :=
      (Fin.castOrderIso hcard_eq.symm).toEquiv.trans (Fintype.equivFin _).symm
    let u : ℕ → Option ((ShiftSeq Bool × unitInterval) × ℕ) := fun i ↦
      if hi : i < 2 ^ (n + 7) then some (ctr (e ⟨i, hi⟩), n) else none
    have huN : ∀ i p, u i = some p → N ≤ p.2 := fun i p hi ↦ by
      dsimp only [u] at hi; split_ifs at hi with hlt; cases hi; exact le_max_left N N₁
    have hucov : ENNReal.ofReal (1 - δ) <
        remMeas (⋃ i, ⋃ p ∈ u i, actionBowenBall (stdFolner p.2 : Set (Multiplicative ℤ))
          p.1 (3 / 4)) := by
      have h1 : (1 : ℝ≥0∞) ≤ remMeas (⋃ i, ⋃ p ∈ u i,
          actionBowenBall (stdFolner p.2 : Set (Multiplicative ℤ)) p.1 (3 / 4)) := by
        rw [← hS]; refine measure_mono (hcov_S₀.trans fun z hz ↦ ?_)
        obtain ⟨w, hw⟩ := mem_iUnion.mp hz; obtain ⟨k, hk⟩ := e.surjective w
        exact mem_iUnion.mpr ⟨k.1, mem_iUnion₂.mpr ⟨(ctr (e ⟨k.1, k.2⟩), n),
          by dsimp only [u]; simp [k.2], by simpa [hk] using hw⟩⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [hδ.1])).trans_le
        (by simpa using h1)
    rw [altKatokBSPremeasure_def]; refine (iInf_le_of_le u (iInf₂_le huN hucov)).trans ?_
    rw [tsum_eq_sum (s := Finset.range (2 ^ (n + 7))) (fun i hi ↦ by
      rw [Finset.mem_range] at hi; dsimp only [u]; rw [dite_eq_right (fun h ↦ False.elim (hi h))])]
    have hterm_le : ∀ i ∈ Finset.range (2 ^ (n + 7)), (match u i with
          | none => 0
          | some p => ENNReal.ofReal
              (Real.exp (-(r : ℝ) * supOrbitPotentialSum (stdFolner p.2) remPot p.1 (3 / 4)))) ≤
          ENNReal.ofReal (Real.exp (-2 * (r : ℝ) * ((n : ℝ) + 1))) := fun i hi ↦ by
      rw [Finset.mem_range] at hi; dsimp only [u]; rw [dite_eq_left hi]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hle := hsup_ge (e ⟨i, hi⟩); have hr0 : 0 ≤ (r : ℝ) := r.2; nlinarith
    have hexp_eq : ((2 ^ (n + 7) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-2 * (r : ℝ) * ((n : ℝ) + 1))) =
        (2 ^ 6 : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(2 * (r : ℝ) - Real.log 2) * ((n : ℝ) + 1))) := by
      have h2eq : ((2 ^ (n + 7) : ℕ) : ℝ≥0∞) =
          (2 ^ 6 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (Real.log 2 * ((n : ℝ) + 1))) := by
        rw [show n + 7 = 6 + (n + 1) by omega, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        rw [show Real.log 2 * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        norm_cast
      rw [h2eq, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 3; ring
    have hcost_le : (∑ i ∈ Finset.range (2 ^ (n + 7)), match u i with
          | none => 0
          | some p => ENNReal.ofReal
              (Real.exp (-(r : ℝ) * supOrbitPotentialSum (stdFolner p.2) remPot p.1 (3 / 4)))) ≤
        (2 ^ 6 : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(2 * (r : ℝ) - Real.log 2) * ((n : ℝ) + 1))) :=
      (Finset.sum_le_sum hterm_le).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hexp_eq])
    have hfin : (2 ^ 6 : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(2 * (r : ℝ) - Real.log 2) * ((n : ℝ) + 1))) ≤ η :=
      (mul_le_mul_of_nonneg_left (hN₁ n (le_max_right N N₁)).le bot_le).trans ENNReal.mul_div_le
    convert hcost_le.trans hfin using 2; cases u _ <;> rfl
  refine ⟨stdFolner, remPot, remMeas, 3 / 4, isFolnerSeq_stdFolner, remPot_pos,
    isProbabilityMeasure_remMeas, by norm_num, fun heq ↦ ?_⟩
  exact not_lt_of_ge ((hlower.trans heq.le).trans hupper)
    ((ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mpr
      (half_lt_self (Real.log_pos one_lt_two)))

/-- Sharp global scale-limit repair of `Remark \ref{rem2.8}(2)`: although fixed-scale supremum-
and center-evaluated Katok thresholds can differ (`exists_fixedScale_counterexample_rem28`),
their `ε → 0⁺` limits agree (`katokBSDim F Φ μ`). -/
theorem katokBSDim_eq_iSup_altKatokBSScaleThreshold {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) :
    katokBSDim F Φ μ =
      ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
        altKatokBSScaleThreshold F Φ μ ε δ := by
  refine le_antisymm ?_ (iSup₂_le fun ε hε ↦ iSup₂_le fun δ hδ ↦ ?_)
  · rcases isEmpty_or_nonempty X with _ | _
    · rw [katokBSDim_def]
      refine iSup₂_mono fun ε _ ↦ ?_
      rw [katokBSScaleDim_def]
      refine iSup₂_mono fun δ _ ↦ le_of_eq ?_
      rw [katokBSScaleThreshold_def, altKatokBSScaleThreshold_def]
      refine iInf_congr fun s ↦ iInf_congr_Prop ?_ (fun _ ↦ rfl)
      simp only [katokBSMeasure_def, altKatokBSMeasure_def, katokBSPremeasure_def,
        altKatokBSPremeasure_def]
      have hpre : ∀ N : ℕ, katokBSPremeasure F Φ μ (s : ℝ) N ε δ =
          altKatokBSPremeasure F Φ μ (s : ℝ) N ε δ := fun N ↦ by
        rw [katokBSPremeasure_def, altKatokBSPremeasure_def]
        refine iInf_congr fun u ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ ?_
        refine tsum_congr fun i ↦ ?_
        cases u i with
        | none => rfl
        | some p => exact isEmptyElim p.1
      simp only [← katokBSPremeasure_def, ← altKatokBSPremeasure_def, hpre]
    have hmin : 0 < minPotential Φ := minPotential_pos hΦ
    rw [katokBSDim_def]; refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    have h_mul : ∀ r : ℝ, r < 1 → 0 < r →
        ENNReal.ofReal r * katokBSScaleDim F Φ μ ε₀ ≤
          ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
            altKatokBSScaleThreshold F Φ μ ε δ := fun r hr1 hr0 ↦ by
      obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
        ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
      let ε : ℝ := min (η / 2) ε₀
      have hε_pos : 0 < ε := lt_min (half_pos hη) hε₀
      have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      have hε_le_ε₀ : ε ≤ ε₀ := min_le_right _ _
      have hosc_lt : potOsc Φ ε < (1 - r) * minPotential Φ := by
        have h1 := hη_uc hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_η)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
      let c : ℝ := 1 - potOsc Φ ε / minPotential Φ
      have hrc : r < c := by
        have hdiv : potOsc Φ ε / minPotential Φ < 1 - r := (div_lt_iff₀ hmin).mpr hosc_lt
        dsimp only [c]; linarith
      have hc_pos : 0 < c := hr0.trans hrc
      rw [katokBSScaleDim_def, ENNReal.mul_iSup]; refine iSup_le fun δ ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_le fun hδ ↦ ?_
      have hthr_anti : katokBSScaleThreshold F Φ μ ε₀ δ ≤ katokBSScaleThreshold F Φ μ ε δ := by
        rw [katokBSScaleThreshold_def, katokBSScaleThreshold_def]
        refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
        rw [← hs, katokBSMeasure_def, katokBSMeasure_def]
        refine iSup_mono fun N ↦ ?_
        rw [katokBSPremeasure_def, katokBSPremeasure_def]
        refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨?_, le_rfl⟩
        exact hcov.trans_le (measure_mono (iUnion_mono fun i ↦ iUnion₂_mono fun p _ ↦
          actionBowenBall_mono (F p.2 : Set G) p.1 hε_le_ε₀))
      have hthr_alt : ENNReal.ofReal c * katokBSScaleThreshold F Φ μ ε δ ≤
          altKatokBSScaleThreshold F Φ μ ε δ := by
        rw [altKatokBSScaleThreshold_def]; refine le_iInf₂ fun u hu ↦ ?_
        let t : ℝ≥0 := ⟨(u : ℝ) / c, div_nonneg u.2 hc_pos.le⟩
        have hct : c * (t : ℝ) = (u : ℝ) := mul_div_cancel₀ _ hc_pos.ne'
        have hcs : katokBSMeasure F Φ μ (t : ℝ) ε δ ≤ altKatokBSMeasure F Φ μ (u : ℝ) ε δ := by
          rw [katokBSMeasure_def, altKatokBSMeasure_def]
          refine iSup_mono fun N ↦ ?_
          rw [katokBSPremeasure_def, altKatokBSPremeasure_def]
          refine iInf_mono fun v ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
          cases v i with
          | none => exact le_rfl
          | some p =>
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hsup_le := supOrbitPotentialSum_le_add_osc (F p.2) Φ p.1 hε_pos
            have hcard_min := card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1
            have hdiv : ((F p.2).card : ℝ) ≤
                supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ :=
              (le_div_iff₀ hmin).mpr
                (hcard_min.trans (orbitPotentialSum_le_supOrbitPotentialSum_self _ _ _ hε_pos))
            have hsup_pos : ((F p.2).card : ℝ) * potOsc Φ ε ≤
                (potOsc Φ ε / minPotential Φ) * supOrbitPotentialSum (F p.2) Φ p.1 ε := by
              have hm := mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε)
              linarith [show supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ *
                potOsc Φ ε = potOsc Φ ε / minPotential Φ *
                supOrbitPotentialSum (F p.2) Φ p.1 ε from by ring]
            have hmul : c * supOrbitPotentialSum (F p.2) Φ p.1 ε ≤
                orbitPotentialSum (F p.2) Φ p.1 := by
              dsimp only [c]; rw [sub_mul, one_mul]; linarith
            have hle_prod := mul_le_mul_of_nonneg_left hmul t.2
            calc -(t : ℝ) * orbitPotentialSum (F p.2) Φ p.1
                = -((t : ℝ) * orbitPotentialSum (F p.2) Φ p.1) := by ring
              _ ≤ -((t : ℝ) * (c * supOrbitPotentialSum (F p.2) Φ p.1 ε)) := neg_le_neg hle_prod
              _ = -(u : ℝ) * supOrbitPotentialSum (F p.2) Φ p.1 ε := by rw [← hct]; ring
        have ht0 : katokBSMeasure F Φ μ (t : ℝ) ε δ = 0 := nonpos_iff_eq_zero.mp (hu ▸ hcs)
        have hkt : katokBSScaleThreshold F Φ μ ε δ ≤ (t : ℝ≥0∞) := by
          rw [katokBSScaleThreshold_def]; exact iInf₂_le t ht0
        calc ENNReal.ofReal c * katokBSScaleThreshold F Φ μ ε δ
            ≤ ENNReal.ofReal c * (t : ℝ≥0∞) := by gcongr
          _ = ENNReal.ofReal (c * (t : ℝ)) := by
              rw [← ENNReal.ofReal_coe_nnreal (p := t), ← ENNReal.ofReal_mul hc_pos.le]
          _ = (u : ℝ≥0∞) := by rw [hct, ENNReal.ofReal_coe_nnreal]
      have hrc_mul : ENNReal.ofReal r * katokBSScaleThreshold F Φ μ ε₀ δ ≤
          altKatokBSScaleThreshold F Φ μ ε δ :=
        ((mul_le_mul' (ENNReal.ofReal_le_ofReal hrc.le) hthr_anti).trans hthr_alt)
      exact hrc_mul.trans ((le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
        altKatokBSScaleThreshold F Φ μ ε d) δ hδ).trans (le_iSup₂ (f := fun e (_ : 0 < e) ↦
        ⨆ (d : ℝ) (_ : d ∈ Set.Ioo 0 1), altKatokBSScaleThreshold F Φ μ e d) ε hε_pos))
    rcases eq_or_ne (katokBSScaleDim F Φ μ ε₀) ⊤ with htop | hfin
    · have hhalf := h_mul (1 / 2) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by simp)] at hhalf; exact htop ▸ hhalf
    · have htend1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have htend_mul : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * katokBSScaleDim F Φ μ ε₀)
          atTop (𝓝 (1 * katokBSScaleDim F Φ μ ε₀)) :=
        ENNReal.Tendsto.mul_const (by simpa [Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 1).comp htend1) (Or.inr hfin)
      rw [one_mul] at htend_mul
      exact le_of_tendsto htend_mul (Eventually.of_forall fun k ↦ h_mul (1 - 1 / ((k : ℝ) + 2))
        (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
        (by have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith))
  · refine (le_trans ?_ ((le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
        katokBSScaleThreshold F Φ μ ε d) δ hδ).trans_eq (katokBSScaleDim_def F Φ μ ε).symm)).trans
      (by rw [katokBSDim_def]; exact le_iSup₂ (f := fun e (_ : 0 < e) ↦
        katokBSScaleDim F Φ μ e) ε hε)
    rw [altKatokBSScaleThreshold_def, katokBSScaleThreshold_def]
    refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
    rw [← hs, altKatokBSMeasure_def, katokBSMeasure_def]
    refine iSup_mono fun N ↦ ?_
    rw [altKatokBSPremeasure_def, katokBSPremeasure_def]
    refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
    cases u i with
    | none => exact le_rfl
    | some p =>
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (orbitPotentialSum_le_supOrbitPotentialSum_self (F p.2) Φ p.1 hε)
          (neg_nonpos.mpr s.2)))

end FixedScaleRem28

end Papers.arxiv_2507_00703
