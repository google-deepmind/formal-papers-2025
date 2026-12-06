module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.UnbalancedKRDefs
public import Papers.arxiv_2510_01015.DyadicPartition

/-!
# Greedy Dyadic Subcoupling Bound and Proposition B.1

Proves the greedy multiscale dyadic subcoupling bound and Proposition B.1
for unbalanced Kantorovich–Rubinstein discrepancies in Appendix B of Lager, Mordant, and
Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_01015.krUnbalancedDist_rpow_le_multiscale`: greedy multiscale dyadic
  subcoupling bound for `krUnbalancedDist p C μ ν ^ p`.
- `Papers.arxiv_2510_01015.prop_kr_rpow`, `prop_kr_one`, `prop_kr_eta_zero`: Proposition B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 2. Greedy dyadic subcoupling bound and Proposition B.1 -/

section GreedyMultiscale

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, lintegral_add_measure, ih]

private lemma measure_le_add_right {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    μ ≤ μ + ν := fun _ ↦ le_self_add

private lemma measure_le_add_left {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    ν ≤ μ + ν := fun _ ↦ le_add_self

private lemma measure_eq_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (γ : Measure α) :
    (∑ x : α, γ {x} • Measure.dirac x) = γ := by
  classical
  ext s hs
  have hpart : (⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set α)) = s := by ext y; simp
  have hsum : ∑ x ∈ Finset.univ.filter (· ∈ s), γ {x} = γ s := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ measurableSet_singleton _), hpart]
  rw [finset_sum_measure_apply, ← hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [smul_apply, Measure.dirac_apply' _ hs, hx]

private lemma fst_add_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π₁ π₂ : Measure (X × Y)) : (π₁ + π₂).fst = π₁.fst + π₂.fst := by
  ext t ht; simp only [Measure.fst_apply ht, add_apply]

private lemma snd_add_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π₁ π₂ : Measure (X × Y)) : (π₁ + π₂).snd = π₁.snd + π₂.snd := by
  ext t ht; simp only [Measure.snd_apply ht, add_apply]

private lemma fst_smul_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (π : Measure (X × Y)) : (c • π).fst = c • π.fst := by
  ext t ht; simp only [Measure.fst_apply ht, smul_apply, smul_eq_mul]

private lemma snd_smul_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (π : Measure (X × Y)) : (c • π).snd = c • π.snd := by
  ext t ht; simp only [Measure.snd_apply ht, smul_apply, smul_eq_mul]

private lemma fst_univ_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) : π.fst Set.univ = π Set.univ := by
  rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]

private lemma snd_univ_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) : π.snd Set.univ = π Set.univ := by
  rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ]

private lemma fst_finset_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (ρ : ι → Measure (X × Y)) : (∑ i ∈ s, ρ i).fst = ∑ i ∈ s, (ρ i).fst := by
  ext t ht; rw [Measure.fst_apply ht, finset_sum_measure_apply, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.fst_apply ht).symm

private lemma snd_finset_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (ρ : ι → Measure (X × Y)) : (∑ i ∈ s, ρ i).snd = ∑ i ∈ s, (ρ i).snd := by
  ext t ht; rw [Measure.snd_apply ht, finset_sum_measure_apply, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.snd_apply ht).symm

private lemma fst_prod_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (μ.prod ν).fst = ν Set.univ • μ := by
  ext s hs
  rw [Measure.fst_apply hs, show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    Measure.prod_prod, smul_apply, smul_eq_mul, mul_comm]

private lemma snd_prod_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (μ.prod ν).snd = μ Set.univ • ν := by
  ext s hs
  rw [Measure.snd_apply hs, show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext ⟨x, y⟩; simp,
    Measure.prod_prod, smul_apply, smul_eq_mul]

private def dyadicParent {k : ℕ} (q : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) :
    Fin (2 ^ k) × Fin (2 ^ k) :=
  (⟨q.1.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact q.1.isLt)⟩,
   ⟨q.2.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact q.2.isLt)⟩)

private lemma torusDyadicCell_subset_parent (n k : ℕ)
    (q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) :
    torusDyadicCell n (k + 1) q' ⊆ torusDyadicCell n k (dyadicParent q') := by
  have h1d (a' : Fin (2 ^ (k + 1))) (i : Fin n) (hi : i ∈ dyadicCell1D n (k + 1) a') :
      i ∈ dyadicCell1D n k
        ⟨a'.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact a'.isLt)⟩ := by
    rw [mem_dyadicCell1D] at hi ⊢
    rw [show i.1 * 2 ^ (k + 1) = 2 * (i.1 * 2 ^ k) by rw [pow_succ]; ring] at hi
    have hlow : 2 * (a'.1 / 2) ≤ a'.1 := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self a'.1 2
    have hhi : a'.1 + 1 ≤ 2 * (a'.1 / 2 + 1) := by
      have := Nat.lt_mul_div_succ a'.1 zero_lt_two; omega
    have h1 : 2 * ((a'.1 / 2) * n) ≤ 2 * (i.1 * 2 ^ k) := by
      calc 2 * ((a'.1 / 2) * n) = 2 * (a'.1 / 2) * n := by ring
        _ ≤ a'.1 * n := Nat.mul_le_mul_right n hlow
        _ ≤ 2 * (i.1 * 2 ^ k) := hi.1
    have h2 : 2 * (i.1 * 2 ^ k) < 2 * ((a'.1 / 2 + 1) * n) := by
      calc 2 * (i.1 * 2 ^ k) < (a'.1 + 1) * n := hi.2
        _ ≤ 2 * (a'.1 / 2 + 1) * n := Nat.mul_le_mul_right n hhi
        _ = 2 * ((a'.1 / 2 + 1) * n) := by ring
    exact ⟨Nat.le_of_mul_le_mul_left h1 zero_lt_two, Nat.lt_of_mul_lt_mul_left h2⟩
  exact fun _ hx ↦ ⟨h1d q'.1 _ hx.1, h1d q'.2 _ hx.2⟩

private lemma two_le_pow_two {η : ℕ} (hη : 1 ≤ η) : 2 ≤ 2 ^ η :=
  (pow_one 2).symm.trans_le (Nat.pow_le_pow_right zero_lt_two hη)

private lemma clog_two_pow (η : ℕ) : Nat.clog 2 (2 ^ η) = η := Nat.clog_pow 2 η (by norm_num)

private lemma torusDyadicCell_eq_singleton_top (η : ℕ) (q : Fin (2 ^ η) × Fin (2 ^ η)) :
    torusDyadicCell (2 ^ η) η q = {torusGridEquiv (2 ^ η) q} := by
  ext x; rw [mem_torusDyadicCell, mem_singleton_iff]
  have hpos : 0 < 2 ^ η := pow_pos zero_lt_two η
  have h1d (a i : Fin (2 ^ η)) : i ∈ dyadicCell1D (2 ^ η) η a ↔ i = a := by
    rw [mem_dyadicCell1D, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
      have := Nat.le_of_mul_le_mul_right h1 hpos; have := Nat.lt_of_mul_lt_mul_right h2; omega,
      fun h ↦ h ▸ ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos⟩⟩
  rw [h1d, h1d]
  exact ⟨fun ⟨h1, h2⟩ ↦ (torusGridEquiv (2 ^ η)).symm.injective
    (by rw [(torusGridEquiv (2 ^ η)).symm_apply_apply]; exact Prod.ext h1 h2),
    fun hx ↦ by subst hx; simp⟩

private lemma torusDyadicCell_disjoint {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η) :
    Pairwise (Disjoint on torusDyadicCell (2 ^ η) k) :=
  (isMultiscalePartition_torusDyadicCell (two_le_pow_two hη)).pairwise_disjoint k
    (by rwa [clog_two_pow])

private lemma torusDyadicCell_iUnion {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η) :
    (⋃ q : Fin (2 ^ k) × Fin (2 ^ k), torusDyadicCell (2 ^ η) k q) = Set.univ :=
  (isMultiscalePartition_torusDyadicCell (two_le_pow_two hη)).iUnion_eq_univ k
    (by rwa [clog_two_pow])

private lemma measure_sum_torusDyadicCell {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η)
    (α : Measure (TorusGrid (2 ^ η))) :
    ∑ q : Fin (2 ^ k) × Fin (2 ^ k), α (torusDyadicCell (2 ^ η) k q) = α Set.univ := by
  have huniv : (⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))),
      torusDyadicCell (2 ^ η) k q) = Set.univ := by
    simpa using torusDyadicCell_iUnion hη hk
  rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ torusDyadicCell_disjoint hη hk hne)
    (fun q _ ↦ (torusDyadicCell (2 ^ η) k q).toFinite.measurableSet), huniv]

private lemma sum_restrict_torusDyadicCell {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η)
    (α : Measure (TorusGrid (2 ^ η))) :
    (∑ q : Fin (2 ^ k) × Fin (2 ^ k), α.restrict (torusDyadicCell (2 ^ η) k q)) = α := by
  ext s hs
  have hunion : (⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))),
      s ∩ torusDyadicCell (2 ^ η) k q) = s := by
    have hu : (⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))),
        torusDyadicCell (2 ^ η) k q) = Set.univ := by
      simpa using torusDyadicCell_iUnion hη hk
    rw [← Set.inter_iUnion₂, hu, Set.inter_univ]
  have hsum : ∑ q : Fin (2 ^ k) × Fin (2 ^ k), α (s ∩ torusDyadicCell (2 ^ η) k q) = α s := by
    rw [← measure_biUnion_finset
      (fun _ _ _ _ hne ↦ (torusDyadicCell_disjoint hη hk hne).mono
        Set.inter_subset_right Set.inter_subset_right)
      (fun q _ ↦ hs.inter (torusDyadicCell (2 ^ η) k q).toFinite.measurableSet), hunion]
  rw [finset_sum_measure_apply]
  simpa only [Measure.restrict_apply hs] using hsum

private lemma measure_torusDyadicCell_eq_sum_children {η k : ℕ} (hη : 1 ≤ η) (hk : k + 1 ≤ η)
    (α : Measure (TorusGrid (2 ^ η))) (q : Fin (2 ^ k) × Fin (2 ^ k)) :
    α (torusDyadicCell (2 ^ η) k q) =
      ∑ q' ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) ↦
        dyadicParent r = q), α (torusDyadicCell (2 ^ η) (k + 1) q') := by
  have hbi : torusDyadicCell (2 ^ η) k q =
      ⋃ q' ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) ↦
        dyadicParent r = q), torusDyadicCell (2 ^ η) (k + 1) q' := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨q', hq'⟩ := mem_iUnion.1 (by rw [torusDyadicCell_iUnion hη hk]; exact mem_univ x)
      refine ⟨q', ?_, hq'⟩
      by_contra hne
      exact (torusDyadicCell_disjoint hη (by omega) hne).notMem_of_mem_left
        (torusDyadicCell_subset_parent (2 ^ η) k q' hq') hx
    · rintro ⟨q', hpar, hq'⟩
      rw [← hpar]
      exact torusDyadicCell_subset_parent (2 ^ η) k q' hq'
  rw [hbi]
  exact measure_biUnion_finset (fun _ _ _ _ hne ↦ torusDyadicCell_disjoint hη hk hne)
    fun q' _ ↦ (torusDyadicCell (2 ^ η) (k + 1) q').toFinite.measurableSet

private lemma toReal_torusDyadicCell_eq_sum_children {η k : ℕ} (hη : 1 ≤ η) (hk : k + 1 ≤ η)
    (α : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure α] (q : Fin (2 ^ k) × Fin (2 ^ k)) :
    (α (torusDyadicCell (2 ^ η) k q)).toReal =
      ∑ q' ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) ↦
        dyadicParent r = q), (α (torusDyadicCell (2 ^ η) (k + 1) q')).toReal := by
  rw [measure_torusDyadicCell_eq_sum_children hη hk α q,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top α _]

private lemma sum_abs_torusDyadicCell_le_succ {η k : ℕ} (hη : 1 ≤ η) (hk : k + 1 ≤ η)
    (μ ν : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
        |(μ (torusDyadicCell (2 ^ η) k q)).toReal - (ν (torusDyadicCell (2 ^ η) k q)).toReal| ≤
      ∑ q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
        |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
          (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal| := by
  calc _ ≤ ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
          ∑ q' ∈ Finset.univ.filter (fun r ↦ dyadicParent r = q),
            |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
              (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal| := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [toReal_torusDyadicCell_eq_sum_children hη hk μ q,
          toReal_torusDyadicCell_eq_sum_children hη hk ν q, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma cell_greedy_step_le {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η) {p : ℝ} (hp : 0 < p)
    (α β : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure β]
    (q : Fin (2 ^ k) × Fin (2 ^ k)) (hab : α (torusDyadicCell (2 ^ η) k q) ≤
      β (torusDyadicCell (2 ^ η) k q)) :
    let Q := torusDyadicCell (2 ^ η) k q
    ∃ (ρ : Measure (TorusGrid (2 ^ η) × TorusGrid (2 ^ η))) (β' : Measure (TorusGrid (2 ^ η))),
      ρ.fst = α.restrict Q ∧ ρ.snd + β' = β.restrict Q ∧ (∀ s, s ⊆ Qᶜ → β' s = 0) ∧
      (β' Q).toReal = (β Q).toReal - (α Q).toReal ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂ρ ≤ ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * α Q := by
  intro Q; set a := α Q; set b := β Q
  have hb_top : b ≠ ⊤ := measure_ne_top β Q
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := le_antisymm (hab.trans_eq hb0) bot_le
    exact ⟨0, 0, by simp [Measure.fst, Measure.restrict_eq_zero.2 ha0],
      by simp [Measure.snd, Measure.restrict_eq_zero.2 hb0], fun _ _ ↦ rfl,
      by simp [ha0, hb0], by simp⟩
  · refine ⟨b⁻¹ • ((α.restrict Q).prod (β.restrict Q)), ((b - a) * b⁻¹) • (β.restrict Q),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [fst_smul_eq, fst_prod_eq, Measure.restrict_apply_univ, smul_smul,
        ENNReal.inv_mul_cancel hb0 hb_top, one_smul]
    · rw [snd_smul_eq, snd_prod_eq, Measure.restrict_apply_univ, smul_smul, ← add_smul,
        mul_comm b⁻¹ a, ← add_mul, add_tsub_cancel_of_le hab, ENNReal.mul_inv_cancel hb0 hb_top,
        one_smul]
    · intro s hs
      have hdisj : Disjoint s Q := Set.disjoint_left.2 fun x hxs hxQ ↦ hs hxs hxQ
      simp [smul_apply, Measure.restrict_apply s.toFinite.measurableSet, hdisj.inter_eq]
    · simp only [smul_apply, smul_eq_mul, Measure.restrict_apply Q.toFinite.measurableSet,
        Set.inter_self]
      rw [mul_assoc, ENNReal.inv_mul_cancel hb0 hb_top, mul_one,
        ENNReal.toReal_sub_of_le hab hb_top]
    · have hQ : MeasurableSet Q := Q.toFinite.measurableSet
      have hdiam : Metric.ediam Q ≤ ENNReal.ofReal (torusDyadicRadius (2 ^ η) k) :=
        (isMultiscalePartition_torusDyadicCell (two_le_pow_two hη)).diam_le k
          (by rwa [clog_two_pow]) q
      have hprod : ∫⁻ z, edist z.1 z.2 ^ p ∂((α.restrict Q).prod (β.restrict Q)) ≤
          ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * (a * b) := by
        rw [lintegral_prod _ (measurable_edist.pow_const p).aemeasurable]
        calc _ ≤ ∫⁻ _x in Q, ∫⁻ _y in Q, ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) ∂β ∂α :=
              setLIntegral_mono_ae' hQ (ae_of_all _ fun x hx ↦
                setLIntegral_mono_ae' hQ (ae_of_all _ fun y hy ↦ by
                  rw [← ENNReal.ofReal_rpow_of_nonneg (torusDyadicRadius_nonneg _ _) hp.le]
                  exact ENNReal.rpow_le_rpow
                    ((Metric.edist_le_ediam_of_mem hx hy).trans hdiam) hp.le))
          _ = ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * (a * b) := by
              simp only [setLIntegral_const]; dsimp only [a, b]; ring
      rw [lintegral_smul_measure, smul_eq_mul]
      calc b⁻¹ * ∫⁻ z, edist z.1 z.2 ^ p ∂((α.restrict Q).prod (β.restrict Q))
          ≤ b⁻¹ * (ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * (a * b)) := by gcongr
        _ = ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * (a * (b⁻¹ * b)) := by ring
        _ = ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * a := by
            rw [ENNReal.inv_mul_cancel hb0 hb_top, mul_one]

private lemma cell_greedy_step {η k : ℕ} (hη : 1 ≤ η) (hk : k ≤ η) {p : ℝ} (hp : 0 < p)
    (α β : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (q : Fin (2 ^ k) × Fin (2 ^ k)) :
    let Q := torusDyadicCell (2 ^ η) k q
    ∃ (ρ : Measure (TorusGrid (2 ^ η) × TorusGrid (2 ^ η)))
      (α' β' : Measure (TorusGrid (2 ^ η))),
      ρ.fst + α' = α.restrict Q ∧ ρ.snd + β' = β.restrict Q ∧
      (∀ s, s ⊆ Qᶜ → α' s = 0 ∧ β' s = 0) ∧ (α' Q = 0 ∨ β' Q = 0) ∧
      (α' Q).toReal - (β' Q).toReal = (α Q).toReal - (β Q).toReal ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂ρ ≤
        ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) * min (α Q) (β Q) := by
  intro Q
  rcases le_total (α Q) (β Q) with hab | hba
  · obtain ⟨ρ, β', hfst, hsnd, hsupp, hdiff, hcost⟩ := cell_greedy_step_le hη hk hp α β q hab
    refine ⟨ρ, 0, β', by rw [add_zero, hfst], hsnd, fun s hs ↦ ⟨rfl, hsupp s hs⟩, Or.inl rfl, ?_,
      by rwa [min_eq_left hab]⟩
    dsimp only [Q]; simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_sub]
    linarith [hdiff]
  · obtain ⟨ρ, α', hfst, hsnd, hsupp, hdiff, hcost⟩ := cell_greedy_step_le hη hk hp β α q hba
    have hsw1 : (ρ.map Prod.swap).fst = ρ.snd := by
      ext s hs; rw [Measure.fst_apply hs, Measure.map_apply measurable_swap (measurable_fst hs),
        Measure.snd_apply hs]; rfl
    have hsw2 : (ρ.map Prod.swap).snd = ρ.fst := by
      ext s hs; rw [Measure.snd_apply hs, Measure.map_apply measurable_swap (measurable_snd hs),
        Measure.fst_apply hs]; rfl
    refine ⟨ρ.map Prod.swap, α', 0, by rw [hsw1, hsnd], by rw [add_zero, hsw2, hfst],
      fun s hs ↦ ⟨hsupp s hs, rfl⟩, Or.inr rfl, ?_, ?_⟩
    · dsimp only [Q]; simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
      linarith [hdiff]
    · rw [lintegral_map (measurable_edist.pow_const p) measurable_swap]
      simpa [edist_comm, min_eq_right hba] using hcost

private lemma greedy_dyadic_subcoupling_aux {η : ℕ} (hη : 1 ≤ η) {p : ℝ} (hp : 0 < p)
    (μ ν : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ d ≤ η,
      let k := η - d
      ∃ (π : Measure (TorusGrid (2 ^ η) × TorusGrid (2 ^ η)))
        (μ_res ν_res : Measure (TorusGrid (2 ^ η))),
        π.fst + μ_res = μ ∧ π.snd + ν_res = ν ∧
        (∀ q : Fin (2 ^ k) × Fin (2 ^ k),
          μ_res (torusDyadicCell (2 ^ η) k q) = 0 ∨ ν_res (torusDyadicCell (2 ^ η) k q) = 0) ∧
        (∀ q : Fin (2 ^ k) × Fin (2 ^ k),
          (μ_res (torusDyadicCell (2 ^ η) k q)).toReal -
              (ν_res (torusDyadicCell (2 ^ η) k q)).toReal =
            (μ (torusDyadicCell (2 ^ η) k q)).toReal -
              (ν (torusDyadicCell (2 ^ η) k q)).toReal) ∧
        ∫⁻ z, edist z.1 z.2 ^ p ∂π ≤
          ENNReal.ofReal (2⁻¹ * ∑ j ∈ Finset.Icc (k + 1) η,
            torusDyadicRadius (2 ^ η) (j - 1) ^ p *
              ∑ q : Fin (2 ^ j) × Fin (2 ^ j),
                |(μ (torusDyadicCell (2 ^ η) j q)).toReal -
                  (ν (torusDyadicCell (2 ^ η) j q)).toReal|) := by
  intro d; induction d with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    let π := ∑ x : TorusGrid (2 ^ η), min (μ {x}) (ν {x}) • Measure.dirac (x, x)
    let μ_res := ∑ x : TorusGrid (2 ^ η), (μ {x} - min (μ {x}) (ν {x})) • Measure.dirac x
    let ν_res := ∑ x : TorusGrid (2 ^ η), (ν {x} - min (μ {x}) (ν {x})) • Measure.dirac x
    have hfst : π.fst = ∑ x, min (μ {x}) (ν {x}) • Measure.dirac x := by
      rw [fst_finset_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      ext s hs
      rw [Measure.fst_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
      congr 1
    have hsnd : π.snd = ∑ x, min (μ {x}) (ν {x}) • Measure.dirac x := by
      rw [snd_finset_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      ext s hs
      rw [Measure.snd_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
      congr 1
    have heval (f : TorusGrid (2 ^ η) → ℝ≥0∞) (x : TorusGrid (2 ^ η)) :
        (∑ y, f y • Measure.dirac y) {x} = f x := by
      rw [finset_sum_measure_apply, Finset.sum_eq_single x]
      · simp [smul_apply]
      · intro y _ hyx; simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x), hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    refine ⟨π, μ_res, ν_res, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfst, ← Finset.sum_add_distrib]
      simpa [← add_smul, add_tsub_cancel_of_le (min_le_left _ _)] using measure_eq_sum_dirac μ
    · rw [hsnd, ← Finset.sum_add_distrib]
      simpa [← add_smul, add_tsub_cancel_of_le (min_le_right _ _)] using measure_eq_sum_dirac ν
    · intro q; rw [torusDyadicCell_eq_singleton_top η q, heval, heval]
      rcases le_total (μ {torusGridEquiv (2 ^ η) q}) (ν {torusGridEquiv (2 ^ η) q}) with h | h
      · exact Or.inl (by simp [min_eq_left h])
      · exact Or.inr (by simp [min_eq_right h])
    · intro q; rw [torusDyadicCell_eq_singleton_top η q, heval, heval]
      set x := torusGridEquiv (2 ^ η) q
      rcases le_total (μ {x}) (ν {x}) with h | h
      · simp [min_eq_left h, ENNReal.toReal_sub_of_le h (measure_ne_top ν _)]
      · simp [min_eq_right h, ENNReal.toReal_sub_of_le h (measure_ne_top μ _)]
    · have h0 : ∫⁻ z, edist z.1 z.2 ^ p ∂π = 0 := by
        rw [lintegral_finset_sum_measure']
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_edist.pow_const p), edist_self,
            ENNReal.zero_rpow_of_pos hp, smul_zero]
      rw [h0]; exact bot_le
  | succ d ih =>
    intro hd; set k := η - (d + 1)
    have hk1 : k + 1 = η - d := by omega
    have hk_le : k ≤ η := by omega
    have hk1_le : k + 1 ≤ η := by omega
    obtain ⟨π₁, μ₁, ν₁, hμ₁, hν₁, hdisj₁, hdiff₁, hcost₁⟩ := ih (Nat.le_of_succ_le hd)
    rw [← hk1] at hdisj₁ hdiff₁ hcost₁
    have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ (hμ₁ ▸ measure_le_add_left _ _)
    have _ : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le ν (hν₁ ▸ measure_le_add_left _ _)
    choose ρ α' β' hρ_fst hρ_snd hsupp hzero hdiff_step hcost_step using
      fun q : Fin (2 ^ k) × Fin (2 ^ k) ↦ cell_greedy_step hη hk_le hp μ₁ ν₁ q
    let π := π₁ + ∑ q : Fin (2 ^ k) × Fin (2 ^ k), ρ q
    let μ_res := ∑ q : Fin (2 ^ k) × Fin (2 ^ k), α' q
    let ν_res := ∑ q : Fin (2 ^ k) × Fin (2 ^ k), β' q
    have hμ_eq : π.fst + μ_res = μ := by
      rw [fst_add_eq, fst_finset_sum, add_assoc, ← Finset.sum_add_distrib]
      simpa [hρ_fst, sum_restrict_torusDyadicCell hη hk_le μ₁] using hμ₁
    have hν_eq : π.snd + ν_res = ν := by
      rw [snd_add_eq, snd_finset_sum, add_assoc, ← Finset.sum_add_distrib]
      simpa [hρ_snd, sum_restrict_torusDyadicCell hη hk_le ν₁] using hν₁
    have hcell (q₀) : μ_res (torusDyadicCell (2 ^ η) k q₀) = α' q₀ (torusDyadicCell (2 ^ η) k q₀) ∧
        ν_res (torusDyadicCell (2 ^ η) k q₀) = β' q₀ (torusDyadicCell (2 ^ η) k q₀) := by
      constructor <;> rw [finset_sum_measure_apply]
      · exact Finset.sum_eq_single q₀ (fun q _ hq ↦ (hsupp q _
          (torusDyadicCell_disjoint hη hk_le hq.symm).subset_compl_right).1)
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      · exact Finset.sum_eq_single q₀ (fun q _ hq ↦ (hsupp q _
          (torusDyadicCell_disjoint hη hk_le hq.symm).subset_compl_right).2)
          (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hdiff_par (q) : (μ₁ (torusDyadicCell (2 ^ η) k q)).toReal -
        (ν₁ (torusDyadicCell (2 ^ η) k q)).toReal =
        (μ (torusDyadicCell (2 ^ η) k q)).toReal - (ν (torusDyadicCell (2 ^ η) k q)).toReal := by
      rw [toReal_torusDyadicCell_eq_sum_children hη hk1_le μ₁ q,
        toReal_torusDyadicCell_eq_sum_children hη hk1_le ν₁ q,
        toReal_torusDyadicCell_eq_sum_children hη hk1_le μ q,
        toReal_torusDyadicCell_eq_sum_children hη hk1_le ν q,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q' _ ↦ hdiff₁ q'
    have hmin_sum :
        ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
            min (μ₁ (torusDyadicCell (2 ^ η) k q)) (ν₁ (torusDyadicCell (2 ^ η) k q)) ≤
          ENNReal.ofReal (2⁻¹ * ∑ q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
            |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
              (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal|) := by
      have hnt (q) : min (μ₁ (torusDyadicCell (2 ^ η) k q))
          (ν₁ (torusDyadicCell (2 ^ η) k q)) ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_ne_top μ₁ _) (min_le_left _ _)
      rw [← ENNReal.ofReal_toReal (ENNReal.sum_lt_top.2 fun q _ ↦ (hnt q).lt_top).ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_sum fun q _ ↦ hnt q]
      calc _ ≤ 2⁻¹ * ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              ((μ₁ (torusDyadicCell (2 ^ η) k q)).toReal +
                (ν₁ (torusDyadicCell (2 ^ η) k q)).toReal) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
            linarith [ENNReal.toReal_mono (measure_ne_top μ₁ _) (min_le_left
                (μ₁ (torusDyadicCell (2 ^ η) k q)) (ν₁ (torusDyadicCell (2 ^ η) k q))),
              ENNReal.toReal_mono (measure_ne_top ν₁ _) (min_le_right
                (μ₁ (torusDyadicCell (2 ^ η) k q)) (ν₁ (torusDyadicCell (2 ^ η) k q)))]
        _ = 2⁻¹ * ∑ q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
              |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
                (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal| := by
            congr 1
            have hfib : ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
                ((μ₁ (torusDyadicCell (2 ^ η) k q)).toReal +
                  (ν₁ (torusDyadicCell (2 ^ η) k q)).toReal) =
                ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
                  ∑ q' ∈ Finset.univ.filter (fun r ↦ dyadicParent r = q),
                    ((μ₁ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal +
                      (ν₁ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal) :=
              Finset.sum_congr rfl fun q _ ↦ by
                rw [toReal_torusDyadicCell_eq_sum_children hη hk1_le μ₁ q,
                  toReal_torusDyadicCell_eq_sum_children hη hk1_le ν₁ q, ← Finset.sum_add_distrib]
            rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun q' _ ↦ ?_
            rw [← hdiff₁ q']; rcases hdisj₁ q' with h0 | h0 <;>
              simp [h0, abs_of_nonneg ENNReal.toReal_nonneg]
    refine ⟨π, μ_res, ν_res, hμ_eq, hν_eq,
      fun q ↦ by rw [(hcell q).1, (hcell q).2]; exact hzero q,
      fun q ↦ by rw [(hcell q).1, (hcell q).2, hdiff_step q, hdiff_par q], ?_⟩
    rw [lintegral_add_measure, lintegral_finset_sum_measure']
    have hnew : ∑ q, ∫⁻ z, edist z.1 z.2 ^ p ∂ρ q ≤
        ENNReal.ofReal (2⁻¹ * (torusDyadicRadius (2 ^ η) k ^ p *
          ∑ q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
            |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
              (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal|)) := by
      calc _ ≤ ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) *
              ∑ q, min (μ₁ (torusDyadicCell (2 ^ η) k q)) (ν₁ (torusDyadicCell (2 ^ η) k q)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ hcost_step q
        _ ≤ ENNReal.ofReal (torusDyadicRadius (2 ^ η) k ^ p) *
              ENNReal.ofReal (2⁻¹ * ∑ q' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
                |(μ (torusDyadicCell (2 ^ η) (k + 1) q')).toReal -
                  (ν (torusDyadicCell (2 ^ η) (k + 1) q')).toReal|) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (torusDyadicRadius_nonneg _ _) _)]
            congr 1; ring
    have hsplit : Finset.Icc (k + 1) η = insert (k + 1) (Finset.Icc (k + 1 + 1) η) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine (add_le_add hcost₁ hnew).trans_eq ?_
    rw [← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg (torusDyadicRadius_nonneg _ _) _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (torusDyadicRadius_nonneg _ _) _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))),
      hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.add_sub_cancel]; congr 1; ring

/-- Greedy multiscale dyadic subcoupling upper bound on `krUnbalancedDist p C μ ν ^ p` at any
cutoff scale `0 ≤ ℓ₀ ≤ η` on `TorusGrid (2 ^ η)` (`1 ≤ η`, `0 < p`, `0 ≤ C`). -/
theorem krUnbalancedDist_rpow_le_multiscale {η ℓ₀ : ℕ} (hη : 1 ≤ η) (hℓ₀ : ℓ₀ ≤ η)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (μ ν : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    krUnbalancedDist p C μ ν ^ p ≤
      C ^ p / 2 * ∑ q : Fin (2 ^ ℓ₀) × Fin (2 ^ ℓ₀),
        |(μ (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal - (ν (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal| +
      2⁻¹ * ∑ k ∈ Finset.Icc (ℓ₀ + 1) η, torusDyadicRadius (2 ^ η) (k - 1) ^ p *
        ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
          |(μ (torusDyadicCell (2 ^ η) k q)).toReal -
            (ν (torusDyadicCell (2 ^ η) k q)).toReal| := by
  obtain ⟨π, μ_res, ν_res, hμ, hν, hdisj, hdiff, hcost⟩ :=
    greedy_dyadic_subcoupling_aux hη hp μ ν (η - ℓ₀) (Nat.sub_le η ℓ₀)
  rw [Nat.sub_sub_self hℓ₀] at hdisj hdiff hcost
  have hsub : IsSubCoupling π μ ν :=
    isSubCoupling_iff.2 ⟨hμ ▸ measure_le_add_right _ _, hν ▸ measure_le_add_right _ _⟩
  have hπ_top : π Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (isSubCoupling_univ_le_left hsub)
  have hμ_sub : μ Set.univ - π Set.univ = μ_res Set.univ := by
    have h := congrArg (fun γ : Measure (TorusGrid (2 ^ η)) ↦ γ Set.univ) hμ
    simp only [add_apply, fst_univ_eq] at h; rw [← h, ENNReal.add_sub_cancel_left hπ_top]
  have hν_sub : ν Set.univ - π Set.univ = ν_res Set.univ := by
    have h := congrArg (fun γ : Measure (TorusGrid (2 ^ η)) ↦ γ Set.univ) hν
    simp only [add_apply, snd_univ_eq] at h; rw [← h, ENNReal.add_sub_cancel_left hπ_top]
  have _ : IsFiniteMeasure μ_res := isFiniteMeasure_of_le μ (hμ ▸ measure_le_add_left _ _)
  have _ : IsFiniteMeasure ν_res := isFiniteMeasure_of_le ν (hν ▸ measure_le_add_left _ _)
  have hres_univ : μ_res Set.univ + ν_res Set.univ =
      ENNReal.ofReal (∑ q : Fin (2 ^ ℓ₀) × Fin (2 ^ ℓ₀),
        |(μ (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal -
          (ν (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal|) := by
    rw [← measure_sum_torusDyadicCell hη hℓ₀ μ_res, ← measure_sum_torusDyadicCell hη hℓ₀ ν_res,
      ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← ENNReal.ofReal_toReal
        (ENNReal.add_ne_top.2 ⟨measure_ne_top μ_res _, measure_ne_top ν_res _⟩),
      ENNReal.toReal_add (measure_ne_top μ_res _) (measure_ne_top ν_res _)]
    congr 1; rw [← hdiff q]
    rcases hdisj q with h0 | h0 <;> simp [h0, abs_of_nonneg ENNReal.toReal_nonneg]
  have hnnA : 0 ≤ C ^ p / 2 * ∑ q : Fin (2 ^ ℓ₀) × Fin (2 ^ ℓ₀),
      |(μ (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal - (ν (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal| :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hnnB : 0 ≤ 2⁻¹ * ∑ k ∈ Finset.Icc (ℓ₀ + 1) η, torusDyadicRadius (2 ^ η) (k - 1) ^ p *
      ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
        |(μ (torusDyadicCell (2 ^ η) k q)).toReal - (ν (torusDyadicCell (2 ^ η) k q)).toReal| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (Real.rpow_nonneg (torusDyadicRadius_nonneg _ _) _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hle : krUnbalancedCost p C μ ν ≤ ENNReal.ofReal (
      C ^ p / 2 * ∑ q : Fin (2 ^ ℓ₀) × Fin (2 ^ ℓ₀),
        |(μ (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal - (ν (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal| +
      2⁻¹ * ∑ k ∈ Finset.Icc (ℓ₀ + 1) η, torusDyadicRadius (2 ^ η) (k - 1) ^ p *
        ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
          |(μ (torusDyadicCell (2 ^ η) k q)).toReal -
            (ν (torusDyadicCell (2 ^ η) k q)).toReal|) := by
    refine (krUnbalancedCost_le p C hsub).trans ?_
    rw [hμ_sub, hν_sub, hres_univ,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hC p) (by norm_num)),
      ENNReal.ofReal_add hnnA hnnB, add_comm]
    exact add_le_add_right hcost _
  rw [krUnbalancedDist_rpow_eq hp C μ ν]
  simpa [ENNReal.toReal_ofReal (add_nonneg hnnA hnnB)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private lemma radius_rpow_le_diam {η k : ℕ} (hη : 1 ≤ η) (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    2⁻¹ * torusDyadicRadius (2 ^ η) (k - 1) ^ p ≤
      D ^ p * (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (-(p * (k : ℝ))) := by
  intro D
  have hD : D = √2 / 2 := torusGrid_diam_eq_of_pow_two hη
  have hD_pos : 0 < D := by rw [hD]; positivity
  have hr : torusDyadicRadius (2 ^ η) (k - 1) ≤ D * (2 : ℝ) ^ (2 - (k : ℝ)) := by
    refine (torusDyadicRadius_le_two_pow (2 ^ η) (k - 1)).trans_eq ?_
    rw [hD, ← Real.rpow_natCast (2 : ℝ) (k - 1), Nat.cast_sub hk, Nat.cast_one,
      show √2 / (2 : ℝ) ^ ((k : ℝ) - 1) =
        (√2 / 2) * ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) - 1)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub zero_lt_two]
    congr 2; ring
  calc 2⁻¹ * torusDyadicRadius (2 ^ η) (k - 1) ^ p
      ≤ 2⁻¹ * (D * (2 : ℝ) ^ (2 - (k : ℝ))) ^ p :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (torusDyadicRadius_nonneg _ _) hr hp.le) (by positivity)
    _ = D ^ p * (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (-(p * (k : ℝ))) := by
        rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
          show (2 - (k : ℝ)) * p = (2 * p - 1) + 1 + -(p * (k : ℝ)) by ring,
          Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
        ring

private lemma cutoff_C_rpow_le {η : ℕ} {D C p : ℝ} (hD : 0 < D) (hC : 0 < C) (hp : 0 < p)
    (hpos : 0 < krCutoffLevel η D C - 1) :
    let lStar := krCutoffLevel η D C
    C ^ p / 2 ≤ D ^ p * (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (-(p * (lStar : ℝ))) := by
  intro lStar; set ℓ₀ := lStar - 1
  have hℓ₀_eq : ℓ₀ = min (η - 1) (Nat.floor (max 0 (Real.logb 2 (2 * D / C)))) := by
    simp [ℓ₀, lStar, krCutoffLevel_def]
  have hfl : 1 ≤ Nat.floor (max 0 (Real.logb 2 (2 * D / C))) :=
    hpos.trans_le (hℓ₀_eq ▸ min_le_right _ _)
  have hlog : 0 < Real.logb 2 (2 * D / C) := by
    have hmax : (1 : ℝ) ≤ max 0 (Real.logb 2 (2 * D / C)) :=
      le_trans (by exact_mod_cast hfl) (Nat.floor_le (le_max_left _ _))
    by_contra hle; push Not at hle; rw [max_eq_left hle] at hmax; linarith
  have hℓ₀_le_log : (ℓ₀ : ℝ) ≤ Real.logb 2 (2 * D / C) :=
    ((Nat.cast_le.2 (hℓ₀_eq ▸ min_le_right _ _)).trans (Nat.floor_le (le_max_left _ _))).trans_eq
      (max_eq_right hlog.le)
  have h2pow : (2 : ℝ) ^ (ℓ₀ : ℝ) ≤ 2 * D / C :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hℓ₀_le_log).trans_eq
      (Real.rpow_logb zero_lt_two (by norm_num) (by positivity))
  have hC_le : C ≤ D * (2 : ℝ) ^ (2 - (lStar : ℝ)) := by
    have hmul : C * (2 : ℝ) ^ (ℓ₀ : ℝ) ≤ 2 * D := by rwa [le_div_iff₀ hC, mul_comm] at h2pow
    have hl_eq : (lStar : ℝ) = (ℓ₀ : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (one_le_krCutoffLevel η D C)).symm
    have hshift : (2 : ℝ) ^ (2 - (lStar : ℝ)) = 2 * ((2 : ℝ) ^ (ℓ₀ : ℝ))⁻¹ := by
      have h1 : (2 : ℝ) ^ (2 - (lStar : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) + -(ℓ₀ : ℝ)) := by
        rw [hl_eq]; congr 1; ring
      rw [h1, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
    rw [hshift]
    calc C = C * (2 : ℝ) ^ (ℓ₀ : ℝ) * ((2 : ℝ) ^ (ℓ₀ : ℝ))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', mul_one]
      _ ≤ (2 * D) * ((2 : ℝ) ^ (ℓ₀ : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 (Real.rpow_nonneg zero_le_two _))
      _ = D * (2 * ((2 : ℝ) ^ (ℓ₀ : ℝ))⁻¹) := by ring
  calc C ^ p / 2 ≤ (D * (2 : ℝ) ^ (2 - (lStar : ℝ))) ^ p / 2 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hC.le hC_le hp.le) (by norm_num)
    _ = D ^ p * (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (-(p * (lStar : ℝ))) := by
        rw [Real.mul_rpow hD.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
          show (2 - (lStar : ℝ)) * p = (2 * p - 1) + 1 + -(p * (lStar : ℝ)) by ring,
          Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
        ring

/-- Proposition B.1 (`ICML_camera_ready_for_arxiv.tex:1416-1437`, `p`-th power form for all
`1 ≤ p` and `1 ≤ η`): unbalanced Kantorovich–Rubinstein multiscale dyadic bound on
`TorusGrid (2 ^ η)`. -/
theorem prop_kr_rpow {η : ℕ} (hη : 1 ≤ η) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 < C)
    (μ ν : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    krUnbalancedDist p C μ ν ^ p ≤
      C ^ p / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| +
        D ^ p * (2 : ℝ) ^ (3 * p - 1) *
          ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              |(μ (torusDyadicCell (2 ^ η) k q)).toReal -
                (ν (torusDyadicCell (2 ^ η) k q)).toReal| := by
  intro D lStar
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hD_pos : 0 < D := by dsimp only [D]; rw [torusGrid_diam_eq_of_pow_two hη]; positivity
  set ℓ₀ := lStar - 1
  have hℓ₀_succ : ℓ₀ + 1 = lStar := Nat.sub_add_cancel (one_le_krCutoffLevel η D C)
  have hlStar_le : lStar ≤ η := krCutoffLevel_le hη D C
  let A : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(p * (k : ℝ))) * ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
    |(μ (torusDyadicCell (2 ^ η) k q)).toReal - (ν (torusDyadicCell (2 ^ η) k q)).toReal|
  have hA_nn (k : ℕ) : 0 ≤ A k :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hbase := krUnbalancedDist_rpow_le_multiscale hη (by omega : ℓ₀ ≤ η) hp_pos hC.le μ ν
  rw [hℓ₀_succ] at hbase
  have htail :
      2⁻¹ * ∑ k ∈ Finset.Icc lStar η, torusDyadicRadius (2 ^ η) (k - 1) ^ p *
          ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
            |(μ (torusDyadicCell (2 ^ η) k q)).toReal -
              (ν (torusDyadicCell (2 ^ η) k q)).toReal| ≤
        D ^ p * (2 : ℝ) ^ (2 * p - 1) * ∑ k ∈ Finset.Icc lStar η, A k := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (one_le_krCutoffLevel η D C).trans (Finset.mem_Icc.1 hk).1
    dsimp only [A]; rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radius_rpow_le_diam hη hk1 hp_pos)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rcases Nat.eq_zero_or_pos ℓ₀ with h0 | hpos
  · have hzero_cell : ∑ q : Fin (2 ^ 0) × Fin (2 ^ 0),
        |(μ (torusDyadicCell (2 ^ η) 0 q)).toReal - (ν (torusDyadicCell (2 ^ η) 0 q)).toReal| =
        |(μ Set.univ).toReal - (ν Set.univ).toReal| := by
      let q₀ : Fin (2 ^ 0) × Fin (2 ^ 0) := (⟨0, by decide⟩, ⟨0, by decide⟩)
      have hq_eq (q : Fin (2 ^ 0) × Fin (2 ^ 0)) : q = q₀ := Prod.ext
        (Fin.ext (by have := q.1.isLt; simp only [pow_zero] at this; omega))
        (Fin.ext (by have := q.2.isLt; simp only [pow_zero] at this; omega))
      have huniv_fin : (Finset.univ : Finset (Fin (2 ^ 0) × Fin (2 ^ 0))) = {q₀} := by
        ext q; simp [hq_eq q]
      have huniv : torusDyadicCell (2 ^ η) 0 q₀ = Set.univ := by
        have h := torusDyadicCell_iUnion hη (Nat.zero_le η)
        ext x; simp only [mem_univ, iff_true]
        obtain ⟨q, hq⟩ := mem_iUnion.1 (h.symm ▸ mem_univ x)
        rwa [hq_eq q] at hq
      rw [huniv_fin, Finset.sum_singleton, huniv]
    have hpow_le : (2 : ℝ) ^ (2 * p - 1) ≤ (2 : ℝ) ^ (3 * p - 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine hbase.trans ?_; rw [h0, hzero_cell]
    exact add_le_add le_rfl (htail.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hD_pos.le p))
      (Finset.sum_nonneg fun k _ ↦ hA_nn k)))
  · have hhead :
        C ^ p / 2 * ∑ q : Fin (2 ^ ℓ₀) × Fin (2 ^ ℓ₀),
            |(μ (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal -
              (ν (torusDyadicCell (2 ^ η) ℓ₀ q)).toReal| ≤
          D ^ p * (2 : ℝ) ^ (2 * p - 1) * ∑ k ∈ Finset.Icc lStar η, A k := by
      have htri := sum_abs_torusDyadicCell_le_succ hη (by omega : ℓ₀ + 1 ≤ η) μ ν
      rw [hℓ₀_succ] at htri
      calc _ ≤ (D ^ p * (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (-(p * (lStar : ℝ)))) *
              ∑ q : Fin (2 ^ lStar) × Fin (2 ^ lStar),
                |(μ (torusDyadicCell (2 ^ η) lStar q)).toReal -
                  (ν (torusDyadicCell (2 ^ η) lStar q)).toReal| :=
            mul_le_mul (cutoff_C_rpow_le hD_pos hC hp_pos hpos) htri
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ = D ^ p * (2 : ℝ) ^ (2 * p - 1) * A lStar := by dsimp only [A]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ hA_nn k) (Finset.mem_Icc.2 ⟨le_rfl, hlStar_le⟩))
            (by positivity)
    have hdouble : (2 : ℝ) ^ (2 * p - 1) + (2 : ℝ) ^ (2 * p - 1) ≤ (2 : ℝ) ^ (3 * p - 1) := by
      rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (2 * p - 1) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * p - 1) by rw [Real.rpow_one],
        ← Real.rpow_add zero_lt_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc krUnbalancedDist p C μ ν ^ p
        ≤ D ^ p * ((2 : ℝ) ^ (2 * p - 1) + (2 : ℝ) ^ (2 * p - 1)) *
            ∑ k ∈ Finset.Icc lStar η, A k := by
          linarith [hbase.trans (add_le_add hhead htail)]
      _ ≤ D ^ p * (2 : ℝ) ^ (3 * p - 1) * ∑ k ∈ Finset.Icc lStar η, A k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdouble (Real.rpow_nonneg hD_pos.le p))
            (Finset.sum_nonneg fun k _ ↦ hA_nn k)
      _ ≤ _ := le_add_of_nonneg_left
          (mul_nonneg (div_nonneg (Real.rpow_nonneg hC.le p) (by norm_num)) (abs_nonneg _))

/-- Proposition B.1 specialized to `p = 1` on `TorusGrid (2 ^ η)`. -/
theorem prop_kr_one {η : ℕ} (hη : 1 ≤ η) {C : ℝ} (hC : 0 < C)
    (μ ν : Measure (TorusGrid (2 ^ η))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    krUnbalancedDist 1 C μ ν ≤
      C / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| +
        D * 4 * ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(k : ℝ)) *
          ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
            |(μ (torusDyadicCell (2 ^ η) k q)).toReal -
              (ν (torusDyadicCell (2 ^ η) k q)).toReal| := by
  have h := prop_kr_rpow hη (p := 1) le_rfl hC μ ν
  have h4 : (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 := by norm_num
  simpa only [Real.rpow_one, mul_one, one_mul, h4] using h

/-- Base case `η = 0` (`1 × 1` pixel grid `TorusGrid 1`) of Proposition B.1. -/
theorem prop_kr_eta_zero {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (μ ν : Measure (TorusGrid 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    krUnbalancedDist p C μ ν ^ p ≤ C ^ p / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| := by
  let x₀ : TorusGrid 1 := torusGridEquiv 1 (⟨0, by decide⟩, ⟨0, by decide⟩)
  have _ : Subsingleton (TorusGrid 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [fintype_card_torusGrid]; norm_num)
  let π : Measure (TorusGrid 1 × TorusGrid 1) :=
    min (μ Set.univ) (ν Set.univ) • Measure.dirac (x₀, x₀)
  have hπ_univ : π Set.univ = min (μ Set.univ) (ν Set.univ) := by
    simp [π, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  have hsub : IsSubCoupling π μ ν := by
    rw [isSubCoupling_iff]
    have hset (s : Set (TorusGrid 1)) : s = Set.univ ∨ s = ∅ := by
      by_cases hx : x₀ ∈ s
      · exact Or.inl (Set.eq_univ_iff_forall.2 fun y ↦ Subsingleton.elim y x₀ ▸ hx)
      · exact Or.inr (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ hx (Subsingleton.elim y x₀ ▸ hy))
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩ <;> rcases hset s with rfl | rfl
    · rw [fst_univ_eq, hπ_univ]; exact min_le_left _ _
    · simp
    · rw [snd_univ_eq, hπ_univ]; exact min_le_right _ _
    · simp
  have hcost := krUnbalancedCost_le p C hsub
  have hint0 : ∫⁻ z, edist z.1 z.2 ^ p ∂π = 0 := by
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_edist.pow_const p), edist_self,
      ENNReal.zero_rpow_of_pos hp, smul_zero]
  have hdiff : (μ Set.univ - π Set.univ) + (ν Set.univ - π Set.univ) =
      ENNReal.ofReal |(μ Set.univ).toReal - (ν Set.univ).toReal| := by
    rw [hπ_univ]
    rcases le_total (μ Set.univ) (ν Set.univ) with h | h
    · rw [min_eq_left h, tsub_self, zero_add,
        ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top ν _) tsub_le_self),
        ENNReal.toReal_sub_of_le h (measure_ne_top ν _), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top ν _) h))]
    · rw [min_eq_right h, tsub_self, add_zero,
        ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top μ _) tsub_le_self),
        ENNReal.toReal_sub_of_le h (measure_ne_top μ _),
        abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top μ _) h))]
  rw [hint0, zero_add, hdiff,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))] at hcost
  rw [krUnbalancedDist_rpow_eq hp C μ ν]
  have hnn : 0 ≤ C ^ p / 2 * |(μ Set.univ).toReal - (ν Set.univ).toReal| :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hC p) (by norm_num)) (abs_nonneg _)
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost

end GreedyMultiscale

end Papers.arxiv_2510_01015
