module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs

import PaperLib.Dynamics.Interval.UnimodalMap
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sensitivity Notions and Tent-Map Counterexamples

This module formalizes Section 6 of `arXiv:2507.12272` under standard Lean axioms, establishing the
implication hierarchy among strong sensitivity, Hausdorff set-sensitivity, weak sensitivity, and
Li--Yorke sensitivity for compact-valued upper semicontinuous correspondences, together with the
constant-map remark and the tent-map counterexamples separating each implication.

## Main declarations

- Hierarchy implications: `isSetSensitive_of_isStronglySensitive`,
  `isWeaklySensitive_of_isSetSensitive`, `isWeaklySensitive_of_isStronglySensitive`
  (Proposition 6.1), `isWeaklySensitive_of_isDevaneySensitive` (Lemma 6.2), and
  `isSetSensitive_of_isLiYorkeSensitive` (Proposition 6.4).
- Constant-map remark: `constUnivMap` and `isWeaklySensitive_and_not_isSetSensitive_constUnivMap`.
- Tent-map examples: `tentMap`, `isDevaneySensitive_tentMap`,
  `exists_hasSingleDenseOrbit_tentMap`, `sensExampleF`,
  `isSetSensitive_and_not_isStronglySensitive_sensExampleF` (Example 6.3, Affirmation 1),
  `sensExampleG`, `isWeaklySensitive_and_not_isSetSensitive_sensExampleG` (Example 6.3,
  Affirmation 2), and `not_isLiYorkeSensitive_sensExampleF` (Example 6.5).

## Source correspondence

- `arXiv:2507.12272`, Section 6 (`\label{Sensitive}`): Proposition 6.1 (`\label{prop8uy61}`),
  constant-map remark, Lemma 6.2 (`\label{lem1}`), Example 6.3 (`\label{ex00}`, `\label{aff1}`),
  Proposition 6.4 (`\label{propbshdgst}`), and Example 6.5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section SetValuedIterHelpers

private lemma setMapIter_nonempty {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (n : ℕ) (x : X) :
    (setMapIter F n x).Nonempty := by
  induction n generalizing x with
  | zero => rw [setMapIter_zero]; exact singleton_nonempty x
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := (F y).nonempty'
    rw [setMapIter_succ]
    exact ⟨z, mem_setImage_iff.mpr ⟨y, hy, hz⟩⟩

private lemma isCompact_setImage_of_upperHemicontinuous {X : Type*} [TopologicalSpace X]
    {G : X → Set X} (hG : UpperHemicontinuous G) (hGc : ∀ x : X, IsCompact (G x))
    {K : Set X} (hK : IsCompact K) :
    IsCompact (setImage G K) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  have hpt : ∀ y ∈ K, ∃ (s : Finset ι) (W : Set X),
      IsOpen W ∧ y ∈ W ∧ ∀ z ∈ W, G z ⊆ ⋃ i ∈ s, U i := by
    intro y hy
    have hGy : G y ⊆ ⋃ i, U i := fun w hw ↦ hcov (mem_setImage_iff.mpr ⟨y, hy, hw⟩)
    obtain ⟨s, hs⟩ := (hGc y).elim_finite_subcover U hUo hGy
    let V : Set X := ⋃ i ∈ s, U i
    have hVo : IsOpen V := isOpen_biUnion fun i _ ↦ hUo i
    have hnhds : {z : X | G z ⊆ V} ∈ 𝓝 y := hG.forall_isOpen y V hVo hs
    refine ⟨s, interior {z : X | G z ⊆ V}, isOpen_interior, mem_interior_iff_mem_nhds.mpr hnhds,
      fun z hz ↦ interior_subset hz⟩
  choose s W hWo hyW hWsub using hpt
  classical
  let W' : X → Set X := fun y ↦ if hy : y ∈ K then W y hy else ∅
  have hW'o : ∀ y ∈ K, IsOpen (W' y) := fun y hy ↦ by simp [W', hy, hWo y hy]
  have hKcov : K ⊆ ⋃ y ∈ K, W' y := fun y hy ↦
    mem_iUnion₂.mpr ⟨y, hy, by simp [W', hy, hyW y hy]⟩
  obtain ⟨t, htK, htfin, htcov⟩ := IsCompact.elim_finite_subcover_image hK hW'o hKcov
  refine ⟨htfin.toFinset.biUnion fun y ↦ if hy : y ∈ K then s y hy else ∅, fun w hw ↦ ?_⟩
  obtain ⟨y, hyK, hwy⟩ := mem_setImage_iff.mp hw
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (htcov hyK)
  have hzK : z ∈ K := htK hzt
  have hzt' : z ∈ htfin.toFinset := htfin.mem_toFinset.mpr hzt
  have hyz' : y ∈ W z hzK := by simpa [W', hzK] using hyz
  have hwV : w ∈ ⋃ i ∈ s z hzK, U i := hWsub z hzK y hyz' hwy
  obtain ⟨i, his, hwi⟩ := mem_iUnion₂.mp hwV
  refine mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨z, hzt', ?_⟩, hwi⟩
  simp [hzK, his]

private lemma isCompact_setMapIter {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun z ↦ (F z : Set X))) (n : ℕ) (x : X) :
    IsCompact (setMapIter F n x) := by
  induction n generalizing x with
  | zero => rw [setMapIter_zero]; exact isCompact_singleton
  | succ n ih =>
    rw [setMapIter_succ]
    exact isCompact_setImage_of_upperHemicontinuous hF (fun y ↦ (F y).isCompact') (ih x)

private lemma hausdorffEDist_setMapIter_ne_top {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (n m : ℕ) (x y : X) :
    Metric.hausdorffEDist (setMapIter F n x) (setMapIter F m y) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (setMapIter_nonempty F n x) (setMapIter_nonempty F m y)
    (isCompact_univ.isBounded.subset (subset_univ _))
    (isCompact_univ.isBounded.subset (subset_univ _))

private lemma exists_prefix_of_mem_setMapIter {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    ∀ (m : ℕ) (x u : X), u ∈ setMapIter F m x →
      ∃ p : Fin (m + 1) → X, p 0 = x ∧ p ⟨m, Nat.lt_succ_self m⟩ = u ∧
        ∀ (i : ℕ) (hi : i < m),
          p ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ (F (p ⟨i, Nat.lt_succ_of_lt hi⟩) : Set X)
  | 0, x, u, hu => by
    rw [setMapIter_zero, mem_singleton_iff] at hu
    subst u
    exact ⟨fun _ ↦ x, rfl, rfl, fun _ hi ↦ by omega⟩
  | Nat.succ m, x, u, hu => by
    rw [setMapIter_succ, mem_setImage_iff] at hu
    obtain ⟨y, hy, huy⟩ := hu
    obtain ⟨p₀, hp₀0, hp₀m, hp₀step⟩ := exists_prefix_of_mem_setMapIter F m x y hy
    let p : Fin (m + 2) → X := fun j ↦
      if h : j.1 ≤ m then p₀ ⟨j.1, Nat.lt_succ_of_le h⟩ else u
    refine ⟨p, ?_, ?_, fun i hi ↦ ?_⟩
    · simp [p, hp₀0]
    · simp [p]
    · by_cases him : i < m
      · have h1 : i + 1 ≤ m := by omega
        have h2 : i ≤ m := by omega
        simpa [p, h1, h2] using hp₀step i him
      · have him_eq : i = m := by omega
        subst i
        have h1 : ¬ (m + 1 ≤ m) := by omega
        have h2 : m ≤ m := le_rfl
        simpa [p, h1, h2, hp₀m] using huy

private lemma exists_orbit_eq_of_mem_setMapIter {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) {m : ℕ} {x u : X}
    (hu : u ∈ setMapIter F m x) :
    ∃ ox ∈ orbitSet (fun z ↦ (F z : Set X)) x, ox m = u := by
  obtain ⟨p, hp0, hpm, hpstep⟩ := exists_prefix_of_mem_setMapIter F m x u hu
  let tail : ℕ → X := Nat.rec u fun _ prev ↦ (F prev).nonempty'.some
  have htail_step : ∀ k : ℕ, tail (k + 1) ∈ (F (tail k) : Set X) := fun k ↦
    (F (tail k)).nonempty'.some_mem
  let ox : ℕ → X := fun n ↦
    if h : n ≤ m then p ⟨n, Nat.lt_succ_of_le h⟩ else tail (n - m)
  refine ⟨ox, mem_orbitSet_iff.mpr ⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [ox, hp0]
  · by_cases hnm : n < m
    · have h1 : n + 1 ≤ m := by omega
      have h2 : n ≤ m := by omega
      simpa [ox, h1, h2] using hpstep n hnm
    · by_cases heq : n = m
      · subst n
        have h1 : ¬ (m + 1 ≤ m) := by omega
        have h2 : m ≤ m := le_rfl
        have hsub : m + 1 - m = 1 := by omega
        simpa [ox, h1, h2, hsub, hpm, tail] using htail_step 0
      · have h1 : ¬ (n + 1 ≤ m) := by omega
        have h2 : ¬ (n ≤ m) := by omega
        have hsub : n + 1 - m = (n - m) + 1 := by omega
        simpa [ox, h1, h2, hsub] using htail_step (n - m)
  · simp [ox, hpm]

end SetValuedIterHelpers

section HierarchyAndExamples

/-- **Proposition 6.1 (`\label{prop8uy61}`, `(1) → (2)`)**: Every strongly sensitive compact-valued
map on a compact metric space is Hausdorff set-sensitive. -/
theorem isSetSensitive_of_isStronglySensitive {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : IsStronglySensitive F) : IsSetSensitive F := by
  rw [isStronglySensitive_iff] at hF
  rw [isSetSensitive_iff]
  obtain ⟨ε, hε, hstrong⟩ := hF
  refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨y, hy, m, hm, hnsub⟩ := hstrong x δ hδ
  refine ⟨y, hy, m, hm, ?_⟩
  rw [not_subset] at hnsub
  obtain ⟨v, hvy, hvnot⟩ := hnsub
  simp only [mem_metricThickening_iff, not_exists, not_and, not_lt] at hvnot
  by_contra! hlt
  obtain ⟨u, hux, huv⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hvy hlt
    (hausdorffEDist_setMapIter_ne_top F m m x y)
  exact not_lt_of_ge (hvnot u hux) (dist_comm u v ▸ huv)

/-- **Proposition 6.1 (`\label{prop8uy61}`, `(2) → (3)`)**: Every Hausdorff set-sensitive
upper semicontinuous compact-valued map on a metric space is weakly sensitive. -/
theorem isWeaklySensitive_of_isSetSensitive {X : Type*} [MetricSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF_uhc : UpperHemicontinuous (fun z ↦ (F z : Set X)))
    (hF : IsSetSensitive F) : IsWeaklySensitive F := by
  rw [isSetSensitive_iff] at hF
  rw [isWeaklySensitive_iff]
  obtain ⟨ε, hε, hset⟩ := hF
  refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨y, hy, m, _, hhaus⟩ := hset x δ hδ
  have hAx_comp : IsCompact (setMapIter F m x) := isCompact_setMapIter F hF_uhc m x
  have hBy_comp : IsCompact (setMapIter F m y) := isCompact_setMapIter F hF_uhc m y
  have hAx_ne : (setMapIter F m x).Nonempty := setMapIter_nonempty F m x
  have hBy_ne : (setMapIter F m y).Nonempty := setMapIter_nonempty F m y
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
    (hAx_comp.prod hBy_comp).exists_isMaxOn (hAx_ne.prod hBy_ne) continuous_dist.continuousOn
  rw [mem_prod] at huv_mem
  have hle_uv : Metric.hausdorffDist (setMapIter F m x) (setMapIter F m y) ≤ dist u v := by
    refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · obtain ⟨b₀, hb₀⟩ := hBy_ne
      exact ⟨b₀, hb₀, huv_max (mk_mem_prod ha hb₀)⟩
    · obtain ⟨a₀, ha₀⟩ := hAx_ne
      exact ⟨a₀, ha₀, dist_comm b a₀ ▸ huv_max (mk_mem_prod ha₀ hb)⟩
  obtain ⟨ox, hox, hoxm⟩ := exists_orbit_eq_of_mem_setMapIter F huv_mem.1
  obtain ⟨oy, hoy, hoym⟩ := exists_orbit_eq_of_mem_setMapIter F huv_mem.2
  exact ⟨y, hy, ox, hox, oy, hoy, m, hhaus.trans (hle_uv.trans_eq (by rw [hoxm, hoym]))⟩

/-- Chained consequence of Proposition 6.1 (`(1) → (3)`): strong sensitivity implies weak
sensitivity for upper semicontinuous compact-valued maps on a compact metric space. -/
theorem isWeaklySensitive_of_isStronglySensitive {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF_uhc : UpperHemicontinuous (fun z ↦ (F z : Set X)))
    (hF : IsStronglySensitive F) : IsWeaklySensitive F :=
  isWeaklySensitive_of_isSetSensitive hF_uhc (isSetSensitive_of_isStronglySensitive hF)

/-- Constant set-valued map sending every point of a nonempty compact space `X` to `X` itself. -/
@[expose] def constUnivMap (X : Type*) [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    X → TopologicalSpace.NonemptyCompacts X :=
  fun _ ↦ ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩

theorem constUnivMap_def (X : Type*) [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    constUnivMap X = fun _ ↦ ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩ := rfl

@[simp, grind =]
theorem coe_constUnivMap {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (x : X) :
    (constUnivMap X x : Set X) = Set.univ := rfl

private lemma setMapIter_constUnivMap_succ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (k : ℕ) (x : X) :
    setMapIter (constUnivMap X) (k + 1) x = Set.univ := by
  induction k generalizing x with
  | zero => rw [zero_add, setMapIter_one, coe_constUnivMap]
  | succ k ih =>
    rw [setMapIter_succ, ih]
    ext z
    simp

/-- **Constant-map remark (Section 6)**: On any nontrivial compact metric space `X`, the constant
map `F(x) = X` is weakly sensitive but not Hausdorff set-sensitive. -/
theorem isWeaklySensitive_and_not_isSetSensitive_constUnivMap
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nontrivial X] :
    IsWeaklySensitive (constUnivMap X) ∧ ¬ IsSetSensitive (constUnivMap X) := by
  rw [isWeaklySensitive_iff, isSetSensitive_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have hdist : 0 < dist a b := dist_pos.mpr hab
    refine ⟨dist a b / 2, half_pos hdist, fun x δ hδ ↦ ?_⟩
    refine ⟨x, Metric.mem_ball_self hδ,
      fun n ↦ if n = 0 then x else a, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ by simp⟩,
      fun n ↦ if n = 0 then x else b, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ by simp⟩,
      1, ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    linarith
  · rintro ⟨ε, hε, hset⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨y, _, m, hm, hhaus⟩ := hset x₀ 1 zero_lt_one
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [setMapIter_constUnivMap_succ, setMapIter_constUnivMap_succ,
      Metric.hausdorffDist_self_zero] at hhaus
    linarith

/-- **Lemma 6.2 (`\label{lem1}`)**: If `f : X → X` is sensitive in the sense of Devaney and
`f^n(x) ∈ F^n(x)` for all `x ∈ X` and `n ≥ 1`, then `F` is weakly sensitive. -/
theorem isWeaklySensitive_of_isDevaneySensitive {X : Type*} [MetricSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} {f : X → X}
    (hf : IsDevaneySensitive f)
    (hsub : ∀ (x : X) (n : ℕ), 0 < n → f^[n] x ∈ setMapIter F n x) :
    IsWeaklySensitive F := by
  rw [isDevaneySensitive_iff] at hf
  rw [isWeaklySensitive_iff]
  obtain ⟨ε, hε, hdev⟩ := hf
  have hstep : ∀ z : X, f z ∈ (F z : Set X) := fun z ↦ by
    simpa [setMapIter_one] using hsub z 1 zero_lt_one
  refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨y, hy, m, _, hdist⟩ := hdev x δ hδ
  refine ⟨y, hy,
    fun n ↦ f^[n] x, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩,
    fun n ↦ f^[n] y, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩,
    m, hdist⟩
  · rw [Function.iterate_succ_apply']
    exact hstep (f^[n] x)
  · rw [Function.iterate_succ_apply']
    exact hstep (f^[n] y)

/-- The standard tent map $T : [0, 1] \to [0, 1]$ defined by $T(t) = 2t$ on $[0, 1/2]$ and
$T(t) = 2(1 - t)$ on $[1/2, 1]$. -/
@[expose] def tentMap (t : unitInterval) : unitInterval :=
  ⟨1 - |2 * (t : ℝ) - 1|,
    ⟨by have := t.2.1; have := t.2.2; cases abs_cases (2 * (t : ℝ) - 1) <;> linarith,
     by have := abs_nonneg (2 * (t : ℝ) - 1); linarith⟩⟩

theorem tentMap_apply (t : unitInterval) : (tentMap t : ℝ) = 1 - |2 * (t : ℝ) - 1| := rfl

private lemma tentMap_eq_tentMapIcc : tentMap = Dynamics.tentMapIcc := by
  ext t
  rfl

private lemma tentMap_zero : tentMap 0 = 0 := by
  rw [tentMap_eq_tentMapIcc]
  exact Subtype.ext Dynamics.tentMap_zero

private lemma tentMap_iterate_zero (d : ℕ) : tentMap^[d] 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, tentMap_zero]

theorem tentMap_of_le_half {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (tentMap t : ℝ) = 2 * (t : ℝ) := by
  rw [tentMap_eq_tentMapIcc, Dynamics.coe_tentMapIcc]
  exact Dynamics.tentMap_of_le_half ht

theorem tentMap_of_half_le {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (tentMap t : ℝ) = 2 * (1 - (t : ℝ)) := by
  rw [tentMap_eq_tentMapIcc, Dynamics.coe_tentMapIcc]
  exact Dynamics.tentMap_of_half_le ht

theorem continuous_tentMap : Continuous tentMap := by
  rw [tentMap_eq_tentMapIcc]
  exact (Dynamics.continuous_tentMap.comp continuous_subtype_val).subtype_mk _

/-- The tent map on `[0, 1]` is sensitive in the sense of Devaney (with sensitivity constant
`1 / 2`). -/
theorem isDevaneySensitive_tentMap : IsDevaneySensitive tentMap := by
  rw [isDevaneySensitive_iff, tentMap_eq_tentMapIcc]
  refine ⟨1 / 2, by norm_num, fun x δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Dynamics.exists_tentMapIcc_iterate_image_eq_univ
    (Metric.isOpen_ball (x := x) (ε := δ)) ⟨x, Metric.mem_ball_self hδ⟩
  let m : ℕ := max N 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have himg : Dynamics.tentMapIcc^[m] '' Metric.ball x δ = Set.univ := hN m (le_max_left N 1)
  obtain ⟨y₀, hy₀, hy₀_eq⟩ : (0 : unitInterval) ∈ Dynamics.tentMapIcc^[m] '' Metric.ball x δ := by
    rw [himg]; exact mem_univ _
  obtain ⟨y₁, hy₁, hy₁_eq⟩ : (1 : unitInterval) ∈ Dynamics.tentMapIcc^[m] '' Metric.ball x δ := by
    rw [himg]; exact mem_univ _
  have hdist01 : dist (0 : unitInterval) 1 = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num
  have htri : (1 : ℝ) ≤ dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₀) +
      dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₁) := by
    calc (1 : ℝ) = dist (0 : unitInterval) 1 := hdist01.symm
      _ = dist (Dynamics.tentMapIcc^[m] y₀) (Dynamics.tentMapIcc^[m] y₁) := by
        rw [hy₀_eq, hy₁_eq]
      _ ≤ dist (Dynamics.tentMapIcc^[m] y₀) (Dynamics.tentMapIcc^[m] x) +
          dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₁) :=
        dist_triangle _ _ _
      _ = dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₀) +
          dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₁) := by
        rw [dist_comm (Dynamics.tentMapIcc^[m] y₀)]
  by_cases hcase : (1 / 2 : ℝ) ≤ dist (Dynamics.tentMapIcc^[m] x) (Dynamics.tentMapIcc^[m] y₀)
  · exact ⟨y₀, hy₀, m, hm_pos, hcase⟩
  · exact ⟨y₁, hy₁, m, hm_pos, by linarith⟩

/-- There exists a point `t₀ ∈ [0, 1]` whose forward orbit under the tent map is dense in
`[0, 1]`. -/
theorem exists_hasSingleDenseOrbit_tentMap :
    ∃ t₀ : unitInterval, HasSingleDenseOrbit tentMap t₀ := by
  obtain ⟨ℬ, hℬ_count, hℬ_nemp, hℬ_basis⟩ :=
    TopologicalSpace.exists_countable_basis unitInterval
  have : Countable ℬ := hℬ_count.to_subtype
  let G : ℬ → Set unitInterval := fun B ↦ ⋃ n : ℕ, (tentMap^[n]) ⁻¹' B.1
  have hG_open : ∀ B : ℬ, IsOpen (G B) := fun B ↦
    isOpen_iUnion fun n ↦ (hℬ_basis.isOpen B.2).preimage (continuous_tentMap.iterate n)
  have hG_dense : ∀ B : ℬ, Dense (G B) := fun B ↦ by
    refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
    obtain ⟨N, hN⟩ := Dynamics.exists_tentMapIcc_iterate_image_eq_univ hUo hUne
    have hBne : B.1.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hℬ_nemp (h ▸ B.2)
    obtain ⟨b, hb⟩ := hBne
    have hb_mem : b ∈ tentMap^[N] '' U := by
      rw [tentMap_eq_tentMapIcc, hN N le_rfl]; exact mem_univ b
    obtain ⟨u, huU, hub⟩ := hb_mem
    exact ⟨u, huU, mem_iUnion.mpr ⟨N, by simp [hub, hb]⟩⟩
  obtain ⟨t₀, ht₀⟩ := (dense_iInter_of_isOpen hG_open hG_dense).nonempty
  refine ⟨t₀, hasSingleDenseOrbit_iff.mpr (hℬ_basis.dense_iff.mpr fun B hB _ ↦ ?_)⟩
  have ht₀B : t₀ ∈ G ⟨B, hB⟩ := mem_iInter.mp ht₀ ⟨B, hB⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht₀B
  exact ⟨tentMap^[n] t₀, hn, ⟨n, rfl⟩⟩

/-- The upper semicontinuous map $F : [0, 1] \to 2^{[0, 1]}$ of Example 6.3 sending
$0 \mapsto [0, 1]$ and $t \mapsto \{T(t)\}$ for $t \in (0, 1]$. -/
noncomputable def sensExampleF (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval := by
  classical
  exact if t = 0 then ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩
  else ⟨⟨{tentMap t}, isCompact_singleton⟩, Set.singleton_nonempty _⟩

@[simp]
theorem coe_sensExampleF_zero : (sensExampleF 0 : Set unitInterval) = Set.univ := by
  classical
  simp [sensExampleF]

theorem coe_sensExampleF_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    (sensExampleF t : Set unitInterval) = {tentMap t} := by
  classical
  simp [sensExampleF, ht]

theorem upperHemicontinuous_sensExampleF :
    UpperHemicontinuous (fun t ↦ (sensExampleF t : Set unitInterval)) := by
  refine upperHemicontinuous_iff_forall_isOpen.mpr fun t u hu hsub ↦ ?_
  by_cases ht : t = 0
  · subst ht
    rw [coe_sensExampleF_zero, univ_subset_iff] at hsub
    exact Filter.Eventually.of_forall fun t' ↦ by simp [hsub]
  · rw [coe_sensExampleF_of_ne_zero ht, singleton_subset_iff] at hsub
    have hopen : IsOpen ({(0 : unitInterval)}ᶜ ∩ tentMap ⁻¹' u) :=
      isClosed_singleton.isOpen_compl.inter (hu.preimage continuous_tentMap)
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hsub⟩) fun t' ht' ↦ ?_
    change (sensExampleF t' : Set unitInterval) ⊆ u
    rw [coe_sensExampleF_of_ne_zero ht'.1, singleton_subset_iff]
    exact ht'.2

private lemma setMapIter_sensExampleF_zero_succ (k : ℕ) :
    setMapIter sensExampleF (k + 1) 0 = Set.univ := by
  induction k with
  | zero => rw [zero_add, setMapIter_one, coe_sensExampleF_zero]
  | succ k ih =>
    rw [setMapIter_succ, ih]
    ext z
    simp only [mem_setImage_iff, mem_univ, true_and, iff_true]
    exact ⟨0, by simp⟩

private lemma setMapIter_sensExampleF_dichotomy (k : ℕ) (t : unitInterval) :
    ((∃ i ≤ k, tentMap^[i] t = 0) ∧ setMapIter sensExampleF (k + 1) t = Set.univ) ∨
      ((∀ i ≤ k, tentMap^[i] t ≠ 0) ∧
        setMapIter sensExampleF (k + 1) t = {tentMap^[k + 1] t}) := by
  induction k with
  | zero =>
    by_cases ht : t = 0
    · subst ht
      exact Or.inl ⟨⟨0, le_rfl, rfl⟩, setMapIter_sensExampleF_zero_succ 0⟩
    · refine Or.inr ⟨fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        exact ht
      · rw [zero_add, setMapIter_one, coe_sensExampleF_of_ne_zero ht, Function.iterate_one]
  | succ k ih =>
    rcases ih with ⟨⟨i, hik, hi0⟩, hiter⟩ | ⟨hall, hiter⟩
    · refine Or.inl ⟨⟨i, by omega, hi0⟩, ?_⟩
      rw [setMapIter_succ, hiter]
      ext z
      simp only [mem_setImage_iff, mem_univ, true_and, iff_true]
      exact ⟨0, by simp⟩
    · by_cases hnext : tentMap^[k + 1] t = 0
      · refine Or.inl ⟨⟨k + 1, le_rfl, hnext⟩, ?_⟩
        rw [setMapIter_succ, hiter]
        ext z
        simp only [mem_setImage_iff, mem_singleton_iff, exists_eq_left, hnext,
          coe_sensExampleF_zero]
      · have hnext' : tentMap (tentMap^[k] t) ≠ 0 := by
          rwa [Function.iterate_succ_apply'] at hnext
        refine Or.inr ⟨fun i hi ↦ ?_, ?_⟩
        · by_cases hik : i ≤ k
          · exact hall i hik
          · have hieq : i = k + 1 := by omega
            subst hieq
            exact hnext
        · rw [setMapIter_succ, hiter]
          ext z
          simp only [mem_setImage_iff, mem_singleton_iff, exists_eq_left,
            Function.iterate_succ_apply', coe_sensExampleF_of_ne_zero hnext']

private lemma half_le_hausdorffDist_univ_singleton (z : unitInterval) :
    (1 / 2 : ℝ) ≤ Metric.hausdorffDist Set.univ {z} := by
  by_contra! hlt
  have hfin : Metric.hausdorffEDist (Set.univ : Set unitInterval) {z} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded univ_nonempty (singleton_nonempty z)
      isCompact_univ.isBounded isCompact_singleton.isBounded
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  by_cases hz : (z : ℝ) ≤ 1 / 2
  · obtain ⟨w, hw, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (mem_univ (1 : unitInterval))
      hlt hfin
    rw [mem_singleton_iff] at hw
    subst w
    rw [Subtype.dist_eq, h1, Real.dist_eq, abs_of_nonneg (by linarith [z.2.2])] at hdist
    linarith
  · obtain ⟨w, hw, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (mem_univ (0 : unitInterval))
      hlt hfin
    rw [mem_singleton_iff] at hw
    subst w
    rw [Subtype.dist_eq, h0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg z.2.1] at hdist
    linarith

private lemma exists_min_zero_iterate {t : unitInterval} {j : ℕ} (hj : tentMap^[j] t = 0) :
    ∃ r ≤ j, tentMap^[r] t = 0 ∧ ∀ l < r, tentMap^[l] t ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, tentMap^[n] t = 0 := ⟨j, hj⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hj, Nat.find_spec hex, fun l hl ↦ Nat.find_min hex hl⟩

/-- **Example 6.3, Affirmation 1 (`\label{ex00}`, `\label{aff1}`)**: The correspondence
`sensExampleF` is Hausdorff set-sensitive but not strongly sensitive. -/
theorem isSetSensitive_and_not_isStronglySensitive_sensExampleF :
    IsSetSensitive sensExampleF ∧ ¬ IsStronglySensitive sensExampleF := by
  rw [isSetSensitive_iff, isStronglySensitive_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨ε₀, hε₀, hdev⟩ := isDevaneySensitive_iff.mp isDevaneySensitive_tentMap
    let ε : ℝ := min ε₀ (1 / 2)
    have hε : 0 < ε := lt_min hε₀ (by norm_num)
    refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      let y : unitInterval := ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
      have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      have hy_ball : y ∈ Metric.ball (0 : unitInterval) δ := by
        rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, h0, Real.dist_eq,
          zero_sub, abs_neg, abs_of_nonneg y.2.1]
        have hle : (y : ℝ) ≤ δ / 2 := min_le_left _ _
        linarith
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hyval : (y : ℝ) = 0 := congrArg Subtype.val hy0
        have hpos : (0 : ℝ) < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
        linarith
      refine ⟨y, hy_ball, 1, zero_lt_one, ?_⟩
      rw [setMapIter_one, setMapIter_one, coe_sensExampleF_zero, coe_sensExampleF_of_ne_zero hy_ne]
      exact (min_le_right ε₀ (1 / 2)).trans (half_le_hausdorffDist_univ_singleton (tentMap y))
    · obtain ⟨y, hy, m, hm, hdist⟩ := hdev x δ hδ
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rcases setMapIter_sensExampleF_dichotomy k x with ⟨⟨i, hik, hix0⟩, hFx⟩ | ⟨_, hFx⟩
      · rcases setMapIter_sensExampleF_dichotomy k y with ⟨⟨j, hjk, hjy0⟩, hFy⟩ | ⟨_, hFy⟩
        · have hij_ne : i ≠ j := by
            intro hij
            subst hij
            have heq : tentMap^[k + 1] x = tentMap^[k + 1] y := by
              have hsub : k + 1 = (k + 1 - i) + i := by omega
              rw [hsub, Function.iterate_add_apply, Function.iterate_add_apply, hix0, hjy0]
            rw [heq, dist_self] at hdist
            linarith
          rcases lt_or_gt_of_ne hij_ne with hij | hji
          · obtain ⟨r, hrj, hry0, hrmin⟩ := exists_min_zero_iterate hjy0
            have hir : i < r := by
              by_contra! hri
              have hyi0 : tentMap^[i] y = 0 := by
                have hsub : i = (i - r) + r := by omega
                rw [hsub, Function.iterate_add_apply, hry0, tentMap_iterate_zero]
              have heq : tentMap^[k + 1] x = tentMap^[k + 1] y := by
                have hsub : k + 1 = (k + 1 - i) + i := by omega
                rw [hsub, Function.iterate_add_apply, Function.iterate_add_apply, hix0, hyi0]
              rw [heq, dist_self] at hdist
              linarith
            obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            have hFx_r : setMapIter sensExampleF (r' + 1) x = Set.univ := by
              rcases setMapIter_sensExampleF_dichotomy r' x with ⟨_, h⟩ | ⟨hall, _⟩
              · exact h
              · exact False.elim (hall i (by omega) hix0)
            have hFy_r : setMapIter sensExampleF (r' + 1) y = {tentMap^[r' + 1] y} := by
              rcases setMapIter_sensExampleF_dichotomy r' y with ⟨⟨l, hlr, hly0⟩, _⟩ | ⟨_, h⟩
              · exact False.elim (hrmin l (by omega) hly0)
              · exact h
            refine ⟨y, hy, r' + 1, Nat.succ_pos r', ?_⟩
            rw [hFx_r, hFy_r]
            exact (min_le_right ε₀ (1 / 2)).trans
              (half_le_hausdorffDist_univ_singleton (tentMap^[r' + 1] y))
          · obtain ⟨r, hri, hrx0, hrmin⟩ := exists_min_zero_iterate hix0
            have hjr : j < r := by
              by_contra! hrj
              have hxj0 : tentMap^[j] x = 0 := by
                have hsub : j = (j - r) + r := by omega
                rw [hsub, Function.iterate_add_apply, hrx0, tentMap_iterate_zero]
              have heq : tentMap^[k + 1] x = tentMap^[k + 1] y := by
                have hsub : k + 1 = (k + 1 - j) + j := by omega
                rw [hsub, Function.iterate_add_apply, Function.iterate_add_apply, hxj0, hjy0]
              rw [heq, dist_self] at hdist
              linarith
            obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            have hFx_r : setMapIter sensExampleF (r' + 1) x = {tentMap^[r' + 1] x} := by
              rcases setMapIter_sensExampleF_dichotomy r' x with ⟨⟨l, hlr, hlx0⟩, _⟩ | ⟨_, h⟩
              · exact False.elim (hrmin l (by omega) hlx0)
              · exact h
            have hFy_r : setMapIter sensExampleF (r' + 1) y = Set.univ := by
              rcases setMapIter_sensExampleF_dichotomy r' y with ⟨_, h⟩ | ⟨hall, _⟩
              · exact h
              · exact False.elim (hall j (by omega) hjy0)
            refine ⟨y, hy, r' + 1, Nat.succ_pos r', ?_⟩
            rw [hFx_r, hFy_r, Metric.hausdorffDist_comm]
            exact (min_le_right ε₀ (1 / 2)).trans
              (half_le_hausdorffDist_univ_singleton (tentMap^[r' + 1] x))
        · refine ⟨y, hy, k + 1, Nat.succ_pos k, ?_⟩
          rw [hFx, hFy]
          exact (min_le_right ε₀ (1 / 2)).trans
            (half_le_hausdorffDist_univ_singleton (tentMap^[k + 1] y))
      · rcases setMapIter_sensExampleF_dichotomy k y with ⟨_, hFy⟩ | ⟨_, hFy⟩
        · refine ⟨y, hy, k + 1, Nat.succ_pos k, ?_⟩
          rw [hFx, hFy, Metric.hausdorffDist_comm]
          exact (min_le_right ε₀ (1 / 2)).trans
            (half_le_hausdorffDist_univ_singleton (tentMap^[k + 1] x))
        · refine ⟨y, hy, k + 1, Nat.succ_pos k, ?_⟩
          rw [hFx, hFy, Metric.hausdorffDist_singleton]
          exact (min_le_left ε₀ (1 / 2)).trans hdist
  · rintro ⟨ε, hε, hstrong⟩
    obtain ⟨y, _, m, hm, hnsub⟩ := hstrong 0 1 zero_lt_one
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    apply hnsub
    intro z _
    rw [setMapIter_sensExampleF_zero_succ, mem_metricThickening_iff]
    exact ⟨z, mem_univ z, by simpa using hε⟩

/-- The upper semicontinuous map $G : [0, 1] \to 2^{[0, 1]}$ of Example 6.3 defined by
$G(t) = \{t_0, T(t)\}$. -/
@[expose] def sensExampleG (t₀ : unitInterval) (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨{t₀, tentMap t}, isCompact_singleton.union isCompact_singleton⟩,
    Set.insert_nonempty t₀ {tentMap t}⟩

@[simp, grind =]
theorem coe_sensExampleG (t₀ t : unitInterval) :
    (sensExampleG t₀ t : Set unitInterval) = {t₀, tentMap t} := rfl

theorem upperHemicontinuous_sensExampleG (t₀ : unitInterval) :
    UpperHemicontinuous (fun t ↦ (sensExampleG t₀ t : Set unitInterval)) := by
  have hfun : (fun t ↦ (sensExampleG t₀ t : Set unitInterval)) =
      fun t ↦ ({t₀} : Set unitInterval) ∪ {tentMap t} := by
    ext t z
    simp only [coe_sensExampleG, mem_insert_iff, mem_singleton_iff, mem_union]
  rw [hfun]
  exact UpperHemicontinuous.union
    (Continuous.upperHemicontinuous (f := fun _ : unitInterval ↦ t₀) continuous_const)
    continuous_tentMap.upperHemicontinuous

private lemma tentMap_iterate_mem_setMapIter_sensExampleG (t₀ t : unitInterval) (n : ℕ) :
    tentMap^[n] t ∈ setMapIter (sensExampleG t₀) n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [setMapIter_succ, mem_setImage_iff]
    refine ⟨tentMap^[n] t, ih, ?_⟩
    simp [Function.iterate_succ_apply']

private lemma tentMap_iterate_base_mem_setMapIter_sensExampleG (t₀ x : unitInterval) :
    ∀ (k i : ℕ), i ≤ k → tentMap^[i] t₀ ∈ setMapIter (sensExampleG t₀) (k + 1) x
  | 0, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | k + 1, 0, _ => by
    obtain ⟨y, hy⟩ := setMapIter_nonempty (sensExampleG t₀) (k + 1) x
    rw [setMapIter_succ, mem_setImage_iff]
    exact ⟨y, hy, by simp⟩
  | k + 1, i + 1, hi => by
    rw [setMapIter_succ, mem_setImage_iff]
    refine ⟨tentMap^[i] t₀,
      tentMap_iterate_base_mem_setMapIter_sensExampleG t₀ x k i (by omega), ?_⟩
    simp [Function.iterate_succ_apply']

private lemma setImage_insert {X : Type*} (G : X → Set X) (a : X) (S : Set X) :
    setImage G (insert a S) = G a ∪ setImage G S := by
  ext z
  simp only [mem_setImage_iff, mem_insert_iff, exists_eq_or_imp, mem_union]

private lemma setImage_sensExampleG_insert (t₀ a : unitInterval) (S : Set unitInterval) :
    setImage (fun y ↦ (sensExampleG t₀ y : Set unitInterval)) (insert a S) =
      insert (tentMap a) ({t₀} ∪ tentMap '' S) := by
  rw [setImage_insert]
  ext z
  simp only [coe_sensExampleG, setImage_def, mem_union, mem_insert_iff, mem_singleton_iff,
    mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ((rfl | rfl) | ⟨w, hwS, rfl | rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨w, hwS, rfl⟩)
  · rintro (rfl | rfl | ⟨w, hwS, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨w, hwS, Or.inr rfl⟩

private lemma setMapIter_sensExampleG_common_set (t₀ x y : unitInterval) (n : ℕ) :
    ∃ S : Set unitInterval,
      setMapIter (sensExampleG t₀) n x = insert (tentMap^[n] x) S ∧
      setMapIter (sensExampleG t₀) n y = insert (tentMap^[n] y) S := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, hSx, hSy⟩ := ih
    refine ⟨{t₀} ∪ tentMap '' S, ?_, ?_⟩
    · rw [setMapIter_succ, hSx, setImage_sensExampleG_insert, Function.iterate_succ_apply']
    · rw [setMapIter_succ, hSy, setImage_sensExampleG_insert, Function.iterate_succ_apply']

private lemma hausdorffDist_setMapIter_sensExampleG_le (t₀ x y : unitInterval) (n : ℕ) :
    Metric.hausdorffDist (setMapIter (sensExampleG t₀) n x)
      (setMapIter (sensExampleG t₀) n y) ≤ dist (tentMap^[n] x) (tentMap^[n] y) := by
  obtain ⟨S, hSx, hSy⟩ := setMapIter_sensExampleG_common_set t₀ x y n
  rw [hSx, hSy]
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · rcases mem_insert_iff.mp hu with rfl | huS
    · exact ⟨tentMap^[n] y, mem_insert _ _, le_rfl⟩
    · exact ⟨u, mem_insert_of_mem _ huS, by simp⟩
  · rcases mem_insert_iff.mp hv with rfl | hvS
    · exact ⟨tentMap^[n] x, mem_insert _ _, dist_comm (tentMap^[n] y) (tentMap^[n] x) ▸ le_rfl⟩
    · exact ⟨v, mem_insert_of_mem _ hvS, by simp⟩

/-- **Example 6.3, Affirmation 2 (`\label{ex00}`)**: When `t₀ ∈ [0, 1]` has a dense orbit under
the tent map, the correspondence `G(t) = {t₀, T(t)}` is weakly sensitive but not Hausdorff
set-sensitive. -/
theorem isWeaklySensitive_and_not_isSetSensitive_sensExampleG {t₀ : unitInterval}
    (ht₀ : HasSingleDenseOrbit tentMap t₀) :
    IsWeaklySensitive (sensExampleG t₀) ∧ ¬ IsSetSensitive (sensExampleG t₀) := by
  refine ⟨isWeaklySensitive_of_isDevaneySensitive isDevaneySensitive_tentMap
    (fun x n _ ↦ tentMap_iterate_mem_setMapIter_sensExampleG t₀ x n), ?_⟩
  rw [isSetSensitive_iff]
  rintro ⟨ε, hε, hset⟩
  have hcov : (Set.univ : Set unitInterval) ⊆
      ⋃ n : ℕ, Metric.ball (tentMap^[n] t₀ : unitInterval) (ε / 3) := by
    intro w _
    obtain ⟨_, ⟨n, rfl⟩, hwn⟩ :=
      (hasSingleDenseOrbit_iff.mp ht₀).exists_dist_lt w (by linarith : (0 : ℝ) < ε / 3)
    exact mem_iUnion.mpr ⟨n, by simpa [Metric.mem_ball, dist_comm] using hwn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ Metric.ball (tentMap^[n] t₀ : unitInterval) (ε / 3))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let M : ℕ := s.sup id + 1
  have hnear_univ : ∀ (l : ℕ) (z : unitInterval), M ≤ l →
      Metric.hausdorffDist Set.univ (setMapIter (sensExampleG t₀) l z) ≤ ε / 3 := by
    intro l z hl
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    refine Metric.hausdorffDist_le_of_mem_dist (by linarith) (fun w _ ↦ ?_) (fun v _ ↦ ?_)
    · obtain ⟨n, hns, hwn⟩ := mem_iUnion₂.mp (hs (mem_univ w))
      have hnk : n ≤ k := by
        have hnM : n ≤ s.sup id := Finset.le_sup (f := id) hns
        omega
      refine ⟨tentMap^[n] t₀, tentMap_iterate_base_mem_setMapIter_sensExampleG t₀ z k n hnk, ?_⟩
      exact le_of_lt (Metric.mem_ball.mp hwn)
    · refine ⟨v, mem_univ v, ?_⟩
      rw [dist_self]
      linarith
  let x₀ : unitInterval := 0
  let W : Set unitInterval :=
    ⋂ j ∈ Finset.Ico 1 M, {y : unitInterval | dist (tentMap^[j] x₀) (tentMap^[j] y) < ε}
  have hWo : IsOpen W := isOpen_biInter_finset fun j _ ↦
    isOpen_lt (continuous_const.dist (continuous_tentMap.iterate j)) continuous_const
  have hx₀W : x₀ ∈ W := by
    simp [W, hε]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo x₀ hx₀W
  obtain ⟨y, hy, m, hm, hhaus⟩ := hset x₀ δ hδ
  by_cases hmM : m < M
  · have hyW : y ∈ W := hball hy
    have hdist : dist (tentMap^[m] x₀) (tentMap^[m] y) < ε := by
      have hm_mem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm, hmM⟩
      exact mem_iInter₂.mp hyW m hm_mem
    linarith [hausdorffDist_setMapIter_sensExampleG_le t₀ x₀ y m]
  · have hm_ge : M ≤ m := by omega
    have hfin1 : Metric.hausdorffEDist (setMapIter (sensExampleG t₀) m x₀) Set.univ ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (setMapIter_nonempty (sensExampleG t₀) m x₀) univ_nonempty
        (isCompact_univ.isBounded.subset (subset_univ _)) isCompact_univ.isBounded
    have htri : Metric.hausdorffDist (setMapIter (sensExampleG t₀) m x₀)
        (setMapIter (sensExampleG t₀) m y) ≤
        Metric.hausdorffDist Set.univ (setMapIter (sensExampleG t₀) m x₀) +
        Metric.hausdorffDist Set.univ (setMapIter (sensExampleG t₀) m y) := by
      rw [Metric.hausdorffDist_comm (s := Set.univ) (t := setMapIter (sensExampleG t₀) m x₀)]
      exact Metric.hausdorffDist_triangle hfin1
    have h1 := hnear_univ m x₀ hm_ge
    have h2 := hnear_univ m y hm_ge
    linarith

/-- **Proposition 6.4 (`\label{propbshdgst}`)**: Every Li--Yorke sensitive compact-valued map
on a metric space is Hausdorff set-sensitive. -/
theorem isSetSensitive_of_isLiYorkeSensitive {X : Type*} [MetricSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : IsLiYorkeSensitive F) : IsSetSensitive F := by
  rw [isLiYorkeSensitive_iff] at hF
  rw [isSetSensitive_iff]
  obtain ⟨ε, hε, hly⟩ := hF
  refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨y, hy, _, hlimsup⟩ := hly x δ hδ
  let u : ℕ → ℝ := fun n ↦
    Metric.hausdorffDist (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun (_ : ℕ) ↦
      Metric.hausdorffDist_nonneg)⟩
  have hfreq : ∃ᶠ n in atTop, ε < u n :=
    Filter.frequently_lt_of_lt_limsup hbdd.isCoboundedUnder_le hlimsup
  obtain ⟨n, hn⟩ := hfreq.exists
  exact ⟨y, hy, n + 1, Nat.succ_pos n, le_of_lt hn⟩

/-- **Example 6.5**: The correspondence `sensExampleF` of Example 6.3 is Hausdorff set-sensitive
but not Li--Yorke sensitive. -/
theorem not_isLiYorkeSensitive_sensExampleF :
    ¬ IsLiYorkeSensitive sensExampleF := by
  rw [isLiYorkeSensitive_iff]
  rintro ⟨ε, hε, hly⟩
  obtain ⟨y, _, hliminf, hlimsup⟩ := hly 0 1 zero_lt_one
  let u : ℕ → ℝ := fun n ↦
    Metric.hausdorffDist (setMapIter sensExampleF (n + 1) 0) (setMapIter sensExampleF (n + 1) y)
  by_cases hcase : ∃ m : ℕ, setMapIter sensExampleF (m + 1) y = Set.univ
  · obtain ⟨m, hm⟩ := hcase
    have hev : ∀ᶠ n in atTop, u n = 0 := by
      refine Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
      have hyn : setMapIter sensExampleF (n + 1) y = Set.univ := by
        obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
        clear hn hliminf hlimsup hly hε ε
        induction d with
        | zero => simpa using hm
        | succ d ih =>
          rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, setMapIter_succ, ih]
          ext z
          simp only [mem_setImage_iff, mem_univ, true_and, iff_true]
          exact ⟨0, by simp⟩
      dsimp only [u]
      rw [setMapIter_sensExampleF_zero_succ, hyn, Metric.hausdorffDist_self_zero]
    have hlim_zero : Filter.limsup u atTop = 0 :=
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq
    change ε < Filter.limsup u atTop at hlimsup
    linarith
  · push Not at hcase
    have hlow : ∀ n : ℕ, (1 / 2 : ℝ) ≤ u n := fun n ↦ by
      rcases setMapIter_sensExampleF_dichotomy n y with ⟨_, huniv⟩ | ⟨_, hsing⟩
      · exact False.elim (hcase n huniv)
      · dsimp only [u]
        rw [setMapIter_sensExampleF_zero_succ, hsing]
        exact half_le_hausdorffDist_univ_singleton (tentMap^[n + 1] y)
    have hub : ∀ n : ℕ, u n ≤ Metric.diam (Set.univ : Set unitInterval) := fun n ↦
      (Metric.hausdorffDist_le_diam
        (setMapIter_nonempty sensExampleF (n + 1) 0)
        (isCompact_univ.isBounded.subset (subset_univ _))
        (setMapIter_nonempty sensExampleF (n + 1) y)
        (isCompact_univ.isBounded.subset (subset_univ _))).trans
        (Metric.diam_mono (subset_univ _) isCompact_univ.isBounded)
    have hbdd_top : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨Metric.diam (Set.univ : Set unitInterval),
        Filter.eventually_map.mpr (Filter.Eventually.of_forall hub)⟩
    have hle_liminf : (1 / 2 : ℝ) ≤ Filter.liminf u atTop :=
      Filter.le_liminf_of_le hbdd_top.isCoboundedUnder_ge (Filter.Eventually.of_forall hlow)
    change Filter.liminf u atTop = 0 at hliminf
    linarith

end HierarchyAndExamples

end Papers.arxiv_2507_12272
