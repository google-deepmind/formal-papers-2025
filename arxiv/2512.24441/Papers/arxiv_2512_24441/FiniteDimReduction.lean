module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, "Uniform Continuity
   in Distribution for Borel Transformations of Random Fields", arXiv:2512.24441,
   https://arxiv.org/abs/2512.24441. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24441.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite-Dimensional Marginals and Compactness Reduction on `ℂ^ℕ`

Formalization of Section 3 of Bufetov's paper *Uniform Continuity in Distribution for
Borel Transformations of Random Fields* (`arXiv:2512.24441`): finite-dimensional marginal
projections on `ℕ → ℂ`, Lemma 3.2 (`lem:3.2`), Proposition 3.1 (`prop:3.1`), and
Corollary 3.3 (`cor:3.3`).

## Main declarations

* `Papers.«arxiv-2512.24441».finProj` and `Papers.«arxiv-2512.24441».finProjMeasure`:
  coordinate projection `π_l : (ℕ → ℂ) → (Fin l → ℂ)` and induced marginal pushforward
  `π_{l*} : ProbabilityMeasure (ℕ → ℂ) → ProbabilityMeasure (Fin l → ℂ)`.
* `Papers.«arxiv-2512.24441».eq_of_finProjMeasure_eq`: uniqueness of Borel probability
  measures on `ℕ → ℂ` determined by their finite-dimensional marginal distributions.
* `Papers.«arxiv-2512.24441».lem3_2_exists_finDim_le`: Lemma 3.2 (`lem:3.2`), controlling
  Lévy–Prokhorov distance on a compact set `K ⊆ ProbabilityMeasure (ℕ → ℂ)` by a finite
  marginal projection.
* `Papers.«arxiv-2512.24441».prop3_1_uniformContinuous`: Proposition 3.1 (`prop:3.1`),
  uniform continuity of `F : M → C(𝔑, K)` from uniform continuity of its finite-dimensional
  projections (stated without redundant measurability assumptions on `F`).
* `Papers.«arxiv-2512.24441».cor3_3_tendsto_iff`: Corollary 3.3 (`cor:3.3`), characterizing
  uniform convergence of sequences `h_n : 𝔑 → K` by uniform convergence of `π_l ∘ h_n`.

## Source correspondence

* Section 3 (`lem:3.2`, `prop:3.1`, `cor:3.3`, lines 310–369)
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Finite-dimensional projections on `ℕ → ℂ` -/

/-- The projection `π_l : (ℕ → ℂ) → (Fin l → ℂ)` onto the first `l` coordinates. -/
@[expose]
def finProj (l : ℕ) (t : ℕ → ℂ) : Fin l → ℂ :=
  fun i ↦ t i.1

@[simp]
lemma finProj_apply (l : ℕ) (t : ℕ → ℂ) (i : Fin l) : finProj l t i = t i.1 := by rfl

lemma continuous_finProj (l : ℕ) : Continuous (finProj l) :=
  continuous_pi fun i ↦ continuous_apply i.1

lemma measurable_finProj (l : ℕ) : Measurable (finProj l) :=
  (continuous_finProj l).measurable

/-- The `l`-dimensional marginal distribution `π_{l*} η` of a probability measure `η` on `ℕ → ℂ`. -/
noncomputable def finProjMeasure (l : ℕ) (η : ProbabilityMeasure (ℕ → ℂ)) :
    ProbabilityMeasure (Fin l → ℂ) :=
  η.map (finProj l)

lemma finProjMeasure_def (l : ℕ) (η : ProbabilityMeasure (ℕ → ℂ)) :
    finProjMeasure l η = η.map (finProj l) := by rfl

lemma continuous_finProjMeasure (l : ℕ) : Continuous (finProjMeasure l) :=
  ProbabilityMeasure.continuous_map (continuous_finProj l)

lemma measurable_finProjMeasure (l : ℕ) : Measurable (finProjMeasure l) := by
  refine Measurable.subtype_mk ?_
  exact (Measure.measurable_map _ (measurable_finProj l)).comp measurable_subtype_coe

/-- Restriction projection `(Fin l → ℂ) → (Fin m → ℂ)` for `m ≤ l`. -/
def finProjRestrict {m l : ℕ} (hml : m ≤ l) (x : Fin l → ℂ) : Fin m → ℂ :=
  fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hml⟩

lemma finProjRestrict_comp_finProj {m l : ℕ} (hml : m ≤ l) (t : ℕ → ℂ) :
    finProjRestrict hml (finProj l t) = finProj m t := by rfl

lemma finProjRestrict_lipschitz {m l : ℕ} (hml : m ≤ l) :
    LipschitzWith 1 (finProjRestrict hml) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y ⟨i.1, lt_of_lt_of_le i.2 hml⟩

lemma finProjMeasure_eq_map_restrict {m l : ℕ} (hml : m ≤ l) (η : ProbabilityMeasure (ℕ → ℂ)) :
    finProjMeasure m η = (finProjMeasure l η).map (finProjRestrict hml) := by
  ext A hA
  have hlip := (finProjRestrict_lipschitz hml).continuous.measurable
  rw [finProjMeasure, finProjMeasure,
    ProbabilityMeasure.map_apply' _ (measurable_finProj m).aemeasurable hA,
    ProbabilityMeasure.map_apply' _ hlip.aemeasurable hA,
    ProbabilityMeasure.map_apply' _ (measurable_finProj l).aemeasurable (hlip hA)]
  rfl

/-- Monotonicity of Lévy–Prokhorov distance under finite-dimensional coordinate truncation. -/
theorem levyProkhorovDist_finProjMeasure_mono {m l : ℕ} (hml : m ≤ l)
    (η₁ η₂ : ProbabilityMeasure (ℕ → ℂ)) :
    levyProkhorovDist (finProjMeasure m η₁ : Measure (Fin m → ℂ))
      (finProjMeasure m η₂ : Measure (Fin m → ℂ)) ≤
    levyProkhorovDist (finProjMeasure l η₁ : Measure (Fin l → ℂ))
      (finProjMeasure l η₂ : Measure (Fin l → ℂ)) := by
  rw [finProjMeasure_eq_map_restrict hml η₁, finProjMeasure_eq_map_restrict hml η₂]
  unfold levyProkhorovDist
  refine ENNReal.toReal_mono (levyProkhorovEDist_ne_top _ _) ?_
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hlt _ hB ↦ ?_
  have hlip := finProjRestrict_lipschitz hml
  have hmeas := hlip.continuous.measurable
  have hstep : ∀ (μ ν : ProbabilityMeasure (Fin l → ℂ)),
      levyProkhorovEDist (μ : Measure (Fin l → ℂ)) (ν : Measure (Fin l → ℂ)) < ε →
      ((μ.map (finProjRestrict hml)) : Measure (Fin m → ℂ)) B ≤
        ((ν.map (finProjRestrict hml)) : Measure (Fin m → ℂ)) (thickening ε.toReal B) + ε := by
    intro μ ν hμν
    rw [ProbabilityMeasure.map_apply' _ hmeas.aemeasurable hB,
      ProbabilityMeasure.map_apply' _ hmeas.aemeasurable isOpen_thickening.measurableSet]
    refine (left_measure_le_of_levyProkhorovEDist_lt hμν (hmeas hB)).trans ?_
    refine add_le_add_left (measure_mono fun y hy ↦ ?_) _
    rw [mem_preimage]
    rw [mem_thickening_iff] at hy ⊢
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨finProjRestrict hml x, hx, ?_⟩
    exact (hlip.dist_le_mul y x).trans_lt (by simpa using hxy)
  exact ⟨hstep _ _ hlt, hstep _ _ (by rwa [levyProkhorovEDist_comm])⟩

/-! ### Uniqueness from finite-dimensional marginals -/

/-- Family of finite-dimensional measurable cylinder sets on `ℕ → ℂ`. -/
def finCylinders : Set (Set (ℕ → ℂ)) :=
  {S | ∃ (l : ℕ) (A : Fin l → Set ℂ),
    (∀ i, MeasurableSet (A i)) ∧ S = (finProj l) ⁻¹' (Set.univ.pi A)}

lemma isPiSystem_finCylinders : IsPiSystem finCylinders := by
  rintro S₁ ⟨l₁, A₁, hA₁, rfl⟩ S₂ ⟨l₂, A₂, hA₂, rfl⟩ _
  let l : ℕ := max l₁ l₂
  let A : Fin l → Set ℂ := fun i ↦
    (if h₁ : i.1 < l₁ then A₁ ⟨i.1, h₁⟩ else Set.univ) ∩
    (if h₂ : i.1 < l₂ then A₂ ⟨i.1, h₂⟩ else Set.univ)
  refine ⟨l, A, fun i ↦ ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · split_ifs with h₁
      · exact hA₁ ⟨i.1, h₁⟩
      · exact MeasurableSet.univ
    · split_ifs with h₂
      · exact hA₂ ⟨i.1, h₂⟩
      · exact MeasurableSet.univ
  · ext t
    simp only [mem_inter_iff, mem_preimage, Set.mem_pi, A]
    constructor
    · rintro ⟨ht₁, ht₂⟩ i _
      refine ⟨?_, ?_⟩
      · split_ifs with h₁
        · exact ht₁ ⟨i.1, h₁⟩ (mem_univ _)
        · trivial
      · split_ifs with h₂
        · exact ht₂ ⟨i.1, h₂⟩ (mem_univ _)
        · trivial
    · intro ht
      refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
      · have h1 := (ht ⟨i.1, lt_of_lt_of_le i.2 (le_max_left l₁ l₂)⟩ (mem_univ _)).1
        dsimp only [finProj] at h1
        simp only [i.2, ↓reduceDIte] at h1
        exact h1
      · have h2 := (ht ⟨i.1, lt_of_lt_of_le i.2 (le_max_right l₁ l₂)⟩ (mem_univ _)).2
        dsimp only [finProj] at h2
        simp only [i.2, ↓reduceDIte] at h2
        exact h2

lemma generateFrom_finCylinders :
    MeasurableSpace.generateFrom finCylinders = (inferInstance : MeasurableSpace (ℕ → ℂ)) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨l, A, hA, rfl⟩
    exact measurable_finProj l (MeasurableSet.univ_pi hA)
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, U, hU, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    let A : Fin (n + 1) → Set ℂ := fun i ↦ if i.1 = n then U else Set.univ
    refine ⟨n + 1, A, fun i ↦ ?_, ?_⟩
    · dsimp only [A]
      split_ifs
      · exact hU
      · exact MeasurableSet.univ
    · ext t
      simp only [mem_preimage, Set.mem_pi, A]
      constructor
      · intro ht i _
        dsimp only [finProj]
        split_ifs with hi
        · rw [hi]; exact ht
        · trivial
      · intro ht
        have h := ht ⟨n, Nat.lt_succ_self n⟩ (mem_univ _)
        dsimp only [finProj] at h
        simp only [↓reduceIte] at h
        exact h

/-- Two Borel probability measures on `ℕ → ℂ` with identical finite-dimensional marginal
distributions are equal. -/
theorem eq_of_finProjMeasure_eq {η₁ η₂ : ProbabilityMeasure (ℕ → ℂ)}
    (h : ∀ l : ℕ, finProjMeasure l η₁ = finProjMeasure l η₂) :
    η₁ = η₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite finCylinders generateFrom_finCylinders.symm
    isPiSystem_finCylinders ?_ (by simp)
  rintro S ⟨l, A, hA, rfl⟩
  have hm := congrArg (fun ν : ProbabilityMeasure (Fin l → ℂ) ↦
    (ν : Measure (Fin l → ℂ)) (Set.univ.pi A)) (h l)
  simpa only [finProjMeasure, ProbabilityMeasure.map_apply' _
    (measurable_finProj l).aemeasurable (MeasurableSet.univ_pi hA)] using hm

/-! ### Lemma 3.2 (`lem:3.2`) -/

lemma tendsto_levyProkhorovDist_of_tendsto {Ω : Type*} [PseudoMetricSpace Ω]
    [TopologicalSpace.SeparableSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {a b : ℕ → ProbabilityMeasure Ω} {μ ν : ProbabilityMeasure Ω}
    (ha : Tendsto a atTop (𝓝 μ)) (hb : Tendsto b atTop (𝓝 ν)) :
    Tendsto (fun k ↦ levyProkhorovDist (a k : Measure Ω) (b k : Measure Ω))
      atTop (𝓝 (levyProkhorovDist (μ : Measure Ω) (ν : Measure Ω))) := by
  have hball : ∀ (c : ℕ → ProbabilityMeasure Ω) (η : ProbabilityMeasure Ω),
      Tendsto c atTop (𝓝 η) →
      Tendsto (fun k ↦ levyProkhorovDist (c k : Measure Ω) (η : Measure Ω)) atTop (𝓝 0) := by
    intro c η hc
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen
        {κ : ProbabilityMeasure Ω | levyProkhorovDist (κ : Measure Ω) (η : Measure Ω) < ε} :=
      (Metric.isOpen_ball (x := LevyProkhorov.ofMeasure η) (ε := ε)).preimage
        LevyProkhorov.continuous_ofMeasure_probabilityMeasure
    have hmem :
        {κ : ProbabilityMeasure Ω | levyProkhorovDist (κ : Measure Ω) (η : Measure Ω) < ε} ∈
          𝓝 η :=
      hopen.mem_nhds (by simpa [levyProkhorovDist_self] using hε)
    filter_upwards [hc hmem] with k hk
    simpa [Real.dist_eq, abs_of_nonneg (levyProkhorovDist_prob_nonneg _ _)] using hk
  have ha' := hball a μ ha
  have hb' := hball b ν hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' (a := fun k ↦
      levyProkhorovDist (a k : Measure Ω) (μ : Measure Ω) +
        levyProkhorovDist (b k : Measure Ω) (ν : Measure Ω)) ?_ ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    let dab : ℝ := levyProkhorovDist (a k : Measure Ω) (b k : Measure Ω)
    let dmn : ℝ := levyProkhorovDist (μ : Measure Ω) (ν : Measure Ω)
    let dam : ℝ := levyProkhorovDist (a k : Measure Ω) (μ : Measure Ω)
    let dbn : ℝ := levyProkhorovDist (b k : Measure Ω) (ν : Measure Ω)
    have h1 : dab ≤ dam + (dmn + dbn) := by
      calc
        dab ≤ dam + levyProkhorovDist (μ : Measure Ω) (b k : Measure Ω) :=
          levyProkhorovDist_triangle _ (μ : Measure Ω) _
        _ ≤ dam + (dmn + levyProkhorovDist (ν : Measure Ω) (b k : Measure Ω)) :=
          add_le_add_right (levyProkhorovDist_triangle _ (ν : Measure Ω) _) _
        _ = dam + (dmn + dbn) := by rw [levyProkhorovDist_comm (ν : Measure Ω) (b k : Measure Ω)]
    have h2 : dmn ≤ dam + (dab + dbn) := by
      calc
        dmn ≤ levyProkhorovDist (μ : Measure Ω) (a k : Measure Ω) +
              levyProkhorovDist (a k : Measure Ω) (ν : Measure Ω) :=
          levyProkhorovDist_triangle _ (a k : Measure Ω) _
        _ ≤ levyProkhorovDist (μ : Measure Ω) (a k : Measure Ω) + (dab + dbn) :=
          add_le_add_right (levyProkhorovDist_triangle _ (b k : Measure Ω) _) _
        _ = dam + (dab + dbn) := by rw [levyProkhorovDist_comm (μ : Measure Ω) (a k : Measure Ω)]
    rw [norm_norm]
    change ‖dab - dmn‖ ≤ dam + dbn
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · simpa using ha'.add hb'

/-- **Lemma 3.2 (`lem:3.2`)**: Let $K \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ be a
compact set. For every $\varepsilon > 0$ there exist $l \in \mathbb{N}$ and $\delta > 0$,
depending only on $K$, such that if $\eta_1, \eta_2 \in K$ satisfy
$d_{\mathrm{LP}}(\pi_{l*} \eta_1, \pi_{l*} \eta_2) \le \delta$, then
$d_{\mathrm{LP}}(\eta_1, \eta_2) \le \varepsilon$. -/
theorem lem3_2_exists_finDim_le {K : Set (ProbabilityMeasure (ℕ → ℂ))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ η₁ ∈ K, ∀ η₂ ∈ K,
        levyProkhorovDist (finProjMeasure l η₁ : Measure (Fin l → ℂ))
          (finProjMeasure l η₂ : Measure (Fin l → ℂ)) ≤ δ →
        levyProkhorovDist (η₁ : Measure (ℕ → ℂ)) (η₂ : Measure (ℕ → ℂ)) ≤ ε := by
  by_contra! hcontra
  have hex : ∀ n : ℕ, ∃ p : ProbabilityMeasure (ℕ → ℂ) × ProbabilityMeasure (ℕ → ℂ),
      p ∈ K ×ˢ K ∧
      levyProkhorovDist (finProjMeasure n p.1 : Measure (Fin n → ℂ))
        (finProjMeasure n p.2 : Measure (Fin n → ℂ)) ≤ ((n : ℝ) + 1)⁻¹ ∧
      ε < levyProkhorovDist (p.1 : Measure (ℕ → ℂ)) (p.2 : Measure (ℕ → ℂ)) := by
    intro n
    obtain ⟨η₁, hη₁, η₂, hη₂, hle, hgt⟩ := hcontra n ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨(η₁, η₂), ⟨hη₁, hη₂⟩, hle, hgt⟩
  choose p hpK hp_fin hp_far using hex
  obtain ⟨⟨μ₁, μ₂⟩, ⟨hμ₁, hμ₂⟩, φ, hφ_mono, hφ_lim⟩ := (hK.prod hK).tendsto_subseq hpK
  have hlim1 : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 μ₁) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hlim2 : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 μ₂) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have heq_fin : ∀ m : ℕ, finProjMeasure m μ₁ = finProjMeasure m μ₂ := by
    intro m
    have hm1 := (continuous_finProjMeasure m).continuousAt.tendsto.comp hlim1
    have hm2 := (continuous_finProjMeasure m).continuousAt.tendsto.comp hlim2
    have hdist_lim := tendsto_levyProkhorovDist_of_tendsto hm1 hm2
    have hdist_zero : Tendsto (fun k ↦
        levyProkhorovDist (finProjMeasure m (p (φ k)).1 : Measure (Fin m → ℂ))
          (finProjMeasure m (p (φ k)).2 : Measure (Fin m → ℂ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
      refine Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
      rw [Real.norm_of_nonneg (levyProkhorovDist_prob_nonneg _ _), one_div]
      calc
        levyProkhorovDist (finProjMeasure m (p (φ k)).1 : Measure (Fin m → ℂ))
            (finProjMeasure m (p (φ k)).2 : Measure (Fin m → ℂ))
          ≤ levyProkhorovDist (finProjMeasure (φ k) (p (φ k)).1 : Measure (Fin (φ k) → ℂ))
              (finProjMeasure (φ k) (p (φ k)).2 : Measure (Fin (φ k) → ℂ)) :=
            levyProkhorovDist_finProjMeasure_mono (hk.trans (hφ_mono.id_le k)) _ _
        _ ≤ ((φ k : ℝ) + 1)⁻¹ := hp_fin (φ k)
        _ ≤ ((k : ℝ) + 1)⁻¹ := by
            gcongr
            exact Nat.cast_le.mpr (hφ_mono.id_le k)
    have hd0 : levyProkhorovDist (finProjMeasure m μ₁ : Measure (Fin m → ℂ))
        (finProjMeasure m μ₂ : Measure (Fin m → ℂ)) = 0 :=
      tendsto_nhds_unique hdist_lim hdist_zero
    let instLP := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Fin m → ℂ)
    have hlp : (LevyProkhorov.ofMeasure (finProjMeasure m μ₁) :
        LevyProkhorov (ProbabilityMeasure (Fin m → ℂ))) =
        LevyProkhorov.ofMeasure (finProjMeasure m μ₂) := by
      refine (@dist_eq_zero (LevyProkhorov (ProbabilityMeasure (Fin m → ℂ))) instLP _ _).mp ?_
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact hd0
    exact congrArg LevyProkhorov.toMeasure hlp
  have hμ_eq : μ₁ = μ₂ := eq_of_finProjMeasure_eq heq_fin
  have hdistN := tendsto_levyProkhorovDist_of_tendsto hlim1 hlim2
  rw [hμ_eq, levyProkhorovDist_self] at hdistN
  have hle_zero : (0 : ℝ) ≥ ε := ge_of_tendsto' hdistN fun k ↦ (hp_far (φ k)).le
  linarith

/-! ### Proposition 3.1 (`prop:3.1`) and Corollary 3.3 (`cor:3.3`) -/

/-- Finite-dimensional projection of a `BorelMeasureMap 𝔑 (ℕ → ℂ)` onto `Fin l → ℂ`. -/
noncomputable def finProjBorelMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} (l : ℕ) (h : BorelMeasureMap 𝔑 (ℕ → ℂ)) :
    BorelMeasureMap 𝔑 (Fin l → ℂ) where
  toFun η := finProjMeasure l (h η)
  measurable_toFun := (measurable_finProjMeasure l).comp h.measurable

@[simp]
lemma finProjBorelMap_apply {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} (l : ℕ) (h : BorelMeasureMap 𝔑 (ℕ → ℂ)) (η : 𝔑) :
    finProjBorelMap l h η = finProjMeasure l (h η) := by rfl

lemma measurable_continuous_to_probabilityMeasure {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {f : α → ProbabilityMeasure (ℕ → ℂ)} (hf : Continuous f) :
    Measurable f := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  induction A, hA using MeasurableSpace.induction_on_inter with
  | h_eq =>
    exact (BorelSpace.measurable_eq (α := ℕ → ℂ)).trans
      (TopologicalSpace.isTopologicalBasis_opens (α := ℕ → ℂ)).borel_eq_generateFrom
  | h_inter => exact isPiSystem_isOpen
  | empty => simp
  | basic U hU =>
    refine measurable_of_Ioi fun c ↦ ?_
    refine (hf.isOpen_preimage {P : ProbabilityMeasure (ℕ → ℂ) | c < P.toMeasure U}
      ?_).measurableSet
    rw [isOpen_iff_mem_nhds]
    intro P hP
    have hP' : c < P.toMeasure U := hP
    have hpos : 0 < P.toMeasure U - c := tsub_pos_of_lt hP'
    filter_upwards [ProbabilityMeasure.toMeasure_add_pos_gt_mem_nhds P hU hpos] with Q hQ
    change P.toMeasure U < Q.toMeasure U + (P.toMeasure U - c) at hQ
    have h1 : P.toMeasure U + c < Q.toMeasure U + P.toMeasure U := by
      calc
        P.toMeasure U + c < (Q.toMeasure U + (P.toMeasure U - c)) + c :=
          ENNReal.add_lt_add_right (ne_top_of_lt hP') hQ
        _ = Q.toMeasure U + ((P.toMeasure U - c) + c) := add_assoc _ _ _
        _ = Q.toMeasure U + P.toMeasure U := by rw [tsub_add_cancel_of_le hP'.le]
    exact (ENNReal.add_lt_add_iff_right (measure_ne_top _ _)).mp (by simpa [add_comm] using h1)
  | compl A hA ih =>
    have heq : (fun a : α ↦ (f a).toMeasure Aᶜ) =
        fun a : α ↦ 1 - (f a).toMeasure A := by
      ext a
      exact prob_compl_eq_one_sub hA
    change Measurable fun a : α ↦ (f a).toMeasure Aᶜ
    rw [heq]
    exact measurable_const.sub ih
  | iUnion g hdisj hg ih =>
    have heq : (fun a : α ↦ (f a).toMeasure (⋃ i, g i)) =
        fun a : α ↦ ∑' i, (f a).toMeasure (g i) := by
      ext a
      exact measure_iUnion hdisj hg
    change Measurable fun a : α ↦ (f a).toMeasure (⋃ i, g i)
    rw [heq]
    exact Measurable.tsum ih

/-- Convert a continuous map `h : C(𝔑, K)` into a `BorelMeasureMap 𝔑 (ℕ → ℂ)`. -/
def continuousMapToBorelMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] [OpensMeasurableSpace (ProbabilityMeasure W)]
    {𝔑 : Set (ProbabilityMeasure W)} {K : Set (ProbabilityMeasure (ℕ → ℂ))}
    (h : C(𝔑, K)) : BorelMeasureMap 𝔑 (ℕ → ℂ) where
  toFun η := (h η).1
  measurable_toFun :=
    measurable_continuous_to_probabilityMeasure (continuous_subtype_val.comp h.continuous)

/-- `MetricSpace` on `C(𝔑, K)` induced by the Tchebycheff Lévy–Prokhorov metric
(Section 3, line 316). -/
@[instance_reducible]
noncomputable def chebyshevContMapMetricSpace {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] [OpensMeasurableSpace (ProbabilityMeasure W)]
    {𝔑 : Set (ProbabilityMeasure W)} {K : Set (ProbabilityMeasure (ℕ → ℂ))} :
    MetricSpace C(𝔑, K) :=
  @MetricSpace.induced C(𝔑, K) (BorelMeasureMap 𝔑 (ℕ → ℂ))
    continuousMapToBorelMap
    (fun h₁ h₂ h ↦ DFunLike.ext h₁ h₂ fun η ↦
      Subtype.ext (congrFun (congrArg BorelMeasureMap.toFun h) η))
    borelMeasureMapMetricSpace

/-- Uniform continuity criterion for Borel-valued maps into `BorelTargetMeasureMap 𝔑 K`
from finite-dimensional projections (Section 3). -/
theorem uniformContinuous_of_finProj_borel {M : Type*} [PseudoMetricSpace M]
    {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {K : Set (ProbabilityMeasure (ℕ → ℂ))}
    (hK : IsCompact K) (F : M → BorelTargetMeasureMap 𝔑 K)
    (hproj : ∀ l : ℕ,
      let _ : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
      UniformContinuous (fun m : M ↦ finProjBorelMap l (F m).1)) :
    let _ : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    UniformContinuous F := by
  let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
  let instSub : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 K) :=
    PseudoMetricSpace.induced Subtype.val instBM.toPseudoMetricSpace
  rw [@Metric.uniformContinuous_iff _ _ _ instSub]
  intro ε hε
  obtain ⟨l, δ, hδ, hlem⟩ := lem3_2_exists_finDim_le hK (half_pos hε)
  let instBMl : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
  have hproj_l := (@Metric.uniformContinuous_iff _ _ _ instBMl.toPseudoMetricSpace).mp (hproj l)
  obtain ⟨γ, hγ, hγ_step⟩ := hproj_l δ hδ
  refine ⟨γ, hγ, fun {m₁ m₂} hm ↦ ?_⟩
  have hfin_lt : chebyshevLPDist (finProjBorelMap l (F m₁).1) (finProjBorelMap l (F m₂).1) < δ :=
    hγ_step hm
  have hle_half : chebyshevLPDist (F m₁).1 (F m₂).1 ≤ ε / 2 := by
    refine chebyshevLPDist_le_of_forall (F m₁).1 (F m₂).1 (half_pos hε).le fun η ↦ ?_
    refine hlem ((F m₁).1 η) ((F m₁).2 η) ((F m₂).1 η) ((F m₂).2 η) ?_
    exact (chebyshevLPDist_apply_le (finProjBorelMap l (F m₁).1)
      (finProjBorelMap l (F m₂).1) η).trans hfin_lt.le
  exact hle_half.trans_lt (half_lt_self hε)

/-- **Proposition 3.1 (`prop:3.1`)**: Let $M$ be a metric space and let
$F : M \to C(\mathfrak{N}, K)$ be a mapping. If for every $l \in \mathbb{N}$
the finite-dimensional projection mapping $m \mapsto \pi_{l*} \circ F(m)$ is uniformly
continuous with respect to the Lévy–Prokhorov metric, then $F$ is uniformly continuous
with respect to the Tchebycheff Lévy–Prokhorov metric. -/
theorem prop3_1_uniformContinuous {M : Type*} [PseudoMetricSpace M]
    {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] [OpensMeasurableSpace (ProbabilityMeasure W)]
    {𝔑 : Set (ProbabilityMeasure W)} {K : Set (ProbabilityMeasure (ℕ → ℂ))}
    (hK : IsCompact K) (F : M → C(𝔑, K))
    (hproj : ∀ l : ℕ,
      let _ : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
      UniformContinuous (fun m : M ↦ finProjBorelMap l (continuousMapToBorelMap (F m)))) :
    let _ : MetricSpace C(𝔑, K) := chebyshevContMapMetricSpace
    UniformContinuous F := by
  let instCM : MetricSpace C(𝔑, K) := chebyshevContMapMetricSpace
  let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
  let instSub : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 K) :=
    PseudoMetricSpace.induced Subtype.val instBM.toPseudoMetricSpace
  let F' : M → BorelTargetMeasureMap 𝔑 K :=
    fun m ↦ ⟨continuousMapToBorelMap (F m), fun η ↦ (F m η).2⟩
  have hF' : @UniformContinuous M (BorelTargetMeasureMap 𝔑 K) _ instSub.toUniformSpace F' :=
    uniformContinuous_of_finProj_borel hK F' hproj
  rw [@Metric.uniformContinuous_iff _ _ _ instCM.toPseudoMetricSpace]
  rw [@Metric.uniformContinuous_iff _ _ _ instSub] at hF'
  intro ε hε
  obtain ⟨γ, hγ, hstep⟩ := hF' ε hε
  exact ⟨γ, hγ, fun {m₁ m₂} hm ↦ hstep hm⟩

/-- **Corollary 3.3 (`cor:3.3`)**: Let
$\mathfrak{N}, K \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ with $K$ compact and let
$h_n, h \in \mathscr{B}(\mathfrak{N}, K)$ be Borel maps. The sequence $h_n$ converges uniformly
to $h$ if and only if for every $l \in \mathbb{N}$ the sequence $\pi_{l*} \circ h_n$ converges
uniformly to $\pi_{l*} \circ h$ as $n \to \infty$. -/
theorem cor3_3_tendsto_iff {𝔑 K : Set (ProbabilityMeasure (ℕ → ℂ))}
    (hK : IsCompact K)
    (hSeq : ℕ → BorelTargetMeasureMap 𝔑 K) (h : BorelTargetMeasureMap 𝔑 K) :
    let _ : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    let _ : ∀ l : ℕ, MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) :=
      fun _ ↦ borelMeasureMapMetricSpace
    Tendsto hSeq atTop (𝓝 h) ↔
      ∀ l : ℕ, Tendsto (fun n ↦ finProjBorelMap l (hSeq n).1) atTop
        (𝓝 (finProjBorelMap l h.1)) := by
  let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
  let instSub : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 K) :=
    PseudoMetricSpace.induced Subtype.val instBM.toPseudoMetricSpace
  let instBMl : ∀ l : ℕ, MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) :=
    fun _ ↦ borelMeasureMapMetricSpace
  constructor
  · intro ht l
    rw [@Metric.tendsto_atTop _ _ (instBMl l).toPseudoMetricSpace]
    intro ε hε
    let instLPN := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := ℕ → ℂ)
    let instLPl := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Fin l → ℂ)
    let φ : LevyProkhorov (ProbabilityMeasure (ℕ → ℂ)) →
        LevyProkhorov (ProbabilityMeasure (Fin l → ℂ)) :=
      fun μ ↦ LevyProkhorov.ofMeasure (finProjMeasure l μ.toMeasure)
    have hφ_cont : @Continuous (LevyProkhorov (ProbabilityMeasure (ℕ → ℂ)))
        (LevyProkhorov (ProbabilityMeasure (Fin l → ℂ)))
        instLPN.toUniformSpace.toTopologicalSpace
        instLPl.toUniformSpace.toTopologicalSpace φ :=
      LevyProkhorov.probabilityMeasureHomeomorph.continuous.comp
        ((continuous_finProjMeasure l).comp
          LevyProkhorov.probabilityMeasureHomeomorph.symm.continuous)
    have hK_lp : @IsCompact (LevyProkhorov (ProbabilityMeasure (ℕ → ℂ)))
        instLPN.toUniformSpace.toTopologicalSpace (LevyProkhorov.ofMeasure '' K) :=
      hK.image LevyProkhorov.probabilityMeasureHomeomorph.continuous
    have hφ_uc := @IsCompact.uniformContinuousOn_of_continuous
      (LevyProkhorov (ProbabilityMeasure (ℕ → ℂ)))
      (LevyProkhorov (ProbabilityMeasure (Fin l → ℂ)))
      instLPN.toUniformSpace instLPl.toUniformSpace
      (LevyProkhorov.ofMeasure '' K) φ hK_lp hφ_cont.continuousOn
    obtain ⟨δ, hδ, hδ_step⟩ :=
      (@Metric.uniformContinuousOn_iff _ _ instLPN.toPseudoMetricSpace
        instLPl.toPseudoMetricSpace _ _).mp hφ_uc (ε / 2) (half_pos hε)
    rw [@Metric.tendsto_atTop _ _ instSub] at ht
    obtain ⟨N, hN⟩ := ht δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt : chebyshevLPDist (hSeq n).1 h.1 < δ := hN n hn
    have hle : chebyshevLPDist (finProjBorelMap l (hSeq n).1) (finProjBorelMap l h.1) ≤ ε / 2 := by
      refine chebyshevLPDist_le_of_forall _ _ (half_pos hε).le fun η ↦ ?_
      have hd_lt : @dist (LevyProkhorov (ProbabilityMeasure (ℕ → ℂ))) instLPN.toDist
          (LevyProkhorov.ofMeasure ((hSeq n).1 η)) (LevyProkhorov.ofMeasure (h.1 η)) < δ :=
        (chebyshevLPDist_apply_le (hSeq n).1 h.1 η).trans_lt hn_lt
      exact (hδ_step (LevyProkhorov.ofMeasure ((hSeq n).1 η))
        (mem_image_of_mem _ ((hSeq n).2 η))
        (LevyProkhorov.ofMeasure (h.1 η))
        (mem_image_of_mem _ (h.2 η)) hd_lt).le
    exact hle.trans_lt (half_lt_self hε)
  · intro hproj
    rw [@Metric.tendsto_atTop _ _ instSub]
    intro ε hε
    obtain ⟨l, δ, hδ, hlem⟩ := lem3_2_exists_finDim_le hK (half_pos hε)
    have hproj_l := (@Metric.tendsto_atTop _ _ (instBMl l).toPseudoMetricSpace).mp (hproj l)
    obtain ⟨N, hN⟩ := hproj_l δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt : chebyshevLPDist (finProjBorelMap l (hSeq n).1) (finProjBorelMap l h.1) < δ :=
      hN n hn
    have hle : chebyshevLPDist (hSeq n).1 h.1 ≤ ε / 2 := by
      refine chebyshevLPDist_le_of_forall (hSeq n).1 h.1 (half_pos hε).le fun η ↦ ?_
      refine hlem ((hSeq n).1 η) ((hSeq n).2 η) (h.1 η) (h.2 η) ?_
      exact (chebyshevLPDist_apply_le (finProjBorelMap l (hSeq n).1)
        (finProjBorelMap l h.1) η).trans hn_lt.le
    exact hle.trans_lt (half_lt_self hε)

end Papers.arxiv_2512_24441
