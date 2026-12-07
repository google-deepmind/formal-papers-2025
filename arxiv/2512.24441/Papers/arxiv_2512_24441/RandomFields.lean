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

public import Papers.arxiv_2512_24441.SeqSpaceCorollaries

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Random Fields, Bockstein's Theorem, and Second-Moment Families `𝔐₂(ℓ₁⁺, ℓ₂⁺)`

Formalization of Section 4 (`cor:4.1`, `prop:4.2`, `prop:4.3`) and Bockstein's countable-coordinate
factorization theorem on $\mathbb{C}^S$ from Bufetov's paper *Uniform Continuity in Distribution for
Borel Transformations of Random Fields* (`arXiv:2512.24441`).

## Main declarations

* `Papers.«arxiv-2512.24441».bockstein_countable_support` and
  `Papers.«arxiv-2512.24441».bockstein_exists_factor`: Bockstein's theorem (1948) on $\mathbb{C}^S$,
  proving that every continuous function $f : \mathbb{C}^S \to \mathbb{C}$ depends only on a
  countable subset of coordinates and factors continuously through $\mathbb{C}^C$.
* `Papers.«arxiv-2512.24441».finCoordProj`, `Papers.«arxiv-2512.24441».finCoordProjMeasure`,
  and `Papers.«arxiv-2512.24441».prop4_2_tendsto_iff_finDim`: Proposition 4.2 (`prop:4.2`),
  characterizing weak convergence of Borel probability measures on $\mathbb{C}^S$ by weak
  convergence of all finite-dimensional marginals on distinct points $s_1, \ldots, s_l \in S$.
* `Papers.«arxiv-2512.24441».M2Set`, `Papers.«arxiv-2512.24441».subFieldProj`,
  `Papers.«arxiv-2512.24441».subFieldProjMeasure`, and
  `Papers.«arxiv-2512.24441».prop4_3_isEmbedding`: Proposition 4.3 (`prop:4.3`), showing that for
  a countable dense subset $S_0 \subset S$, the projection $\mathbb{C}^S \to \mathbb{C}^{S_0}$
  induces a topological embedding of $\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ onto its image.
* `Papers.«arxiv-2512.24441».l2FieldDist`, `Papers.«arxiv-2512.24441».l2FieldDist_triangle_two`,
  `Papers.«arxiv-2512.24441».l2FieldPseudoMetricSpace`, and
  `Papers.«arxiv-2512.24441».cor4_1_uniformContinuous`: Corollary 4.1 (`cor:4.1`), uniform
  continuity of $g \mapsto g_*$ on $\mathscr{B}(\ell_1^+, \ell_2^+; \widetilde{\ell}_1^+,
  \widetilde{\ell}_2^+)$ endowed with the $L^2$ series distance $d_2$.

## Source correspondence

* Section 4 (`cor:4.1`, `prop:4.2`, `prop:4.3`, lines 380–505)
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Bockstein's Theorem on `S → ℂ` -/

/-- **Bockstein's Theorem (countable coordinate support)**: Any continuous function
`f : (S → ℂ) → ℂ` on the Tychonoff product $\mathbb{C}^S$ depends only on a countable
subcollection of coordinates `C ⊆ S`. -/
theorem bockstein_countable_support {S : Type*} {f : (S → ℂ) → ℂ} (hf : Continuous f) :
    ∃ C : Set S, C.Countable ∧ ∀ x y : S → ℂ, (∀ s ∈ C, x s = y s) → f x = f y := by
  classical
  let box : ℕ → Set ℂ := fun N ↦ Metric.closedBall (0 : ℂ) (N + 1 : ℝ)
  let boxPi : ℕ → Set (S → ℂ) := fun N ↦ Set.pi Set.univ (fun _ : S ↦ box N)
  have hboxPi_cpt : ∀ N : ℕ, IsCompact (boxPi N) := fun N ↦
    isCompact_univ_pi fun _ : S ↦ isCompact_closedBall (0 : ℂ) (N + 1 : ℝ)
  let relSet : ℕ → ℕ → Set S := fun N m ↦
    {s : S | ∃ x y : S → ℂ, x ∈ boxPi N ∧ y ∈ boxPi N ∧
      (∀ s' : S, s' ≠ s → x s' = y s') ∧ 1 / (m + 1 : ℝ) ≤ dist (f x) (f y)}
  have hrel_fin : ∀ N m : ℕ, (relSet N m).Finite := by
    intro N m
    by_contra hinf
    rw [Set.not_finite] at hinf
    let emb := hinf.natEmbedding
    let sSeq : ℕ → S := fun k ↦ (emb k).1
    have hs_inj : Function.Injective sSeq := fun a b h ↦ emb.injective (Subtype.ext h)
    have hs_mem : ∀ k : ℕ, sSeq k ∈ relSet N m := fun k ↦ (emb k).2
    choose xSeq ySeq hx_box hy_box hxy_eq hxy_far using hs_mem
    obtain ⟨x₀, hx₀_box, hclust⟩ :=
      (hboxPi_cpt N).exists_clusterPt (f := Filter.map xSeq atTop)
        (Filter.tendsto_principal.mpr (Eventually.of_forall hx_box))
    let η : ℝ := 1 / (2 * (m + 1 : ℝ))
    have hη_pos : 0 < η := by positivity
    have hnhds_f : {z : S → ℂ | dist (f z) (f x₀) < η} ∈ 𝓝 x₀ :=
      hf.continuousAt (Metric.ball_mem_nhds (f x₀) hη_pos)
    rw [nhds_pi, Filter.mem_pi] at hnhds_f
    obtain ⟨I, hI_fin, t, ht_nhds, hIt_sub⟩ := hnhds_f
    have hpre_fin : (sSeq ⁻¹' (hI_fin.toFinset : Set S)).Finite :=
      (hI_fin.toFinset.finite_toSet).preimage hs_inj.injOn
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, sSeq k ∉ hI_fin.toFinset := by
      by_cases hemp : (sSeq ⁻¹' (hI_fin.toFinset : Set S)).Nonempty
      · obtain ⟨M, hM⟩ := hpre_fin.bddAbove
        refine ⟨M + 1, fun k hk hmem ↦ ?_⟩
        have hle := hM hmem
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine ⟨0, fun k _ hmem ↦ ?_⟩
        have : k ∈ (∅ : Set ℕ) := hemp ▸ hmem
        exact this
    let U : Set (S → ℂ) := Set.pi I t
    have hU_nhds : U ∈ 𝓝 x₀ := by
      rw [nhds_pi]
      exact Filter.mem_pi.mpr ⟨I, hI_fin, t, ht_nhds, Subset.rfl⟩
    have hnb : (𝓟 U ⊓ Filter.map xSeq atTop).NeBot :=
      hclust.neBot.mono (inf_le_inf_right _ (le_principal_iff.mpr hU_nhds))
    have hfreqU : ∃ᶠ k in atTop, xSeq k ∈ U :=
      Filter.frequently_map.mp (Filter.frequently_iff_neBot.mpr (by rw [inf_comm]; exact hnb))
    have hfreq := hfreqU.and_eventually (Filter.eventually_ge_atTop K)
    obtain ⟨k, hxkU, hkK⟩ := hfreq.exists
    have hykU : ySeq k ∈ U := by
      intro s hsI
      have hne : s ≠ sSeq k := by
        intro h_eq
        apply hK k hkK
        rw [Finite.mem_toFinset]
        exact h_eq ▸ hsI
      rw [← hxy_eq k s hne]
      exact hxkU s hsI
    have hfx : dist (f (xSeq k)) (f x₀) < η := hIt_sub hxkU
    have hfy : dist (f (ySeq k)) (f x₀) < η := hIt_sub hykU
    have hfar := hxy_far k
    have htri : dist (f (xSeq k)) (f (ySeq k)) < 1 / (m + 1 : ℝ) := by
      calc
        dist (f (xSeq k)) (f (ySeq k))
          ≤ dist (f (xSeq k)) (f x₀) + dist (f x₀) (f (ySeq k)) := dist_triangle _ _ _
        _ = dist (f (xSeq k)) (f x₀) + dist (f (ySeq k)) (f x₀) := by rw [dist_comm (f x₀)]
        _ < η + η := add_lt_add hfx hfy
        _ = 1 / (m + 1 : ℝ) := by dsimp only [η]; field_simp; ring
    linarith
  let C : Set S := ⋃ N : ℕ, ⋃ m : ℕ, relSet N m
  have hC_cnt : C.Countable :=
    Set.countable_iUnion fun N ↦ Set.countable_iUnion fun m ↦ (hrel_fin N m).countable
  refine ⟨C, hC_cnt, fun x y hxy ↦ ?_⟩
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hnhds_x : {z : S → ℂ | dist (f z) (f x) < ε / 2} ∈ 𝓝 x :=
    hf.continuousAt (Metric.ball_mem_nhds (f x) (half_pos hε))
  have hnhds_y : {z : S → ℂ | dist (f z) (f y) < ε / 2} ∈ 𝓝 y :=
    hf.continuousAt (Metric.ball_mem_nhds (f y) (half_pos hε))
  rw [nhds_pi, Filter.mem_pi] at hnhds_x hnhds_y
  obtain ⟨Ix, hIx_fin, tx, htx_nhds, hIx_sub⟩ := hnhds_x
  obtain ⟨Iy, hIy_fin, ty, hty_nhds, hIy_sub⟩ := hnhds_y
  let F : Finset S := hIx_fin.toFinset ∪ hIy_fin.toFinset
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (∀ s ∈ F, ‖x s‖ ≤ N + 1 ∧ ‖y s‖ ≤ N + 1) := by
    by_cases hemp : F.Nonempty
    · let R : ℝ := F.sup' hemp (fun s ↦ max ‖x s‖ ‖y s‖)
      refine ⟨Nat.ceil (max R 0), fun s hs ↦ ?_⟩
      have hleR : max ‖x s‖ ‖y s‖ ≤ R := Finset.le_sup' (fun s ↦ max ‖x s‖ ‖y s‖) hs
      have hR_le : R ≤ (Nat.ceil (max R 0) : ℝ) + 1 :=
        (le_max_left R 0).trans ((Nat.le_ceil _).trans (by linarith))
      exact ⟨(le_max_left _ _).trans (hleR.trans hR_le),
        (le_max_right _ _).trans (hleR.trans hR_le)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨0, fun s h ↦ False.elim (Finset.notMem_empty s (hemp ▸ h))⟩
  let x₀ : S → ℂ := fun s ↦ if s ∈ F then x s else 0
  let y₀ : S → ℂ := fun s ↦ if s ∈ F then y s else 0
  have hx₀_box : x₀ ∈ boxPi N := by
    intro s _
    simp only [box, Metric.mem_closedBall, dist_zero_right, x₀]
    split_ifs with hs
    · exact (hN s hs).1
    · simp only [norm_zero]; positivity
  have hy₀_box : y₀ ∈ boxPi N := by
    intro s _
    simp only [box, Metric.mem_closedBall, dist_zero_right, y₀]
    split_ifs with hs
    · exact (hN s hs).2
    · simp only [norm_zero]; positivity
  have hfx₀ : dist (f x₀) (f x) < ε / 2 := by
    refine hIx_sub fun s hsI ↦ ?_
    have hsF : s ∈ F := Finset.mem_union_left _ (hIx_fin.mem_toFinset.mpr hsI)
    have heq : x₀ s = x s := by simp [x₀, hsF]
    rw [heq]
    exact mem_of_mem_nhds (htx_nhds s)
  have hfy₀ : dist (f y₀) (f y) < ε / 2 := by
    refine hIy_sub fun s hsI ↦ ?_
    have hsF : s ∈ F := Finset.mem_union_right _ (hIy_fin.mem_toFinset.mpr hsI)
    have heq : y₀ s = y s := by simp [y₀, hsF]
    rw [heq]
    exact mem_of_mem_nhds (hty_nhds s)
  have hstep_walk : ∀ (D : Finset S) (u v : S → ℂ),
      u ∈ boxPi N → v ∈ boxPi N → (∀ s ∈ D, s ∉ C) → (∀ s : S, s ∉ D → u s = v s) → f u = f v := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro u v _ _ _ huv
      congr 1
      funext s
      exact huv s (Finset.notMem_empty s)
    | @insert a D ha ih =>
      intro u v hu hv hnotC huv
      let w : S → ℂ := Function.update u a (v a)
      have hw : w ∈ boxPi N := by
        intro s _
        by_cases hsa : s = a
        · subst hsa
          simpa [w] using hv s trivial
        · simpa [w, hsa] using hu s trivial
      have huw : f u = f w := by
        refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
        refine le_of_forall_pos_le_add fun r hr ↦ ?_
        rw [zero_add]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (m + 1 : ℝ) < r := exists_nat_one_div_lt hr
        have hlt_m : dist (f u) (f w) < 1 / (m + 1 : ℝ) := by
          by_contra! hge
          apply hnotC a (Finset.mem_insert_self a D)
          refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
          refine ⟨u, w, hu, hw, fun s' hs' ↦ ?_, hge⟩
          simp [w, hs']
        exact hlt_m.le.trans hm.le
      have hwv : f w = f v := by
        refine ih w v hw hv (fun s hs ↦ hnotC s (Finset.mem_insert_of_mem hs)) fun s hsD ↦ ?_
        by_cases hsa : s = a
        · subst hsa; simp [w]
        · simp only [w, Function.update_of_ne hsa]
          exact huv s fun hmem ↦ by
            rcases Finset.mem_insert.mp hmem with rfl | hD
            · exact hsa rfl
            · exact hsD hD
      exact huw.trans hwv
  let D : Finset S := F.filter (fun s ↦ s ∉ C)
  have hf_eq0 : f x₀ = f y₀ := by
    refine hstep_walk D x₀ y₀ hx₀_box hy₀_box
      (fun s hs ↦ (Finset.mem_filter.mp hs).2) fun s hsD ↦ ?_
    simp only [x₀, y₀]
    by_cases hsF : s ∈ F
    · simp only [hsF, ↓reduceIte]
      have hsC : s ∈ C := by
        by_contra hnot
        exact hsD (Finset.mem_filter.mpr ⟨hsF, hnot⟩)
      exact hxy s hsC
    · simp [hsF]
  calc
    dist (f x) (f y) ≤ dist (f x) (f x₀) + dist (f y₀) (f y) := by
      rw [hf_eq0]
      exact dist_triangle (f x) (f y₀) (f y)
    _ = dist (f x₀) (f x) + dist (f y₀) (f y) := by rw [dist_comm (f x)]
    _ ≤ ε / 2 + ε / 2 := add_le_add hfx₀.le hfy₀.le
    _ = ε := add_halves ε

private def extZero {S : Type*} (C : Set S) [DecidablePred (· ∈ C)] (u : C → ℂ) (s : S) : ℂ :=
  if hs : s ∈ C then u ⟨s, hs⟩ else 0

private lemma continuous_extZero {S : Type*} (C : Set S) [DecidablePred (· ∈ C)] :
    Continuous (extZero C) := by
  refine continuous_pi fun s ↦ ?_
  by_cases hs : s ∈ C
  · have heq : (fun u : C → ℂ ↦ extZero C u s) = fun u : C → ℂ ↦ u ⟨s, hs⟩ := by
      funext u; simp [extZero, hs]
    rw [heq]; exact continuous_apply (⟨s, hs⟩ : C)
  · have heq : (fun u : C → ℂ ↦ extZero C u s) = fun _ : C → ℂ ↦ 0 := by
      funext u; simp [extZero, hs]
    rw [heq]; exact continuous_const

/-- **Bockstein's Theorem (continuous countable-coordinate factorization)**: Given any continuous
function `f : (S → ℂ) → ℂ` and any countable set `C₀ : Set S`, there exist a countable set
`C ⊇ C₀` and a continuous function `g : (C → ℂ) → ℂ` such that `f t = g (fun s : C ↦ t s.1)`. -/
theorem bockstein_exists_factor {S : Type*} {f : (S → ℂ) → ℂ} (hf : Continuous f)
    {C₀ : Set S} (hC₀ : C₀.Countable) :
    ∃ (C : Set S) (_ : C.Countable) (g : (C → ℂ) → ℂ),
      C₀ ⊆ C ∧ Continuous g ∧ ∀ t : S → ℂ, f t = g (fun s : C ↦ t s.1) := by
  classical
  obtain ⟨C₁, hC₁_cnt, hC₁_supp⟩ := bockstein_countable_support hf
  let C : Set S := C₀ ∪ C₁
  have hC_cnt : C.Countable := hC₀.union hC₁_cnt
  refine ⟨C, hC_cnt, f ∘ extZero C, Set.subset_union_left,
    hf.comp (continuous_extZero C), fun t ↦ ?_⟩
  refine hC₁_supp t (extZero C (fun s : C ↦ t s.1)) fun s hs₁ ↦ ?_
  have hsC : s ∈ C := Or.inr hs₁
  simp [extZero, hsC]

/-! ### Weak Topology on `ProbabilityMeasure (S → ℂ)` and Proposition 4.2 (`prop:4.2`) -/

/-- The weak topology on $\mathfrak{M}_1(\mathbb{C}^S)$ (`cont-distr-301225.tex`, lines 422–423 &
492–499), generated by the integration functionals $\eta \mapsto \int f\, d\eta$ for all
bounded continuous real-valued functions $f : \mathbb{C}^S \to \mathbb{R}$. -/
@[expose, instance_reducible]
noncomputable def weakFieldTopologicalSpace (S : Type*) :
    TopologicalSpace (ProbabilityMeasure (S → ℂ)) :=
  TopologicalSpace.induced
    (fun η : ProbabilityMeasure (S → ℂ) ↦
      fun f : (S → ℂ) →ᵇ ℝ ↦ ∫ t, f t ∂(η : Measure (S → ℂ)))
    Pi.topologicalSpace

lemma weakFieldTopologicalSpace_tendsto_iff {S : Type*}
    {ηSeq : ℕ → ProbabilityMeasure (S → ℂ)} {η : ProbabilityMeasure (S → ℂ)} :
    @Tendsto _ _ ηSeq atTop (@nhds _ (weakFieldTopologicalSpace S) η) ↔
      ∀ f : (S → ℂ) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ t, f t ∂(ηSeq n : Measure (S → ℂ))) atTop
          (𝓝 (∫ t, f t ∂(η : Measure (S → ℂ)))) := by
  let : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  rfl

lemma weakFieldTopologicalSpace_continuous_integral {S : Type*} (f : (S → ℂ) →ᵇ ℝ) :
    @Continuous (ProbabilityMeasure (S → ℂ)) ℝ (weakFieldTopologicalSpace S) _
      (fun η ↦ ∫ t, f t ∂(η : Measure (S → ℂ))) := by
  let : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
  exact (continuous_apply f).comp
    (continuous_induced_dom (f := fun η : ProbabilityMeasure (S → ℂ) ↦
      fun g : (S → ℂ) →ᵇ ℝ ↦ ∫ t, g t ∂(η : Measure (S → ℂ))))

lemma weakFieldTopologicalSpace_continuous_map {S : Type*} {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {φ : (S → ℂ) → Y} (hφ_cont : Continuous φ) (hφ_meas : Measurable φ) :
    @Continuous (ProbabilityMeasure (S → ℂ)) (ProbabilityMeasure Y)
      (weakFieldTopologicalSpace S) _ (fun η ↦ η.map φ) := by
  let : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
  rw [continuous_iff_continuousAt]
  intro η
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hint_eq : ∀ κ : ProbabilityMeasure (S → ℂ),
      ∫ y, g y ∂((κ.map φ : ProbabilityMeasure Y) : Measure Y) =
        ∫ t, (g.compContinuous ⟨φ, hφ_cont⟩) t ∂(κ : Measure (S → ℂ)) := by
    intro κ
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hφ_meas.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  simp_rw [hint_eq]
  exact (weakFieldTopologicalSpace_continuous_integral
    (g.compContinuous ⟨φ, hφ_cont⟩)).continuousAt

/-- Projection `t ↦ (t (s 0), ..., t (s (l - 1)))` from `S → ℂ` onto `Fin l → ℂ`. -/
def finCoordProj {S : Type*} {l : ℕ} (s : Fin l → S) (t : S → ℂ) : Fin l → ℂ :=
  fun i ↦ t (s i)

lemma continuous_finCoordProj {S : Type*} {l : ℕ} (s : Fin l → S) :
    Continuous (finCoordProj s) :=
  continuous_pi fun i ↦ continuous_apply (s i)

lemma measurable_finCoordProj {S : Type*} {l : ℕ} (s : Fin l → S) :
    Measurable (finCoordProj s) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (s i)

/-- Finite-dimensional marginal distribution $\mathrm{distr}^l_\eta(s_1, \ldots, s_l)$
(Section 4, line 428). -/
noncomputable def finCoordProjMeasure {S : Type*}
    {l : ℕ} (s : Fin l → S) (η : ProbabilityMeasure (S → ℂ)) :
    ProbabilityMeasure (Fin l → ℂ) :=
  η.map (finCoordProj s)

/-- **Prokhorov tightness from finite-dimensional marginals (Section 4, lines 450–479)**:
A subset `ℳ ⊆ 𝔐₁(ℂ^ℕ)` whose finite-dimensional projections onto `Fin l → ℂ` have compact
closure for every `l ∈ ℕ` itself has compact closure in `𝔐₁(ℂ^ℕ)`. -/
theorem isCompact_closure_of_finProj_isCompact {ℳ : Set (ProbabilityMeasure (ℕ → ℂ))}
    (hfin : ∀ l : ℕ, IsCompact (closure (finProjMeasure l '' ℳ))) :
    IsCompact (closure ℳ) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top
    exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  let r : ℝ := ε.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
  have hcoord : ∀ l : ℕ, ∃ R : ℝ, 0 ≤ R ∧
      ∀ μ ∈ ℳ, (μ : Measure (ℕ → ℂ)) {t : ℕ → ℂ | R < ‖t l‖} ≤
        ENNReal.ofReal (r / 2 ^ (l + 2)) := by
    intro l
    have htight_l := isTightMeasureSet_of_isCompact_closure (hfin (l + 1))
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight_l
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2 ^ (l + 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨Kl, hKl_cpt, hKl_le⟩ := htight_l (ENNReal.ofReal (r / 2 ^ (l + 2))) hδ_pos
    have him_bdd : BddAbove ((fun v : Fin (l + 1) → ℂ ↦ ‖v ⟨l, Nat.lt_succ_self l⟩‖) '' Kl) :=
      (hKl_cpt.image (continuous_norm.comp (continuous_apply _))).bddAbove
    obtain ⟨M₀, hM₀⟩ := him_bdd
    let R : ℝ := max M₀ 0
    refine ⟨R, le_max_right M₀ 0, fun μ hμ ↦ ?_⟩
    have hsub : {t : ℕ → ℂ | R < ‖t l‖} ⊆ finProj (l + 1) ⁻¹' Klᶜ := by
      intro t ht hmem
      have hleM : ‖finProj (l + 1) t ⟨l, Nat.lt_succ_self l⟩‖ ≤ M₀ :=
        hM₀ ⟨finProj (l + 1) t, hmem, rfl⟩
      rw [finProj_apply] at hleM
      have : ‖t l‖ ≤ R := hleM.trans (le_max_left M₀ 0)
      exact not_lt_of_ge this ht
    have hmeas_Kl : MeasurableSet Klᶜ := hKl_cpt.isClosed.isOpen_compl.measurableSet
    calc
      (μ : Measure (ℕ → ℂ)) {t : ℕ → ℂ | R < ‖t l‖}
        ≤ (μ : Measure (ℕ → ℂ)) (finProj (l + 1) ⁻¹' Klᶜ) := measure_mono hsub
      _ = ((finProjMeasure (l + 1) μ : ProbabilityMeasure (Fin (l + 1) → ℂ)) :
            Measure (Fin (l + 1) → ℂ)) Klᶜ := by
          rw [finProjMeasure_def,
            ProbabilityMeasure.map_apply' _ (measurable_finProj (l + 1)).aemeasurable hmeas_Kl]
      _ ≤ ENNReal.ofReal (r / 2 ^ (l + 2)) :=
          hKl_le _ ⟨finProjMeasure (l + 1) μ, ⟨μ, hμ, rfl⟩, rfl⟩
  choose R _ hR_le using hcoord
  let K : Set (ℕ → ℂ) := Set.pi Set.univ fun l : ℕ ↦ Metric.closedBall (0 : ℂ) (R l)
  have hK_cpt : IsCompact K := isCompact_univ_pi fun l ↦ isCompact_closedBall (0 : ℂ) (R l)
  refine ⟨K, hK_cpt, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hcompl_sub : Kᶜ ⊆ ⋃ l : ℕ, {t : ℕ → ℂ | R l < ‖t l‖} := by
    intro t ht
    simp only [K, mem_compl_iff, Set.mem_pi, mem_univ, Metric.mem_closedBall, dist_zero_right,
      forall_true_left, not_forall, not_le] at ht
    obtain ⟨l, hl⟩ := ht
    exact mem_iUnion.mpr ⟨l, hl⟩
  have hsum_le : (∑' l : ℕ, ENNReal.ofReal (r / 2 ^ (l + 2))) ≤ ε := by
    have hgeom : Summable (fun l : ℕ ↦ r / 2 ^ (l + 2)) := by
      have : (fun l : ℕ ↦ r / 2 ^ (l + 2)) = fun l : ℕ ↦ (r / 4) * ((1 / 2 : ℝ) ^ l) := by
        ext l; simp [pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hgeom]
    have htsum_eq : (∑' l : ℕ, r / 2 ^ (l + 2)) = r / 2 := by
      have : (fun l : ℕ ↦ r / 2 ^ (l + 2)) = fun l : ℕ ↦ (r / 4) * ((1 / 2 : ℝ) ^ l) := by
        ext l; simp [pow_add]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [htsum_eq, ← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (measure_mono hcompl_sub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun l ↦ hR_le l μ hμ).trans hsum_le))

/-- **Proposition 4.2 (`prop:4.2`)**: A sequence of Borel probability measures `η_n ∈ 𝔐₁(ℂ^S)`
converges weakly to `η ∈ 𝔐₁(ℂ^S)` if and only if for every `l ∈ ℕ` and every finite collection
of distinct coordinates `s_1, ..., s_l ∈ S`, the finite-dimensional marginals converge weakly. -/
theorem prop4_2_tendsto_iff_finDim {S : Type*}
    (ηSeq : ℕ → ProbabilityMeasure (S → ℂ)) (η : ProbabilityMeasure (S → ℂ)) :
    let _ : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
    Tendsto ηSeq atTop (𝓝 η) ↔
      ∀ (l : ℕ) (s : Fin l → S), Function.Injective s →
        Tendsto (fun n ↦ finCoordProjMeasure s (ηSeq n)) atTop (𝓝 (finCoordProjMeasure s η)) := by
  intro _instTop
  constructor
  · intro h_tend l s _
    have hcont := weakFieldTopologicalSpace_continuous_map
      (continuous_finCoordProj s) (measurable_finCoordProj s)
    exact hcont.continuousAt.tendsto.comp h_tend
  · intro h_fin
    classical
    rw [weakFieldTopologicalSpace_tendsto_iff]
    intro f
    let fC : (S → ℂ) → ℂ := fun t ↦ (f t : ℂ)
    have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp f.continuous
    obtain ⟨C, hC_cnt, hC_supp⟩ := bockstein_countable_support hfC_cont
    have : Countable C := hC_cnt.to_subtype
    let projC : (S → ℂ) → (C → ℂ) := fun t s ↦ t s.1
    have hprojC_meas : Measurable projC :=
      Measurable.of_eval fun s ↦ measurable_pi_apply s.1
    let g : (C → ℂ) →ᵇ ℝ := f.compContinuous ⟨extZero C, continuous_extZero C⟩
    have hf_eq_g : ∀ t : S → ℂ, f t = g (projC t) := by
      intro t
      apply Complex.ofReal_injective
      exact hC_supp t (extZero C (projC t)) fun s hs ↦ by simp [extZero, projC, hs]
    let μSeq : ℕ → ProbabilityMeasure (C → ℂ) := fun n ↦ (ηSeq n).map projC
    let μ : ProbabilityMeasure (C → ℂ) := η.map projC
    have hμ_tend : Tendsto μSeq atTop (𝓝 μ) := by
      by_cases hC_fin : Finite C
      · cases nonempty_fintype C
        let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
        let s : Fin (Fintype.card C) → S := fun i ↦ (e i).1
        have hs_inj : Function.Injective s := Subtype.val_injective.comp e.injective
        have h_s := h_fin (Fintype.card C) s hs_inj
        let back : (Fin (Fintype.card C) → ℂ) → (C → ℂ) := fun v c ↦ v (e.symm c)
        have hback_cont : Continuous back := continuous_pi fun c ↦ continuous_apply (e.symm c)
        have hmap_eq : ∀ ν : ProbabilityMeasure (S → ℂ),
            ν.map projC = (finCoordProjMeasure s ν).map back := by
          intro ν
          ext A hA
          rw [ProbabilityMeasure.map_apply' _ hprojC_meas.aemeasurable hA,
            ProbabilityMeasure.map_apply' _ hback_cont.measurable.aemeasurable hA,
            finCoordProjMeasure,
            ProbabilityMeasure.map_apply' _ (measurable_finCoordProj s).aemeasurable
              (hback_cont.measurable hA)]
          congr 1
          ext t
          simp [projC, back, finCoordProj, s]
        simp_rw [μSeq, μ, hmap_eq]
        exact ((ProbabilityMeasure.continuous_map hback_cont).continuousAt.tendsto).comp h_s
      · have : Infinite C := not_finite_iff_infinite.mp hC_fin
        let enc : Encodable C := Encodable.ofCountable C
        have : Infinite (Set.range enc.encode) :=
          Infinite.of_surjective (fun x : Set.range enc.encode ↦
            (Equiv.ofInjective enc.encode enc.encode_injective).symm x)
            (Equiv.ofInjective enc.encode enc.encode_injective).symm.surjective
        let instDenR : Denumerable (Set.range enc.encode) := Nat.Subtype.denumerable _
        let e : ℕ ≃ C :=
          instDenR.eqv.symm.trans (Equiv.ofInjective enc.encode enc.encode_injective).symm
        let fwd : (C → ℂ) → (ℕ → ℂ) := fun u n ↦ u (e n)
        have hfwd_cont : Continuous fwd := continuous_pi fun n ↦ continuous_apply (e n)
        let back : (ℕ → ℂ) → (C → ℂ) := fun v c ↦ v (e.symm c)
        have hback_cont : Continuous back := continuous_pi fun c ↦ continuous_apply (e.symm c)
        let νSeq : ℕ → ProbabilityMeasure (ℕ → ℂ) := fun n ↦ (ηSeq n).map (fwd ∘ projC)
        let ν : ProbabilityMeasure (ℕ → ℂ) := η.map (fwd ∘ projC)
        have hproj_eq : ∀ (l : ℕ) (κ : ProbabilityMeasure (S → ℂ)),
            finProjMeasure l (κ.map (fwd ∘ projC)) =
              finCoordProjMeasure (fun i : Fin l ↦ (e i.1).1) κ := by
          intro l κ
          ext A hA
          rw [finProjMeasure_def,
            ProbabilityMeasure.map_apply' _ (measurable_finProj l).aemeasurable hA,
            ProbabilityMeasure.map_apply' _ (hfwd_cont.measurable.comp hprojC_meas).aemeasurable
              (measurable_finProj l hA),
            finCoordProjMeasure,
            ProbabilityMeasure.map_apply' _ (measurable_finCoordProj _).aemeasurable hA]
          congr 1
        have hfin_l : ∀ l : ℕ,
            Tendsto (fun n ↦ finProjMeasure l (νSeq n)) atTop (𝓝 (finProjMeasure l ν)) := by
          intro l
          let s : Fin l → S := fun i ↦ (e i.1).1
          have hs_inj : Function.Injective s :=
            Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
          simpa only [νSeq, ν, hproj_eq l] using h_fin l s hs_inj
        let ℳ : Set (ProbabilityMeasure (ℕ → ℂ)) := insert ν (Set.range νSeq)
        have hℳ_cpt : IsCompact (closure ℳ) := by
          refine isCompact_closure_of_finProj_isCompact fun l ↦ ?_
          have him_eq : finProjMeasure l '' ℳ =
              insert (finProjMeasure l ν) (Set.range fun n ↦ finProjMeasure l (νSeq n)) := by
            ext x; simp [ℳ]
          rw [him_eq]
          have hcpt_l : IsCompact
              (insert (finProjMeasure l ν) (Set.range fun n ↦ finProjMeasure l (νSeq n))) :=
            (hfin_l l).isCompact_insert_range
          rwa [hcpt_l.isClosed.closure_eq]
        let K_seq : Set (ProbabilityMeasure (ℕ → ℂ)) := closure ℳ
        have hνSeq_mem : ∀ n : ℕ, νSeq n ∈ K_seq := fun n ↦
          subset_closure (Or.inr ⟨n, rfl⟩)
        have hν_mem : ν ∈ K_seq := subset_closure (Or.inl rfl)
        have hν_tend : Tendsto νSeq atTop (𝓝 ν) := by
          rw [LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.tendsto_nhds_iff]
          let instLPN :=
            LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := ℕ → ℂ)
          let instLPl := fun l : ℕ ↦
            LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Fin l → ℂ)
          rw [@Metric.tendsto_atTop _ _ instLPN.toPseudoMetricSpace]
          intro ε hε
          obtain ⟨l, δ, hδ, hlem⟩ := lem3_2_exists_finDim_le hℳ_cpt (half_pos hε)
          have hfin_lp :=
            (LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.tendsto_nhds_iff).mp (hfin_l l)
          rw [@Metric.tendsto_atTop _ _ (instLPl l).toPseudoMetricSpace] at hfin_lp
          obtain ⟨N, hN⟩ := hfin_lp δ hδ
          refine ⟨N, fun n hn ↦ ?_⟩
          have hd_l : levyProkhorovDist
              (finProjMeasure l (νSeq n) : Measure (Fin l → ℂ))
              (finProjMeasure l ν : Measure (Fin l → ℂ)) < δ := hN n hn
          have hd_n : levyProkhorovDist (νSeq n : Measure (ℕ → ℂ)) (ν : Measure (ℕ → ℂ)) ≤
              ε / 2 :=
            hlem (νSeq n) (hνSeq_mem n) ν hν_mem hd_l.le
          exact hd_n.trans_lt (half_lt_self hε)
        have hmap_back : ∀ κ : ProbabilityMeasure (S → ℂ),
            κ.map projC = (κ.map (fwd ∘ projC)).map back := by
          intro κ
          ext A hA
          rw [ProbabilityMeasure.map_apply' _ hprojC_meas.aemeasurable hA,
            ProbabilityMeasure.map_apply' _ hback_cont.measurable.aemeasurable hA,
            ProbabilityMeasure.map_apply' _ (hfwd_cont.measurable.comp hprojC_meas).aemeasurable
              (hback_cont.measurable hA)]
          congr 1
          ext t
          simp [projC, back, fwd]
        simp_rw [μSeq, μ, hmap_back]
        exact ((ProbabilityMeasure.continuous_map hback_cont).continuousAt.tendsto).comp hν_tend
    have h_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_tend) g
    have hint_eq : ∀ κ : ProbabilityMeasure (S → ℂ),
        ∫ u, g u ∂((κ.map projC : ProbabilityMeasure (C → ℂ)) : Measure (C → ℂ)) =
          ∫ t, f t ∂(κ : Measure (S → ℂ)) := by
      intro κ
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hprojC_meas.aemeasurable g.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hf_eq_g t).symm)
    simpa only [μSeq, μ, hint_eq] using h_int

/-! ### Second-Moment Families `𝔐₂(ℓ₁⁺, ℓ₂⁺)` and Proposition 4.3 (`prop:4.3`) -/

/-- The family $\mathfrak{M}_2(\ell_1^+, \ell_2^+) \subset \mathfrak{M}_1(\mathbb{C}^S)$ of Borel
probability measures satisfying the second-moment bounds $\|t(s)\|_{L^2(\eta)} \le \ell_1^+(s)$
and $\|t(s_1) - t(s_2)\|_{L^2(\eta)} \le \ell_2^+(s_1, s_2)$ (Section 4, lines 386–390). -/
@[expose]
def M2Set {S : Type*}
    (ℓ₁ : S → ℝ) (ℓ₂ : S × S → ℝ) : Set (ProbabilityMeasure (S → ℂ)) :=
  {η | (∀ s : S,
          MemLp (fun t : S → ℂ ↦ t s) 2 (η : Measure (S → ℂ)) ∧
            (eLpNorm (fun t : S → ℂ ↦ t s) 2 (η : Measure (S → ℂ))).toReal ≤ ℓ₁ s) ∧
        (∀ s₁ s₂ : S,
          MemLp (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ)) ∧
            (eLpNorm (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ))).toReal ≤
              ℓ₂ (s₁, s₂))}

lemma isClosed_memLp_two_eLpNorm_le {S : Type*}
    {φ : (S → ℂ) → ℂ} (hφ : Continuous φ) (hφ_meas : Measurable φ) {B : ℝ} (hB : 0 ≤ B) :
    let _ : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
    IsClosed {η : ProbabilityMeasure (S → ℂ) |
      MemLp φ 2 (η : Measure (S → ℂ)) ∧
        (eLpNorm φ 2 (η : Measure (S → ℂ))).toReal ≤ B} := by
  intro _instTop
  let truncR : ℕ → (S → ℂ) →ᵇ ℝ := fun N ↦
    BoundedContinuousFunction.mkOfBound
      (⟨fun t ↦ min (‖φ t‖ ^ 2) ((N : ℝ) + 1),
        ((continuous_pow 2).comp (continuous_norm.comp hφ)).min continuous_const⟩ :
        C(S → ℂ, ℝ))
      ((N : ℝ) + 1)
      (fun t y ↦ by
        change |min (‖φ t‖ ^ 2) ((N : ℝ) + 1) - min (‖φ y‖ ^ 2) ((N : ℝ) + 1)| ≤ (N : ℝ) + 1
        rw [abs_le]
        have ht0 : 0 ≤ min (‖φ t‖ ^ 2) ((N : ℝ) + 1) := le_min (sq_nonneg _) (by positivity)
        have hy0 : 0 ≤ min (‖φ y‖ ^ 2) ((N : ℝ) + 1) := le_min (sq_nonneg _) (by positivity)
        have htN : min (‖φ t‖ ^ 2) ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := min_le_right _ _
        have hyN : min (‖φ y‖ ^ 2) ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := min_le_right _ _
        constructor <;> linarith)
  have htrunc_meas : ∀ N : ℕ, Measurable (fun t : S → ℂ ↦ truncR N t) := fun N ↦
    (hφ_meas.norm.pow_const 2).min measurable_const
  have htrunc_lint_lt : ∀ (N : ℕ) (η : ProbabilityMeasure (S → ℂ)),
      ∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ)) < ⊤ := by
    intro N η
    have hle : ∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ)) ≤
        ∫⁻ _, ENNReal.ofReal ((N : ℝ) + 1) ∂(η : Measure (S → ℂ)) :=
      lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have htrunc_int_eq : ∀ (N : ℕ) (η : ProbabilityMeasure (S → ℂ)),
      ∫ t, truncR N t ∂(η : Measure (S → ℂ)) =
        (∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ))).toReal := by
    intro N η
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun t ↦ le_min (sq_nonneg _) (by positivity))
      (htrunc_meas N).aestronglyMeasurable
  have heq : {η : ProbabilityMeasure (S → ℂ) |
      MemLp φ 2 (η : Measure (S → ℂ)) ∧
        (eLpNorm φ 2 (η : Measure (S → ℂ))).toReal ≤ B} =
      ⋂ N : ℕ, {η : ProbabilityMeasure (S → ℂ) |
        ∫ t, truncR N t ∂(η : Measure (S → ℂ)) ≤ B ^ 2} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter]
    have hsq_eq : ∫⁻ t, ENNReal.ofReal (‖φ t‖ ^ 2) ∂(η : Measure (S → ℂ)) =
        eLpNorm φ 2 (η : Measure (S → ℂ)) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hφ_meas.aestronglyMeasurable]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      refine lintegral_congr fun t ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
      rfl
    constructor
    · rintro ⟨hmem, hleB⟩ N
      rw [htrunc_int_eq]
      have hle_lint : ∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ)) ≤
          ENNReal.ofReal (B ^ 2) := by
        calc
          ∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ))
            ≤ ∫⁻ t, ENNReal.ofReal (‖φ t‖ ^ 2) ∂(η : Measure (S → ℂ)) :=
                lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = eLpNorm φ 2 (η : Measure (S → ℂ)) ^ (2 : ℝ) := hsq_eq
          _ ≤ ENNReal.ofReal B ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow
                  ((ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_lt_top.ne hB).mpr hleB)
                  (by norm_num)
          _ = ENNReal.ofReal (B ^ 2) := by
                have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
                rw [h2, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hB 2]
      exact (ENNReal.toReal_le_toReal (htrunc_lint_lt N η).ne ENNReal.ofReal_ne_top).mpr hle_lint
        |>.trans (by rw [ENNReal.toReal_ofReal (sq_nonneg B)])
    · intro hN
      have hsup_pt : ∀ t : S → ℂ, (⨆ N : ℕ, ENNReal.ofReal (truncR N t)) =
          ENNReal.ofReal (‖φ t‖ ^ 2) := by
        intro t
        refine le_antisymm ?_ ?_
        · refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
        · let N₀ : ℕ := Nat.ceil (‖φ t‖ ^ 2)
          refine le_iSup_of_le (f := fun N : ℕ ↦ ENNReal.ofReal (truncR N t)) N₀ ?_
          refine ENNReal.ofReal_le_ofReal (le_min le_rfl ?_)
          exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ N₀)
      have hmono : Monotone fun N : ℕ ↦ fun t : S → ℂ ↦ ENNReal.ofReal (truncR N t) := by
        intro a b hab t
        exact ENNReal.ofReal_le_ofReal
          (min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hab) 1))
      have hlint_le : eLpNorm φ 2 (η : Measure (S → ℂ)) ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
        calc
          eLpNorm φ 2 (η : Measure (S → ℂ)) ^ (2 : ℝ)
            = ∫⁻ t, ENNReal.ofReal (‖φ t‖ ^ 2) ∂(η : Measure (S → ℂ)) := hsq_eq.symm
          _ = ∫⁻ t, ⨆ N : ℕ, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ)) :=
                lintegral_congr fun t ↦ (hsup_pt t).symm
          _ = ⨆ N : ℕ, ∫⁻ t, ENNReal.ofReal (truncR N t) ∂(η : Measure (S → ℂ)) :=
                lintegral_iSup (fun N ↦ (htrunc_meas N).ennreal_ofReal) hmono
          _ ≤ ENNReal.ofReal (B ^ 2) := by
                refine iSup_le fun N ↦ ?_
                have h1 := hN N
                rw [htrunc_int_eq] at h1
                exact (ENNReal.le_ofReal_iff_toReal_le
                  (htrunc_lint_lt N η).ne (sq_nonneg B)).mpr h1
      have hnorm_lt : eLpNorm φ 2 (η : Measure (S → ℂ)) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlint_le
        simp at hlint_le
      refine ⟨hnorm_lt, ?_⟩
      have hpow_le : (eLpNorm φ 2 (η : Measure (S → ℂ))).toReal ^ (2 : ℕ) ≤ B ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hlint_le
        rw [← ENNReal.toReal_pow]
        exact (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hnorm_lt.ne)
          ENNReal.ofReal_ne_top).mpr hlint_le |>.trans (by rw [ENNReal.toReal_ofReal (sq_nonneg B)])
      exact abs_le_of_sq_le_sq' hpow_le hB |>.2
  rw [heq]
  exact isClosed_iInter fun N ↦
    isClosed_le (weakFieldTopologicalSpace_continuous_integral (truncR N)) continuous_const

/-- **Section 4 (line 481)**: $\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ is weakly closed in
$\mathfrak{M}_1(\mathbb{C}^S)$. -/
theorem isClosed_m2Set {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s) (hℓ₂ : ∀ p : S × S, 0 ≤ ℓ₂ p) :
    let _ : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
    IsClosed (M2Set ℓ₁ ℓ₂) := by
  intro _instTop
  have heq : M2Set ℓ₁ ℓ₂ =
      (⋂ s : S, {η : ProbabilityMeasure (S → ℂ) |
        MemLp (fun t : S → ℂ ↦ t s) 2 (η : Measure (S → ℂ)) ∧
          (eLpNorm (fun t : S → ℂ ↦ t s) 2 (η : Measure (S → ℂ))).toReal ≤ ℓ₁ s}) ∩
      (⋂ p : S × S, {η : ProbabilityMeasure (S → ℂ) |
        MemLp (fun t : S → ℂ ↦ t p.1 - t p.2) 2 (η : Measure (S → ℂ)) ∧
          (eLpNorm (fun t : S → ℂ ↦ t p.1 - t p.2) 2 (η : Measure (S → ℂ))).toReal ≤ ℓ₂ p}) := by
    ext η
    simp [M2Set, Prod.forall]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun s ↦
      isClosed_memLp_two_eLpNorm_le (continuous_apply s) (measurable_pi_apply s) (hℓ₁ s)
  · exact isClosed_iInter fun p ↦
      isClosed_memLp_two_eLpNorm_le ((continuous_apply p.1).sub (continuous_apply p.2))
        ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)) (hℓ₂ p)

/-- Coordinate restriction `(S → ℂ) → (S₀ → ℂ)` onto a subset `S₀ ⊆ S`. -/
@[expose] def subFieldProj {S : Type*} (S₀ : Set S) (t : S → ℂ) : S₀ → ℂ :=
  fun s ↦ t s.1

lemma continuous_subFieldProj {S : Type*} (S₀ : Set S) : Continuous (subFieldProj S₀) :=
  continuous_pi fun s ↦ continuous_apply s.1

lemma measurable_subFieldProj {S : Type*} (S₀ : Set S) :
    Measurable (subFieldProj S₀) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply s.1

/-- Pushforward of a probability measure on `S → ℂ` along `subFieldProj S₀`. -/
noncomputable def subFieldProjMeasure {S : Type*}
    (S₀ : Set S) (η : ProbabilityMeasure (S → ℂ)) : ProbabilityMeasure (S₀ → ℂ) :=
  η.map (subFieldProj S₀)

lemma subFieldProjMeasure_def {S : Type*}
    (S₀ : Set S) (η : ProbabilityMeasure (S → ℂ)) :
    subFieldProjMeasure S₀ η = η.map (subFieldProj S₀) := by rfl

lemma continuous_subFieldProjMeasure {S : Type*}
    (S₀ : Set S) [Countable S₀] :
    @Continuous (ProbabilityMeasure (S → ℂ)) (ProbabilityMeasure (S₀ → ℂ))
      (weakFieldTopologicalSpace S) _ (subFieldProjMeasure S₀) :=
  weakFieldTopologicalSpace_continuous_map
    (continuous_subFieldProj S₀) (measurable_subFieldProj S₀)

lemma m2Set_chebyshev_tail_lt {S : Type*}
    {η : ProbabilityMeasure (S → ℂ)} {s₁ s₂ : S} {B δ ε : ℝ}
    (hB_nonneg : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε)
    (hmem : MemLp (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ)))
    (hleB : (eLpNorm (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ))).toReal ≤ B)
    (hB_lt : B < δ * Real.sqrt (ε / 2)) :
    (η : Measure (S → ℂ)).real {t : S → ℂ | δ < dist (t s₁) (t s₂)} < ε := by
  have hcheb := mul_meas_ge_le_pow_eLpNorm' (η : Measure (S → ℂ)) (p := 2)
    (by norm_num) (by norm_num) (f := fun t : S → ℂ ↦ t s₁ - t s₂) (ENNReal.ofReal δ)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, h2nat, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hcheb
  have hsub : {t : S → ℂ | δ < dist (t s₁) (t s₂)} ⊆
      {t : S → ℂ | ENNReal.ofReal δ ≤ ‖t s₁ - t s₂‖ₑ} := by
    intro t ht
    rw [mem_ofPred_eq, Complex.dist_eq] at ht
    rw [mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hnorm_le : eLpNorm (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ)) ≤
      ENNReal.ofReal B :=
    (ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_lt_top.ne hB_nonneg).mpr hleB
  have hmul_le : ENNReal.ofReal (δ ^ 2) *
      (η : Measure (S → ℂ)) {t : S → ℂ | δ < dist (t s₁) (t s₂)} ≤
      ENNReal.ofReal (B ^ 2) := by
    calc
      ENNReal.ofReal (δ ^ 2) * (η : Measure (S → ℂ)) {t : S → ℂ | δ < dist (t s₁) (t s₂)}
        ≤ ENNReal.ofReal δ ^ (2 : ℕ) *
            (η : Measure (S → ℂ)) {t : S → ℂ | ENNReal.ofReal δ ≤ ‖t s₁ - t s₂‖ₑ} := by
          rw [ENNReal.ofReal_pow hδ.le]
          exact mul_le_mul_right (measure_mono hsub) _
      _ ≤ eLpNorm (fun t : S → ℂ ↦ t s₁ - t s₂) 2 (η : Measure (S → ℂ)) ^ (2 : ℕ) := hcheb
      _ ≤ ENNReal.ofReal B ^ (2 : ℕ) := pow_le_pow_left' hnorm_le 2
      _ = ENNReal.ofReal (B ^ 2) := (ENNReal.ofReal_pow hB_nonneg 2).symm
  have hreal_mul : δ ^ 2 *
      (η : Measure (S → ℂ)).real {t : S → ℂ | δ < dist (t s₁) (t s₂)} ≤ B ^ 2 := by
    have h1 := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top).mpr hmul_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    exact h1
  have hB_sq_lt : B ^ 2 < δ ^ 2 * (ε / 2) := by
    calc
      B ^ 2 < (δ * Real.sqrt (ε / 2)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hB_nonneg, abs_of_pos (by positivity)]; exact hB_lt)
      _ = δ ^ 2 * (Real.sqrt (ε / 2) ^ 2) := by ring
      _ = δ ^ 2 * (ε / 2) := by rw [Real.sq_sqrt (by positivity)]
  have hreal_lt : (η : Measure (S → ℂ)).real {t : S → ℂ | δ < dist (t s₁) (t s₂)} < ε / 2 := by
    nlinarith [sq_pos_of_pos hδ]
  linarith

lemma m2Set_countable_isCompact_closure {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ} (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s)
    (D : Set S) [Countable D] :
    IsCompact (closure (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂)) := by
  classical
  by_cases hD_fin : Finite D
  · cases nonempty_fintype D
    refine isCompact_closure_of_isTightMeasureSet ?_
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let r : ℝ := ε.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
    let N : ℕ := Fintype.card D
    let R : D → ℝ := fun d ↦ (ℓ₁ d.1 + 1) * Real.sqrt ((N + 1 : ℝ) / r)
    have hR_pos : ∀ d : D, 0 < R d := fun d ↦ by
      have : 0 ≤ ℓ₁ d.1 := hℓ₁ d.1
      have : 0 < (N : ℝ) + 1 := by positivity
      positivity
    let K : Set (D → ℂ) := Set.pi Set.univ fun d : D ↦ Metric.closedBall (0 : ℂ) (R d)
    have hK_cpt : IsCompact K := isCompact_univ_pi fun d ↦ isCompact_closedBall (0 : ℂ) (R d)
    refine ⟨K, hK_cpt, ?_⟩
    rintro _ ⟨ν, ⟨η, hη, rfl⟩, rfl⟩
    have hcompl_sub : Kᶜ ⊆ ⋃ d : D, {u : D → ℂ | R d < ‖u d‖} := by
      intro u hu
      simp only [K, mem_compl_iff, Set.mem_pi, mem_univ, Metric.mem_closedBall, dist_zero_right,
        forall_true_left, not_forall, not_le] at hu
      obtain ⟨d, hd⟩ := hu
      exact mem_iUnion.mpr ⟨d, hd⟩
    have hd_le : ∀ d : D,
        ((subFieldProjMeasure D η : ProbabilityMeasure (D → ℂ)) : Measure (D → ℂ))
          {u : D → ℂ | R d < ‖u d‖} ≤ ENNReal.ofReal (r / (N + 1 : ℝ)) := by
      intro d
      have hcheb := mul_meas_ge_le_pow_eLpNorm' (η : Measure (S → ℂ)) (p := 2)
        (by norm_num) (by norm_num) (f := fun t : S → ℂ ↦ t d.1) (ENNReal.ofReal (R d))
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, h2nat, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hcheb
      have hpre_eq : subFieldProj D ⁻¹' {u : D → ℂ | R d < ‖u d‖} =
          {t : S → ℂ | R d < ‖t d.1‖} := rfl
      have hmeas_d : MeasurableSet {u : D → ℂ | R d < ‖u d‖} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply d))).measurableSet
      rw [subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable hmeas_d, hpre_eq]
      have hsub : {t : S → ℂ | R d < ‖t d.1‖} ⊆
          {t : S → ℂ | ENNReal.ofReal (R d) ≤ ‖t d.1‖ₑ} := by
        intro t ht
        rw [mem_ofPred_eq] at ht
        rw [mem_ofPred_eq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ht.le
      have hnorm_le : eLpNorm (fun t : S → ℂ ↦ t d.1) 2 (η : Measure (S → ℂ)) ≤
          ENNReal.ofReal (ℓ₁ d.1) :=
        (ENNReal.le_ofReal_iff_toReal_le (hη.1 d.1).1.eLpNorm_lt_top.ne (hℓ₁ d.1)).mpr (hη.1 d.1).2
      have hmul_le : ENNReal.ofReal ((R d) ^ 2) *
          (η : Measure (S → ℂ)) {t : S → ℂ | R d < ‖t d.1‖} ≤ ENNReal.ofReal ((ℓ₁ d.1) ^ 2) := by
        calc
          ENNReal.ofReal ((R d) ^ 2) * (η : Measure (S → ℂ)) {t : S → ℂ | R d < ‖t d.1‖}
            ≤ ENNReal.ofReal (R d) ^ (2 : ℕ) *
                (η : Measure (S → ℂ)) {t : S → ℂ | ENNReal.ofReal (R d) ≤ ‖t d.1‖ₑ} := by
              rw [ENNReal.ofReal_pow (hR_pos d).le]
              exact mul_le_mul_right (measure_mono hsub) _
          _ ≤ eLpNorm (fun t : S → ℂ ↦ t d.1) 2 (η : Measure (S → ℂ)) ^ (2 : ℕ) := hcheb
          _ ≤ ENNReal.ofReal (ℓ₁ d.1) ^ (2 : ℕ) := pow_le_pow_left' hnorm_le 2
          _ = ENNReal.ofReal ((ℓ₁ d.1) ^ 2) := (ENNReal.ofReal_pow (hℓ₁ d.1) 2).symm
      refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (div_nonneg hr_pos.le (by positivity))).mpr ?_
      have h1 := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        ENNReal.ofReal_ne_top).mpr hmul_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (sq_nonneg _)] at h1
      have hR_sq : (R d) ^ 2 = (ℓ₁ d.1 + 1) ^ 2 * ((N + 1 : ℝ) / r) := by
        dsimp only [R]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hℓ_le : (ℓ₁ d.1) ^ 2 ≤ (ℓ₁ d.1 + 1) ^ 2 := by
        nlinarith [hℓ₁ d.1]
      rw [hR_sq] at h1
      have h2' : ((ℓ₁ d.1 + 1) ^ 2 * ((N + 1 : ℝ) / r)) *
          (η : Measure (S → ℂ)).real {t : S → ℂ | R d < ‖t d.1‖} ≤
          ((ℓ₁ d.1 + 1) ^ 2 * ((N + 1 : ℝ) / r)) * (r / (N + 1 : ℝ)) := by
        have hr_eq : ((ℓ₁ d.1 + 1) ^ 2 * ((N + 1 : ℝ) / r)) * (r / (N + 1 : ℝ)) =
            (ℓ₁ d.1 + 1) ^ 2 := by field_simp
        rw [hr_eq]
        exact h1.trans hℓ_le
      exact le_of_mul_le_mul_left h2'
        (mul_pos (sq_pos_of_pos (by linarith [hℓ₁ d.1])) (div_pos (by positivity) hr_pos))
    have hsum_le : (∑' d : D, ENNReal.ofReal (r / (N + 1 : ℝ))) ≤ ε := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_toReal hε_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN : (Fintype.card D : ℝ) = (N : ℝ) := rfl
      rw [hN]
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hposN]
      nlinarith
    exact (measure_mono hcompl_sub).trans ((measure_iUnion_le _).trans
      ((tsum_le_tsum hd_le).trans hsum_le))
  · have : Infinite D := not_finite_iff_infinite.mp hD_fin
    let enc : Encodable D := Encodable.ofCountable D
    have : Infinite (Set.range enc.encode) :=
      Infinite.of_surjective (fun x : Set.range enc.encode ↦
        (Equiv.ofInjective enc.encode enc.encode_injective).symm x)
        (Equiv.ofInjective enc.encode enc.encode_injective).symm.surjective
    let instDenR : Denumerable (Set.range enc.encode) := Nat.Subtype.denumerable _
    let e : ℕ ≃ D :=
      instDenR.eqv.symm.trans (Equiv.ofInjective enc.encode enc.encode_injective).symm
    let fwd : (D → ℂ) → (ℕ → ℂ) := fun u n ↦ u (e n)
    have hfwd_cont : Continuous fwd := continuous_pi fun n ↦ continuous_apply (e n)
    let back : (ℕ → ℂ) → (D → ℂ) := fun v d ↦ v (e.symm d)
    have hback_cont : Continuous back := continuous_pi fun d ↦ continuous_apply (e.symm d)
    let ℳ_ℕ : Set (ProbabilityMeasure (ℕ → ℂ)) :=
      (fun ν : ProbabilityMeasure (D → ℂ) ↦ ν.map fwd) '' (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂)
    have hℳ_ℕ_cpt : IsCompact (closure ℳ_ℕ) := by
      refine isCompact_closure_of_finProj_isCompact fun l ↦ ?_
      refine isCompact_closure_of_isTightMeasureSet ?_
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      by_cases hε_top : ε = ⊤
      · subst hε_top
        exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
      let r : ℝ := ε.toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
      let R : Fin l → ℝ := fun i ↦ (ℓ₁ (e i.1).1 + 1) * Real.sqrt ((l + 1 : ℝ) / r)
      have hR_pos : ∀ i : Fin l, 0 < R i := fun i ↦ by
        have : 0 ≤ ℓ₁ (e i.1).1 := hℓ₁ (e i.1).1
        have : 0 < (l : ℝ) + 1 := by positivity
        positivity
      let Kl : Set (Fin l → ℂ) := Set.pi Set.univ fun i : Fin l ↦ Metric.closedBall (0 : ℂ) (R i)
      have hKl_cpt : IsCompact Kl := isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℂ) (R i)
      refine ⟨Kl, hKl_cpt, ?_⟩
      rintro _ ⟨μ_l, ⟨μ_ℕ, ⟨ν_D, ⟨η, hη, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hcompl_sub : Klᶜ ⊆ ⋃ i : Fin l, {v : Fin l → ℂ | R i < ‖v i‖} := by
        intro v hv
        simp only [Kl, mem_compl_iff, Set.mem_pi, mem_univ, Metric.mem_closedBall, dist_zero_right,
          forall_true_left, not_forall, not_le] at hv
        obtain ⟨i, hi⟩ := hv
        exact mem_iUnion.mpr ⟨i, hi⟩
      have hi_le : ∀ i : Fin l,
          ((finProjMeasure l ((subFieldProjMeasure D η).map fwd) :
            ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ))
            {v : Fin l → ℂ | R i < ‖v i‖} ≤ ENNReal.ofReal (r / (l + 1 : ℝ)) := by
        intro i
        have hcheb := mul_meas_ge_le_pow_eLpNorm' (η : Measure (S → ℂ)) (p := 2)
          (by norm_num) (by norm_num) (f := fun t : S → ℂ ↦ t (e i.1).1) (ENNReal.ofReal (R i))
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2, h2nat, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hcheb
        have hmeas_i : MeasurableSet {v : Fin l → ℂ | R i < ‖v i‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i))).measurableSet
        rw [finProjMeasure_def,
          ProbabilityMeasure.map_apply' _ (measurable_finProj l).aemeasurable hmeas_i,
          subFieldProjMeasure,
          ProbabilityMeasure.map_apply' _ hfwd_cont.aemeasurable (measurable_finProj l hmeas_i),
          ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable
            (hfwd_cont.measurable (measurable_finProj l hmeas_i))]
        have hpre_eq : subFieldProj D ⁻¹' (fwd ⁻¹' (finProj l ⁻¹' {v : Fin l → ℂ | R i < ‖v i‖})) =
            {t : S → ℂ | R i < ‖t (e i.1).1‖} := by
          ext t; simp [fwd, subFieldProj]
        rw [hpre_eq]
        have hsub : {t : S → ℂ | R i < ‖t (e i.1).1‖} ⊆
            {t : S → ℂ | ENNReal.ofReal (R i) ≤ ‖t (e i.1).1‖ₑ} := by
          intro t ht
          rw [mem_ofPred_eq] at ht
          rw [mem_ofPred_eq, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ht.le
        have hnorm_le : eLpNorm (fun t : S → ℂ ↦ t (e i.1).1) 2 (η : Measure (S → ℂ)) ≤
            ENNReal.ofReal (ℓ₁ (e i.1).1) :=
          (ENNReal.le_ofReal_iff_toReal_le (hη.1 (e i.1).1).1.eLpNorm_lt_top.ne
            (hℓ₁ (e i.1).1)).mpr (hη.1 (e i.1).1).2
        have hmul_le : ENNReal.ofReal ((R i) ^ 2) *
            (η : Measure (S → ℂ)) {t : S → ℂ | R i < ‖t (e i.1).1‖} ≤
            ENNReal.ofReal ((ℓ₁ (e i.1).1) ^ 2) := by
          calc
            ENNReal.ofReal ((R i) ^ 2) * (η : Measure (S → ℂ)) {t : S → ℂ | R i < ‖t (e i.1).1‖}
              ≤ ENNReal.ofReal (R i) ^ (2 : ℕ) *
                  (η : Measure (S → ℂ)) {t : S → ℂ | ENNReal.ofReal (R i) ≤ ‖t (e i.1).1‖ₑ} := by
                rw [ENNReal.ofReal_pow (hR_pos i).le]
                exact mul_le_mul_right (measure_mono hsub) _
            _ ≤ eLpNorm (fun t : S → ℂ ↦ t (e i.1).1) 2 (η : Measure (S → ℂ)) ^ (2 : ℕ) := hcheb
            _ ≤ ENNReal.ofReal (ℓ₁ (e i.1).1) ^ (2 : ℕ) := pow_le_pow_left' hnorm_le 2
            _ = ENNReal.ofReal ((ℓ₁ (e i.1).1) ^ 2) := (ENNReal.ofReal_pow (hℓ₁ _) 2).symm
        refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (div_nonneg hr_pos.le (by positivity))).mpr ?_
        have h1 := (ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ENNReal.ofReal_ne_top).mpr hmul_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
          ENNReal.toReal_ofReal (sq_nonneg _)] at h1
        have hR_sq : (R i) ^ 2 = (ℓ₁ (e i.1).1 + 1) ^ 2 * ((l + 1 : ℝ) / r) := by
          dsimp only [R]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hℓ_le : (ℓ₁ (e i.1).1) ^ 2 ≤ (ℓ₁ (e i.1).1 + 1) ^ 2 := by
          nlinarith [hℓ₁ (e i.1).1]
        rw [hR_sq] at h1
        have h2' : ((ℓ₁ (e i.1).1 + 1) ^ 2 * ((l + 1 : ℝ) / r)) *
            (η : Measure (S → ℂ)).real {t : S → ℂ | R i < ‖t (e i.1).1‖} ≤
            ((ℓ₁ (e i.1).1 + 1) ^ 2 * ((l + 1 : ℝ) / r)) * (r / (l + 1 : ℝ)) := by
          have hr_eq : ((ℓ₁ (e i.1).1 + 1) ^ 2 * ((l + 1 : ℝ) / r)) * (r / (l + 1 : ℝ)) =
              (ℓ₁ (e i.1).1 + 1) ^ 2 := by field_simp
          rw [hr_eq]
          exact h1.trans hℓ_le
        exact le_of_mul_le_mul_left h2'
          (mul_pos (sq_pos_of_pos (by linarith [hℓ₁ (e i.1).1])) (div_pos (by positivity) hr_pos))
      have hsum_le : (∑' i : Fin l, ENNReal.ofReal (r / (l + 1 : ℝ))) ≤ ε := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_toReal hε_top]
        refine ENNReal.ofReal_le_ofReal ?_
        have hposl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hposl]
        nlinarith
      exact (measure_mono hcompl_sub).trans ((measure_iUnion_le _).trans
        ((tsum_le_tsum hi_le).trans hsum_le))
    have hsub_back : subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂ ⊆
        (fun μ : ProbabilityMeasure (ℕ → ℂ) ↦ μ.map back) '' closure ℳ_ℕ := by
      rintro _ ⟨η, hη, rfl⟩
      refine ⟨(subFieldProjMeasure D η).map fwd,
        subset_closure ⟨subFieldProjMeasure D η, ⟨η, hη, rfl⟩, rfl⟩, ?_⟩
      apply ProbabilityMeasure.toMeasure_injective
      ext A hA
      rw [subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ hback_cont.measurable.aemeasurable hA,
        ProbabilityMeasure.map_apply' _ hfwd_cont.aemeasurable (hback_cont.measurable hA),
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable
          (hfwd_cont.measurable (hback_cont.measurable hA)),
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable hA]
      refine congrArg (fun E : Set (S → ℂ) ↦ (η : Measure (S → ℂ)) E) ?_
      ext t
      simp [subFieldProj, back, fwd]
      rfl
    have hcpt_im : IsCompact
        ((fun μ : ProbabilityMeasure (ℕ → ℂ) ↦ μ.map back) '' closure ℳ_ℕ) :=
      hℳ_ℕ_cpt.image (ProbabilityMeasure.continuous_map hback_cont)
    exact IsCompact.of_isClosed_subset hcpt_im isClosed_closure
      (hcpt_im.isClosed.closure_subset_iff.mpr hsub_back)

/-- **Proposition 4.3 (`prop:4.3`)**: Let $S_0 \subset S$ be a countable dense subset. The
coordinate projection $\mathbb{C}^S \to \mathbb{C}^{S_0}$ induces a topological embedding of
$\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ onto its image. -/
theorem prop4_3_isEmbedding {S : Type*} [MetricSpace S]
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s) (hℓ₂_nonneg : ∀ p : S × S, 0 ≤ ℓ₂ p)
    (hℓ₂_cont : Continuous ℓ₂) (hℓ₂_diag : ∀ s : S, ℓ₂ (s, s) = 0)
    {S₀ : Set S} [Countable S₀] (hS₀_dense : Dense S₀) :
    let _ : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
    Topology.IsEmbedding (fun η : M2Set ℓ₁ ℓ₂ ↦ subFieldProjMeasure S₀ η.1) := by
  intro _instTop
  classical
  have hS₀_cnt : S₀.Countable := Set.countable_coe_iff.mp ‹Countable S₀›
  have hpi_cont : Continuous (fun η : M2Set ℓ₁ ℓ₂ ↦ subFieldProjMeasure S₀ η.1) :=
    (continuous_subFieldProjMeasure S₀).comp continuous_subtype_val
  have hcoord_approx : ∀ (D : Set S) [Countable D] (_ : S₀ ⊆ D)
      (K_D : Set (ProbabilityMeasure (D → ℂ)))
      (_ : K_D ⊆ closure (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂))
      (d : D) {δ ε : ℝ}, 0 < δ → 0 < ε →
      ∃ s₀ ∈ ({x : D | x.1 ∈ S₀} : Set D), ∀ ν : K_D,
        (ν.1 : Measure (D → ℂ)).real {u : D → ℂ | δ < dist (u d) (u s₀)} < ε := by
    intro D _ hS₀D K_D hKD d δ ε hδ hε
    let target : ℝ := δ * Real.sqrt (ε / 4)
    have htarget_pos : 0 < target := mul_pos hδ (Real.sqrt_pos.mpr (by positivity))
    have hcont_at : ContinuousAt (fun s' : S ↦ ℓ₂ (d.1, s')) d.1 :=
      hℓ₂_cont.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hball_nhds : {s' : S | dist (ℓ₂ (d.1, s')) (ℓ₂ (d.1, d.1)) < target} ∈ 𝓝 d.1 :=
      hcont_at (Metric.ball_mem_nhds _ htarget_pos)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_nhds
    obtain ⟨s₀, hs₀_dist, hs₀_mem⟩ := Metric.dense_iff.mp hS₀_dense d.1 r hr_pos
    have hℓ₂_lt : ℓ₂ (d.1, s₀) < δ * Real.sqrt ((ε / 2) / 2) := by
      have h1 := hr_sub hs₀_dist
      simp only [mem_ofPred_eq, hℓ₂_diag d.1, Real.dist_eq, sub_zero,
        abs_of_nonneg (hℓ₂_nonneg _)] at h1
      have h_eq : (ε / 2) / 2 = ε / 4 := by ring
      rw [h_eq]
      exact h1
    let s₀D : D := ⟨s₀, hS₀D hs₀_mem⟩
    refine ⟨s₀D, hs₀_mem, fun ν ↦ ?_⟩
    have hopen : IsOpen {u : D → ℂ | δ < dist (u d) (u s₀D)} :=
      isOpen_lt continuous_const ((continuous_apply d).dist (continuous_apply s₀D))
    have hbase : ∀ μ ∈ subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂,
        (μ : Measure (D → ℂ)).real {u : D → ℂ | δ < dist (u d) (u s₀D)} ≤ ε / 2 := by
      rintro _ ⟨η, hη, rfl⟩
      have hmeas_open : MeasurableSet {u : D → ℂ | δ < dist (u d) (u s₀D)} :=
        hopen.measurableSet
      have hpre_eq : subFieldProj D ⁻¹' {u : D → ℂ | δ < dist (u d) (u s₀D)} =
          {t : S → ℂ | δ < dist (t d.1) (t s₀)} := rfl
      have hreal_eq :
          ((subFieldProjMeasure D η : ProbabilityMeasure (D → ℂ)) : Measure (D → ℂ)).real
            {u : D → ℂ | δ < dist (u d) (u s₀D)} =
          (η : Measure (S → ℂ)).real {t : S → ℂ | δ < dist (t d.1) (t s₀)} := by
        simp only [Measure.real, subFieldProjMeasure,
          ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable hmeas_open,
          hpre_eq]
      rw [hreal_eq]
      exact (m2Set_chebyshev_tail_lt (hℓ₂_nonneg _) hδ (half_pos hε)
        (hη.2 d.1 s₀).1 (hη.2 d.1 s₀).2 hℓ₂_lt).le
    have hlim : (ν.1 : Measure (D → ℂ)).real {u : D → ℂ | δ < dist (u d) (u s₀D)} ≤ ε / 2 := by
      by_contra! hgt
      let U_meas : Set (ProbabilityMeasure (D → ℂ)) :=
        {μ | ε / 2 < (μ : Measure (D → ℂ)).real {u : D → ℂ | δ < dist (u d) (u s₀D)}}
      have : Encodable D := Encodable.ofCountable D
      let psD : PseudoMetricSpace (D → ℂ) := PiCountable.metricSpace.toPseudoMetricSpace
      have hU_open : IsOpen U_meas := by
        rw [isOpen_iff_mem_nhds]
        intro μ hμ
        have hμ' : ENNReal.ofReal (ε / 2) <
            (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)]
          exact hμ
        have hpos : 0 < (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} -
            ENNReal.ofReal (ε / 2) := tsub_pos_of_lt hμ'
        have hnhds := @ProbabilityMeasure.toMeasure_add_pos_gt_mem_nhds (D → ℂ) psD _ _
          μ _ hopen _ hpos
        filter_upwards [hnhds] with κ hκ
        have h1 : (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} <
            (κ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
              ((μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} -
                ENNReal.ofReal (ε / 2)) := hκ
        have h2 : ENNReal.ofReal (ε / 2) <
            (κ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} := by
          have hadd : (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
              ENNReal.ofReal (ε / 2) <
              (κ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
                (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} := by
            calc
              (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
                  ENNReal.ofReal (ε / 2)
                < ((κ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
                    ((μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} -
                      ENNReal.ofReal (ε / 2))) + ENNReal.ofReal (ε / 2) :=
                  ENNReal.add_lt_add_right ENNReal.ofReal_ne_top h1
              _ = (κ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} +
                    (μ : Measure (D → ℂ)) {u : D → ℂ | δ < dist (u d) (u s₀D)} := by
                  rw [add_assoc, tsub_add_cancel_of_le hμ'.le]
          exact (ENNReal.add_lt_add_iff_right (measure_ne_top _ _)).mp
            (by simpa [add_comm (ENNReal.ofReal (ε / 2))] using hadd)
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp h2
      obtain ⟨μ, hμ_U, hμ_mem⟩ := mem_closure_iff.mp (hKD ν.2) U_meas hU_open hgt
      linarith [hbase μ hμ_mem, show ε / 2 < (μ : Measure (D → ℂ)).real
        {u : D → ℂ | δ < dist (u d) (u s₀D)} from hμ_U]
    linarith
  have hemb_D : ∀ (D : Set S) [Countable D] (hS₀D : S₀ ⊆ D)
      (K_D : Set (ProbabilityMeasure (D → ℂ))) (hKD_cpt : IsCompact K_D)
      (hKD_sub : K_D ⊆ closure (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂)),
      Topology.IsEmbedding
        (fun ν : K_D ↦ ν.1.map (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, hS₀D s.2⟩)) := by
    intro D _ hS₀D K_D hKD_cpt hKD_sub
    let encD : Encodable D := Encodable.ofCountable D
    by_cases hempD : IsEmpty D
    · have hsub_D : Subsingleton (D → ℂ) := ⟨fun u v ↦ funext fun d ↦ hempD.elim d⟩
      have hsub_KD : Subsingleton K_D := by
        refine ⟨fun a b ↦ Subtype.ext ?_⟩
        apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
        intro A _
        have hsubA : A = ∅ ∨ A = Set.univ := by
          by_cases hne : A.Nonempty
          · refine Or.inr (Set.eq_univ_of_forall fun u ↦ ?_)
            obtain ⟨u₀, hu₀⟩ := hne
            rwa [Subsingleton.elim u u₀]
          · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
        rcases hsubA with rfl | rfl <;> simp
      let projDS₀ : (D → ℂ) → (S₀ → ℂ) := fun u s ↦ u ⟨s.1, hS₀D s.2⟩
      have hproj_cont : Continuous projDS₀ :=
        continuous_pi fun s ↦ continuous_apply (⟨s.1, hS₀D s.2⟩ : D)
      have hcpt_KD : CompactSpace K_D := isCompact_iff_compactSpace.mp hKD_cpt
      have ht2_S₀ : T2Space (ProbabilityMeasure (S₀ → ℂ)) := inferInstance
      exact (((ProbabilityMeasure.continuous_map hproj_cont).comp
        continuous_subtype_val).isClosedEmbedding (fun a b _ ↦ Subsingleton.elim a b)).isEmbedding
    · rw [not_isEmpty_iff] at hempD
      obtain ⟨d₀⟩ := hempD
      have hneS : Nonempty S := ⟨d₀.1⟩
      obtain ⟨s_base, hs_base⟩ := hS₀_dense.nonempty
      let d_base : D := ⟨s_base, hS₀D hs_base⟩
      let fwd : (D → ℂ) → (ℕ → ℂ) := fun u n ↦ u ((encD.decode n).getD d_base)
      have hfwd_cont : Continuous fwd := by
        refine continuous_pi fun n ↦ ?_
        exact continuous_apply ((encD.decode n).getD d_base)
      let back : (ℕ → ℂ) → (D → ℂ) := fun v d ↦ v (encD.encode d)
      have hback_cont : Continuous back := continuous_pi fun d ↦ continuous_apply (encD.encode d)
      have hback_fwd : ∀ u : D → ℂ, back (fwd u) = u := by
        intro u; funext d; simp [back, fwd, encD.encodek]
      let K_ℕ : Set (ProbabilityMeasure (ℕ → ℂ)) :=
        (fun ν : ProbabilityMeasure (D → ℂ) ↦ ν.map fwd) '' K_D
      have hK_ℕ_cpt : IsCompact K_ℕ :=
        hKD_cpt.image (ProbabilityMeasure.continuous_map hfwd_cont)
      let S₀_ℕ : Set ℕ := encD.encode '' {d : D | d.1 ∈ S₀}
      have hcond_ℕ : HasUniformCoordApprox S₀_ℕ K_ℕ := by
        intro n δ ε hδ hε
        let dn : D := (encD.decode n).getD d_base
        obtain ⟨s₀D, hs₀D_mem, hs₀D_lt⟩ := hcoord_approx D hS₀D K_D hKD_sub dn hδ hε
        refine ⟨encD.encode s₀D, ⟨s₀D, hs₀D_mem, rfl⟩, ?_⟩
        rintro ⟨_, ν, hν_KD, rfl⟩
        have hpre : fwd ⁻¹' {v : ℕ → ℂ | δ < dist (v n) (v (encD.encode s₀D))} =
            {u : D → ℂ | δ < dist (u dn) (u s₀D)} := by
          ext u; simp [fwd, dn, encD.encodek]
        have hopen_n : IsOpen {v : ℕ → ℂ | δ < dist (v n) (v (encD.encode s₀D))} :=
          isOpen_lt continuous_const ((continuous_apply n).dist (continuous_apply _))
        rw [Measure.real,
          ProbabilityMeasure.map_apply' _ hfwd_cont.aemeasurable hopen_n.measurableSet, hpre]
        exact hs₀D_lt ⟨ν, hν_KD⟩
      have hemb_ℕ := prop2_5_isEmbedding hK_ℕ_cpt hcond_ℕ
      let toℕ : K_D → K_ℕ := fun ν ↦ ⟨ν.1.map fwd, ⟨ν.1, ν.2, rfl⟩⟩
      have htoℕ_emb : Topology.IsEmbedding toℕ := by
        have hcpt_KD : CompactSpace K_D := isCompact_iff_compactSpace.mp hKD_cpt
        have ht2_ℕ : T2Space (ProbabilityMeasure (ℕ → ℂ)) :=
          (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℕ → ℂ)).isEmbedding.t2Space
        have htoℕ_cont : Continuous toℕ :=
          ((ProbabilityMeasure.continuous_map hfwd_cont).comp continuous_subtype_val).subtype_mk _
        refine (htoℕ_cont.isClosedEmbedding ?_).isEmbedding
        intro ν₁ ν₂ h12
        have h12' : ν₁.1.map fwd = ν₂.1.map fwd := congrArg Subtype.val h12
        apply Subtype.ext
        have hmap_back : ∀ ν : ProbabilityMeasure (D → ℂ), (ν.map fwd).map back = ν := by
          intro ν
          ext A hA
          rw [ProbabilityMeasure.map_apply' _ hback_cont.measurable.aemeasurable hA,
            ProbabilityMeasure.map_apply' _ hfwd_cont.aemeasurable (hback_cont.measurable hA)]
          congr 1; ext u; simp [hback_fwd]
        rw [← hmap_back ν₁.1, ← hmap_back ν₂.1, h12']
      let proj_ℕ_S₀ : (S₀_ℕ → ℂ) → (S₀ → ℂ) :=
        fun w s ↦ w ⟨encD.encode ⟨s.1, hS₀D s.2⟩, ⟨⟨s.1, hS₀D s.2⟩, s.2, rfl⟩⟩
      have hproj_ℕ_S₀_cont : Continuous proj_ℕ_S₀ :=
        continuous_pi fun s ↦ continuous_apply _
      have hcomp_eq :
          (fun ν : K_D ↦ ν.1.map (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, hS₀D s.2⟩)) =
          (fun μ : ProbabilityMeasure (S₀_ℕ → ℂ) ↦ μ.map proj_ℕ_S₀) ∘
            (fun ξ : K_ℕ ↦ subCoordProjMeasure S₀_ℕ ξ.1) ∘ toℕ := by
        ext ν A hA
        dsimp only [Function.comp_apply, toℕ]
        rw [subCoordProjMeasure_def]
        have h1 : Measurable (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, hS₀D s.2⟩) :=
          (continuous_pi fun s : S₀ ↦ continuous_apply (⟨s.1, hS₀D s.2⟩ : D)).measurable
        rw [ProbabilityMeasure.map_apply' _ h1.aemeasurable hA,
          ProbabilityMeasure.map_apply' _ hproj_ℕ_S₀_cont.aemeasurable hA,
          ProbabilityMeasure.map_apply' _ (measurable_subCoordProj S₀_ℕ).aemeasurable
            (hproj_ℕ_S₀_cont.measurable hA),
          ProbabilityMeasure.map_apply' _ hfwd_cont.aemeasurable
            (measurable_subCoordProj S₀_ℕ (hproj_ℕ_S₀_cont.measurable hA))]
        congr 1; ext u; simp [proj_ℕ_S₀, fwd, encD.encodek]
      have h1_emb := hemb_ℕ.comp htoℕ_emb
      have h_inj_enc : Function.Injective (fun s : S₀ ↦
          (⟨encD.encode ⟨s.1, hS₀D s.2⟩, ⟨⟨s.1, hS₀D s.2⟩, s.2, rfl⟩⟩ : S₀_ℕ)) := by
        intro s₁ s₂ h
        have h1 : encD.encode (⟨s₁.1, hS₀D s₁.2⟩ : D) =
            encD.encode (⟨s₂.1, hS₀D s₂.2⟩ : D) := congrArg Subtype.val h
        have h2 : (⟨s₁.1, hS₀D s₁.2⟩ : D) = ⟨s₂.1, hS₀D s₂.2⟩ := encD.encode_injective h1
        exact Subtype.ext (congrArg (Subtype.val : D → S) h2)
      have h_surj_enc : Function.Surjective (fun s : S₀ ↦
          (⟨encD.encode ⟨s.1, hS₀D s.2⟩, ⟨⟨s.1, hS₀D s.2⟩, s.2, rfl⟩⟩ : S₀_ℕ)) := by
        rintro ⟨_, d, hdS₀, rfl⟩
        exact ⟨⟨d.1, hdS₀⟩, rfl⟩
      let eS₀ : S₀ ≃ S₀_ℕ := Equiv.ofBijective _ ⟨h_inj_enc, h_surj_enc⟩
      let inv_S₀_ℕ : (S₀ → ℂ) → (S₀_ℕ → ℂ) := fun z x ↦ z (eS₀.symm x)
      have hinv_cont : Continuous inv_S₀_ℕ := continuous_pi fun x ↦ continuous_apply (eS₀.symm x)
      have hpush_emb : Topology.IsEmbedding
          (fun μ : ProbabilityMeasure (S₀_ℕ → ℂ) ↦ μ.map proj_ℕ_S₀) := by
        refine Topology.IsEmbedding.of_leftInverse
          (fun μ : ProbabilityMeasure (S₀_ℕ → ℂ) ↦ ?_)
          (ProbabilityMeasure.continuous_map hinv_cont)
          (ProbabilityMeasure.continuous_map hproj_ℕ_S₀_cont)
        ext A hA
        rw [ProbabilityMeasure.map_apply' _ hinv_cont.measurable.aemeasurable hA,
          ProbabilityMeasure.map_apply' _ hproj_ℕ_S₀_cont.measurable.aemeasurable
            (hinv_cont.measurable hA)]
        congr 1; ext w
        suffices inv_S₀_ℕ (proj_ℕ_S₀ w) = w by simp [this]
        funext x
        have hx : eS₀ (eS₀.symm x) = x := eS₀.apply_symm_apply x
        exact congrArg w hx
      rw [hcomp_eq]
      exact hpush_emb.comp h1_emb
  refine Topology.IsEmbedding.mk ?_ ?_
  · rw [isInducing_iff_nhds]
    intro η₀
    refine le_antisymm (hpi_cont.continuousAt.tendsto.le_comap) ?_
    intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    obtain ⟨W_pm, hW_nhds, hW_sub⟩ := hU
    let gR : ProbabilityMeasure (S → ℂ) → (((S → ℂ) →ᵇ ℝ) → ℝ) :=
      fun P f ↦ ∫ t, f t ∂(P : Measure (S → ℂ))
    have hW_ind : W_pm ∈ @nhds _ (TopologicalSpace.induced gR Pi.topologicalSpace) η₀.1 := hW_nhds
    rw [nhds_induced, nhds_pi, Filter.mem_comap] at hW_ind
    obtain ⟨S_pi, hS_pi_nhds, hS_pi_sub⟩ := hW_ind
    rw [Filter.mem_pi'] at hS_pi_nhds
    obtain ⟨I, O, hO_nhds, hIO_sub⟩ := hS_pi_nhds
    have hrad : ∀ f ∈ I, ∃ r : ℝ, 0 < r ∧ Metric.ball (gR η₀.1 f) r ⊆ O f := fun f hf ↦
      Metric.nhds_basis_ball.mem_iff.mp (hO_nhds f)
    choose r hr_pos hr_sub using hrad
    have hsupp_ex : ∀ f ∈ I, ∃ C : Set S, C.Countable ∧
        ∀ t₁ t₂ : S → ℂ, (∀ s ∈ C, t₁ s = t₂ s) →
          (f t₁ : ℂ) = (f t₂ : ℂ) := by
      intro f _
      exact bockstein_countable_support (Complex.continuous_ofReal.comp f.continuous)
    choose C hC_cnt hC_supp using hsupp_ex
    let D : Set S := S₀ ∪ ⋃ (f : (S → ℂ) →ᵇ ℝ) (hf : f ∈ I), C f hf
    have hD_cnt : D.Countable :=
      hS₀_cnt.union (I.countable_toSet.biUnion fun f hf ↦ hC_cnt f hf)
    have : Countable D := hD_cnt.to_subtype
    let K_D : Set (ProbabilityMeasure (D → ℂ)) :=
      closure (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂)
    have hKD_cpt : IsCompact K_D := m2Set_countable_isCompact_closure hℓ₁ D
    have hemb := hemb_D D Set.subset_union_left K_D hKD_cpt Subset.rfl
    let ext0 : (D → ℂ) → (S → ℂ) := fun u s ↦ if hs : s ∈ D then u ⟨s, hs⟩ else 0
    have hext0_cont : Continuous ext0 := by
      refine continuous_pi fun s ↦ ?_
      by_cases hs : s ∈ D
      · have heq' : (fun u : D → ℂ ↦ ext0 u s) = fun u : D → ℂ ↦ u ⟨s, hs⟩ := by
          funext u; simp [ext0, hs]
        rw [heq']; exact continuous_apply (⟨s, hs⟩ : D)
      · have heq' : (fun u : D → ℂ ↦ ext0 u s) = fun _ : D → ℂ ↦ 0 := by
          funext u; simp [ext0, hs]
        rw [heq']; exact continuous_const
    let fD : ((S → ℂ) →ᵇ ℝ) → ((D → ℂ) →ᵇ ℝ) := fun f ↦
      f.compContinuous ⟨ext0, hext0_cont⟩
    have hf_eq_fD : ∀ (f : (S → ℂ) →ᵇ ℝ) (hf : f ∈ I) (t : S → ℂ),
        f t = fD f (subFieldProj D t) := by
      intro f hf t
      apply Complex.ofReal_injective
      exact hC_supp f hf t (ext0 (subFieldProj D t)) fun s hs ↦ by
        have hsD : s ∈ D := Or.inr (Set.mem_iUnion₂.mpr ⟨f, hf, hs⟩)
        simp [ext0, subFieldProj, hsD]
    have hgR_eq : ∀ (f : (S → ℂ) →ᵇ ℝ) (hf : f ∈ I) (η : M2Set ℓ₁ ℓ₂),
        gR η.1 f =
          ∫ u, fD f u ∂((subFieldProjMeasure D η.1 : ProbabilityMeasure (D → ℂ)) :
            Measure (D → ℂ)) := by
      intro f hf η
      dsimp only [gR]
      rw [subFieldProjMeasure, ProbabilityMeasure.toMeasure_map,
        integral_map (measurable_subFieldProj D).aemeasurable
          (fD f).continuous.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (hf_eq_fD f hf))
    let r' : ((S → ℂ) →ᵇ ℝ) → ℝ := fun f ↦ if hf : f ∈ I then r f hf else 1
    have hr'_eq : ∀ f (hf : f ∈ I), r' f = r f hf := fun f hf ↦ by simp [r', hf]
    let ν₀ : K_D := ⟨subFieldProjMeasure D η₀.1, subset_closure ⟨η₀.1, η₀.2, rfl⟩⟩
    let W_KD : Set K_D := ⋂ f ∈ I,
      {ν : K_D | |∫ u, fD f u ∂(ν.1 : Measure (D → ℂ)) -
        ∫ u, fD f u ∂(ν₀.1 : Measure (D → ℂ))| < r' f}
    have hW_KD_open : IsOpen W_KD := by
      refine isOpen_biInter_finset fun f hf ↦ ?_
      have hcont_f : Continuous (fun ν : K_D ↦ ∫ u, fD f u ∂(ν.1 : Measure (D → ℂ))) :=
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (fD f)).comp
          continuous_subtype_val
      exact isOpen_lt ((hcont_f.sub continuous_const).norm) continuous_const
    have hν₀_mem : ν₀ ∈ W_KD := by
      simp only [W_KD, mem_iInter, mem_ofPred_eq, sub_self, abs_zero]
      intro f hf
      rw [hr'_eq f hf]
      exact hr_pos f hf
    have hW_KD_nhds : W_KD ∈ 𝓝 ν₀ := hW_KD_open.mem_nhds hν₀_mem
    rw [hemb.isInducing.nhds_eq_comap, Filter.mem_comap] at hW_KD_nhds
    obtain ⟨V_pm, hV_nhds, hV_sub⟩ := hW_KD_nhds
    let proj_DS₀ : K_D → ProbabilityMeasure (S₀ → ℂ) :=
      fun ν ↦ ν.1.map (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, Set.subset_union_left s.2⟩)
    have hproj_eq_sub : ∀ η : M2Set ℓ₁ ℓ₂,
        proj_DS₀ ⟨subFieldProjMeasure D η.1, subset_closure ⟨η.1, η.2, rfl⟩⟩ =
          subFieldProjMeasure S₀ η.1 := by
      intro η
      ext A hA
      dsimp only [proj_DS₀]
      have h1 : Measurable (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, Set.subset_union_left s.2⟩) :=
        (continuous_pi fun s : S₀ ↦
          continuous_apply (⟨s.1, Set.subset_union_left s.2⟩ : D)).measurable
      rw [ProbabilityMeasure.map_apply' _ h1.aemeasurable hA,
        subFieldProjMeasure, subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable (h1 hA),
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj S₀).aemeasurable hA]
      rfl
    have hV_nhds' : V_pm ∈ 𝓝 (subFieldProjMeasure S₀ η₀.1) := by
      change V_pm ∈ 𝓝
        (proj_DS₀ ⟨subFieldProjMeasure D η₀.1, subset_closure ⟨η₀.1, η₀.2, rfl⟩⟩) at hV_nhds
      rwa [hproj_eq_sub η₀] at hV_nhds
    rw [Filter.mem_comap]
    refine ⟨V_pm, hV_nhds', fun η hηV ↦ hW_sub (hS_pi_sub (hIO_sub ?_))⟩
    intro f hf
    have hν_mem : (⟨subFieldProjMeasure D η.1, subset_closure ⟨η.1, η.2, rfl⟩⟩ : K_D) ∈ W_KD := by
      apply hV_sub
      change proj_DS₀ ⟨subFieldProjMeasure D η.1, subset_closure ⟨η.1, η.2, rfl⟩⟩ ∈ V_pm
      rw [hproj_eq_sub η]
      exact hηV
    simp only [W_KD, mem_iInter, mem_ofPred_eq] at hν_mem
    have hdist_lt : dist (gR η.1 f) (gR η₀.1 f) < r f hf := by
      rw [Real.dist_eq, hgR_eq f hf η, hgR_eq f hf η₀, ← hr'_eq f hf]
      exact hν_mem f hf
    exact hr_sub f hf hdist_lt
  · intro η₁ η₂ heq
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    let Rect : Set (Set (S → ℂ)) :=
      {E | ∃ (F : Finset S) (A : F → Set ℂ),
        (∀ i : F, MeasurableSet (A i)) ∧
        E = {t : S → ℂ | ∀ i : F, t i.1 ∈ A i}}
    have hgen : (inferInstance : MeasurableSpace (S → ℂ)) =
        MeasurableSpace.generateFrom Rect := by
      refine le_antisymm ?_ ?_
      · rw [MeasurableSpace.pi_eq_generateFrom_projections]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨s, U, hU, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨{s}, fun _ ↦ U, fun _ ↦ hU, ?_⟩
        ext t
        simp [Function.eval]
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨F, A, hA, rfl⟩
        have heqE : {t : S → ℂ | ∀ i : F, t i.1 ∈ A i} =
            ⋂ i : F, (fun t : S → ℂ ↦ t i.1) ⁻¹' (A i) := by
          ext t; simp
        rw [heqE]
        exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 (hA i)
    have hpi_sys : IsPiSystem Rect := by
      rintro _ ⟨F₁, A₁, hA₁, rfl⟩ _ ⟨F₂, A₂, hA₂, rfl⟩ _
      let F : Finset S := F₁ ∪ F₂
      let A : F → Set ℂ := fun k ↦
        (if h₁ : k.1 ∈ F₁ then A₁ ⟨k.1, h₁⟩ else Set.univ) ∩
          (if h₂ : k.1 ∈ F₂ then A₂ ⟨k.1, h₂⟩ else Set.univ)
      refine ⟨F, A, fun k ↦ ?_, ?_⟩
      · refine MeasurableSet.inter ?_ ?_
        · split_ifs with h₁
          · exact hA₁ _
          · exact MeasurableSet.univ
        · split_ifs with h₂
          · exact hA₂ _
          · exact MeasurableSet.univ
      · ext t
        simp only [mem_inter_iff, mem_ofPred_eq, A]
        constructor
        · rintro ⟨h1, h2⟩ k
          refine ⟨?_, ?_⟩
          · split_ifs with hk1
            · exact h1 ⟨k.1, hk1⟩
            · trivial
          · split_ifs with hk2
            · exact h2 ⟨k.1, hk2⟩
            · trivial
        · intro h
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have hk := (h ⟨i.1, Finset.mem_union_left _ i.2⟩).1
            simpa [i.2] using hk
          · have hk := (h ⟨j.1, Finset.mem_union_right _ j.2⟩).2
            simpa [j.2] using hk
    refine MeasureTheory.ext_of_generate_finite Rect hgen hpi_sys (fun E hE ↦ ?_) (by simp)
    rcases hE with ⟨F, A, hA, rfl⟩
    let D : Set S := S₀ ∪ (F : Set S)
    have hD_cnt : D.Countable := hS₀_cnt.union F.countable_toSet
    have : Countable D := hD_cnt.to_subtype
    let K_D : Set (ProbabilityMeasure (D → ℂ)) :=
      closure (subFieldProjMeasure D '' M2Set ℓ₁ ℓ₂)
    have hKD_cpt : IsCompact K_D := m2Set_countable_isCompact_closure hℓ₁ D
    have hemb := hemb_D D Set.subset_union_left K_D hKD_cpt Subset.rfl
    have h1_mem : subFieldProjMeasure D η₁.1 ∈ K_D := subset_closure ⟨η₁.1, η₁.2, rfl⟩
    have h2_mem : subFieldProjMeasure D η₂.1 ∈ K_D := subset_closure ⟨η₂.1, η₂.2, rfl⟩
    have hproj_eq :
        (⟨subFieldProjMeasure D η₁.1, h1_mem⟩ : K_D).1.map
          (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, Set.subset_union_left s.2⟩) =
        (⟨subFieldProjMeasure D η₂.1, h2_mem⟩ : K_D).1.map
          (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, Set.subset_union_left s.2⟩) := by
      ext B hB
      have h1 : Measurable (fun u : D → ℂ ↦ fun s : S₀ ↦ u ⟨s.1, Set.subset_union_left s.2⟩) :=
        (continuous_pi fun s : S₀ ↦
          continuous_apply (⟨s.1, Set.subset_union_left s.2⟩ : D)).measurable
      dsimp only
      rw [ProbabilityMeasure.map_apply' _ h1.aemeasurable hB,
        ProbabilityMeasure.map_apply' _ h1.aemeasurable hB,
        subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable (h1 hB),
        subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable (h1 hB)]
      have hB_eq := congrArg (fun μ : ProbabilityMeasure (S₀ → ℂ) ↦ (μ : Measure (S₀ → ℂ)) B) heq
      dsimp only at hB_eq
      rw [subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj S₀).aemeasurable hB,
        subFieldProjMeasure,
        ProbabilityMeasure.map_apply' _ (measurable_subFieldProj S₀).aemeasurable hB] at hB_eq
      exact hB_eq
    have hD_eq : subFieldProjMeasure D η₁.1 = subFieldProjMeasure D η₂.1 :=
      congrArg Subtype.val (hemb.injective hproj_eq)
    let ED : Set (D → ℂ) := {u : D → ℂ | ∀ i : F, u ⟨i.1, Or.inr i.2⟩ ∈ A i}
    have hED_meas : MeasurableSet ED := by
      have heqED : ED = ⋂ i : F, (fun u : D → ℂ ↦ u ⟨i.1, Or.inr i.2⟩) ⁻¹' (A i) := by
        ext u; simp [ED]
      rw [heqED]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply _ (hA i)
    have hpre_eq : subFieldProj D ⁻¹' ED = {t : S → ℂ | ∀ i : F, t i.1 ∈ A i} := rfl
    have hED_eq := congrArg (fun μ : ProbabilityMeasure (D → ℂ) ↦ (μ : Measure (D → ℂ)) ED) hD_eq
    rw [subFieldProjMeasure,
      ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable hED_meas,
      subFieldProjMeasure,
      ProbabilityMeasure.map_apply' _ (measurable_subFieldProj D).aemeasurable hED_meas,
      hpre_eq] at hED_eq
    exact hED_eq

end Papers.arxiv_2512_24441
