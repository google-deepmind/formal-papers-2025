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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Basic Spaces, Pushforwards, and Metrics for Borel Transformations of Random Fields

Foundational definitions and topological-metric structures for Bufetov's paper
*Uniform Continuity in Distribution for Borel Transformations of Random Fields*
(`arXiv:2512.24441`, Sections 1–2).

## Main declarations

* `Papers.«arxiv-2512.24441».seqComplexDist`: the Fréchet-type product distance on `ℕ → ℂ`
  inducing the Tychonoff product topology and uniformity.
* `Papers.«arxiv-2512.24441».BorelKernelMap`: the space $\mathscr{B}(\mathfrak{N} \times V, Y)$
  of Borel measurable kernels $g : \mathfrak{N} \times V \to Y$.
* `Papers.«arxiv-2512.24441».pushforwardMap`: the induced pushforward map
  $g_* : \mathfrak{N} \to \mathfrak{M}_1(Y)$ given by $g_* \eta = (g(\eta, \cdot))_* \eta$.
* `Papers.«arxiv-2512.24441».probDist`, `Papers.«arxiv-2512.24441».kyFanDist`, and
  `Papers.«arxiv-2512.24441».probNbhd`: the semimetric/metric and subbasis neighborhoods
  generating the topology $\mathfrak{T}_{\mathrm{prob}}$ of uniform convergence in probability on
  $\mathscr{B}(\mathfrak{N} \times V, Y)$.
* `Papers.«arxiv-2512.24441».BorelMeasureMap`, `Papers.«arxiv-2512.24441».chebyshevLPDist`,
  `Papers.«arxiv-2512.24441».levyProkhorovDist_prob_nonneg`,
  `Papers.«arxiv-2512.24441».BorelTargetMeasureMap`, and
  `Papers.«arxiv-2512.24441».BorelTargetKernelMap`: Borel measure-valued maps with the
  Tchebycheff Lévy–Prokhorov uniform metric and target-constrained subspaces.

## Source correspondence

* Section 1 (`eq:g`, `eq:pushforward-def`, `eq:pushforward`, `eq:phi`, lines 94–176)
* Section 2 (`seqComplexDist`, lines 186–196)

## Formalization notes

See `README.md#formalization-notes` regarding Proposition 2.1 (`prop:2.1`) and the
$2$-relaxed triangle inequality of the series distance `probDist` on line 156.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

/-! ### Auxiliary bounded-ratio and geometric-series inequalities -/

/-- The concave increasing function `u ↦ u / (1 + u)` on `[0, ∞)`. -/
@[expose]
noncomputable def ratioOneAdd (u : ℝ) : ℝ := u / (1 + u)

lemma ratioOneAdd_def (u : ℝ) : ratioOneAdd u = u / (1 + u) := by rfl

lemma ratioOneAdd_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ratioOneAdd u := by
  unfold ratioOneAdd
  positivity

lemma ratioOneAdd_le_one {u : ℝ} (hu : 0 ≤ u) : ratioOneAdd u ≤ 1 := by
  unfold ratioOneAdd
  rw [div_le_one (by linarith)]
  linarith

lemma ratioOneAdd_le_self {u : ℝ} (hu : 0 ≤ u) : ratioOneAdd u ≤ u := by
  unfold ratioOneAdd
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma ratioOneAdd_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ratioOneAdd u ≤ ratioOneAdd v := by
  unfold ratioOneAdd
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma ratioOneAdd_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ratioOneAdd (u + v) ≤ ratioOneAdd u + ratioOneAdd v := by
  unfold ratioOneAdd
  have h1 : (u + v) / (1 + (u + v)) = u / (1 + u + v) + v / (1 + u + v) := by
    rw [← add_div]
    ring_nf
  rw [h1]
  have hu' : u / (1 + u + v) ≤ u / (1 + u) :=
    div_le_div_of_nonneg_left hu (by linarith) (by linarith)
  have hv' : v / (1 + u + v) ≤ v / (1 + v) :=
    div_le_div_of_nonneg_left hv (by linarith) (by linarith)
  linarith

lemma summable_half_pow_succ : Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1)) := by
  have h : Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ l) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (2 : ℝ)⁻¹

lemma tsum_half_pow_succ : ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) = 1 := by
  have h : ∑' l : ℕ, (2 : ℝ)⁻¹ ^ l = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h' : ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) = (2 : ℝ)⁻¹ * ∑' l : ℕ, (2 : ℝ)⁻¹ ^ l := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [h', h]
  norm_num

/-! ### Fréchet-type product distance on `ℕ → ℂ` -/

/-- The Fréchet-type metric on `ℕ → ℂ` defined by
`d(t₁, t₂) = ∑' l : ℕ, 2⁻¹ ^ (l + 1) * (‖t₁ l - t₂ l‖ / (1 + ‖t₁ l - t₂ l‖))`. -/
noncomputable def seqComplexDist (t₁ t₂ : ℕ → ℂ) : ℝ :=
  ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖

lemma seqComplexDist_def (t₁ t₂ : ℕ → ℂ) :
    seqComplexDist t₁ t₂ = ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ := by rfl

lemma seqComplexDist_term_nonneg (t₁ t₂ : ℕ → ℂ) (l : ℕ) :
    0 ≤ (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ :=
  mul_nonneg (by positivity) (ratioOneAdd_nonneg (norm_nonneg _))

lemma seqComplexDist_term_le_pow (t₁ t₂ : ℕ → ℂ) (l : ℕ) :
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ ≤ (2 : ℝ)⁻¹ ^ (l + 1) := by
  calc
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖
      ≤ (2 : ℝ)⁻¹ ^ (l + 1) * 1 :=
        mul_le_mul_of_nonneg_left (ratioOneAdd_le_one (norm_nonneg _)) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (l + 1) := mul_one _

lemma seqComplexDist_summable (t₁ t₂ : ℕ → ℂ) :
    Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖) :=
  Summable.of_nonneg_of_le (seqComplexDist_term_nonneg t₁ t₂)
    (seqComplexDist_term_le_pow t₁ t₂) summable_half_pow_succ

lemma seqComplexDist_nonneg (t₁ t₂ : ℕ → ℂ) : 0 ≤ seqComplexDist t₁ t₂ :=
  tsum_nonneg (seqComplexDist_term_nonneg t₁ t₂)

lemma seqComplexDist_le_one (t₁ t₂ : ℕ → ℂ) : seqComplexDist t₁ t₂ ≤ 1 := by
  calc
    seqComplexDist t₁ t₂ ≤ ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) :=
      (seqComplexDist_summable t₁ t₂).tsum_le_tsum
        (seqComplexDist_term_le_pow t₁ t₂) summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

@[simp]
lemma seqComplexDist_self (t : ℕ → ℂ) : seqComplexDist t t = 0 := by
  simp [seqComplexDist, ratioOneAdd]

lemma seqComplexDist_comm (t₁ t₂ : ℕ → ℂ) :
    seqComplexDist t₁ t₂ = seqComplexDist t₂ t₁ := by
  simp only [seqComplexDist, norm_sub_rev]

lemma seqComplexDist_triangle (t₁ t₂ t₃ : ℕ → ℂ) :
    seqComplexDist t₁ t₃ ≤ seqComplexDist t₁ t₂ + seqComplexDist t₂ t₃ := by
  unfold seqComplexDist
  rw [← (seqComplexDist_summable t₁ t₂).tsum_add (seqComplexDist_summable t₂ t₃)]
  refine (seqComplexDist_summable t₁ t₃).tsum_le_tsum (fun l ↦ ?_)
    ((seqComplexDist_summable t₁ t₂).add (seqComplexDist_summable t₂ t₃))
  have hnorm : ‖t₁ l - t₃ l‖ ≤ ‖t₁ l - t₂ l‖ + ‖t₂ l - t₃ l‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hr : ratioOneAdd ‖t₁ l - t₃ l‖ ≤
      ratioOneAdd ‖t₁ l - t₂ l‖ + ratioOneAdd ‖t₂ l - t₃ l‖ :=
    (ratioOneAdd_mono (norm_nonneg _) hnorm).trans
      (ratioOneAdd_add_le (norm_nonneg _) (norm_nonneg _))
  calc
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₃ l‖
      ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (ratioOneAdd ‖t₁ l - t₂ l‖ + ratioOneAdd ‖t₂ l - t₃ l‖) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ +
          (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₂ l - t₃ l‖ := by ring

lemma eq_of_seqComplexDist_eq_zero {t₁ t₂ : ℕ → ℂ} (h : seqComplexDist t₁ t₂ = 0) :
    t₁ = t₂ := by
  ext l
  have hle : (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ ≤ 0 :=
    ((seqComplexDist_summable t₁ t₂).le_tsum l
      (fun k _ ↦ seqComplexDist_term_nonneg t₁ t₂ k)).trans_eq h
  have hterm : (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ = 0 :=
    le_antisymm hle (seqComplexDist_term_nonneg t₁ t₂ l)
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (l + 1) := by positivity
  have hrat : ratioOneAdd ‖t₁ l - t₂ l‖ = 0 := (mul_eq_zero.mp hterm).resolve_left hpos.ne'
  unfold ratioOneAdd at hrat
  have hden : (0 : ℝ) < 1 + ‖t₁ l - t₂ l‖ := by linarith [norm_nonneg (t₁ l - t₂ l)]
  have hn : ‖t₁ l - t₂ l‖ = 0 := (div_eq_zero_iff.mp hrat).resolve_right hden.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma seqComplexDist_coord_bound {t₁ t₂ : ℕ → ℂ} (l : ℕ) :
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ ≤ seqComplexDist t₁ t₂ :=
  (seqComplexDist_summable t₁ t₂).le_tsum l (fun k _ ↦ seqComplexDist_term_nonneg t₁ t₂ k)

lemma seqComplexDist_uniformity_eq_pi (M : PseudoMetricSpace (ℕ → ℂ))
    (hdist : ∀ t₁ t₂, @dist (ℕ → ℂ) M.toDist t₁ t₂ = seqComplexDist t₁ t₂) :
    M.toUniformSpace = Pi.uniformSpace (fun _ : ℕ ↦ ℂ) := by
  refine UniformSpace.ext ?_
  rw [Pi.uniformity]
  refine le_antisymm ?_ ?_
  · rw [le_iInf_iff]
    intro l
    rw [← Filter.map_le_iff_le_comap]
    rw [Filter.HasBasis.le_basis_iff ((@Metric.uniformity_basis_dist _ M).map _)
      (Metric.uniformity_basis_dist (α := ℂ))]
    intro ε hε
    let δ0 : ℝ := min (ε / (1 + ε)) (1 / 2)
    have hδ0_pos : 0 < δ0 := lt_min (div_pos hε (by linarith)) (by norm_num)
    refine ⟨(2 : ℝ)⁻¹ ^ (l + 1) * δ0, mul_pos (by positivity) hδ0_pos, ?_⟩
    rintro _ ⟨⟨t₁, t₂⟩, ht, rfl⟩
    simp only [mem_ofPred_eq] at ht ⊢
    rw [hdist] at ht
    have h1 : (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ <
        (2 : ℝ)⁻¹ ^ (l + 1) * δ0 :=
      (seqComplexDist_coord_bound l).trans_lt ht
    have h2 : ratioOneAdd ‖t₁ l - t₂ l‖ < δ0 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h3 : ratioOneAdd ‖t₁ l - t₂ l‖ < ε / (1 + ε) := h2.trans_le (min_le_left _ _)
    unfold ratioOneAdd at h3
    rw [div_lt_div_iff₀ (by linarith [norm_nonneg (t₁ l - t₂ l)]) (by linarith)] at h3
    rw [dist_eq_norm]
    nlinarith
  · rw [(@Metric.uniformity_basis_dist _ M).ge_iff]
    intro ε hε
    obtain ⟨L, hL⟩ : ∃ L : ℕ, (2 : ℝ)⁻¹ ^ L < ε / 2 :=
      exists_pow_lt_of_lt_one (by linarith) (by norm_num)
    let η : ℝ := ε / (2 * (L + 1 : ℝ))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    let S : Set ((ℕ → ℂ) × (ℕ → ℂ)) :=
      ⋂ l ∈ Finset.range L, {p | dist (p.1 l) (p.2 l) < η}
    have hS_mem : S ∈ ⨅ l : ℕ,
        Filter.comap (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ (p.1 l, p.2 l)) (uniformity ℂ) := by
      refine (Filter.biInter_finset_mem (Finset.range L)).mpr fun l _ ↦ ?_
      refine Filter.mem_iInf_of_mem l ?_
      exact Filter.mem_comap.mpr ⟨{q : ℂ × ℂ | dist q.1 q.2 < η},
        Metric.dist_mem_uniformity hη_pos, Subset.rfl⟩
    refine Filter.mem_of_superset hS_mem ?_
    rintro ⟨t₁, t₂⟩ ht
    simp only [mem_ofPred_eq, hdist]
    simp only [S, mem_iInter, Finset.mem_range, mem_ofPred_eq, dist_eq_norm] at ht
    have hsplit := (seqComplexDist_summable t₁ t₂).sum_add_tsum_nat_add L
    unfold seqComplexDist
    rw [← hsplit]
    have hhead : ∑ l ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖ ≤
        ∑ _l ∈ Finset.range L, η := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      calc
        (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖t₁ l - t₂ l‖
          ≤ 1 * ‖t₁ l - t₂ l‖ :=
            mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
              (ratioOneAdd_le_self (norm_nonneg _))
              (ratioOneAdd_nonneg (norm_nonneg _)) zero_le_one
        _ = ‖t₁ l - t₂ l‖ := one_mul _
        _ ≤ η := (ht l (Finset.mem_range.mp hl)).le
    have hhead' : ∑ _l ∈ Finset.range L, η < ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (L : ℝ) * (ε / (2 * (L + 1 : ℝ))) < (L + 1 : ℝ) * (ε / (2 * (L + 1 : ℝ))) :=
          mul_lt_mul_of_pos_right (by linarith) hη_pos
        _ = ε / 2 := by field_simp
    have htail :
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) * ratioOneAdd ‖t₁ (k + L) - t₂ (k + L)‖ ≤
        (2 : ℝ)⁻¹ ^ L := by
      have hs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1)) :=
        summable_half_pow_succ.mul_left _
      have hterm : ∀ k : ℕ,
          (2 : ℝ)⁻¹ ^ (k + L + 1) * ratioOneAdd ‖t₁ (k + L) - t₂ (k + L)‖ ≤
            (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
        intro k
        have hpow : (2 : ℝ)⁻¹ ^ (k + L + 1) = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [← pow_add]; ring_nf
        rw [hpow]
        calc
          (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) * ratioOneAdd ‖t₁ (k + L) - t₂ (k + L)‖
            ≤ (2 : ℝ)⁻¹ ^ L * ((2 : ℝ)⁻¹ ^ (k + 1) * 1) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (ratioOneAdd_le_one (norm_nonneg _)) (by positivity))
                (by positivity)
          _ = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by ring
      calc
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) * ratioOneAdd ‖t₁ (k + L) - t₂ (k + L)‖
          ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) :=
            ((seqComplexDist_summable t₁ t₂).comp_injective
              (add_left_injective L)).tsum_le_tsum hterm hs
        _ = (2 : ℝ)⁻¹ ^ L * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := tsum_mul_left
        _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_half_pow_succ, mul_one]
    linarith [hhead.trans_lt hhead', htail.trans_lt hL]

/-- `MetricSpace` structure on `ℕ → ℂ` with distance `seqComplexDist`, whose `UniformSpace`
and `TopologicalSpace` agree with the Tychonoff product structures. -/
@[expose, instance_reducible]
noncomputable def seqComplexMetricSpace : MetricSpace (ℕ → ℂ) :=
  let Mpi : MetricSpace (ℕ → ℂ) := PiCountable.metricSpace
  let Maux : PseudoMetricSpace (ℕ → ℂ) :=
    { dist := seqComplexDist
      dist_self := seqComplexDist_self
      dist_comm := seqComplexDist_comm
      dist_triangle := seqComplexDist_triangle }
  have hunif : Maux.toUniformSpace = Pi.uniformSpace (fun _ : ℕ ↦ ℂ) :=
    seqComplexDist_uniformity_eq_pi Maux fun _ _ ↦ rfl
  { dist := seqComplexDist
    dist_self := seqComplexDist_self
    dist_comm := seqComplexDist_comm
    dist_triangle := seqComplexDist_triangle
    eq_of_dist_eq_zero := fun h ↦ eq_of_seqComplexDist_eq_zero h
    toUniformSpace := Pi.uniformSpace (fun _ : ℕ ↦ ℂ)
    uniformity_dist := by
      have hu : @uniformity (ℕ → ℂ) (Pi.uniformSpace (fun _ : ℕ ↦ ℂ)) =
          @uniformity (ℕ → ℂ) Maux.toUniformSpace := congrArg (@uniformity (ℕ → ℂ)) hunif.symm
      rw [hu]
      exact Maux.uniformity_dist
    toBornology := Mpi.toBornology
    cobounded_sets := by
      ext s
      rw [Mpi.cobounded_sets]
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨(1 : ℝ), fun x _ y _ ↦ ?_⟩
        exact seqComplexDist_le_one x y
      · rintro ⟨r, hr⟩
        refine ⟨(2 : ℝ), fun x _ y _ ↦ ?_⟩
        have he : @edist (ℕ → ℂ) Mpi.toEDist x y ≤ 2 := PiCountable.edist_le_two
        rw [@dist_edist (ℕ → ℂ) Mpi.toPseudoMetricSpace]
        exact ENNReal.toReal_mono (by norm_num) he }

/-! ### Borel kernel maps `ℬ(𝔑 × V, Y)` and pushforwards `g_*` -/

/-- The space $\mathscr{B}(\mathfrak{N} \times V, Y)$ of Borel measurable mappings
$g : \mathfrak{N} \times V \to Y$ (`eq:g`). -/
@[ext]
structure BorelKernelMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    (𝔑 : Set (ProbabilityMeasure W)) (V : Set W) (Y : Type*) [MeasurableSpace Y] where
  /-- Underlying function `𝔑 → V → Y`. -/
  toFun : 𝔑 → V → Y
  /-- Joint Borel measurability of `Function.uncurry toFun : 𝔑 × V → Y`. -/
  measurable_toFun : Measurable (Function.uncurry toFun)

namespace BorelKernelMap

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
  {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} {Y : Type*} [MeasurableSpace Y]

instance : CoeFun (BorelKernelMap 𝔑 V Y) (fun _ ↦ 𝔑 → V → Y) where
  coe := toFun

@[simp]
lemma coe_mk (f : 𝔑 → V → Y) (hf : Measurable (Function.uncurry f)) :
    ((⟨f, hf⟩ : BorelKernelMap 𝔑 V Y) : 𝔑 → V → Y) = f := rfl

lemma measurable_uncurry (g : BorelKernelMap 𝔑 V Y) :
    Measurable (Function.uncurry g) := g.measurable_toFun

lemma measurable_apply (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) :
    Measurable (g η) :=
  g.measurable_toFun.comp (measurable_const.prodMk measurable_id)

end BorelKernelMap

/-- Restrict a Borel probability measure `η` on `W` to a measurable subset `V ⊆ W`
satisfying `η V = 1`. -/
noncomputable def restrictToSubtype {W : Type*} [MeasurableSpace W] {V : Set W}
    (hV : MeasurableSet V) (η : ProbabilityMeasure W) (hη : (η : Measure W) V = 1) :
    ProbabilityMeasure V where
  val := (η : Measure W).comap (Subtype.val : V → W)
  property := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe hV).comap_apply]
    simpa using hη

lemma restrictToSubtype_toMeasure {W : Type*} [MeasurableSpace W] {V : Set W}
    (hV : MeasurableSet V) (η : ProbabilityMeasure W) (hη : (η : Measure W) V = 1) :
    (restrictToSubtype hV η hη : Measure V) = (η : Measure W).comap Subtype.val := by rfl

lemma restrictToSubtype_apply {W : Type*} [MeasurableSpace W] {V : Set W}
    (hV : MeasurableSet V) (η : ProbabilityMeasure W) (hη : (η : Measure W) V = 1)
    {A : Set V} :
    (restrictToSubtype hV η hη : Measure V) A = (η : Measure W) (Subtype.val '' A) := by
  rw [restrictToSubtype_toMeasure, (MeasurableEmbedding.subtype_coe hV).comap_apply]

/-- The induced pushforward map $g_* : \mathfrak{N} \to \mathfrak{M}_1(Y)$ defined by
$g_* \eta = (g(\eta, \cdot))_* \eta$ (`eq:pushforward-def`, `eq:pushforward`). -/
noncomputable def pushforwardMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) :
    ProbabilityMeasure Y :=
  (restrictToSubtype hV η.1 (h𝔑V η.1 η.2)).map (g η)

lemma pushforwardMap_def {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) :
    pushforwardMap hV h𝔑V g η = (restrictToSubtype hV η.1 (h𝔑V η.1 η.2)).map (g η) := by rfl

lemma pushforwardMap_apply {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (g : BorelKernelMap 𝔑 V Y) (η : 𝔑)
    {A : Set Y} (hA : MeasurableSet A) :
    (pushforwardMap hV h𝔑V g η : Measure Y) A =
      (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V) (g η ⁻¹' A) := by
  unfold pushforwardMap
  rw [ProbabilityMeasure.map_apply' _ (g.measurable_apply η).aemeasurable hA]

/-- Equivalence of `pushforwardMap hV h𝔑V g η` with `η.1.map gExt` for any measurable extension
`gExt : W → Y` agreeing with `g η` on `V` (`eq:pushforward`). -/
theorem pushforwardMap_eq_map_extension {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (g : BorelKernelMap 𝔑 V Y) (η : 𝔑)
    {gExt : W → Y} (hgExt : Measurable gExt) (hagree : ∀ v : V, gExt v = g η v) :
    pushforwardMap hV h𝔑V g η = η.1.map gExt := by
  ext A hA
  rw [pushforwardMap_apply hV h𝔑V g η hA,
    ProbabilityMeasure.map_apply' _ hgExt.aemeasurable hA,
    restrictToSubtype_apply hV η.1 (h𝔑V η.1 η.2)]
  have hcompl : (η.1 : Measure W) Vᶜ = 0 := by
    rw [prob_compl_eq_one_sub hV, h𝔑V η.1 η.2]
    exact tsub_self 1
  have heq : (Subtype.val '' (g η ⁻¹' A)) ∩ V = (gExt ⁻¹' A) ∩ V := by
    ext w
    simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨⟨hwV, hgw⟩, _⟩
      refine ⟨?_, hwV⟩
      rwa [hagree ⟨w, hwV⟩]
    · rintro ⟨hgw, hwV⟩
      refine ⟨⟨hwV, ?_⟩, hwV⟩
      rwa [← hagree ⟨w, hwV⟩]
  have hinter_eq : ∀ S : Set W, (η.1 : Measure W) S = (η.1 : Measure W) (S ∩ V) := by
    intro S
    rw [← measure_inter_add_sdiff S hV,
      measure_mono_null (sdiff_subset_compl (s := S) (t := V)) hcompl, add_zero]
  rw [hinter_eq (Subtype.val '' (g η ⁻¹' A)), heq, ← hinter_eq (gExt ⁻¹' A)]

/-- Change-of-variables formula `∫ y, φ y ∂(g_* η) = ∫ v : V, φ (g η v) ∂η|_V` for bounded
continuous real-valued test functions (`eq:phi`). -/
theorem integral_pushforwardMap_real {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) (φ : BoundedContinuousFunction Y ℝ) :
    ∫ y, φ y ∂(pushforwardMap hV h𝔑V g η : Measure Y) =
      ∫ v : V, φ (g η v) ∂(restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V) := by
  unfold pushforwardMap
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (g.measurable_apply η).aemeasurable φ.continuous.measurable.aestronglyMeasurable]

/-- Change-of-variables formula `∫ y, φ y ∂(g_* η) = ∫ v : V, φ (g η v) ∂η|_V` for bounded
continuous complex-valued test functions (`eq:phi`). -/
theorem integral_pushforwardMap_complex {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) (φ : BoundedContinuousFunction Y ℂ) :
    ∫ y, φ y ∂(pushforwardMap hV h𝔑V g η : Measure Y) =
      ∫ v : V, φ (g η v) ∂(restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V) := by
  unfold pushforwardMap
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (g.measurable_apply η).aemeasurable φ.continuous.measurable.aestronglyMeasurable]

/-- Borel measurability of the induced map `pushforwardMap hV h𝔑V g : 𝔑 → ProbabilityMeasure Y`. -/
theorem measurable_pushforwardMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (g : BorelKernelMap 𝔑 V Y) :
    Measurable (pushforwardMap hV h𝔑V g) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let κ : 𝔑 → Measure V := fun η ↦ (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V)
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun η : 𝔑 ↦ κ η B) =
        fun η : 𝔑 ↦ (η.1 : Measure W) (Subtype.val '' B) := by
      ext η
      exact restrictToSubtype_apply hV η.1 (h𝔑V η.1 η.2)
    rw [heq]
    have himg : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtype_coe hV).measurableSet_image.mpr hB
    exact (Measure.measurable_coe himg).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  have hsect : ∀ E : Set (𝔑 × V), MeasurableSet E →
      Measurable (fun η : 𝔑 ↦ κ η {v : V | (η, v) ∈ E}) := by
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter with
    | h_eq => exact generateFrom_prod.symm
    | h_inter => exact isPiSystem_prod
    | empty => simp
    | basic E hE_rect =>
      rcases hE_rect with ⟨S, hS, T, hT, rfl⟩
      have heq : (fun η : 𝔑 ↦ κ η {v : V | (η, v) ∈ S ×ˢ T}) =
          S.indicator (fun η : 𝔑 ↦ κ η T) := by
        ext η
        by_cases hηS : η ∈ S
        · simp [hηS]
        · simp [hηS]
      rw [heq]
      exact ((Measure.measurable_coe hT).comp hκ).indicator hS
    | compl E hE ih =>
      have heq : (fun η : 𝔑 ↦ κ η {v : V | (η, v) ∈ Eᶜ}) =
          fun η : 𝔑 ↦ 1 - κ η {v : V | (η, v) ∈ E} := by
        ext η
        have hpre : {v : V | (η, v) ∈ Eᶜ} = {v : V | (η, v) ∈ E}ᶜ := rfl
        rw [hpre, prob_compl_eq_one_sub (μ := κ η) (s := {v : V | (η, v) ∈ E})
          (hE.preimage (measurable_const.prodMk measurable_id))]
      rw [heq]
      exact measurable_const.sub ih
    | iUnion f hdisj hf ih =>
      have heq : (fun η : 𝔑 ↦ κ η {v : V | (η, v) ∈ ⋃ i, f i}) =
          fun η : 𝔑 ↦ ∑' i, κ η {v : V | (η, v) ∈ f i} := by
        ext η
        have hpre : {v : V | (η, v) ∈ ⋃ i, f i} = ⋃ i, {v : V | (η, v) ∈ f i} := by
          ext v; simp
        rw [hpre, measure_iUnion]
        · intro i j hij
          exact (hdisj hij).preimage (fun v ↦ (η, v))
        · intro i
          exact (hf i).preimage (measurable_const.prodMk measurable_id)
      rw [heq]
      exact Measurable.tsum ih
  have heq_goal :
      (fun η : 𝔑 ↦ ((pushforwardMap hV h𝔑V g η : ProbabilityMeasure Y) : Measure Y) A) =
      fun η : 𝔑 ↦ κ η {v : V | (η, v) ∈ Function.uncurry g ⁻¹' A} := by
    ext η
    rw [pushforwardMap_apply hV h𝔑V g η hA]
    rfl
  change Measurable fun η : 𝔑 ↦
    ((pushforwardMap hV h𝔑V g η : ProbabilityMeasure Y) : Measure Y) A
  rw [heq_goal]
  exact hsect (Function.uncurry g ⁻¹' A) (g.measurable_uncurry hA)

/-! ### Topology `𝔗_prob`, series semimetric `probDist`, and Ky Fan metric `kyFanDist` -/

/-- The supremum over `η ∈ 𝔑` of `η {v ∈ V | ε < dist (g₁ η v) (g₂ η v)}`. -/
noncomputable def probSupTail {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) : ℝ :=
  ⨆ η : 𝔑, (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
    {v : V | ε < dist (g₁ η v) (g₂ η v)}

lemma probSupTail_def {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) :
    probSupTail hV h𝔑V g₁ g₂ ε =
      ⨆ η : 𝔑, (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
        {v : V | ε < dist (g₁ η v) (g₂ η v)} := by rfl

lemma probSupTail_nonneg {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) :
    0 ≤ probSupTail hV h𝔑V g₁ g₂ ε := by
  unfold probSupTail
  by_cases hne : Nonempty 𝔑
  · exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg
  · simp [not_nonempty_iff.mp hne]

lemma probSupTail_le_one {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) :
    probSupTail hV h𝔑V g₁ g₂ ε ≤ 1 := by
  unfold probSupTail
  by_cases hne : Nonempty 𝔑
  · exact ciSup_le fun _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · simp [not_nonempty_iff.mp hne]

lemma probSupTail_bddAbove {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) :
    BddAbove (range fun η : 𝔑 ↦ (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | ε < dist (g₁ η v) (g₂ η v)}) :=
  ⟨1, by rintro _ ⟨η, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

lemma probSupTail_apply_le {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) (η : 𝔑) :
    (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | ε < dist (g₁ η v) (g₂ η v)} ≤ probSupTail hV h𝔑V g₁ g₂ ε :=
  le_ciSup (probSupTail_bddAbove hV h𝔑V g₁ g₂ ε) η

@[simp]
lemma probSupTail_self {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) {ε : ℝ} (hε : 0 ≤ ε) :
    probSupTail hV h𝔑V g g ε = 0 := by
  unfold probSupTail
  have h0 : ∀ η : 𝔑,
      (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
        {v : V | ε < dist (g η v) (g η v)} = 0 := by
    intro η
    have hemp : {v : V | ε < dist (g η v) (g η v)} = ∅ := by
      ext v
      simp [not_lt.mpr hε]
    rw [hemp, measureReal_empty]
  simp_rw [h0]
  simp

lemma probSupTail_comm {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) (ε : ℝ) :
    probSupTail hV h𝔑V g₁ g₂ ε = probSupTail hV h𝔑V g₂ g₁ ε := by
  simp only [probSupTail, dist_comm]

lemma probSupTail_anti {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    probSupTail hV h𝔑V g₁ g₂ ε₂ ≤ probSupTail hV h𝔑V g₁ g₂ ε₁ := by
  unfold probSupTail
  by_cases hne : Nonempty 𝔑
  · refine ciSup_mono (probSupTail_bddAbove hV h𝔑V g₁ g₂ ε₁) fun η ↦ ?_
    exact measureReal_mono fun v hv ↦ hε.trans_lt hv
  · simp [not_nonempty_iff.mp hne]

lemma probSupTail_triangle {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ g₃ : BorelKernelMap 𝔑 V Y) (ε₁ ε₂ : ℝ) :
    probSupTail hV h𝔑V g₁ g₃ (ε₁ + ε₂) ≤
      probSupTail hV h𝔑V g₁ g₂ ε₁ + probSupTail hV h𝔑V g₂ g₃ ε₂ := by
  unfold probSupTail
  by_cases hne : Nonempty 𝔑
  · refine ciSup_le fun η ↦ ?_
    have hsub : {v : V | ε₁ + ε₂ < dist (g₁ η v) (g₃ η v)} ⊆
        {v : V | ε₁ < dist (g₁ η v) (g₂ η v)} ∪ {v : V | ε₂ < dist (g₂ η v) (g₃ η v)} := by
      intro v hv
      simp only [mem_ofPred_eq, mem_union] at hv ⊢
      by_contra! h
      linarith [dist_triangle (g₁ η v) (g₂ η v) (g₃ η v)]
    calc
      (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
          {v : V | ε₁ + ε₂ < dist (g₁ η v) (g₃ η v)}
        ≤ (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
            ({v : V | ε₁ < dist (g₁ η v) (g₂ η v)} ∪ {v : V | ε₂ < dist (g₂ η v) (g₃ η v)}) :=
          measureReal_mono hsub
      _ ≤ (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
            {v : V | ε₁ < dist (g₁ η v) (g₂ η v)} +
          (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
            {v : V | ε₂ < dist (g₂ η v) (g₃ η v)} :=
          measureReal_union_le _ _
      _ ≤ probSupTail hV h𝔑V g₁ g₂ ε₁ + probSupTail hV h𝔑V g₂ g₃ ε₂ :=
          add_le_add (probSupTail_apply_le hV h𝔑V g₁ g₂ ε₁ η)
            (probSupTail_apply_le hV h𝔑V g₂ g₃ ε₂ η)
  · simp [not_nonempty_iff.mp hne]

/-- The series semimetric of uniform convergence in probability on
$\mathscr{B}(\mathfrak{N} \times V, Y)$ (Section 1, line 156). -/
noncomputable def probDist {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) : ℝ :=
  ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) *
    ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1)))

lemma probDist_summable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) *
      ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1)))) :=
  Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (by positivity) (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g₁ g₂ _)))
    (fun l ↦ mul_le_of_le_one_right (by positivity)
      (ratioOneAdd_le_one (probSupTail_nonneg hV h𝔑V g₁ g₂ _)))
    summable_half_pow_succ

lemma probDist_nonneg {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    0 ≤ probDist hV h𝔑V g₁ g₂ :=
  tsum_nonneg fun l ↦ mul_nonneg (by positivity)
    (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g₁ g₂ _))

@[simp]
lemma probDist_self {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) :
    probDist hV h𝔑V g g = 0 := by
  simp [probDist, ratioOneAdd]

lemma probDist_comm {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    probDist hV h𝔑V g₁ g₂ = probDist hV h𝔑V g₂ g₁ := by
  simp only [probDist, probSupTail_comm]

/-- `probDist` satisfies the $2$-relaxed triangle inequality
`probDist g₁ g₃ ≤ 2 * (probDist g₁ g₂ + probDist g₂ g₃)`. -/
theorem probDist_triangle_two {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ g₃ : BorelKernelMap 𝔑 V Y) :
    probDist hV h𝔑V g₁ g₃ ≤ 2 * (probDist hV h𝔑V g₁ g₂ + probDist hV h𝔑V g₂ g₃) := by
  let f12 : ℕ → ℝ := fun l ↦
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1)))
  let f23 : ℕ → ℝ := fun l ↦
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (l + 1)))
  let f13 : ℕ → ℝ := fun l ↦
    (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g₁ g₃ ((2 : ℝ)⁻¹ ^ (l + 1)))
  have hs12 : Summable f12 := probDist_summable hV h𝔑V g₁ g₂
  have hs23 : Summable f23 := probDist_summable hV h𝔑V g₂ g₃
  have hs13 : Summable f13 := probDist_summable hV h𝔑V g₁ g₃
  have hterm : ∀ l : ℕ, f13 l ≤ 2 * (f12 (l + 1) + f23 (l + 1)) := by
    intro l
    have hpow : (2 : ℝ)⁻¹ ^ (l + 1 + 1) + (2 : ℝ)⁻¹ ^ (l + 1 + 1) = (2 : ℝ)⁻¹ ^ (l + 1) := by
      rw [pow_succ']; ring
    have htail : probSupTail hV h𝔑V g₁ g₃ ((2 : ℝ)⁻¹ ^ (l + 1)) ≤
        probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1 + 1)) +
          probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (l + 1 + 1)) := by
      rw [← hpow]
      exact probSupTail_triangle hV h𝔑V g₁ g₂ g₃ _ _
    have hrat : ratioOneAdd (probSupTail hV h𝔑V g₁ g₃ ((2 : ℝ)⁻¹ ^ (l + 1))) ≤
        ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) +
          ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) :=
      (ratioOneAdd_mono (probSupTail_nonneg hV h𝔑V g₁ g₃ _) htail).trans
        (ratioOneAdd_add_le (probSupTail_nonneg hV h𝔑V g₁ g₂ _)
          (probSupTail_nonneg hV h𝔑V g₂ g₃ _))
    dsimp only [f12, f23, f13]
    have hpow2 : (2 : ℝ)⁻¹ ^ (l + 1) = 2 * (2 : ℝ)⁻¹ ^ (l + 1 + 1) := by
      rw [pow_succ']; ring
    calc
      (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g₁ g₃ ((2 : ℝ)⁻¹ ^ (l + 1)))
        ≤ (2 : ℝ)⁻¹ ^ (l + 1) *
            (ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) +
              ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (l + 1 + 1)))) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 2 * ((2 : ℝ)⁻¹ ^ (l + 1 + 1) *
              ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) +
            (2 : ℝ)⁻¹ ^ (l + 1 + 1) *
              ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (l + 1 + 1)))) := by
          rw [hpow2]; ring
  have hshift12 : ∑' l : ℕ, f12 (l + 1) ≤ ∑' l : ℕ, f12 l := by
    rw [hs12.tsum_eq_zero_add]
    have hf0 : 0 ≤ f12 0 :=
      mul_nonneg (by positivity) (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g₁ g₂ _))
    linarith
  have hshift23 : ∑' l : ℕ, f23 (l + 1) ≤ ∑' l : ℕ, f23 l := by
    rw [hs23.tsum_eq_zero_add]
    have hf0 : 0 ≤ f23 0 :=
      mul_nonneg (by positivity) (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g₂ g₃ _))
    linarith
  have hs12_shift : Summable fun l : ℕ ↦ f12 (l + 1) := hs12.comp_injective (add_left_injective 1)
  have hs23_shift : Summable fun l : ℕ ↦ f23 (l + 1) := hs23.comp_injective (add_left_injective 1)
  have hs_rhs : Summable fun l : ℕ ↦ 2 * (f12 (l + 1) + f23 (l + 1)) :=
    (hs12_shift.add hs23_shift).mul_left 2
  calc
    probDist hV h𝔑V g₁ g₃ = ∑' l : ℕ, f13 l := rfl
    _ ≤ ∑' l : ℕ, 2 * (f12 (l + 1) + f23 (l + 1)) := hs13.tsum_le_tsum hterm hs_rhs
    _ = 2 * ((∑' l : ℕ, f12 (l + 1)) + ∑' l : ℕ, f23 (l + 1)) := by
        rw [tsum_mul_left, hs12_shift.tsum_add hs23_shift]
    _ ≤ 2 * ((∑' l : ℕ, f12 l) + ∑' l : ℕ, f23 l) := by linarith

/-- Explicit counterexample showing that the series distance `probDist` (line 156) does not satisfy
the strict triangle inequality `d(g₁, g₃) ≤ d(g₁, g₂) + d(g₂, g₃)` even on a compact set `𝔑`:
taking `W = ℝ`, `𝔑 = {δ₀}`, `V = univ`, and constant maps `0, 3/8, 9/16 : ℝ` yields
`d(g₁, g₂) + d(g₂, g₃) = 1/4 + 1/8 = 3/8 < 1/2 = d(g₁, g₃)`. -/
theorem probDist_not_triangle :
    ∃ (𝔑 : Set (ProbabilityMeasure ℝ)) (_ : IsCompact 𝔑) (V : Set ℝ) (hV : MeasurableSet V)
      (h𝔑V : ∀ η ∈ 𝔑, (η : Measure ℝ) V = 1)
      (g₁ g₂ g₃ : BorelKernelMap 𝔑 V ℝ),
      probDist hV h𝔑V g₁ g₂ + probDist hV h𝔑V g₂ g₃ < probDist hV h𝔑V g₁ g₃ := by
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let 𝔑 : Set (ProbabilityMeasure ℝ) := {δ₀}
  have h𝔑_cpt : IsCompact 𝔑 := isCompact_singleton
  let V : Set ℝ := Set.univ
  have hV : MeasurableSet V := MeasurableSet.univ
  have h𝔑V : ∀ η ∈ 𝔑, (η : Measure ℝ) V = 1 := fun η _ ↦ by simp [V]
  let g₁ : BorelKernelMap 𝔑 V ℝ := ⟨fun _ _ ↦ 0, measurable_const⟩
  let g₂ : BorelKernelMap 𝔑 V ℝ := ⟨fun _ _ ↦ 3 / 8, measurable_const⟩
  let g₃ : BorelKernelMap 𝔑 V ℝ := ⟨fun _ _ ↦ 9 / 16, measurable_const⟩
  refine ⟨𝔑, h𝔑_cpt, V, hV, h𝔑V, g₁, g₂, g₃, ?_⟩
  have hsup_const : ∀ (c : ℝ) (a b : BorelKernelMap 𝔑 V ℝ),
      (∀ η v, dist (a η v) (b η v) = c) →
      ∀ ε : ℝ, probSupTail hV h𝔑V a b ε = if ε < c then 1 else 0 := by
    intro c a b hab ε
    have hne : Nonempty 𝔑 := ⟨⟨δ₀, rfl⟩⟩
    unfold probSupTail
    split_ifs with hε
    · have hset : ∀ η : 𝔑, {v : V | ε < dist (a η v) (b η v)} = Set.univ := by
        intro η; ext v; simp [hab η v, hε]
      simp [hset]
    · have hset : ∀ η : 𝔑, {v : V | ε < dist (a η v) (b η v)} = ∅ := by
        intro η; ext v; simp [hab η v, hε]
      simp [hset]
  have h12_sup : ∀ ε : ℝ, probSupTail hV h𝔑V g₁ g₂ ε = if ε < 3 / 8 then 1 else 0 :=
    hsup_const (3 / 8) g₁ g₂ fun _ _ ↦ by simp [g₁, g₂, Real.dist_eq]; norm_num
  have h23_sup : ∀ ε : ℝ, probSupTail hV h𝔑V g₂ g₃ ε = if ε < 3 / 16 then 1 else 0 :=
    hsup_const (3 / 16) g₂ g₃ fun _ _ ↦ by simp [g₂, g₃, Real.dist_eq]; norm_num
  have h13_sup : ∀ ε : ℝ, probSupTail hV h𝔑V g₁ g₃ ε = if ε < 9 / 16 then 1 else 0 :=
    hsup_const (9 / 16) g₁ g₃ fun _ _ ↦ by simp [g₁, g₃, Real.dist_eq]; norm_num
  have hrat1 : ratioOneAdd 1 = 1 / 2 := by unfold ratioOneAdd; norm_num
  have hd12 : probDist hV h𝔑V g₁ g₂ = 1 / 4 := by
    unfold probDist
    rw [(probDist_summable hV h𝔑V g₁ g₂).tsum_eq_zero_add]
    have h0 : (2 : ℝ)⁻¹ ^ (0 + 1) * ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (0 + 1))) =
        0 := by rw [h12_sup]; norm_num [ratioOneAdd]
    have htail : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1 + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (k + 1 + 1))) =
        ∑' k : ℕ, (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have hlt : (2 : ℝ)⁻¹ ^ (k + 1 + 1) < 3 / 8 := by
        have hle : (2 : ℝ)⁻¹ ^ (k + 1 + 1) ≤ (2 : ℝ)⁻¹ ^ (2 : ℕ) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show ((2 : ℝ)⁻¹ ^ (2 : ℕ)) = 1 / 4 by norm_num]
      simp only [h12_sup, hlt, ↓reduceIte, hrat1]
      rw [pow_succ']; ring
    change (2 : ℝ)⁻¹ ^ (0 + 1) * ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (0 + 1))) +
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1 + 1) *
          ratioOneAdd (probSupTail hV h𝔑V g₁ g₂ ((2 : ℝ)⁻¹ ^ (k + 1 + 1))) = 1 / 4
    rw [h0, zero_add, htail, tsum_mul_left, tsum_half_pow_succ]
    norm_num
  have hd23 : probDist hV h𝔑V g₂ g₃ = 1 / 8 := by
    unfold probDist
    have hsum1 : Summable fun b : ℕ ↦ (2 : ℝ)⁻¹ ^ (b + 1 + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (b + 1 + 1))) :=
      (probDist_summable hV h𝔑V g₂ g₃).comp_injective (add_left_injective 1)
    rw [(probDist_summable hV h𝔑V g₂ g₃).tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    have h0 : (2 : ℝ)⁻¹ ^ (0 + 1) * ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (0 + 1))) =
        0 := by rw [h23_sup]; norm_num [ratioOneAdd]
    have h1 : (2 : ℝ)⁻¹ ^ (0 + 1 + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (0 + 1 + 1))) = 0 := by
      rw [h23_sup]; norm_num [ratioOneAdd]
    have htail : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1))) =
        ∑' k : ℕ, (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have hlt : (2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1) < 3 / 16 := by
        have hle : (2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1) ≤ (2 : ℝ)⁻¹ ^ (3 : ℕ) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show ((2 : ℝ)⁻¹ ^ (3 : ℕ)) = 1 / 8 by norm_num]
      simp only [h23_sup, hlt, ↓reduceIte, hrat1]
      rw [pow_succ', pow_succ']; ring
    change (2 : ℝ)⁻¹ ^ (0 + 1) * ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (0 + 1))) +
        ((2 : ℝ)⁻¹ ^ (0 + 1 + 1) *
          ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (0 + 1 + 1))) +
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1) *
          ratioOneAdd (probSupTail hV h𝔑V g₂ g₃ ((2 : ℝ)⁻¹ ^ (k + 1 + 1 + 1)))) = 1 / 8
    rw [h0, h1, zero_add, zero_add, htail, tsum_mul_left, tsum_half_pow_succ]
    norm_num
  have hd13 : probDist hV h𝔑V g₁ g₃ = 1 / 2 := by
    unfold probDist
    have hterm : (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g₁ g₃ ((2 : ℝ)⁻¹ ^ (l + 1)))) =
        fun l : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (l + 1) := by
      ext l
      have hlt : (2 : ℝ)⁻¹ ^ (l + 1) < 9 / 16 := by
        have hle : (2 : ℝ)⁻¹ ^ (l + 1) ≤ (2 : ℝ)⁻¹ ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show ((2 : ℝ)⁻¹ ^ (1 : ℕ)) = 1 / 2 by norm_num]
      simp only [h13_sup, hlt, ↓reduceIte, hrat1]
      ring
    rw [hterm, tsum_mul_left, tsum_half_pow_succ]
    norm_num
  linarith

/-- The Ky Fan pseudometric of uniform convergence in probability on
$\mathscr{B}(\mathfrak{N} \times V, Y)$, inducing the same topology $\mathfrak{T}_{\mathrm{prob}}$
as `probDist` while satisfying the exact triangle inequality. -/
@[expose]
noncomputable def kyFanDist {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ probSupTail hV h𝔑V g₁ g₂ ε ≤ ε}

lemma kyFanDist_set_nonempty {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    {ε : ℝ | 0 ≤ ε ∧ probSupTail hV h𝔑V g₁ g₂ ε ≤ ε}.Nonempty :=
  ⟨1, zero_le_one, probSupTail_le_one hV h𝔑V g₁ g₂ 1⟩

lemma kyFanDist_set_bddBelow {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    BddBelow {ε : ℝ | 0 ≤ ε ∧ probSupTail hV h𝔑V g₁ g₂ ε ≤ ε} :=
  ⟨0, fun _ h ↦ h.1⟩

lemma kyFanDist_nonneg {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    0 ≤ kyFanDist hV h𝔑V g₁ g₂ :=
  le_csInf (kyFanDist_set_nonempty hV h𝔑V g₁ g₂) fun _ h ↦ h.1

@[simp]
lemma kyFanDist_self {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) :
    kyFanDist hV h𝔑V g g = 0 := by
  refine le_antisymm ?_ (kyFanDist_nonneg hV h𝔑V g g)
  refine csInf_le (kyFanDist_set_bddBelow hV h𝔑V g g) ?_
  simp

lemma kyFanDist_comm {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    kyFanDist hV h𝔑V g₁ g₂ = kyFanDist hV h𝔑V g₂ g₁ := by
  simp only [kyFanDist, probSupTail_comm]

lemma kyFanDist_triangle {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ g₃ : BorelKernelMap 𝔑 V Y) :
    kyFanDist hV h𝔑V g₁ g₃ ≤ kyFanDist hV h𝔑V g₁ g₂ + kyFanDist hV h𝔑V g₂ g₃ := by
  have h1 : ∀ ε₁ ∈ {ε : ℝ | 0 ≤ ε ∧ probSupTail hV h𝔑V g₁ g₂ ε ≤ ε},
      kyFanDist hV h𝔑V g₁ g₃ - ε₁ ≤ kyFanDist hV h𝔑V g₂ g₃ := by
    intro ε₁ hε₁
    refine le_csInf (kyFanDist_set_nonempty hV h𝔑V g₂ g₃) fun ε₂ hε₂ ↦ ?_
    have hmem : ε₁ + ε₂ ∈ {ε : ℝ | 0 ≤ ε ∧ probSupTail hV h𝔑V g₁ g₃ ε ≤ ε} := by
      refine ⟨add_nonneg hε₁.1 hε₂.1, ?_⟩
      exact (probSupTail_triangle hV h𝔑V g₁ g₂ g₃ ε₁ ε₂).trans (add_le_add hε₁.2 hε₂.2)
    have hle : kyFanDist hV h𝔑V g₁ g₃ ≤ ε₁ + ε₂ :=
      csInf_le (kyFanDist_set_bddBelow hV h𝔑V g₁ g₃) hmem
    linarith
  have h2 : kyFanDist hV h𝔑V g₁ g₃ - kyFanDist hV h𝔑V g₂ g₃ ≤ kyFanDist hV h𝔑V g₁ g₂ := by
    refine le_csInf (kyFanDist_set_nonempty hV h𝔑V g₁ g₂) fun ε₁ hε₁ ↦ ?_
    have := h1 ε₁ hε₁
    linarith
  linarith

lemma probSupTail_le_of_kyFanDist_lt {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {g₁ g₂ : BorelKernelMap 𝔑 V Y} {r : ℝ} (h : kyFanDist hV h𝔑V g₁ g₂ < r) :
    probSupTail hV h𝔑V g₁ g₂ r ≤ r := by
  obtain ⟨ε, hε_mem, hε_lt⟩ := (csInf_lt_iff (kyFanDist_set_bddBelow hV h𝔑V g₁ g₂)
    (kyFanDist_set_nonempty hV h𝔑V g₁ g₂)).mp h
  exact (probSupTail_anti hV h𝔑V g₁ g₂ hε_lt.le).trans (hε_mem.2.trans hε_lt.le)

/-- The `PseudoMetricSpace` structure on `BorelKernelMap 𝔑 V Y` induced by `kyFanDist`. -/
@[expose, instance_reducible]
noncomputable def probPseudoMetricSpace {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] :
    PseudoMetricSpace (BorelKernelMap 𝔑 V Y) where
  dist := kyFanDist hV h𝔑V
  dist_self := kyFanDist_self hV h𝔑V
  dist_comm := kyFanDist_comm hV h𝔑V
  dist_triangle := kyFanDist_triangle hV h𝔑V

/-- Subbasis neighborhood $U(g_0, \varepsilon, \delta)$ generating $\mathfrak{T}_{\mathrm{prob}}$
(Section 1, line 149). -/
def probNbhd {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₀ : BorelKernelMap 𝔑 V Y) (ε δ : ℝ) : Set (BorelKernelMap 𝔑 V Y) :=
  {g | ∀ η : 𝔑, (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
    {v : V | ε < dist (g η v) (g₀ η v)} < δ}

/-- A `probDist`-ball around `g₀` is contained in `probNbhd g₀ ε δ` for every `ε > 0, δ > 0`. -/
theorem probDist_ball_subset_probNbhd {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₀ : BorelKernelMap 𝔑 V Y) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r > 0, {g | probDist hV h𝔑V g g₀ < r} ⊆ probNbhd hV h𝔑V g₀ ε δ := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) < ε := by
    obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨l, lt_trans ?_ hl⟩
    rw [pow_succ']
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ l by positivity]
  let δ0 : ℝ := min (δ / (1 + δ)) (1 / 2)
  have hδ0_pos : 0 < δ0 := lt_min (div_pos hδ (by linarith)) (by norm_num)
  refine ⟨(2 : ℝ)⁻¹ ^ (l + 1) * δ0, mul_pos (by positivity) hδ0_pos, fun g hg η ↦ ?_⟩
  simp only [mem_ofPred_eq] at hg
  have hterm :
      (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1))) <
        (2 : ℝ)⁻¹ ^ (l + 1) * δ0 :=
    ((probDist_summable hV h𝔑V g g₀).le_tsum l fun k _ ↦
      mul_nonneg (by positivity)
        (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g g₀ _))).trans_lt hg
  have hrat : ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1))) < δ0 :=
    lt_of_mul_lt_mul_left hterm (by positivity)
  have hrat' : ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1))) < δ / (1 + δ) :=
    hrat.trans_le (min_le_left _ _)
  unfold ratioOneAdd at hrat'
  have hsup : probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1)) < δ := by
    rw [div_lt_div_iff₀ (by linarith [probSupTail_nonneg hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1))])
      (by linarith)] at hrat'
    nlinarith
  have hle1 : (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | ε < dist (g η v) (g₀ η v)} ≤
    (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | (2 : ℝ)⁻¹ ^ (l + 1) < dist (g η v) (g₀ η v)} :=
    measureReal_mono fun v hv ↦ hl.trans hv
  exact (hle1.trans (probSupTail_apply_le hV h𝔑V g g₀ _ η)).trans_lt hsup

/-- Every `probDist`-ball around `g₀` contains a finite intersection of `probNbhd` sets. -/
theorem probNbhd_inter_subset_probDist_ball {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₀ : BorelKernelMap 𝔑 V Y) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℕ, ∃ δ > 0,
      (⋂ l ∈ Finset.range L, probNbhd hV h𝔑V g₀ ((2 : ℝ)⁻¹ ^ (l + 1)) δ) ⊆
        {g | probDist hV h𝔑V g g₀ < r} := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (2 : ℝ)⁻¹ ^ L < r / 2 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  let δ : ℝ := r / (2 * (L + 1 : ℝ))
  have hδ_pos : 0 < δ := div_pos hr (by positivity)
  refine ⟨L, δ, hδ_pos, fun g hg ↦ ?_⟩
  simp only [mem_iInter, Finset.mem_range, probNbhd, mem_ofPred_eq] at hg ⊢
  unfold probDist
  rw [← (probDist_summable hV h𝔑V g g₀).sum_add_tsum_nat_add L]
  have hhead :
      ∑ l ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (l + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1))) ≤
      ∑ _l ∈ Finset.range L, δ := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hsup : probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1)) ≤ δ := by
      unfold probSupTail
      by_cases hne : Nonempty 𝔑
      · exact ciSup_le fun η ↦ (hg l (Finset.mem_range.mp hl) η).le
      · rw [not_nonempty_iff] at hne
        simp [hδ_pos.le]
    calc
      (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1)))
        ≤ 1 * probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1)) :=
          mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
            (ratioOneAdd_le_self (probSupTail_nonneg hV h𝔑V g g₀ _))
            (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V g g₀ _)) zero_le_one
      _ = probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (l + 1)) := one_mul _
      _ ≤ δ := hsup
  have hhead' : ∑ _l ∈ Finset.range L, δ < r / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (L : ℝ) * (r / (2 * (L + 1 : ℝ))) < (L + 1 : ℝ) * (r / (2 * (L + 1 : ℝ))) :=
        mul_lt_mul_of_pos_right (by linarith) hδ_pos
      _ = r / 2 := by field_simp
  have htail :
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) *
        ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (k + L + 1))) ≤
      (2 : ℝ)⁻¹ ^ L := by
    have hs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1)) :=
      summable_half_pow_succ.mul_left _
    calc
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) *
          ratioOneAdd (probSupTail hV h𝔑V g g₀ ((2 : ℝ)⁻¹ ^ (k + L + 1)))
        ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
          refine ((probDist_summable hV h𝔑V g g₀).comp_injective
            (add_left_injective L)).tsum_le_tsum (fun k ↦ ?_) hs
          have hpow : (2 : ℝ)⁻¹ ^ (k + L + 1) = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
            rw [← pow_add]; ring_nf
          rw [hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity)
              (ratioOneAdd_le_one (probSupTail_nonneg hV h𝔑V g g₀ _)))
            (by positivity)
      _ = (2 : ℝ)⁻¹ ^ L * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := tsum_mul_left
      _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_half_pow_succ, mul_one]
  linarith [hhead.trans_lt hhead', htail.trans_lt hL]

/-- Every `kyFanDist`-ball around `g₀` is contained in `probNbhd g₀ ε δ` for `ε > 0, δ > 0`. -/
theorem kyFanDist_ball_subset_probNbhd {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₀ : BorelKernelMap 𝔑 V Y) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r > 0, {g | kyFanDist hV h𝔑V g g₀ < r} ⊆ probNbhd hV h𝔑V g₀ ε δ := by
  let r : ℝ := min ε (δ / 2)
  refine ⟨r, lt_min hε (half_pos hδ), fun g hg η ↦ ?_⟩
  simp only [mem_ofPred_eq] at hg
  have hsup : probSupTail hV h𝔑V g g₀ r ≤ r :=
    probSupTail_le_of_kyFanDist_lt hV h𝔑V hg
  have hle : (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | ε < dist (g η v) (g₀ η v)} ≤
    (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
      {v : V | r < dist (g η v) (g₀ η v)} :=
    measureReal_mono fun v hv ↦ (min_le_left ε (δ / 2)).trans_lt hv
  have hr_lt : r < δ := (min_le_right ε (δ / 2)).trans_lt (half_lt_self hδ)
  exact ((hle.trans (probSupTail_apply_le hV h𝔑V g g₀ r η)).trans hsup).trans_lt hr_lt

/-- Every `kyFanDist`-ball around `g₀` contains a `probNbhd` set. -/
theorem probNbhd_subset_kyFanDist_ball {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₀ : BorelKernelMap 𝔑 V Y) {r : ℝ} (hr : 0 < r) :
    probNbhd hV h𝔑V g₀ (r / 2) (r / 2) ⊆ {g | kyFanDist hV h𝔑V g g₀ < r} := by
  intro g hg
  simp only [probNbhd, mem_ofPred_eq] at hg ⊢
  have hsup : probSupTail hV h𝔑V g g₀ (r / 2) ≤ r / 2 := by
    unfold probSupTail
    by_cases hne : Nonempty 𝔑
    · exact ciSup_le fun η ↦ (hg η).le
    · rw [not_nonempty_iff] at hne
      simp [(half_pos hr).le]
  have hle : kyFanDist hV h𝔑V g g₀ ≤ r / 2 :=
    csInf_le (kyFanDist_set_bddBelow hV h𝔑V g g₀) ⟨(half_pos hr).le, hsup⟩
  exact hle.trans_lt (half_lt_self hr)

/-! ### Borel measure maps `ℬ(𝔑, 𝔐₁(Y))` with Tchebycheff Lévy–Prokhorov metric -/

/-- The space $\mathscr{B}(\mathfrak{N}, \mathfrak{M}_1(Y))$ of Borel measurable maps
$h : \mathfrak{N} \to \mathfrak{M}_1(Y)$ (Section 1, line 166). -/
@[ext]
structure BorelMeasureMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    (𝔑 : Set (ProbabilityMeasure W)) (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y] where
  /-- Underlying map `𝔑 → ProbabilityMeasure Y`. -/
  toFun : 𝔑 → ProbabilityMeasure Y
  /-- Borel measurability of `toFun`. -/
  measurable_toFun : Measurable toFun

namespace BorelMeasureMap

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
  {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

instance : CoeFun (BorelMeasureMap 𝔑 Y) (fun _ ↦ 𝔑 → ProbabilityMeasure Y) where
  coe := toFun

@[simp]
lemma coe_mk (f : 𝔑 → ProbabilityMeasure Y) (hf : Measurable f) :
    ((⟨f, hf⟩ : BorelMeasureMap 𝔑 Y) : 𝔑 → ProbabilityMeasure Y) = f := rfl

lemma measurable (h : BorelMeasureMap 𝔑 Y) : Measurable h := h.measurable_toFun

end BorelMeasureMap

/-- The Borel measure-valued map `g_* ∈ ℬ(𝔑, 𝔐₁(Y))` induced by `g ∈ ℬ(𝔑 × V, Y)`. -/
@[expose]
noncomputable def pushforwardBorelMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) : BorelMeasureMap 𝔑 Y where
  toFun := pushforwardMap hV h𝔑V g
  measurable_toFun := measurable_pushforwardMap hV h𝔑V g

@[simp]
lemma pushforwardBorelMap_apply {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (g : BorelKernelMap 𝔑 V Y) (η : 𝔑) :
    pushforwardBorelMap hV h𝔑V g η = pushforwardMap hV h𝔑V g η := by rfl

/-- The Tchebycheff uniform metric on $\mathscr{B}(\mathfrak{N}, \mathfrak{M}_1(Y))$ with respect
to the Lévy–Prokhorov distance (`d(h₁, h₂) = sup_{η ∈ 𝔑} d_LP(h₁ η, h₂ η)`). -/
noncomputable def chebyshevLPDist {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) : ℝ :=
  ⨆ η : 𝔑, levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y)

lemma levyProkhorovDist_prob_nonneg {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    (μ ν : ProbabilityMeasure Y) :
    0 ≤ levyProkhorovDist (μ : Measure Y) (ν : Measure Y) :=
  ENNReal.toReal_nonneg

lemma levyProkhorovDist_prob_le_one {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    (μ ν : ProbabilityMeasure Y) :
    levyProkhorovDist (μ : Measure Y) (ν : Measure Y) ≤ 1 := by
  have h := levyProkhorovEDist_le_max_measure_univ (μ : Measure Y) (ν : Measure Y)
  simp only [measure_univ, max_self] at h
  exact ENNReal.toReal_mono ENNReal.one_ne_top h

lemma chebyshevLPDist_bddAbove {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) :
    BddAbove (range fun η : 𝔑 ↦ levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y)) :=
  ⟨1, by rintro _ ⟨η, rfl⟩; exact levyProkhorovDist_prob_le_one _ _⟩

lemma chebyshevLPDist_apply_le {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) (η : 𝔑) :
    levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y) ≤ chebyshevLPDist h₁ h₂ :=
  le_ciSup (chebyshevLPDist_bddAbove h₁ h₂) η

lemma chebyshevLPDist_le_of_forall {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ η : 𝔑, levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y) ≤ c) :
    chebyshevLPDist h₁ h₂ ≤ c := by
  unfold chebyshevLPDist
  by_cases hne : Nonempty 𝔑
  · exact ciSup_le h
  · simp [not_nonempty_iff.mp hne, hc]

lemma chebyshevLPDist_nonneg {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) : 0 ≤ chebyshevLPDist h₁ h₂ := by
  unfold chebyshevLPDist
  by_cases hne : Nonempty 𝔑
  · exact Real.iSup_nonneg fun _ ↦ levyProkhorovDist_prob_nonneg _ _
  · simp [not_nonempty_iff.mp hne]

@[simp]
lemma chebyshevLPDist_self {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h : BorelMeasureMap 𝔑 Y) : chebyshevLPDist h h = 0 := by
  simp [chebyshevLPDist, levyProkhorovDist_self]

lemma chebyshevLPDist_comm {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (h₁ h₂ : BorelMeasureMap 𝔑 Y) : chebyshevLPDist h₁ h₂ = chebyshevLPDist h₂ h₁ := by
  simp only [chebyshevLPDist, levyProkhorovDist_comm]

lemma chebyshevLPDist_triangle {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (h₁ h₂ h₃ : BorelMeasureMap 𝔑 Y) :
    chebyshevLPDist h₁ h₃ ≤ chebyshevLPDist h₁ h₂ + chebyshevLPDist h₂ h₃ := by
  refine chebyshevLPDist_le_of_forall h₁ h₃
    (add_nonneg (chebyshevLPDist_nonneg h₁ h₂) (chebyshevLPDist_nonneg h₂ h₃)) fun η ↦ ?_
  calc
    levyProkhorovDist (h₁ η : Measure Y) (h₃ η : Measure Y)
      ≤ levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y) +
          levyProkhorovDist (h₂ η : Measure Y) (h₃ η : Measure Y) :=
        levyProkhorovDist_triangle _ _ _
    _ ≤ chebyshevLPDist h₁ h₂ + chebyshevLPDist h₂ h₃ :=
        add_le_add (chebyshevLPDist_apply_le h₁ h₂ η) (chebyshevLPDist_apply_le h₂ h₃ η)

/-- `MetricSpace` structure on `BorelMeasureMap 𝔑 Y` induced by `chebyshevLPDist`. -/
@[expose, instance_reducible]
noncomputable def borelMeasureMapMetricSpace {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [BorelSpace Y] :
    MetricSpace (BorelMeasureMap 𝔑 Y) where
  dist := chebyshevLPDist
  dist_self := chebyshevLPDist_self
  dist_comm := chebyshevLPDist_comm
  dist_triangle := chebyshevLPDist_triangle
  eq_of_dist_eq_zero {h₁ h₂} h := by
    ext1
    funext η
    have hη0 : levyProkhorovDist (h₁ η : Measure Y) (h₂ η : Measure Y) = 0 :=
      le_antisymm (h ▸ chebyshevLPDist_apply_le h₁ h₂ η) (levyProkhorovDist_prob_nonneg _ _)
    let instLP := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Y)
    have hlp : (LevyProkhorov.ofMeasure (h₁ η) : LevyProkhorov (ProbabilityMeasure Y)) =
        LevyProkhorov.ofMeasure (h₂ η) := by
      refine (@dist_eq_zero (LevyProkhorov (ProbabilityMeasure Y)) instLP
        (LevyProkhorov.ofMeasure (h₁ η)) (LevyProkhorov.ofMeasure (h₂ η))).mp ?_
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact hη0
    exact congrArg LevyProkhorov.toMeasure hlp

/-- The target-restricted subspace $\mathscr{B}(\mathfrak{N}, K) \subset
\mathscr{B}(\mathfrak{N}, \mathfrak{M}_1(Y))$ of Borel maps taking values in $K$
(Section 1, line 168). -/
@[expose]
def BorelTargetMeasureMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    (𝔑 : Set (ProbabilityMeasure W)) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (K : Set (ProbabilityMeasure Y)) : Set (BorelMeasureMap 𝔑 Y) :=
  {h | ∀ η : 𝔑, h η ∈ K}

/-- The target-restricted subspace $\mathscr{B}_{K}(\mathfrak{N} \times V, Y)
\subset \mathscr{B}(\mathfrak{N} \times V, Y)$ of Borel kernels whose pushforwards land in $K$
(Section 1, line 172). -/
@[expose]
def BorelTargetKernelMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [MeasurableSpace Y] (K : Set (ProbabilityMeasure Y)) :
    Set (BorelKernelMap 𝔑 V Y) :=
  {g | ∀ η : 𝔑, pushforwardMap hV h𝔑V g η ∈ K}

/-- `BorelTargetMeasureMap 𝔑 K` is closed in `BorelMeasureMap 𝔑 Y` whenever `K` is closed
(Section 1, line 170). -/
theorem isClosed_borelTargetMeasureMap {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [BorelSpace Y]
    {K : Set (ProbabilityMeasure Y)} (hK : IsClosed K) :
    let _ : MetricSpace (BorelMeasureMap 𝔑 Y) := borelMeasureMapMetricSpace
    IsClosed (BorelTargetMeasureMap 𝔑 K) := by
  let instBM : MetricSpace (BorelMeasureMap 𝔑 Y) := borelMeasureMapMetricSpace
  have heq : BorelTargetMeasureMap 𝔑 K = ⋂ η : 𝔑, {h : BorelMeasureMap 𝔑 Y | h η ∈ K} := by
    ext h; simp [BorelTargetMeasureMap]
  rw [heq]
  refine isClosed_iInter fun η ↦ hK.preimage ?_
  have hev : @Continuous (BorelMeasureMap 𝔑 Y) (LevyProkhorov (ProbabilityMeasure Y))
      instBM.toUniformSpace.toTopologicalSpace _
      (fun h : BorelMeasureMap 𝔑 Y ↦ LevyProkhorov.ofMeasure (h η)) := by
    let instLP := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Y)
    refine (@Metric.continuous_iff _ _ instBM.toPseudoMetricSpace
      instLP.toPseudoMetricSpace _).mpr fun h ε hε ↦ ⟨ε, hε, fun h' hh' ↦ ?_⟩
    exact (chebyshevLPDist_apply_le h' h η).trans_lt hh'
  exact LevyProkhorov.probabilityMeasureHomeomorph.symm.continuous.comp hev

end Papers.arxiv_2512_24441
