module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.LimitMartingale
public import Papers.arxiv_2511_13554.HawkesUniqueness
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.IntervalCompactness
import PaperLib.Probability.SkorokhodSpace.Compactness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Weak Convergence of the Hawkes iVi Scheme (Theorem 3.1)

This module combines the tightness (`Tightness.lean`), accumulation-point characterization
(`LimitCharacterization.lean`, `LimitMartingale.lean`), and finite-horizon Hawkes uniqueness in
law (`HawkesUniqueness.lean`) to prove the main convergence theorem (Theorem 3.1,
`main.tex` L337–347) of Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`) under standard Lean
axioms, for arbitrary `T > 0` and nonnegative `L¹([0, T])` kernels `g₀, K` (without assuming
`n₀ = 1` or `∫_0^T K(s) ds < 1`).

Weak convergence of `(Λ^n, N^n)` is established both in the joint single-time-change Skorokhod
space `D([0, T], ℝ × ℝ)` (`ProbabilityTheory.SkorokhodIcc T (ℝ × ℝ)`)—matching `main.tex` L343
literally—and in the rescaled product Skorokhod space `SkorokhodD01 × SkorokhodD01`.

## Main declarations

* `Papers.arxiv_2511_13554.pairD01ToIcc`, `Papers.arxiv_2511_13554.pairIccToD01`: canonical
  time-rescaling bijection between `SkorokhodD01 × SkorokhodD01` and `SkorokhodIcc T (ℝ × ℝ)`,
  Borel measurable in both directions and continuous at every pair with continuous first
  component.
* `Papers.arxiv_2511_13554.HawkesIviScheme.schemePairIcc`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemePairIccLaw`: joint trajectory `(Λ^n, N^n)` and
  its law on `SkorokhodIcc T (ℝ × ℝ)`.
* `Papers.arxiv_2511_13554.isHawkesProcessOnIcc_of_tendsto_schemePairD01Law`: every weak
  accumulation point `μ_lim` of `(Λ^{ν_k}, N^{ν_k})` induces a finite-horizon Hawkes process
  `(volterraMap T hT g₀ K _ _ p.2, p.2)` with joint law `μ_lim` itself.
* `Papers.arxiv_2511_13554.exists_isHawkesProcessOnIcc`: existence of a finite-horizon Hawkes
  process law on `SkorokhodD01 × SkorokhodD01` via Prokhorov compactness of the canonical Hawkes
  iVi scheme.
* `Papers.arxiv_2511_13554.tendsto_schemePairD01Law_of_isHawkesProcessOnIcc`,
  `Papers.arxiv_2511_13554.tendsto_schemePairIccLaw_of_isHawkesProcessOnIcc`: weak convergence
  `(Λ^{ν_k}, N^{ν_k}) ⇒ (Λ, N)` in both `SkorokhodD01 × SkorokhodD01` and the joint Skorokhod
  space `SkorokhodIcc T (ℝ × ℝ)`.
* `Papers.arxiv_2511_13554.theorem_convergence`: main convergence theorem
  (Theorem 3.1) in `SkorokhodIcc T (ℝ × ℝ)` combining existence, uniqueness in
  law, and weak convergence of both general and canonical Hawkes iVi simulation schemes as `n → ∞`.
* `Papers.arxiv_2511_13554.tendsto_canonicalHawkesIviScheme`: specialization of
  `theorem_convergence` to the canonical Ionescu–Tulcea scheme for `n ≥ n₀` in
  `SkorokhodIcc T (ℝ × ℝ)`.

## Source correspondence

* Section 3, Theorem 3.1 (`main.tex` L337–347):
  `isHawkesProcessOnIcc_of_tendsto_schemePairD01Law`, `exists_isHawkesProcessOnIcc`,
  `tendsto_schemePairD01Law_of_isHawkesProcessOnIcc`,
  `tendsto_schemePairIccLaw_of_isHawkesProcessOnIcc`, `theorem_convergence`,
  `tendsto_canonicalHawkesIviScheme`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TopologicalSpace Topology
open scoped ENNReal NNReal BigOperators Uniformity unitInterval

namespace Papers.arxiv_2511_13554

private lemma clampUnit_eq_rescaleI {T : ℝ} (hT : 0 < T) (s : ℝ) :
    clampUnit T s = rescaleI T hT s :=
  Subtype.ext <| (clampUnit_coe T s).trans (rescaleI_apply T hT s).symm

private lemma volterraMap_snd_apply_rescaleI {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) (hK_int : IntegrableOn K (Icc 0 T))
    (t : I) (p : SkorokhodD01 × SkorokhodD01) :
    volterraMap T hT g₀ K hg₀_int hK_int p.2 t = volterraComp T g₀ K t p := by
  rw [volterraMap_apply, volterraComp_def]
  simp_rw [clampUnit_eq_rescaleI hT]

private lemma naturalFiltrationOfD01_snd_eq_countFiltration01 {T : ℝ} (hT : 0 < T)
    (t : Icc (0 : ℝ) T) :
    naturalFiltrationOfD01 T hT Prod.snd measurable_snd t.1 =
      countFiltration01 (rescaleI T hT t.1) := by
  rw [naturalFiltrationOfD01_apply, countFiltration01_apply]
  have hiff (u : I) : (u : ℝ) * T ≤ t.1 ↔ u ≤ rescaleI T hT t.1 := by
    change (u : ℝ) * T ≤ t.1 ↔ (u : ℝ) ≤ (rescaleI T hT t.1 : ℝ)
    rw [rescaleI_eq_div hT t.2.1 t.2.2, le_div_iff₀ hT]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ((hiff u).mp hu) le_rfl)
  · exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ((hiff u).mpr hu) le_rfl)

/-! ### 0. Joint Skorokhod Space `D([0, T], ℝ × ℝ)` Bridge -/

section JointSkorokhodSpace

private lemma isCadlag_prodMk {α E F : Type*} [Preorder α] [TopologicalSpace α]
    [TopologicalSpace E] [TopologicalSpace F] {f : α → E} {g : α → F}
    (hf : IsCadlag f) (hg : IsCadlag g) : IsCadlag (fun t ↦ (f t, g t)) := by
  refine ⟨fun t ↦ (hf.1 t).prodMk_nhds (hg.1 t), fun t ↦ ?_⟩
  obtain ⟨l₁, hl₁⟩ := hf.2 t
  obtain ⟨l₂, hl₂⟩ := hg.2 t
  exact ⟨(l₁, l₂), hl₁.prodMk_nhds hl₂⟩

/-- Canonical time-rescaling map from `SkorokhodD01 × SkorokhodD01` into the joint
single-time-change Skorokhod space `SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`). -/
@[nolint defsWithUnderscore]
def pairD01ToIcc (T : ℝ) (hT : 0 < T) (p : SkorokhodD01 × SkorokhodD01) :
    SkorokhodIcc T (ℝ × ℝ) :=
  ⟨fun t ↦ (p.1 ((iccZeroOneOrderIso T hT).symm t), p.2 ((iccZeroOneOrderIso T hT).symm t)),
    isCadlag_prodMk
      (isCadlag_comp_orderIso p.1.toIsCadlag (iccZeroOneOrderIso T hT).symm)
      (isCadlag_comp_orderIso p.2.toIsCadlag (iccZeroOneOrderIso T hT).symm)⟩

@[simp]
theorem pairD01ToIcc_apply {T : ℝ} (hT : 0 < T) (p : SkorokhodD01 × SkorokhodD01)
    (t : Icc (0 : ℝ) T) :
    pairD01ToIcc T hT p t =
      (p.1 ((iccZeroOneOrderIso T hT).symm t), p.2 ((iccZeroOneOrderIso T hT).symm t)) := by
  unfold pairD01ToIcc; rfl

/-- Canonical projection from `SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`) back to the rescaled
product space `SkorokhodD01 × SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def pairIccToD01 (T : ℝ) (hT : 0 < T) (x : SkorokhodIcc T (ℝ × ℝ)) :
    SkorokhodD01 × SkorokhodD01 :=
  (skorokhodIccToD01 hT (x.map Prod.fst continuous_fst),
    skorokhodIccToD01 hT (x.map Prod.snd continuous_snd))

@[simp]
theorem pairIccToD01_fst_apply {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T (ℝ × ℝ)) (u : I) :
    (pairIccToD01 T hT x).1 u = (x (iccZeroOneOrderIso T hT u)).1 := by
  unfold pairIccToD01; rfl

@[simp]
theorem pairIccToD01_snd_apply {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T (ℝ × ℝ)) (u : I) :
    (pairIccToD01 T hT x).2 u = (x (iccZeroOneOrderIso T hT u)).2 := by
  unfold pairIccToD01; rfl

@[simp]
theorem pairIccToD01_pairD01ToIcc {T : ℝ} (hT : 0 < T) (p : SkorokhodD01 × SkorokhodD01) :
    pairIccToD01 T hT (pairD01ToIcc T hT p) = p :=
  Prod.ext (SkorokhodD01.ext fun u ↦ by simp) (SkorokhodD01.ext fun u ↦ by simp)

@[simp]
theorem pairD01ToIcc_pairIccToD01 {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T (ℝ × ℝ)) :
    pairD01ToIcc T hT (pairIccToD01 T hT x) = x :=
  SkorokhodIcc.ext fun t ↦ Prod.ext (by simp) (by simp)

/-- Continuity of `pairIccToD01 T hT : SkorokhodIcc T (ℝ × ℝ) → SkorokhodD01 × SkorokhodD01`. -/
@[continuity]
theorem continuous_pairIccToD01 (T : ℝ) (hT : 0 < T) : Continuous (pairIccToD01 T hT) := by
  unfold pairIccToD01
  exact ((skorokhodIccEquivD01 hT).continuous.comp
    (SkorokhodIcc.continuous_map_of_uniformContinuous uniformContinuous_fst)).prodMk
    ((skorokhodIccEquivD01 hT).continuous.comp
      (SkorokhodIcc.continuous_map_of_uniformContinuous uniformContinuous_snd))

/-- Continuity of `pairD01ToIcc T hT` at any pair `(p.1, p.2)` whose first coordinate `p.1` is
continuous on `[0, 1]`. -/
theorem continuousAt_pairD01ToIcc_of_continuous_fst {T : ℝ} (hT : 0 < T)
    {p : SkorokhodD01 × SkorokhodD01} (hf : Continuous (p.1 : I → ℝ)) :
    ContinuousAt (pairD01ToIcc T hT) p := by
  refine (SkorokhodIcc.nhds_hasBasis (pairD01ToIcc T hT p)).tendsto_right_iff.mpr ?_
  rintro ⟨ε, U⟩ ⟨hε, hU⟩
  rcases Metric.mem_uniformity_dist.mp hU with ⟨δ, hδ, hδU⟩
  have huc : UniformContinuous (p.1 : I → ℝ) := CompactSpace.uniformContinuous_of_continuous hf
  rcases Metric.uniformContinuous_iff.mp huc (δ / 4) (by positivity) with ⟨η, hη, hpη⟩
  let γ : ℝ := min (ε / T) (min (δ / 4) η)
  have hγ : 0 < γ := lt_min (div_pos hε hT) (lt_min (by positivity) hη)
  filter_upwards [Metric.ball_mem_nhds p hγ] with r hr
  have hr' : max (dist r.1 p.1) (dist r.2 p.2) < γ := by simpa [Prod.dist_eq] using hr
  have hr1 : skorokhodJ1Dist p.1 r.1 < γ := by
    rw [← SkorokhodD01.dist_eq, dist_comm]; exact (le_max_left _ _).trans_lt hr'
  have hr2 : skorokhodJ1Dist p.2 r.2 < γ := by
    rw [← SkorokhodD01.dist_eq, dist_comm]; exact (le_max_right _ _).trans_lt hr'
  rcases exists_timeChange01_skorokhodJ1Cost_lt hr1 with ⟨mu, hmu⟩
  rcases exists_timeChange01_skorokhodJ1Cost_lt hr2 with ⟨lam, hlam⟩
  let τ : SkorokhodIcc.TimeChange T :=
    let e01 : I ≃o I :=
      { toEquiv := lam.toHomeomorph.toEquiv
        map_rel_iff' := lam.strictMono.le_iff_le }
    (iccZeroOneOrderIso T hT).symm.trans (e01.trans (iccZeroOneOrderIso T hT))
  refine ⟨τ, fun t ↦ ?_, fun t ↦ hδU ?_⟩
  · let u : I := (iccZeroOneOrderIso T hT).symm t
    have hlam_v : |(lam u : ℝ) - (u : ℝ)| < γ :=
      (abs_timeChange_sub_le_skorokhodJ1Cost p.2 r.2 lam u).trans_lt hlam
    have hsub : |(τ t : ℝ) - (t : ℝ)| = T * |(lam u : ℝ) - (u : ℝ)| := by
      have hτt : (τ t : ℝ) = (lam u : ℝ) * T := rfl
      have ht_eq : (t : ℝ) = (u : ℝ) * T := (div_mul_cancel₀ (t : ℝ) hT.ne').symm
      rw [hτt, ht_eq, show (lam u : ℝ) * T - (u : ℝ) * T = T * ((lam u : ℝ) - (u : ℝ)) by ring,
        abs_mul, abs_of_pos hT]
    rw [hsub]
    calc T * |(lam u : ℝ) - (u : ℝ)| < T * γ := mul_lt_mul_of_pos_left hlam_v hT
      _ ≤ T * (ε / T) := mul_le_mul_of_nonneg_left (min_le_left _ _) hT.le
      _ = ε := mul_div_cancel₀ ε hT.ne'
  · let u : I := (iccZeroOneOrderIso T hT).symm t
    have hτ_symm : (iccZeroOneOrderIso T hT).symm (τ t) = lam u :=
      (iccZeroOneOrderIso T hT).symm_apply_apply _
    change dist (pairD01ToIcc T hT p (τ t)) (pairD01ToIcc T hT r t) < δ
    rw [pairD01ToIcc_apply, pairD01ToIcc_apply, hτ_symm, Prod.dist_eq]
    refine max_lt ?_ ?_
    · change |p.1 (lam u) - r.1 u| < δ
      have hlam_dist : dist (lam u) u < η := by
        change |(lam u : ℝ) - (u : ℝ)| < η
        exact ((abs_timeChange_sub_le_skorokhodJ1Cost p.2 r.2 lam u).trans_lt hlam).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : |p.1 (lam u) - p.1 u| < δ / 4 := by simpa [Real.dist_eq] using hpη hlam_dist
      have hmu_dist : dist u (mu u) < η := by
        change |(u : ℝ) - (mu u : ℝ)| < η
        rw [abs_sub_comm]
        exact ((abs_timeChange_sub_le_skorokhodJ1Cost p.1 r.1 mu u).trans_lt hmu).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : |p.1 u - p.1 (mu u)| < δ / 4 := by simpa [Real.dist_eq] using hpη hmu_dist
      have h3 : |p.1 (mu u) - r.1 u| < δ / 4 :=
        ((abs_apply_sub_le_skorokhodJ1Cost p.1 r.1 mu u).trans_lt hmu).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
      linarith [abs_sub_le (p.1 (lam u)) (p.1 u) (r.1 u),
        abs_sub_le (p.1 u) (p.1 (mu u)) (r.1 u)]
    · change |p.2 (lam u) - r.2 u| < δ
      have h2 : |p.2 (lam u) - r.2 u| < γ :=
        (abs_apply_sub_le_skorokhodJ1Cost p.2 r.2 lam u).trans_lt hlam
      linarith [min_le_right (ε / T) (min (δ / 4) η), min_le_left (δ / 4) η]

private lemma t0Space_skorokhodIcc_one_prod : T0Space (SkorokhodIcc 1 (ℝ × ℝ)) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have _ : T2Space (SkorokhodIcc 1 ℝ) :=
    (skorokhodIccEquivD01 zero_lt_one).isEmbedding.t2Space
  have h1 : x.map Prod.fst continuous_fst = y.map Prod.fst continuous_fst :=
    (hxy.map (SkorokhodIcc.continuous_map_of_uniformContinuous uniformContinuous_fst)).eq
  have h2 : x.map Prod.snd continuous_snd = y.map Prod.snd continuous_snd :=
    (hxy.map (SkorokhodIcc.continuous_map_of_uniformContinuous uniformContinuous_snd)).eq
  refine SkorokhodIcc.ext fun t ↦ Prod.ext ?_ ?_
  · exact DFunLike.congr_fun h1 t
  · exact DFunLike.congr_fun h2 t

private lemma isCountablyGenerated_uniformity_skorokhodIcc_one_prod :
    (𝓤 (SkorokhodIcc 1 (ℝ × ℝ))).IsCountablyGenerated := by
  have hb : (𝓤 (SkorokhodIcc 1 (ℝ × ℝ))).HasBasis (fun _ : ℕ × ℕ ↦ True)
      (fun k : ℕ × ℕ ↦ SkorokhodIcc.skorokhodEntourage 1 (1 / ((k.1 : ℝ) + 1))
        {p : (ℝ × ℝ) × (ℝ × ℝ) | dist p.1 p.2 < 1 / ((k.2 : ℝ) + 1)}) := by
    refine ⟨fun U ↦ ?_⟩
    rw [SkorokhodIcc.uniformity_hasBasis.mem_iff]
    constructor
    · rintro ⟨⟨ε, V⟩, ⟨hε, hV⟩, hsub⟩
      rcases Metric.mem_uniformity_dist.mp hV with ⟨δ, hδ, hδV⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨(m, n), trivial,
        (SkorokhodIcc.skorokhodEntourage_mono hm.le fun p hp ↦ ?_).trans hsub⟩
      exact hδV (lt_trans hp hn)
    · rintro ⟨⟨m, n⟩, -, hsub⟩
      refine ⟨(1 / ((m : ℝ) + 1), {p : (ℝ × ℝ) × (ℝ × ℝ) | dist p.1 p.2 < 1 / ((n : ℝ) + 1)}),
        ⟨by positivity, Metric.dist_mem_uniformity (by positivity)⟩, hsub⟩
  exact hb.isCountablyGenerated

private noncomputable def gridPt01 (m k : ℕ) : I :=
  ⟨min ((k : ℝ) / (m : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma gridPt01_coe {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    (gridPt01 m k : ℝ) = (k : ℝ) / (m : ℝ) := by
  change min ((k : ℝ) / (m : ℝ)) 1 = (k : ℝ) / (m : ℝ)
  exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hk))

private noncomputable def stepIcc01Fin (n : ℕ) (v : Fin (n + 2) → ℝ × ℝ) :
    SkorokhodIcc 1 (ℝ × ℝ) :=
  pairD01ToIcc 1 zero_lt_one
    (flatRightInterpD01 (fun k ↦ (v ⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩).1)
        (n + 1),
      flatRightInterpD01 (fun k ↦ (v ⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩).2)
        (n + 1))

private lemma continuous_stepIcc01Fin (n : ℕ) : Continuous (stepIcc01Fin n) := by
  refine continuous_iff_continuousAt.mpr fun v ↦
    (SkorokhodIcc.nhds_hasBasis (stepIcc01Fin n v)).tendsto_right_iff.mpr ?_
  rintro ⟨ε, U⟩ ⟨hε, hU⟩
  rcases Metric.mem_uniformity_dist.mp hU with ⟨δ, hδ, hδU⟩
  filter_upwards [Metric.ball_mem_nhds v hδ] with w hw
  refine ⟨OrderIso.refl _, fun t ↦ by simpa using hε, fun t ↦ hδU ?_⟩
  let idx : Fin (n + 2) :=
    ⟨min ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h1 : stepIcc01Fin n v t = v idx := by
    simp [stepIcc01Fin, pairD01ToIcc_apply, flatRightInterpD01_apply, idx]
  have h2 : stepIcc01Fin n w t = w idx := by
    simp [stepIcc01Fin, pairD01ToIcc_apply, flatRightInterpD01_apply, idx]
  rw [OrderIso.refl_apply, h1, h2]
  exact (dist_le_pi_dist v w idx).trans_lt (by simpa [dist_comm] using hw)

private noncomputable def stepIcc01 (n : ℕ) (p : SkorokhodD01 × SkorokhodD01) :
    SkorokhodIcc 1 (ℝ × ℝ) :=
  stepIcc01Fin n fun k ↦ (p.1 (gridPt01 (n + 1) k.1), p.2 (gridPt01 (n + 1) k.1))

private lemma stepIcc01_apply (n : ℕ) (p : SkorokhodD01 × SkorokhodD01) (u : I) :
    stepIcc01 n p u =
      (p.1 (gridPt01 (n + 1) (min ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ (n + 1))),
        p.2 (gridPt01 (n + 1) (min ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ (n + 1)))) := by
  simp [stepIcc01, stepIcc01Fin, pairD01ToIcc_apply, flatRightInterpD01_apply]

private lemma measurable_stepIcc01 (n : ℕ) : Measurable (stepIcc01 n) :=
  (continuous_stepIcc01Fin n).measurable.comp <| measurable_pi_iff.mpr fun _ ↦
    ((SkorokhodD01.measurable_eval _).comp measurable_fst).prodMk
      ((SkorokhodD01.measurable_eval _).comp measurable_snd)

private lemma exists_mem_Ico_part01 {k : ℕ} {s : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ x ∧ x < s j.succ := by
  classical
  let A : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ s i ≤ x
  have h0A : (0 : Fin (k + 2)) ∈ A := by simp [A, hs0, hx0]
  let m : Fin (k + 2) := A.max' ⟨0, h0A⟩
  have hm_le : s m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.1, hm_lt⟩
  have hj_cast : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hj_cast.symm ▸ hm_le, ?_⟩
  by_contra! hle
  have hle_max := Finset.le_max' A j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  exact not_lt_of_ge (hj_cast ▸ hle_max) j.castSucc_lt_succ

private lemma fin_sum_succ_sub_castSucc01 {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private noncomputable def pwLin01 (k : ℕ) (s t : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (k + 1),
    (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
      (max (s j.castSucc) (min (s j.succ) x) - s j.castSucc)

private lemma monotone_pwLin01 (k : ℕ) {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) : Monotone (pwLin01 k s t) :=
  fun _ _ hxy ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl hxy)) _)
    (div_nonneg (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j))))

private lemma pwLin01_eq_on_Icc {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (ht0 : t 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : s m.castSucc ≤ x) (hx_le : x ≤ s m.succ) :
    pwLin01 k s t x =
      t m.castSucc +
        (t m.succ - t m.castSucc) / (s m.succ - s m.castSucc) * (x - s m.castSucc) := by
  let val : ℝ :=
    t m.castSucc + (t m.succ - t m.castSucc) / (s m.succ - s m.castSucc) * (x - s m.castSucc)
  let F : Fin (k + 2) → ℝ := fun i ↦ if i ≤ m.castSucc then t i else val
  have hterms : ∀ j : Fin (k + 1),
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
        (max (s j.castSucc) (min (s j.succ) x) - s j.castSucc) = F j.succ - F j.castSucc := by
    intro j; dsimp only [F]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · have hj_succ : j.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      simp only [hj_succ, (Fin.castSucc_le_succ j).trans hj_succ, ↓reduceIte,
        min_eq_left ((hs.monotone hj_succ).trans hx_ge),
        max_eq_right (hs.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (hs j.castSucc_lt_succ).ne')]
    · simp only [not_le.mpr j.castSucc_lt_succ, le_rfl, ↓reduceIte, min_eq_right hx_le,
        max_eq_right hx_ge, val]; ring
    · have hx_cs : x ≤ s j.castSucc :=
        hx_le.trans (hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      simp only [not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt),
        not_le.mpr ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ), ↓reduceIte,
        min_eq_right (hx_cs.trans (hs.monotone (Fin.castSucc_le_succ j))),
        max_eq_left hx_cs, sub_self, mul_zero]
  unfold pwLin01
  rw [Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc01 F]
  simp [F, ht0, not_le.mpr (Fin.castSucc_lt_last m), val]

private lemma pwLin01_maps_Ico {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (ht0 : t 0 = 0) (ht : StrictMono t) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : s m.castSucc ≤ x) (hx_lt : x < s m.succ) :
    t m.castSucc ≤ pwLin01 k s t x ∧ pwLin01 k s t x < t m.succ := by
  rw [pwLin01_eq_on_Icc hs ht0 m hx_ge hx_lt.le]
  have hden : 0 < s m.succ - s m.castSucc := sub_pos.mpr (hs m.castSucc_lt_succ)
  have hnum : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg hnum.le hden.le)
    (sub_nonneg.mpr hx_ge)), ?_⟩
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx_lt (s m.castSucc)) (div_pos hnum hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private lemma pwLin01_apply_node {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (ht0 : t 0 = 0) (i : Fin (k + 2)) : pwLin01 k s t (s i) = t i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simpa [ht0] using pwLin01_eq_on_Icc hs ht0 0 le_rfl (hs.monotone (Fin.zero_le _))
  · rw [pwLin01_eq_on_Icc hs ht0 j (hs.monotone (Fin.castSucc_le_succ j)) le_rfl]
    field_simp [sub_ne_zero.mpr (hs j.castSucc_lt_succ).ne']; ring

private lemma pwLin01_left_inv {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    pwLin01 k t s (pwLin01 k s t x) = x := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · rw [← hs1, pwLin01_apply_node hs ht0, ht1, ← ht1, pwLin01_apply_node ht hs0, hs1]
  · obtain ⟨m, hm_ge, hm_lt⟩ := exists_mem_Ico_part01 hs0 hs1 hx0 hx_lt
    have hmaps := pwLin01_maps_Ico hs ht0 ht m hm_ge hm_lt
    rw [pwLin01_eq_on_Icc ht hs0 m hmaps.1 hmaps.2.le, pwLin01_eq_on_Icc hs ht0 m hm_ge hm_lt.le]
    field_simp [sub_ne_zero.mpr (hs m.castSucc_lt_succ).ne',
      sub_ne_zero.mpr (ht m.castSucc_lt_succ).ne']; ring

private lemma pwLin01_sub_abs_le {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ i : Fin (k + 2), |t i - s i| ≤ ε) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |pwLin01 k s t x - x| ≤ ε := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · rw [← hs1, pwLin01_apply_node hs ht0, ht1, hs1, sub_self, abs_zero]; exact hε
  · obtain ⟨m, hm_ge, hm_lt⟩ := exists_mem_Ico_part01 hs0 hs1 hx0 hx_lt
    rw [pwLin01_eq_on_Icc hs ht0 m hm_ge hm_lt.le]
    let α : ℝ := (x - s m.castSucc) / (s m.succ - s m.castSucc)
    have hden : 0 < s m.succ - s m.castSucc := sub_pos.mpr (hs m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm_ge) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm_lt.le _)
    rw [show t m.castSucc +
        (t m.succ - t m.castSucc) / (s m.succ - s m.castSucc) * (x - s m.castSucc) - x =
        (1 - α) * (t m.castSucc - s m.castSucc) + α * (t m.succ - s m.succ) by
      dsimp only [α]; field_simp [hden.ne']; ring]
    have hmid : |(1 - α) * (t m.castSucc - s m.castSucc) + α * (t m.succ - s m.succ)| ≤
        (1 - α) * ε + α * ε := (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
      exact add_le_add (mul_le_mul_of_nonneg_left (hclose m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (hclose m.succ) hα0)
    exact hmid.trans_eq (by ring)

private lemma tendsto_stepIcc01 (p : SkorokhodD01 × SkorokhodD01) :
    Tendsto (fun n ↦ stepIcc01 n p) atTop (𝓝 (pairD01ToIcc 1 zero_lt_one p)) := by
  let x : SkorokhodIcc 1 (ℝ × ℝ) := pairD01ToIcc 1 zero_lt_one p
  refine (SkorokhodIcc.nhds_hasBasis x).tendsto_right_iff.mpr ?_
  rintro ⟨ε, U⟩ ⟨hε, hU⟩
  rcases Metric.mem_uniformity_dist.mp hU with ⟨δ, hδ, hδU⟩
  let η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨k, tI, ht0, ht1, ht_mono, ht_osc⟩ :=
    PaperLib.ProbabilityTheory.SkorokhodIcc.exists_osc_partition x (half_pos hη)
  let t : Fin (k + 2) → ℝ := fun i ↦ (tI i : ℝ)
  have ht0_r : t 0 = 0 := by simp [t, ht0]
  have ht1_r : t (Fin.last (k + 1)) = 1 := by simp [t, ht1]
  have ht_mono_r : StrictMono t := fun _ _ h ↦ Subtype.coe_lt_coe.mpr (ht_mono h)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦ t j.succ - t j.castSucc
  have hgap_pos : 0 < gap := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun j _ ↦ sub_pos.mpr (ht_mono_r j.castSucc_lt_succ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min (half_pos hη) (half_pos hgap_pos))
  filter_upwards [eventually_ge_atTop N₀] with n hn
  let q : ℝ := ((n + 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq_inv : 1 / q < min (η / 2) (gap / 2) := (one_div_le_one_div_of_le (by positivity)
    (by dsimp [q]; exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN₀
  let s : Fin (k + 2) → ℝ := fun i ↦ (⌈q * t i⌉₊ : ℝ) / q
  have hs_ge_t : ∀ i, t i ≤ s i := fun i ↦ (le_div_iff₀' hq_pos).mpr (Nat.le_ceil (q * t i))
  have hs_lt_t : ∀ i, s i ≤ t i + 1 / q := fun i ↦ by
    have hceil : (⌈q * t i⌉₊ : ℝ) ≤ q * t i + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hq_pos.le (tI i).2.1)).le
    dsimp [s]; rw [div_le_iff₀' hq_pos]; linarith [mul_one_div_cancel hq_pos.ne']
  have hs0 : s 0 = 0 := by simp [s, ht0_r]
  have hs1 : s (Fin.last (k + 1)) = 1 := by
    simp only [s, ht1_r, mul_one, q]
    have hq_nat : ⌈((n + 1 : ℕ) : ℝ)⌉₊ = n + 1 := Nat.ceil_natCast (n + 1)
    rw [hq_nat, div_self hq_pos.ne']
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    linarith [Finset.inf'_le (fun j : Fin (k + 1) ↦ t j.succ - t j.castSucc) (Finset.mem_univ j),
      hs_lt_t j.castSucc, hs_ge_t j.succ, hq_inv.trans_le (min_le_right _ _)]
  have hmem : ∀ u : I, pwLin01 k s t u.1 ∈ I := fun u ↦ by
    have h0 : pwLin01 k s t 0 = 0 := by
      simpa [hs0, ht0_r] using pwLin01_apply_node hs_mono ht0_r 0
    have h1 : pwLin01 k s t 1 = 1 := by
      simpa [hs1, ht1_r] using pwLin01_apply_node hs_mono ht0_r (Fin.last (k + 1))
    exact ⟨h0.symm.trans_le (monotone_pwLin01 k hs_mono ht_mono_r u.2.1),
      (monotone_pwLin01 k hs_mono ht_mono_r u.2.2).trans_eq h1⟩
  have hmem_inv : ∀ u : I, pwLin01 k t s u.1 ∈ I := fun u ↦ by
    have h0 : pwLin01 k t s 0 = 0 := by
      simpa [ht0_r, hs0] using pwLin01_apply_node ht_mono_r hs0 0
    have h1 : pwLin01 k t s 1 = 1 := by
      simpa [ht1_r, hs1] using pwLin01_apply_node ht_mono_r hs0 (Fin.last (k + 1))
    exact ⟨h0.symm.trans_le (monotone_pwLin01 k ht_mono_r hs_mono u.2.1),
      (monotone_pwLin01 k ht_mono_r hs_mono u.2.2).trans_eq h1⟩
  let fwd : I → I := fun u ↦ ⟨pwLin01 k s t u.1, hmem u⟩
  let bwd : I → I := fun u ↦ ⟨pwLin01 k t s u.1, hmem_inv u⟩
  have hli : ∀ u, bwd (fwd u) = u := fun u ↦
    Subtype.ext (pwLin01_left_inv hs0 hs1 hs_mono ht0_r ht1_r ht_mono_r u.2.1 u.2.2)
  let γ : SkorokhodIcc.TimeChange 1 :=
    { toFun := fwd
      invFun := bwd
      left_inv := hli
      right_inv := fun u ↦
        Subtype.ext (pwLin01_left_inv ht0_r ht1_r ht_mono_r hs0 hs1 hs_mono u.2.1 u.2.2)
      map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ Subtype.coe_le_coe.mp (by
          have h' : pwLin01 k t s (fwd u).1 ≤ pwLin01 k t s (fwd v).1 :=
            monotone_pwLin01 k ht_mono_r hs_mono h
          simpa only [show pwLin01 k t s (fwd u).1 = u.1 from congrArg Subtype.val (hli u),
            show pwLin01 k t s (fwd v).1 = v.1 from congrArg Subtype.val (hli v)] using h'),
        fun h ↦ monotone_pwLin01 k hs_mono ht_mono_r h⟩ }
  have hclose : ∀ i : Fin (k + 2), |t i - s i| ≤ 1 / q := fun i ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs_ge_t i))]; linarith [hs_lt_t i]
  refine ⟨γ, fun u ↦ ?_, fun u ↦ hδU ?_⟩
  · have hq_lt : 1 / q < ε := by
      linarith [hq_inv, min_le_left (η / 2) (gap / 2), min_le_left ε δ]
    exact (pwLin01_sub_abs_le hs0 hs1 hs_mono ht0_r ht1_r (by positivity) hclose
      u.2.1 u.2.2).trans_lt hq_lt
  · change dist (x (γ u)) (stepIcc01 n p u) < δ
    have h1 (w : I) : (iccZeroOneOrderIso 1 zero_lt_one).symm w = w := Subtype.ext (div_one _)
    rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
    · have hu_eq : u = 1 := Subtype.ext hu1
      have hγ1 : γ u = 1 := by
        subst hu_eq
        refine Subtype.ext ?_
        change pwLin01 k s t 1 = 1
        simpa [hs1, ht1_r] using pwLin01_apply_node hs_mono ht0_r (Fin.last (k + 1))
      have hstep1 : stepIcc01 n p 1 = x 1 := by
        rw [stepIcc01_apply]
        have hfl : ⌊((n + 1 : ℕ) : ℝ) * ((1 : I) : ℝ)⌋₊ = n + 1 := by
          rw [Set.Icc.coe_one, mul_one, Nat.floor_natCast]
        have hgp : gridPt01 (n + 1) (n + 1) = 1 := Subtype.ext <| by
          rw [gridPt01_coe (Nat.succ_pos n) le_rfl,
            div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
          rfl
        rw [hfl, min_self, hgp]
        simp [x, pairD01ToIcc_apply, h1]
      rw [hγ1, hu_eq, hstep1, dist_self]; exact hδ
    · obtain ⟨m, hm_ge, hm_lt⟩ := exists_mem_Ico_part01 hs0 hs1 u.2.1 hu_lt
      have hmaps := pwLin01_maps_Ico hs_mono ht0_r ht_mono_r m hm_ge hm_lt
      let idx : ℕ := ⌊q * (u : ℝ)⌋₊
      have hidx_le : idx ≤ n + 1 := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left u.2.2 hq_pos.le; linarith)
      have hceil_le_idx : ⌈q * t m.castSucc⌉₊ ≤ idx := Nat.le_floor ((div_le_iff₀' hq_pos).mp hm_ge)
      have hidx_lt_ceil : idx < ⌈q * t m.succ⌉₊ := by
        by_contra! hge
        exact not_le_of_gt ((lt_div_iff₀' hq_pos).mp hm_lt)
          ((Nat.cast_le.mpr hge).trans (Nat.floor_le (mul_nonneg hq_pos.le u.2.1)))
      let gPt : I := gridPt01 (n + 1) idx
      have hgPt_coe : (gPt : ℝ) = (idx : ℝ) / q := gridPt01_coe (Nat.succ_pos n) hidx_le
      have hgPt_ge : tI m.castSucc ≤ gPt := Subtype.coe_le_coe.mp <| by
        rw [hgPt_coe]
        exact (le_div_iff₀' hq_pos).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le_idx))
      have hgPt_lt : gPt < tI m.succ := Subtype.coe_lt_coe.mp <| by
        rw [hgPt_coe]; exact (div_lt_iff₀' hq_pos).mpr (Nat.lt_ceil.mp hidx_lt_ceil)
      have hstep_eq : stepIcc01 n p u = x gPt := by
        rw [stepIcc01_apply]
        change (p.1 (gridPt01 (n + 1) (min idx (n + 1))),
            p.2 (gridPt01 (n + 1) (min idx (n + 1)))) = x gPt
        rw [min_eq_left hidx_le]
        simp [x, pairD01ToIcc_apply, h1, gPt]
      rw [hstep_eq]
      exact (ht_osc m (γ u) gPt hmaps.1 hmaps.2 hgPt_ge hgPt_lt).trans_le
        ((half_le_self hη.le).trans (min_le_right _ _))

/-- Borel measurability of
`pairD01ToIcc T hT : SkorokhodD01 × SkorokhodD01 → SkorokhodIcc T (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_pairD01ToIcc (T : ℝ) (hT : 0 < T) : Measurable (pairD01ToIcc T hT) := by
  have hm1 : Measurable (pairD01ToIcc 1 zero_lt_one) := by
    have : T0Space (SkorokhodIcc 1 (ℝ × ℝ)) := t0Space_skorokhodIcc_one_prod
    have : (𝓤 (SkorokhodIcc 1 (ℝ × ℝ))).IsCountablyGenerated :=
      isCountablyGenerated_uniformity_skorokhodIcc_one_prod
    have : MetrizableSpace (SkorokhodIcc 1 (ℝ × ℝ)) := UniformSpace.metrizableSpace
    exact measurable_of_tendsto_metrizable measurable_stepIcc01
      (tendsto_pi_nhds.mpr tendsto_stepIcc01)
  have hcomp : pairD01ToIcc T hT =
      (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT).symm ∘
        pairD01ToIcc 1 zero_lt_one := by
    have h1 (u : I) : (iccZeroOneOrderIso 1 zero_lt_one).symm u = u := Subtype.ext (div_one _)
    ext p t
    · simp [pairD01ToIcc_apply, h1]
    · simp [pairD01ToIcc_apply, h1]
  rw [hcomp]
  exact (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT).symm.continuous.measurable.comp hm1

namespace HawkesIviScheme

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-- Joint trajectory `t ↦ (Λ_t^n(ω), N_t^n(ω))` in the single-time-change Skorokhod space
`SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`). -/
@[nolint defsWithUnderscore]
def schemePairIcc (ω : Ω) : SkorokhodIcc T (ℝ × ℝ) :=
  pairD01ToIcc T S.hT (S.schemeLambdaD01 ω, S.schemeCountD01 ω)

@[simp]
theorem schemePairIcc_apply (ω : Ω) (t : Icc (0 : ℝ) T) :
    S.schemePairIcc ω t = (S.schemeLambda t.1 ω, S.schemeCount t.1 ω) := by
  unfold schemePairIcc
  simp only [pairD01ToIcc_apply, schemeLambdaD01_apply, schemeCountD01_apply]
  ext
  · rw [coe_iccZeroOneOrderIso_symm, div_mul_cancel₀ _ S.hT.ne']
  · rw [coe_iccZeroOneOrderIso_symm, div_mul_cancel₀ _ S.hT.ne']

/-- Borel measurability of `S.schemePairIcc : Ω → SkorokhodIcc T (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_schemePairIcc : Measurable S.schemePairIcc :=
  (measurable_pairD01ToIcc T S.hT).comp
    (S.measurable_schemeLambdaD01.prodMk S.measurable_schemeCountD01)

/-- Joint law of `(Λ^n, N^n)` in `SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`). -/
@[nolint defsWithUnderscore]
def schemePairIccLaw : ProbabilityMeasure (SkorokhodIcc T (ℝ × ℝ)) :=
  ⟨P.map S.schemePairIcc,
    (Measure.isProbabilityMeasure_map_iff
      S.measurable_schemePairIcc.aemeasurable).mpr inferInstance⟩

@[simp]
theorem coe_schemePairIccLaw :
    (S.schemePairIccLaw : Measure (SkorokhodIcc T (ℝ × ℝ))) = P.map S.schemePairIcc := by
  unfold schemePairIccLaw; rfl

theorem schemePairIccLaw_eq_map :
    S.schemePairIccLaw = S.schemePairD01Law.map (pairD01ToIcc T S.hT) := by
  ext s hs
  rw [ProbabilityMeasure.map_apply' _ (measurable_pairD01ToIcc T S.hT).aemeasurable hs,
    coe_schemePairIccLaw, coe_schemePairD01Law,
    Measure.map_apply S.measurable_schemePairIcc hs,
    Measure.map_apply (S.measurable_schemeLambdaD01.prodMk S.measurable_schemeCountD01)
      ((measurable_pairD01ToIcc T S.hT) hs)]
  rfl

end HawkesIviScheme

end JointSkorokhodSpace

/-! ### 1. Accumulation Points as Finite-Horizon Hawkes Processes -/

section AccumulationPoint

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ}
  (hν : Tendsto ν atTop atTop) (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
  {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
  {μ_lim : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01)}
  (hlim : Tendsto (fun j ↦ (S (φ j)).schemePairD01Law) atTop (𝓝 μ_lim))
include hν S hφ hlim

/-- Any weak accumulation point `μ_lim` of `(Λ^{ν_k}, N^{ν_k})` induces a finite-horizon Hawkes
process `(volterraMap ... p.2, p.2)` on `(SkorokhodD01 × SkorokhodD01, μ_lim)` whose joint law
equals `μ_lim`. -/
theorem isHawkesProcessOnIcc_of_tendsto_schemePairD01Law :
    IsHawkesProcessOnIcc (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))
        T (S 0).hT g₀ K (fun p ↦ volterraMap T (S 0).hT g₀ K (S 0).hg₀_int (S 0).hK_int p.2)
        Prod.snd ∧
      ((μ_lim : Measure (SkorokhodD01 × SkorokhodD01)).map
          (fun p ↦ (volterraMap T (S 0).hT g₀ K (S 0).hg₀_int (S 0).hK_int p.2, p.2)) =
        (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))) := by
  have hT := (S 0).hT
  have hg₀_int := (S 0).hg₀_int
  have hK_int := (S 0).hK_int
  let Λ_v : SkorokhodD01 × SkorokhodD01 → SkorokhodD01 :=
    fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2
  have hae_eq : (fun p : SkorokhodD01 × SkorokhodD01 ↦ Λ_v p) =ᵐ[(μ_lim : Measure _)]
      Prod.fst := by
    filter_upwards [ae_limit_volterra hν S hφ hlim] with p hp
    refine SkorokhodD01.ext fun u ↦ ?_
    dsimp only [Λ_v]
    rw [volterraMap_apply, hp u]
    simp_rw [clampUnit_eq_rescaleI hT]
  have h_isHawkes : IsHawkesProcessOnIcc (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))
      T hT g₀ K Λ_v Prod.snd := by
    refine
      { measurable_Lambda := (measurable_volterraMap T hT g₀ K hg₀_int hK_int).comp measurable_snd
        measurable_N := measurable_snd
        ae_Lambda_props := by
          filter_upwards [ae_limit_Lambda_props hν S hφ hlim, hae_eq] with p hpL hpeq
          rwa [hpeq]
        ae_N_counting := by
          filter_upwards [ae_limit_count_props hν S hφ hlim] with p ⟨h0, hm, hn, hj⟩
          refine isCountingPathOnIcc_iff.mpr ⟨h0, hm, hn, fun u hu ↦
            ⟨leftLimAt p.2 u, tendsto_nhdsLT_leftLimAt p.2 hu, ?_⟩⟩
          have habs := (abs_jumpAt_le_maxJumpFunctional p.2 u).trans hj
          rw [jumpAt_def] at habs
          exact (le_abs_self _).trans habs
        ae_volterra := ae_of_all _ fun p u ↦ volterraMap_apply T hT g₀ K hg₀_int hK_int p.2 u
        martingale_compensated := ?_ }
    have hmg := martingale_limit_compensated_volterra hν S hφ hlim
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · rw [naturalFiltrationOfD01_snd_eq_countFiltration01 hT t]
      have hsm := hmg.stronglyAdapted (rescaleI T hT t.1)
      dsimp only [Λ_v]
      simp_rw [← volterraMap_snd_apply_rescaleI hT hg₀_int hK_int] at hsm
      exact hsm
    · rw [naturalFiltrationOfD01_snd_eq_countFiltration01 hT s]
      have hce := hmg.condExp_ae_eq (monotone_rescaleI T hT hst)
      dsimp only [Λ_v]
      simp_rw [← volterraMap_snd_apply_rescaleI hT hg₀_int hK_int] at hce
      exact hce
  refine ⟨h_isHawkes, ?_⟩
  have hpair_ae : (fun p : SkorokhodD01 × SkorokhodD01 ↦ (Λ_v p, p.2)) =ᵐ[(μ_lim : Measure _)]
      id := hae_eq.mono fun p hp ↦ Prod.ext hp rfl
  rw [Measure.map_congr hpair_ae, Measure.map_id]

end AccumulationPoint

/-! ### 2. Existence and Weak Convergence (Theorem 3.1) -/

section ConvergenceTheorem

/-- Existence of a finite-horizon Hawkes process on `[0, T]` for arbitrary `0 < T` and
nonnegative `L¹([0, T])` kernels `g₀, K` (obtained as a weak accumulation point of the canonical
Hawkes iVi simulation scheme via Prokhorov's theorem). -/
theorem exists_isHawkesProcessOnIcc {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ μ_hawkes : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))
          T hT g₀ K (fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2) Prod.snd ∧
        ((μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)).map
            (fun p ↦ (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2)) =
          (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))) := by
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := exists_n0_kernelWeight_zero_lt_one hT hK_int
  let ν : ℕ → ℕ := fun k ↦ n₀ + k
  have hν : Tendsto ν atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left k n₀) tendsto_id
  let S : ∀ k : ℕ, HawkesIviScheme (canonicalSchemeMeasure T g₀ K (ν k)
      (hn₀ (ν k) (Nat.le_add_right n₀ k))) T g₀ K (ν k) := fun k ↦
    canonicalHawkesIviScheme T g₀ K (ν k) hT hg₀_nn hg₀_int hK_nn hK_int
      (hn₀_pos.trans (Nat.le_add_right n₀ k)) (hn₀ (ν k) (Nat.le_add_right n₀ k))
  let μs : ℕ → ProbabilityMeasure (SkorokhodD01 × SkorokhodD01) :=
    fun k ↦ (S k).schemePairD01Law
  have hTight : IsTightMeasureSet
      (Set.range fun k ↦ (μs k : Measure (SkorokhodD01 × SkorokhodD01))) := by
    simpa only [μs, HawkesIviScheme.coe_schemePairD01Law] using
      isTightMeasureSet_schemePairD01 hν S
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine hTight.subset ?_
    rintro - ⟨ν', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨μ_lim, -, φ, hφ_mono, hlim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self k)
  exact ⟨μ_lim, isHawkesProcessOnIcc_of_tendsto_schemePairD01Law hν S hφ_mono.tendsto_atTop hlim⟩

/-- **Weak convergence in `SkorokhodD01 × SkorokhodD01`**: for any sequence of Hawkes iVi schemes
`S k` with step counts `ν k → ∞` and any finite-horizon Hawkes process `(Λ, N)` on `[0, T]`, the
joint laws `(Λ^{ν_k}, N^{ν_k})` converge weakly in `SkorokhodD01 × SkorokhodD01` to the law of
`(Λ, N)`. -/
theorem tendsto_schemePairD01Law_of_isHawkesProcessOnIcc
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
    {Λ N : Ω' → SkorokhodD01} (hH : IsHawkesProcessOnIcc P' T hT g₀ K Λ N) :
    let μ_target : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01) :=
      (P'.map fun ω ↦ (Λ ω, N ω)).toProbabilityMeasure
    Tendsto (fun k ↦ (S k).schemePairD01Law) atTop (𝓝 μ_target) := by
  intro μ_target
  have _ : IsProbabilityMeasure (P'.map fun ω ↦ (Λ ω, N ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      (hH.measurable_Lambda.prodMk hH.measurable_N).aemeasurable).mpr inferInstance
  have hTight : IsTightMeasureSet
      (Set.range fun k ↦ ((S k).schemePairD01Law : Measure (SkorokhodD01 × SkorokhodD01))) := by
    simpa only [HawkesIviScheme.coe_schemePairD01Law] using isTightMeasureSet_schemePairD01 hν S
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight
    fun φ μ_lim hφ_mono hlim ↦ ?_
  obtain ⟨hH_lim, hmap_lim⟩ :=
    isHawkesProcessOnIcc_of_tendsto_schemePairD01Law hν S hφ_mono.tendsto_atTop hlim
  have huniq := hawkesProcessOnIcc_uniqueness_in_law hT hg₀_nn hg₀_int hK_nn hK_int hH_lim hH
  rw [hmap_lim] at huniq
  exact ProbabilityMeasure.toMeasure_injective <| by
    simpa only [μ_target, Measure.coe_toProbabilityMeasure] using huniq

/-- **Weak convergence to any finite-horizon Hawkes process in `SkorokhodIcc T (ℝ × ℝ)`**
(Theorem 3.1, `main.tex` L337–347): for any sequence of Hawkes iVi schemes
`S k` with step counts `ν k → ∞` and any finite-horizon Hawkes process `(Λ, N)` on `[0, T]`, the
joint laws `(Λ^{ν_k}, N^{ν_k})` converge weakly in the joint single-time-change Skorokhod space
`SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`) to the law of `(Λ, N)`. -/
theorem tendsto_schemePairIccLaw_of_isHawkesProcessOnIcc
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
    {Λ N : Ω' → SkorokhodD01} (hH : IsHawkesProcessOnIcc P' T hT g₀ K Λ N) :
    let μ_target : ProbabilityMeasure (SkorokhodIcc T (ℝ × ℝ)) :=
      (P'.map fun ω ↦ pairD01ToIcc T hT (Λ ω, N ω)).toProbabilityMeasure
    Tendsto (fun k ↦ (S k).schemePairIccLaw) atTop (𝓝 μ_target) := by
  intro μ_target
  have hmeas_pair : Measurable (fun ω ↦ (Λ ω, N ω)) := hH.measurable_Lambda.prodMk hH.measurable_N
  have hmeas_icc : Measurable (fun ω ↦ pairD01ToIcc T hT (Λ ω, N ω)) :=
    (measurable_pairD01ToIcc T hT).comp hmeas_pair
  have _ : IsProbabilityMeasure (P'.map fun ω ↦ (Λ ω, N ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_pair.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P'.map fun ω ↦ pairD01ToIcc T hT (Λ ω, N ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_icc.aemeasurable).mpr inferInstance
  let μ_prod : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01) :=
    (P'.map fun ω ↦ (Λ ω, N ω)).toProbabilityMeasure
  have htend_prod : Tendsto (fun k ↦ (S k).schemePairD01Law) atTop (𝓝 μ_prod) :=
    tendsto_schemePairD01Law_of_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int hν S hH
  have hcont_fst : ∀ᵐ p ∂(μ_prod : Measure (SkorokhodD01 × SkorokhodD01)),
      Continuous (p.1 : I → ℝ) := by
    rw [show (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) = P'.map fun ω ↦ (Λ ω, N ω) from by
      simp [μ_prod]]
    exact (ae_map_iff hmeas_pair.aemeasurable
      (measurable_fst isClosed_continuous_skorokhodD01.measurableSet)).mpr
      (hH.ae_Lambda_props.mono fun _ hω ↦ hω.1)
  have hcont_ae : ∀ᵐ p ∂(μ_prod : Measure (SkorokhodD01 × SkorokhodD01)),
      ContinuousAt (pairD01ToIcc T hT) p :=
    hcont_fst.mono fun p hp ↦ continuousAt_pairD01ToIcc_of_continuous_fst hT hp
  have htend_map := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
    htend_prod (measurable_pairD01ToIcc T hT) hcont_ae
  have htarget_eq : μ_prod.map (pairD01ToIcc T hT) = μ_target := by
    ext s hs
    rw [ProbabilityMeasure.map_apply' _ (measurable_pairD01ToIcc T hT).aemeasurable hs]
    simp only [μ_prod, μ_target, Measure.coe_toProbabilityMeasure]
    rw [Measure.map_apply hmeas_pair ((measurable_pairD01ToIcc T hT) hs),
      Measure.map_apply hmeas_icc hs]
    rfl
  rw [htarget_eq] at htend_map
  have hscheme_eq : (fun k ↦ (S k).schemePairIccLaw) =
      fun k ↦ (S k).schemePairD01Law.map (pairD01ToIcc T hT) := by
    funext k
    exact (S k).schemePairIccLaw_eq_map
  simpa only [hscheme_eq] using htend_map

/-- **Theorem 3.1 (`main.tex` L337–347)**: for arbitrary `0 < T` and
nonnegative `L¹([0, T])` kernels `g₀, K`, there exists a unique finite-horizon Hawkes process law
`μ_hawkes` on the joint single-time-change Skorokhod space `SkorokhodIcc T (ℝ × ℝ)`
(`D([0, T], ℝ × ℝ)`), every `IsHawkesProcessOnIcc` realization has joint law `μ_hawkes` in
`SkorokhodIcc T (ℝ × ℝ)`, and every sequence of Hawkes iVi schemes `(Λ^{ν_k}, N^{ν_k})` with
`ν_k → ∞` (in particular the canonical Ionescu–Tulcea scheme for `n ≥ n₀`) converges weakly to
`μ_hawkes` in `SkorokhodIcc T (ℝ × ℝ)` equipped with the Skorokhod $J_1$ topology. -/
theorem theorem_convergence {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ μ_hawkes : ProbabilityMeasure (SkorokhodIcc T (ℝ × ℝ)),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ)))
          T hT g₀ K (fun x ↦ volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2)
          (fun x ↦ (pairIccToD01 T hT x).2) ∧
        ((μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))).map
            (fun x ↦ pairD01ToIcc T hT
              (volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2,
                (pairIccToD01 T hT x).2)) =
          (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ)))) ∧
        (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Λ N : Ω' → SkorokhodD01},
          IsHawkesProcessOnIcc P' T hT g₀ K Λ N →
            (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) =
              P'.map (fun ω ↦ pairD01ToIcc T hT (Λ ω, N ω))) ∧
        (∀ {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
          [∀ k, IsProbabilityMeasure (P k)] {ν : ℕ → ℕ},
          Tendsto ν atTop atTop →
          (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k)) →
            Tendsto (fun k ↦ (S k).schemePairIccLaw) atTop (𝓝 μ_hawkes)) := by
  obtain ⟨μ_prod, hH_prod, hmap_prod⟩ :=
    exists_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int
  let μ_hawkes : ProbabilityMeasure (SkorokhodIcc T (ℝ × ℝ)) :=
    μ_prod.map (pairD01ToIcc T hT)
  have hμ_coe : (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) =
      (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)).map (pairD01ToIcc T hT) := by
    ext s hs
    rw [ProbabilityMeasure.map_apply' _ (measurable_pairD01ToIcc T hT).aemeasurable hs,
      Measure.map_apply (measurable_pairD01ToIcc T hT) hs]
  have h_isHawkes : IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ)))
      T hT g₀ K (fun x ↦ volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2)
      (fun x ↦ (pairIccToD01 T hT x).2) := by
    have hm_to : Measurable (pairIccToD01 T hT) := (continuous_pairIccToD01 T hT).measurable
    have hm_snd : Measurable (fun x : SkorokhodIcc T (ℝ × ℝ) ↦ (pairIccToD01 T hT x).2) :=
      measurable_snd.comp hm_to
    have hm_vol : Measurable (fun x : SkorokhodIcc T (ℝ × ℝ) ↦
        volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2) :=
      (measurable_volterraMap T hT g₀ K hg₀_int hK_int).comp hm_snd
    have hae_L : ∀ᵐ x ∂(μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))),
        (let Λ := volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2
        Continuous (Λ : I → ℝ) ∧ Monotone (Λ : I → ℝ) ∧ (∀ u : I, 0 ≤ Λ u) ∧ Λ 0 = 0) := by
      rw [hμ_coe, ae_map_iff (measurable_pairD01ToIcc T hT).aemeasurable ?_]
      · filter_upwards [hH_prod.ae_Lambda_props] with p hp
        simpa [pairIccToD01_pairD01ToIcc] using hp
      · have hset : {x : SkorokhodIcc T (ℝ × ℝ) |
            let Λ := volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2
            Continuous (Λ : I → ℝ) ∧ Monotone (Λ : I → ℝ) ∧ (∀ u : I, 0 ≤ Λ u) ∧ Λ 0 = 0} =
            (fun x ↦ volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2) ⁻¹'
              ({f : SkorokhodD01 | Continuous (f : I → ℝ)} ∩
                {f : SkorokhodD01 | Monotone (f : I → ℝ)} ∩
                {f : SkorokhodD01 | ∀ u : I, 0 ≤ f u} ∩
                {f : SkorokhodD01 | f 0 = 0}) := by
          ext x; simp [Set.mem_inter_iff, and_assoc]
        rw [hset]
        exact hm_vol (((isClosed_continuous_skorokhodD01.measurableSet.inter
          isClosed_monotone_skorokhodD01.measurableSet).inter
          isClosed_nonneg_skorokhodD01.measurableSet).inter
          (SkorokhodD01.measurable_eval 0 (measurableSet_singleton 0)))
    have hae_N : ∀ᵐ x ∂(μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))),
        IsCountingPathOnIcc (pairIccToD01 T hT x).2 := by
      rw [hμ_coe]
      exact (ae_map_iff (measurable_pairD01ToIcc T hT).aemeasurable
        (hm_snd measurableSet_isCountingPathOnIcc)).mpr
        (hH_prod.ae_N_counting.mono fun p hp ↦ by simpa [pairIccToD01_pairD01ToIcc] using hp)
    have hcomp_filt : ∀ t : ℝ,
        naturalFiltrationOfD01 T hT (fun x ↦ (pairIccToD01 T hT x).2) hm_snd t =
          (naturalFiltrationOfD01 T hT Prod.snd measurable_snd t).comap (pairIccToD01 T hT) := by
      intro t
      rw [naturalFiltrationOfD01_apply, naturalFiltrationOfD01_apply, MeasurableSpace.comap_iSup]
      refine iSup_congr fun u ↦ ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_congr fun _ ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    have hmap_back : (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))).map (pairIccToD01 T hT) =
        (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) := by
      rw [hμ_coe, Measure.map_map hm_to (measurable_pairD01ToIcc T hT)]
      rw [show pairIccToD01 T hT ∘ pairD01ToIcc T hT = id from
        funext (pairIccToD01_pairD01ToIcc hT), Measure.map_id]
    refine
      { measurable_Lambda := hm_vol
        measurable_N := hm_snd
        ae_Lambda_props := hae_L
        ae_N_counting := hae_N
        ae_volterra := ae_of_all _ fun x u ↦
          volterraMap_apply T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2 u
        martingale_compensated := ?_ }
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · rw [hcomp_filt t]
      exact (hH_prod.martingale_compensated.stronglyAdapted t).comp_measurable
        (comap_measurable (pairIccToD01 T hT))
    · have hmg_prod := hH_prod.martingale_compensated
      let f_prod : SkorokhodD01 × SkorokhodD01 → ℝ := fun p ↦
        p.2 (rescaleI T hT t.1) - volterraMap T hT g₀ K hg₀_int hK_int p.2 (rescaleI T hT t.1)
      let g_prod : SkorokhodD01 × SkorokhodD01 → ℝ := fun p ↦
        p.2 (rescaleI T hT s.1) - volterraMap T hT g₀ K hg₀_int hK_int p.2 (rescaleI T hT s.1)
      have hce_prod := hmg_prod.condExp_ae_eq hst
      have hm_le := (naturalFiltrationOfD01 T hT
        (Prod.snd : SkorokhodD01 × SkorokhodD01 → SkorokhodD01) measurable_snd).le s
      have hm_le' := (naturalFiltrationOfD01 T hT (fun x ↦ (pairIccToD01 T hT x).2) hm_snd).le s
      have hg_sm : StronglyMeasurable[naturalFiltrationOfD01 T hT Prod.snd measurable_snd s]
          g_prod := hmg_prod.stronglyAdapted s
      have hf_int : Integrable f_prod (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) :=
        hmg_prod.integrable t
      have hg_int : Integrable g_prod (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) :=
        hmg_prod.integrable s
      have hf_map : Integrable f_prod
          ((μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))).map (pairIccToD01 T hT)) :=
        hmap_back.symm ▸ hf_int
      have hg_map : Integrable g_prod
          ((μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))).map (pairIccToD01 T hT)) :=
        hmap_back.symm ▸ hg_int
      have hf_int' : Integrable (f_prod ∘ pairIccToD01 T hT)
          (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) :=
        (integrable_map_measure hf_map.aestronglyMeasurable hm_to.aemeasurable).mp hf_map
      have hg_sm' : StronglyMeasurable[naturalFiltrationOfD01 T hT
          (fun x ↦ (pairIccToD01 T hT x).2) hm_snd s] (g_prod ∘ pairIccToD01 T hT) := by
        rw [hcomp_filt s]
        exact hg_sm.comp_measurable (comap_measurable (pairIccToD01 T hT))
      have hg_int' : Integrable (g_prod ∘ pairIccToD01 T hT)
          (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) :=
        (integrable_map_measure hg_map.aestronglyMeasurable hm_to.aemeasurable).mp hg_map
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le' hf_int'
        (fun _ _ _ ↦ hg_int'.integrableOn) (fun A hA _ ↦ ?_)
        hg_sm'.aestronglyMeasurable).symm
      rw [hcomp_filt s] at hA
      rcases hA with ⟨B, hB, rfl⟩
      have hB_meas : MeasurableSet B := hm_le B hB
      have hset_f : ∫ x in (pairIccToD01 T hT) ⁻¹' B, (f_prod ∘ pairIccToD01 T hT) x
          ∂(μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) =
          ∫ p in B, f_prod p ∂(μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) := by
        dsimp only [Function.comp_apply]
        rw [← setIntegral_map hB_meas hf_map.aestronglyMeasurable hm_to.aemeasurable, hmap_back]
      have hset_g : ∫ x in (pairIccToD01 T hT) ⁻¹' B, (g_prod ∘ pairIccToD01 T hT) x
          ∂(μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ))) =
          ∫ p in B, g_prod p ∂(μ_prod : Measure (SkorokhodD01 × SkorokhodD01)) := by
        dsimp only [Function.comp_apply]
        rw [← setIntegral_map hB_meas hg_map.aestronglyMeasurable hm_to.aemeasurable, hmap_back]
      rw [hset_g, hset_f]
      exact ((setIntegral_condExp hm_le hf_int hB).symm.trans
        (setIntegral_congr_ae hB_meas (hce_prod.mono fun _ hp _ ↦ hp))).symm
  have hm_prod_map : Measurable (fun p : SkorokhodD01 × SkorokhodD01 ↦
      (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2)) :=
    ((measurable_volterraMap T hT g₀ K hg₀_int hK_int).comp measurable_snd).prodMk measurable_snd
  have hcomp_prod : ((μ_prod : Measure (SkorokhodD01 × SkorokhodD01)).map
      (pairD01ToIcc T hT ∘ fun p : SkorokhodD01 × SkorokhodD01 ↦
        (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2))) =
      (μ_prod : Measure (SkorokhodD01 × SkorokhodD01)).map (pairD01ToIcc T hT) := by
    ext s hs
    rw [Measure.map_apply ((measurable_pairD01ToIcc T hT).comp hm_prod_map) hs,
      Measure.map_apply (measurable_pairD01ToIcc T hT) hs]
    nth_rw 2 [← hmap_prod]
    rw [Measure.map_apply hm_prod_map ((measurable_pairD01ToIcc T hT) hs)]
    rfl
  refine ⟨μ_hawkes, h_isHawkes, ?_, fun {Ω'} _ {P'} _ {Λ} {N} hH' ↦ ?_, ?_⟩
  · have hm_id : Measurable (fun x : SkorokhodIcc T (ℝ × ℝ) ↦ pairD01ToIcc T hT
        (volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2,
          (pairIccToD01 T hT x).2)) :=
      (measurable_pairD01ToIcc T hT).comp
        (((measurable_volterraMap T hT g₀ K hg₀_int hK_int).comp
          (measurable_snd.comp (continuous_pairIccToD01 T hT).measurable)).prodMk
          (measurable_snd.comp (continuous_pairIccToD01 T hT).measurable))
    rw [hμ_coe, Measure.map_map hm_id (measurable_pairD01ToIcc T hT)]
    have hcomp_eq : (fun x : SkorokhodIcc T (ℝ × ℝ) ↦ pairD01ToIcc T hT
          (volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2,
            (pairIccToD01 T hT x).2)) ∘ pairD01ToIcc T hT =
        pairD01ToIcc T hT ∘ (fun p : SkorokhodD01 × SkorokhodD01 ↦
          (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2)) := by
      ext p t <;> simp
    rw [hcomp_eq, hcomp_prod]
  · have h := hawkesProcessOnIcc_uniqueness_in_law hT hg₀_nn hg₀_int hK_nn hK_int hH_prod hH'
    rw [hmap_prod] at h
    rw [hμ_coe, h, Measure.map_map (measurable_pairD01ToIcc T hT)
      (hH'.measurable_Lambda.prodMk hH'.measurable_N)]
    rfl
  · intro Ω _ P _ ν hν S
    have htend := tendsto_schemePairIccLaw_of_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int
      hν S hH_prod
    have hμ_eq : ((μ_prod : Measure (SkorokhodD01 × SkorokhodD01)).map
        (fun p ↦ pairD01ToIcc T hT
          (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2))).toProbabilityMeasure = μ_hawkes := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [Measure.coe_toProbabilityMeasure, hμ_coe]
      exact hcomp_prod
    simpa only [hμ_eq] using htend

/-- **Canonical Hawkes iVi convergence corollary** (Theorem 3.1, `main.tex`
L337–347): for the canonical Ionescu–Tulcea schemes `canonicalHawkesIviScheme` at step counts
`n ≥ n₀` (where `n₀ ≥ 1` ensures `k_0^n < 1`), the joint laws `(Λ^n, N^n)` converge weakly in the
joint single-time-change Skorokhod space `SkorokhodIcc T (ℝ × ℝ)` (`D([0, T], ℝ × ℝ)`) as `n → ∞`
to the unique finite-horizon Hawkes process law `μ_hawkes`. -/
theorem tendsto_canonicalHawkesIviScheme {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ (n₀ : ℕ) (hn₀_pos : 1 ≤ n₀) (hn₀ : ∀ n ≥ n₀, kernelWeight K T n 0 < 1)
      (μ_hawkes : ProbabilityMeasure (SkorokhodIcc T (ℝ × ℝ))),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodIcc T (ℝ × ℝ)))
          T hT g₀ K (fun x ↦ volterraMap T hT g₀ K hg₀_int hK_int (pairIccToD01 T hT x).2)
          (fun x ↦ (pairIccToD01 T hT x).2) ∧
        Tendsto (fun k : ℕ ↦ (canonicalHawkesIviScheme T g₀ K (n₀ + k) hT hg₀_nn hg₀_int
          hK_nn hK_int (hn₀_pos.trans (Nat.le_add_right n₀ k))
          (hn₀ (n₀ + k) (Nat.le_add_right n₀ k))).schemePairIccLaw) atTop (𝓝 μ_hawkes) := by
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := exists_n0_kernelWeight_zero_lt_one hT hK_int
  obtain ⟨μ_hawkes, hH_hawkes, _, _, htend⟩ :=
    theorem_convergence.{0, 0} hT hg₀_nn hg₀_int hK_nn hK_int
  refine ⟨n₀, hn₀_pos, hn₀, μ_hawkes, hH_hawkes, ?_⟩
  exact htend (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k n₀) tendsto_id)
    (fun k ↦ canonicalHawkesIviScheme T g₀ K (n₀ + k) hT hg₀_nn hg₀_int hK_nn hK_int
      (hn₀_pos.trans (Nat.le_add_right n₀ k)) (hn₀ (n₀ + k) (Nat.le_add_right n₀ k)))

end ConvergenceTheorem

end Papers.arxiv_2511_13554
