module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20491.CutAndOptimality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Metric-Carrier Synthesis of the Sub-Riemannian Limit (`ε → 0⁺`)

Metric-carrier synthesis of Section 10 (lines 392–542) of Yu. Sachkov, *"Family of Riemannian
problems on the Heisenberg group"* (`arXiv:2511.20491v1`), lifting the sub-Riemannian problem `P_0`
and the parameterized limit results onto `HeisenbergSpace ε hε`, `Heisenberg.ccDist`, and
`TauCeti.Manifold.cutLocus`:

- Unified distance family `riemannianDistFamily`, Carnot–Carathéodory sphere `ccSphereSet`,
  pointwise convergence `d_ε → Heisenberg.ccDist` (`tendsto_riemannianDistFamily_zero`,
  `tendsto_riemannianDistFamily`), sub-Riemannian sphere parameterization
  `ccSphereSet_eq_sphereParamZero` (eq. (21)), and vertical distance `ccDist_zero_vertical`.
- Global controllability `exists_isSubRiemannianAdmissible_ccDist` and time-optimality
  characterization `isSubRiemannianTimeOptimal_iff_ccDist_eq` for problem `P_0`, plus the exact
  cut-set dichotomy for `cutSetFamily 0` (eq. (19)): `S¹`-families of optimal extremals with
  distinct midpoints (`expZeroCircle_vertical_cutSet`, `isSubRiemannianTimeOptimal_vertical_cutSet`,
  `injective_midpoint_expZeroCircle_vertical_cutSet`, `expZeroCircle_vertical_midpoint_zero_ne_pi`)
  versus unique parameters off `cutSetFamily 0`
  (`existsUnique_expZeroCircle_eq_of_notMem_cutSetFamily_zero`,
  `mem_cutSetFamily_zero_iff_exists_ne_expZeroCircle`).
- Propositions 5 and 7 (and full Kuratowski continuity, line 541) lifted onto
  `TauCeti.Manifold.cutLocus` (`cutLocusCoordFamily_ssubset`,
  `tendsto_indicator_cutLocusCoordFamily`) and true metric spheres
  (`isKuratowskiLowerSemicontinuousAtZero_metricSphereFamily`,
  `isKuratowskiContinuousAtZero_metricSphereFamily`).

## Main declarations

- `Papers.«arxiv-2511.20491».riemannianDistFamily`, `Papers.«arxiv-2511.20491».ccSphereSet`,
  `Papers.«arxiv-2511.20491».tendsto_riemannianDistFamily_zero`,
  `Papers.«arxiv-2511.20491».tendsto_riemannianDistFamily`,
  `Papers.«arxiv-2511.20491».ccSphereSet_eq_sphereParamZero`,
  `Papers.«arxiv-2511.20491».ccDist_zero_vertical`.
- `Papers.«arxiv-2511.20491».expZeroControl`, `Papers.«arxiv-2511.20491».expZeroControlCircle`,
  `Papers.«arxiv-2511.20491».exists_isSubRiemannianAdmissible_ccDist`,
  `Papers.«arxiv-2511.20491».isSubRiemannianTimeOptimal_iff_ccDist_eq`,
  `Papers.«arxiv-2511.20491».expZeroCircle_vertical_cutSet`,
  `Papers.«arxiv-2511.20491».isSubRiemannianTimeOptimal_vertical_cutSet`,
  `Papers.«arxiv-2511.20491».existsUnique_expZeroCircle_eq_of_notMem_cutSetFamily_zero`,
  `Papers.«arxiv-2511.20491».mem_cutSetFamily_zero_iff_exists_ne_expZeroCircle`.
- `Papers.«arxiv-2511.20491».cutLocusCoordFamily`,
  `Papers.«arxiv-2511.20491».cutLocusCoordFamily_ssubset`,
  `Papers.«arxiv-2511.20491».tendsto_indicator_cutLocusCoordFamily`,
  `Papers.«arxiv-2511.20491».metricSphereFamily`,
  `Papers.«arxiv-2511.20491».kuratowskiLiminfAtZero_congr_nhdsGT`,
  `Papers.«arxiv-2511.20491».kuratowskiLimsupAtZero_congr_nhdsGT`,
  `Papers.«arxiv-2511.20491».isKuratowskiLowerSemicontinuousAtZero_metricSphereFamily`,
  `Papers.«arxiv-2511.20491».isKuratowskiContinuousAtZero_metricSphereFamily`.

## Source correspondence

- `riem_heis.tex`, Section 10 (`P_0` eqs. (10)–(16), eq. (19), Proposition 5 / *Предложение 5*,
  eq. (21), Proposition 7 / *Предложение 7*, and Kuratowski continuity conjecture).
-/

public section

open Filter Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Pointwise Metric Convergence `d_ε → ccDist` and Sphere Parameterization -/

section MetricConvergenceAndSpheres

/-- Unified left-invariant distance family on `ℝ³`: Riemannian distance `d_ε` on
`HeisenbergSpace ε hε` for `ε > 0`, and `Heisenberg.ccDist` for `ε ≤ 0`. -/
@[nolint defsWithUnderscore]
def riemannianDistFamily (ε : ℝ) (p q : ℝ × ℝ × ℝ) : ℝ :=
  if hε : 0 < ε then dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) else Heisenberg.ccDist p q

theorem riemannianDistFamily_def (ε : ℝ) (p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε p q =
      if hε : 0 < ε then dist (toHeisenberg ε hε p) (toHeisenberg ε hε q)
      else Heisenberg.ccDist p q := by rfl

@[simp, grind =] theorem riemannianDistFamily_zero (p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily 0 p q = Heisenberg.ccDist p q := by simp [riemannianDistFamily_def]

/-- Evaluation of `riemannianDistFamily ε` for `ε > 0`. -/
theorem riemannianDistFamily_of_pos {ε : ℝ} (hε : 0 < ε) (p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε p q = dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) := by
  simp [riemannianDistFamily_def, hε]

/-- Evaluation of `riemannianDistFamily ε` for `ε ≤ 0`. -/
theorem riemannianDistFamily_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε p q = Heisenberg.ccDist p q := by
  rw [riemannianDistFamily_def]; split_ifs with hpos
  · exact absurd hpos (not_lt.mpr hε)
  · rfl

@[simp, grind =] theorem riemannianDistFamily_self (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε p p = 0 := by rw [riemannianDistFamily_def]; split_ifs <;> simp

/-- Left invariance of `riemannianDistFamily ε` under `Heisenberg.symmMul`. -/
theorem riemannianDistFamily_symmMul_left (ε : ℝ) (a p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε (Heisenberg.symmMul a p) (Heisenberg.symmMul a q) =
      riemannianDistFamily ε p q := by
  rw [riemannianDistFamily_def, riemannianDistFamily_def]; split_ifs with hε
  · exact dist_heisenbergSpace_symmMul_left a p q
  · exact Heisenberg.ccDist_symmMul_left a p q

/-- Antitonicity of `ε ↦ riemannianDistFamily ε p q` for `0 ≤ ε₁ ≤ ε₂`. -/
theorem riemannianDistFamily_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (p q : ℝ × ℝ × ℝ) :
    riemannianDistFamily ε₂ p q ≤ riemannianDistFamily ε₁ p q := by
  rcases hε₁.eq_or_lt with rfl | hε₁_pos
  · rcases h₁₂.eq_or_lt with rfl | hε₂_pos
    · exact le_rfl
    · rw [riemannianDistFamily_of_pos hε₂_pos, riemannianDistFamily_zero]
      exact dist_heisenbergSpace_le_ccDist_of_pair hε₂_pos p q
  · have hε₂_pos : 0 < ε₂ := hε₁_pos.trans_le h₁₂
    rw [riemannianDistFamily_of_pos hε₂_pos, riemannianDistFamily_of_pos hε₁_pos]
    exact dist_heisenbergSpace_anti h₁₂ p q

/-- Sub-Riemannian Carnot–Carathéodory sphere `{q ∈ ℝ³ | Heisenberg.ccDist 0 q = r}` centered at
the origin `0`. -/
@[nolint defsWithUnderscore]
def ccSphereSet (r : ℝ) : Set (ℝ × ℝ × ℝ) := {q | Heisenberg.ccDist 0 q = r}

theorem ccSphereSet_def (r : ℝ) : ccSphereSet r = {q | Heisenberg.ccDist 0 q = r} := by rfl

@[simp, grind =] theorem mem_ccSphereSet_iff {r : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ ccSphereSet r ↔ Heisenberg.ccDist 0 q = r := by rfl

/-- Image of `ccSphereSet r` under `Heisenberg.toCC` is `Metric.sphere` in
`Heisenberg.WithCCMetric`. -/
theorem image_toCC_ccSphereSet (r : ℝ) :
    Heisenberg.toCC '' ccSphereSet r = Metric.sphere (Heisenberg.toCC 0) r := by
  ext p; simp only [mem_image, mem_ccSphereSet_iff, Metric.mem_sphere]
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨Heisenberg.ofCC p, ?_, Heisenberg.toCC_ofCC p⟩⟩
  · rw [← hqp, dist_comm, Heisenberg.dist_toCC]; exact hq
  · rw [← Heisenberg.dist_toCC, Heisenberg.toCC_ofCC, dist_comm]; exact hp

private lemma exists_mem_Icc_coe_addCircle (φ : AddCircle (2 * Real.pi)) :
    ∃ ψ ∈ Icc 0 (2 * Real.pi), (ψ : AddCircle (2 * Real.pi)) = φ := by
  induction φ using QuotientAddGroup.induction_on with | H x =>
  let P := 2 * Real.pi
  let k : ℤ := ⌊x / P⌋
  refine ⟨x - k * P, ⟨sub_nonneg.mpr ((le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / P))), ?_⟩,
    (QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by dsimp [P]; ring⟩))⟩
  linarith [(div_le_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / P)).le]

private lemma tendsto_riemannianDistFamily_zero_and_mem_sphereParamZero {q : ℝ × ℝ × ℝ}
    (hq : q ≠ 0) :
    Tendsto (fun ε ↦ riemannianDistFamily ε 0 q) (𝓝[>] 0) (𝓝 (Heisenberg.ccDist 0 q)) ∧
      q ∈ sphereParamZero (Heisenberg.ccDist 0 q) := by
  let f : ℝ → ℝ := fun ε ↦ riemannianDistFamily ε 0 q
  let S : Set ℝ := f '' Ioi 0
  have hS_ne : S.Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  have hS_ub : ∀ y ∈ S, y ≤ Heisenberg.ccDist 0 q := by
    rintro _ ⟨ε, hε : 0 < ε, rfl⟩
    dsimp [f]; rw [riemannianDistFamily_of_pos hε]; exact dist_heisenbergSpace_le_ccDist hε q
  have hS_bdd : BddAbove S := ⟨Heisenberg.ccDist 0 q, hS_ub⟩
  let L : ℝ := sSup S
  have hr₀_pos : 0 < f 1 := by
    dsimp [f]; rw [riemannianDistFamily_of_pos zero_lt_one]
    exact dist_pos.mpr fun h0 ↦ hq ((toHeisenberg 1 zero_lt_one).injective h0.symm)
  have hL_pos : 0 < L := hr₀_pos.trans_le (le_csSup hS_bdd ⟨1, zero_lt_one, rfl⟩)
  have hL_le_cc : L ≤ Heisenberg.ccDist 0 q := csSup_le hS_ne hS_ub
  have htend_L : Tendsto f (𝓝[>] 0) (𝓝 L) := Metric.tendsto_nhds.mpr fun δ hδ ↦ by
    obtain ⟨_, ⟨ε₀, hε₀ : 0 < ε₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self L hδ)
    refine eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_
    have hf_le : f ε ≤ L := le_csSup hS_bdd ⟨ε, hε_pos, rfl⟩
    have hf_ge : f ε₀ ≤ f ε := riemannianDistFamily_anti hε_pos.le hε_lt.le 0 q
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf_le)]; linarith
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεSeq_pos (n : ℕ) : 0 < εSeq n := by dsimp [εSeq]; positivity
  have hεSeq_le (n : ℕ) : εSeq n ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hεSeq_nhds : Tendsto εSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let rSeq : ℕ → ℝ := fun n ↦ f (εSeq n)
  have hrSeq_ge (n : ℕ) : f 1 ≤ rSeq n :=
    riemannianDistFamily_anti (hεSeq_pos n).le (hεSeq_le n) 0 q
  have hrSeq_pos (n : ℕ) : 0 < rSeq n := hr₀_pos.trans_le (hrSeq_ge n)
  have hrSeq_lim : Tendsto rSeq atTop (𝓝 L) := htend_L.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within εSeq hεSeq_nhds
      (Eventually.of_forall hεSeq_pos))
  have hex_param (n : ℕ) : ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ ψ ∈ Icc 0 (2 * Real.pi),
      rSeq n * |Real.sin θ| ≤ 2 * Real.pi * εSeq n ∧
        expEpsCircle (εSeq n) θ (ψ : AddCircle (2 * Real.pi)) (rSeq n) = q := by
    have hmem : q ∈ sphereParamEps (εSeq n) (rSeq n) := by
      rw [← riemannianSphereSet_eq_sphereParamEps (hεSeq_pos n) (hrSeq_pos n),
        mem_riemannianSphereSet_iff]
      exact (riemannianDistFamily_of_pos (hεSeq_pos n) 0 q).symm
    obtain ⟨θ, hθ, φ, hdom, hexp⟩ := mem_sphereParamEps_iff.mp hmem
    obtain ⟨ψ, hψ_mem, rfl⟩ := exists_mem_Icc_coe_addCircle φ
    exact ⟨θ, hθ, ψ, hψ_mem, hdom, hexp⟩
  choose θSeq hθSeq ψSeq hψSeq hdomSeq hexpSeq using hex_param
  let cSeq : ℕ → ℝ := fun n ↦ subRiemannianFreq (εSeq n) (θSeq n)
  have hrcSeq (n : ℕ) : rSeq n * |cSeq n| ≤ 2 * Real.pi := by
    dsimp [cSeq]; rw [subRiemannianFreq_def, abs_div, abs_of_pos (hεSeq_pos n), mul_div_assoc',
      div_le_iff₀ (hεSeq_pos n)]
    exact hdomSeq n
  let B : ℝ := 2 * Real.pi / f 1
  have hcSeq_mem (n : ℕ) : cSeq n ∈ Icc (-B) B := abs_le.mp <| (le_div_iff₀' hr₀_pos).mpr <|
    (mul_le_mul_of_nonneg_right (hrSeq_ge n) (abs_nonneg _)).trans (hrcSeq n)
  obtain ⟨⟨cStar, ψStar⟩, -, ns, hns_mono, hns_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      fun n ↦ (⟨hcSeq_mem n, hψSeq n⟩ : (cSeq n, ψSeq n) ∈ Icc (-B) B ×ˢ Icc 0 (2 * Real.pi))
  have hc_lim : Tendsto (cSeq ∘ ns) atTop (𝓝 cStar) := (continuous_fst.tendsto _).comp hns_lim
  have hψ_lim : Tendsto (ψSeq ∘ ns) atTop (𝓝 ψStar) := (continuous_snd.tendsto _).comp hns_lim
  have hr_sub : Tendsto (rSeq ∘ ns) atTop (𝓝 L) := hrSeq_lim.comp hns_mono.tendsto_atTop
  have hexp0_lim : Tendsto (fun k ↦ expZero (cSeq (ns k)) (ψSeq (ns k)) (rSeq (ns k))) atTop
      (𝓝 (expZero cStar ψStar L)) :=
    (contDiff_expZero.continuous.tendsto (cStar, ψStar, L)).comp
      (hc_lim.prodMk_nhds (hψ_lim.prodMk_nhds hr_sub))
  let M : ℝ := max ((2 * Real.pi) ^ 2 / f 1) ((2 * Real.pi + 1) / 2)
  have herr_lim : Tendsto (fun k ↦ q - expZero (cSeq (ns k)) (ψSeq (ns k)) (rSeq (ns k))) atTop
      (𝓝 0) := by
    have hbound_lim : Tendsto (fun k ↦ M * (εSeq (ns k)) ^ 2) atTop (𝓝 0) := by
      simpa using ((hεSeq_nhds.comp hns_mono.tendsto_atTop).pow 2).const_mul M
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim)
    have hk := norm_expEpsCircle_sub_expZeroCircle_le (hrSeq_pos (ns k)) (hεSeq_pos (ns k))
      (hθSeq (ns k)) (hdomSeq (ns k)) (ψSeq (ns k) : AddCircle (2 * Real.pi))
    rw [hexpSeq (ns k), expZeroCircle_coe] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (max_le_max_right _
      (div_le_div_of_nonneg_left (by positivity) hr₀_pos (hrSeq_ge (ns k)))) (sq_nonneg _))
  have hq_lim : Tendsto (fun k ↦ expZero (cSeq (ns k)) (ψSeq (ns k)) (rSeq (ns k))) atTop
      (𝓝 q) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := q)).sub herr_lim
  have hexp_eq : expZero cStar ψStar L = q := tendsto_nhds_unique hexp0_lim hq_lim
  have hL_cStar : L * |cStar| ≤ 2 * Real.pi :=
    le_of_tendsto (hr_sub.mul hc_lim.abs) (Eventually.of_forall fun k ↦ hrcSeq (ns k))
  have hmem_sphereL : q ∈ sphereParamZero L := mem_sphereParamZero_iff.mpr
    ⟨cStar, (ψStar : AddCircle (2 * Real.pi)), hL_cStar, by rw [expZeroCircle_coe, hexp_eq]⟩
  have hL_eq : L = Heisenberg.ccDist 0 q :=
    le_antisymm hL_le_cc (hexp_eq ▸ ccDist_zero_expZero_le cStar ψStar hL_pos.le)
  exact ⟨hL_eq ▸ htend_L, hL_eq ▸ hmem_sphereL⟩

/-- Pointwise convergence `d_ε(0, q) → Heisenberg.ccDist 0 q` as `ε → 0⁺`. -/
theorem tendsto_riemannianDistFamily_zero (q : ℝ × ℝ × ℝ) :
    Tendsto (fun ε ↦ riemannianDistFamily ε 0 q) (𝓝[>] 0) (𝓝 (Heisenberg.ccDist 0 q)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [riemannianDistFamily_self, Heisenberg.ccDist_self]; exact tendsto_const_nhds
  · exact (tendsto_riemannianDistFamily_zero_and_mem_sphereParamZero hq).1

/-- Pointwise convergence `d_ε(p, q) → Heisenberg.ccDist p q` as `ε → 0⁺` for all `p, q ∈ ℝ³`. -/
theorem tendsto_riemannianDistFamily (p q : ℝ × ℝ × ℝ) :
    Tendsto (fun ε ↦ riemannianDistFamily ε p q) (𝓝[>] 0) (𝓝 (Heisenberg.ccDist p q)) := by
  let w := Heisenberg.symmMul (Heisenberg.symmInv p) q
  have hdist (ε : ℝ) : riemannianDistFamily ε p q = riemannianDistFamily ε 0 w := by
    simpa [w] using (riemannianDistFamily_symmMul_left ε (Heisenberg.symmInv p) p q).symm
  have hcc : Heisenberg.ccDist p q = Heisenberg.ccDist 0 w := by
    simpa [w] using (Heisenberg.ccDist_symmMul_left (Heisenberg.symmInv p) p q).symm
  simp_rw [hdist, hcc]; exact tendsto_riemannianDistFamily_zero w

/-- Exact identification `ccSphereSet r = sphereParamZero r` for `r > 0`. -/
theorem ccSphereSet_eq_sphereParamZero {r : ℝ} (hr : 0 < r) :
    ccSphereSet r = sphereParamZero r := by
  ext q; rw [mem_ccSphereSet_iff]
  refine ⟨fun hdist ↦ ?_, fun hq ↦ ?_⟩
  · have hq_ne : q ≠ 0 := fun h0 ↦ hr.ne (by rwa [h0, Heisenberg.ccDist_self] at hdist)
    exact hdist ▸ (tendsto_riemannianDistFamily_zero_and_mem_sphereParamZero hq_ne).2
  · obtain ⟨c, ψ, hrc, rfl⟩ := mem_sphereParamZero_iff.mp hq
    let q := expZeroCircle c ψ r
    let qEps : ℝ → ℝ × ℝ × ℝ := fun ε ↦ expEpsCircle ε (riemannianAngle ε c) ψ r
    obtain ⟨hev_mem, htend_q⟩ := tendsto_sphereParam_pointwise hrc ψ
    have hcont_cc : Continuous Heisenberg.toCC :=
      Heisenberg.WithCCMetric.homeomorphProd.symm.continuous
    have hcc_lim : Tendsto (fun ε ↦ Heisenberg.ccDist q (qEps ε)) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [← Heisenberg.dist_toCC]
      have hlim := (tendsto_const_nhds (x := Heisenberg.toCC q)).dist
        ((hcont_cc.tendsto q).comp htend_q)
      rw [dist_self] at hlim
      exact hlim
    have hr_lim : Tendsto (fun ε ↦ riemannianDistFamily ε 0 q) (𝓝[>] 0) (𝓝 r) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((eventually_of_mem self_mem_nhdsWithin fun _ (h : 0 < _) ↦ h).and hev_mem).mono
            fun ε ⟨hε, hmem⟩ ↦ ?_) hcc_lim)
      have hdist_r : dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (qEps ε)) = r := by
        rwa [← mem_riemannianSphereSet_iff, riemannianSphereSet_eq_sphereParamEps hε hr]
      rw [riemannianDistFamily_of_pos hε, ← hdist_r, Real.norm_eq_abs,
        dist_comm (toHeisenberg ε hε 0) (toHeisenberg ε hε q),
        dist_comm (toHeisenberg ε hε 0) (toHeisenberg ε hε (qEps ε))]
      exact (abs_dist_sub_le (toHeisenberg ε hε q) (toHeisenberg ε hε (qEps ε))
        (toHeisenberg ε hε 0)).trans (dist_heisenbergSpace_le_ccDist_of_pair hε q (qEps ε))
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (tendsto_riemannianDistFamily_zero q) hr_lim

/-- Exact vertical sub-Riemannian distance `Heisenberg.ccDist 0 (0, 0, z) = √(4π |z|)`. -/
theorem ccDist_zero_vertical (z : ℝ) :
    Heisenberg.ccDist 0 (0, 0, z) = Real.sqrt (4 * Real.pi * |z|) := by
  rcases eq_or_ne z 0 with rfl | hz
  · change Heisenberg.ccDist 0 0 = _; simp
  · have hδ : 0 < Real.sqrt (|z| / (2 * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hz) Real.two_pi_pos)
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (4 * Real.pi * |z| - 4 * Real.pi ^ 2 * ε ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (4 * Real.pi * |z| - 4 * Real.pi ^ 2 * ε ^ 2))
        (𝓝[>] 0) (𝓝 (Real.sqrt (4 * Real.pi * |z|))) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_eq : Tendsto (fun ε ↦ riemannianDistFamily ε 0 (0, 0, z)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (4 * Real.pi * |z|))) :=
      hlim_rhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε ⟨hε_pos, hε_lt⟩ ↦ by
        dsimp only
        have hsq : ε ^ 2 ≤ |z| / (2 * Real.pi) := by
          have h1 := pow_le_pow_left₀ hε_pos.le hε_lt.le 2
          rwa [Real.sq_sqrt (div_nonneg (abs_nonneg z) Real.two_pi_pos.le)] at h1
        rw [riemannianDistFamily_of_pos hε_pos,
          dist_heisenbergSpace_vertical_of_ge hε_pos ((le_div_iff₀' Real.two_pi_pos).mp hsq)])
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (tendsto_riemannianDistFamily_zero (0, 0, z)) hlim_eq

end MetricConvergenceAndSpheres

/-! ### 2. Global Controllability, Time-Optimality, and Sub-Riemannian Cut-Set Dichotomy -/

section SubRiemannianOptimalityAndCutSet

/-- Unit-circle horizontal control `u(t) = (cos(ψ + c t), sin(ψ + c t))` steering `expZero c ψ`. -/
@[nolint defsWithUnderscore]
def expZeroControl (c ψ t : ℝ) : ℝ × ℝ := (Real.cos (ψ + c * t), Real.sin (ψ + c * t))

theorem expZeroControl_def (c ψ t : ℝ) :
    expZeroControl c ψ t = (Real.cos (ψ + c * t), Real.sin (ψ + c * t)) := by rfl

@[simp, grind =] theorem expZeroControl_fst (c ψ t : ℝ) :
    (expZeroControl c ψ t).1 = Real.cos (ψ + c * t) := by rfl

@[simp, grind =] theorem expZeroControl_snd (c ψ t : ℝ) :
    (expZeroControl c ψ t).2 = Real.sin (ψ + c * t) := by rfl

/-- Periodicity `expZeroControl c (ψ + 2π) t = expZeroControl c ψ t`. -/
theorem periodic_expZeroControl (c t : ℝ) :
    Function.Periodic (fun ψ ↦ expZeroControl c ψ t) (2 * Real.pi) := fun ψ ↦ by
  dsimp only; rw [expZeroControl_def, expZeroControl_def,
    show ψ + 2 * Real.pi + c * t = (ψ + c * t) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Unit-circle horizontal control steering `expZeroCircle c ψ` for `ψ ∈ ℝ/(2πℤ)`. -/
@[nolint defsWithUnderscore]
def expZeroControlCircle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ × ℝ :=
  (periodic_expZeroControl c t).lift ψ

theorem expZeroControlCircle_def (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expZeroControlCircle c ψ t = (periodic_expZeroControl c t).lift ψ := by rfl

@[simp, grind =] theorem expZeroControlCircle_coe (c ψ t : ℝ) :
    expZeroControlCircle c (ψ : AddCircle (2 * Real.pi)) t = expZeroControl c ψ t :=
  (periodic_expZeroControl c t).lift_coe ψ

/-- Admissibility of `(expZeroCircle c ψ, expZeroControlCircle c ψ)` on `[0, t₁]` for `0 < t₁`. -/
theorem isSubRiemannianAdmissible_expZeroCircle (c : ℝ) (ψ : AddCircle (2 * Real.pi))
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsSubRiemannianAdmissible (expZeroCircle c ψ) (expZeroControlCircle c ψ)
      (expZeroCircle c ψ t₁) t₁ := by
  induction ψ using QuotientAddGroup.induction_on with | H ψ₀ =>
  rw [show expZeroCircle c (ψ₀ : AddCircle (2 * Real.pi)) = expZero c ψ₀ from
      funext (expZeroCircle_coe c ψ₀),
    show expZeroControlCircle c (ψ₀ : AddCircle (2 * Real.pi)) = expZeroControl c ψ₀ from
      funext (expZeroControlCircle_coe c ψ₀)]
  exact isSubRiemannianAdmissible_expZero c ψ₀ ht₁

/-- Global controllability of problem `P_0`: every `q₁ ∈ ℝ³` is steered from `0` by an admissible
horizontal trajectory in time `Heisenberg.ccDist 0 q₁`. -/
theorem exists_isSubRiemannianAdmissible_ccDist (q₁ : ℝ × ℝ × ℝ) :
    ∃ q u, IsSubRiemannianAdmissible q u q₁ (Heisenberg.ccDist 0 q₁) := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · rw [Heisenberg.ccDist_self]
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, isSubRiemannianAdmissible_of_contDiff le_rfl contDiff_const
      rfl rfl MeasureTheory.aestronglyMeasurable_const (fun _ _ ↦ by simp) fun _ _ ↦ by simp⟩
  · set r := Heisenberg.ccDist 0 q₁
    have hr_pos : 0 < r := lt_of_le_of_ne (Heisenberg.ccDist_nonneg 0 q₁)
      fun h0 ↦ hq₁ (Heisenberg.ccDist_eq_zero.mp h0.symm).symm
    have hmem : q₁ ∈ sphereParamZero r := by
      rw [← ccSphereSet_eq_sphereParamZero hr_pos, mem_ccSphereSet_iff]
    obtain ⟨c, ψ, -, hq⟩ := mem_sphereParamZero_iff.mp hmem
    exact hq ▸ ⟨expZeroCircle c ψ, expZeroControlCircle c ψ,
      isSubRiemannianAdmissible_expZeroCircle c ψ hr_pos⟩

/-- Time-optimality characterization in problem `P_0`: `(q, u)` is time-optimal on `[0, t₁]` iff
it is admissible and `t₁ = Heisenberg.ccDist 0 q₁`. -/
theorem isSubRiemannianTimeOptimal_iff_ccDist_eq {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ}
    {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsSubRiemannianTimeOptimal q u q₁ t₁ ↔
      IsSubRiemannianAdmissible q u q₁ t₁ ∧ t₁ = Heisenberg.ccDist 0 q₁ := by
  rw [isSubRiemannianTimeOptimal_def]
  refine ⟨fun ⟨hadm, hmin⟩ ↦ ⟨hadm, ?_⟩, fun ⟨hadm, ht⟩ ↦ ⟨hadm, fun _ _ _ hadm' ↦
    ht ▸ ccDist_le_of_isSubRiemannianAdmissible hadm'⟩⟩
  obtain ⟨q', u', hadm'⟩ := exists_isSubRiemannianAdmissible_ccDist q₁
  exact le_antisymm (hmin q' u' _ hadm') (ccDist_le_of_isSubRiemannianAdmissible hadm)

/-- Exact distance `Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) = t₁` when `0 ≤ t₁` and
`t₁ * |c| ≤ 2π`. -/
theorem ccDist_zero_expZeroCircle_eq_of_le (c : ℝ) (ψ : AddCircle (2 * Real.pi)) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hdom : t₁ * |c| ≤ 2 * Real.pi) :
    Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) = t₁ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp
  · rw [← mem_ccSphereSet_iff, ccSphereSet_eq_sphereParamZero ht₁_pos, mem_sphereParamZero_iff]
    exact ⟨c, ψ, hdom, rfl⟩

/-- Time-optimality of `(expZeroCircle c ψ, expZeroControlCircle c ψ)` up to `t₁ * |c| ≤ 2π`. -/
theorem isSubRiemannianTimeOptimal_expZeroCircle_of_le (c : ℝ) (ψ : AddCircle (2 * Real.pi))
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hdom : t₁ * |c| ≤ 2 * Real.pi) :
    IsSubRiemannianTimeOptimal (expZeroCircle c ψ) (expZeroControlCircle c ψ)
      (expZeroCircle c ψ t₁) t₁ :=
  isSubRiemannianTimeOptimal_iff_ccDist_eq.mpr
    ⟨isSubRiemannianAdmissible_expZeroCircle c ψ ht₁,
      (ccDist_zero_expZeroCircle_eq_of_le c ψ ht₁.le hdom).symm⟩

private lemma sinc_two_mul_eq (s : ℝ) : Real.sinc (2 * s) = Real.sinc s * Real.cos s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hs), Real.sinc_of_ne_zero hs,
      Real.sin_two_mul]
    field_simp [hs]

private lemma cosSubOneDiv_two_mul_eq (s : ℝ) :
    cosSubOneDiv (2 * s) = -Real.sinc s * Real.sin s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hc : Real.cos (2 * s) - 1 = -2 * Real.sin s ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq s]
    rw [cosSubOneDiv_of_ne_zero (mul_ne_zero two_ne_zero hs), hc, Real.sinc_of_ne_zero hs]
    field_simp [hs]

private lemma expZero_horiz_polar (c φ t : ℝ) :
    (expZero c φ t).1 = t * Real.sinc (c * t / 2) * Real.cos (φ + c * t / 2) ∧
      (expZero c φ t).2.1 = t * Real.sinc (c * t / 2) * Real.sin (φ + c * t / 2) := by
  rw [expZero_fst, expZero_snd_fst]
  have hsinc : Real.sinc (c * t) = Real.sinc (c * t / 2) * Real.cos (c * t / 2) := by
    simpa [show 2 * (c * t / 2) = c * t by ring] using sinc_two_mul_eq (c * t / 2)
  have hcos : cosSubOneDiv (c * t) = -Real.sinc (c * t / 2) * Real.sin (c * t / 2) := by
    simpa [show 2 * (c * t / 2) = c * t by ring] using cosSubOneDiv_two_mul_eq (c * t / 2)
  rw [hsinc, hcos, Real.cos_add, Real.sin_add]
  exact ⟨by ring, by ring⟩

private lemma sinc_half_pos_of_abs_lt_two_pi {τ : ℝ} (hτ : |τ| < 2 * Real.pi) :
    0 < Real.sinc (τ / 2) := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hp : 0 < (-τ) / 2 := by linarith
    rw [show τ / 2 = -((-τ) / 2) by ring, Real.sinc_neg, Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.mp hτ).1])) hp
  · simp
  · have hp : 0 < τ / 2 := by linarith
    rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.mp hτ).2])) hp

private lemma expZeroCircle_inj_angle {c t : ℝ} (ht : 0 < t) (hct : |c * t| < 2 * Real.pi) :
    Function.Injective (fun ψ : AddCircle (2 * Real.pi) ↦ expZeroCircle c ψ t) := by
  intro ψ₁ ψ₂ heq
  induction ψ₁ using QuotientAddGroup.induction_on with | H φ₁ =>
  induction ψ₂ using QuotientAddGroup.induction_on with | H φ₂ =>
  simp only [expZeroCircle_coe] at heq
  have hpos : t * Real.sinc (c * t / 2) ≠ 0 := (mul_pos ht (sinc_half_pos_of_abs_lt_two_pi hct)).ne'
  obtain ⟨hx₁, hy₁⟩ := expZero_horiz_polar c φ₁ t
  obtain ⟨hx₂, hy₂⟩ := expZero_horiz_polar c φ₂ t
  have hcos := mul_left_cancel₀ hpos (hx₁.symm.trans ((congrArg Prod.fst heq).trans hx₂))
  have hsin := mul_left_cancel₀ hpos (hy₁.symm.trans ((congrArg (·.2.1) heq).trans hy₂))
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos hsin)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩

private lemma sign_mul_abs_and_abs_sign {z : ℝ} (hz : z ≠ 0) :
    Real.sign z * |z| = z ∧ |Real.sign z| = 1 := by
  rcases lt_or_gt_of_ne hz with hn | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; norm_num
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; norm_num

private lemma vertical_cut_freq_mul_dist {z : ℝ} (hz : z ≠ 0) :
    (Real.sign z * Real.sqrt (Real.pi / |z|)) * Real.sqrt (4 * Real.pi * |z|) =
      Real.sign z * (2 * Real.pi) := by
  have habs : 0 < |z| := abs_pos.mpr hz
  rw [mul_assoc, ← Real.sqrt_mul (by positivity),
    show Real.pi / |z| * (4 * Real.pi * |z|) = (2 * Real.pi) ^ 2 by field_simp [habs.ne']; ring,
    Real.sqrt_sq Real.two_pi_pos.le]

/-- Every angle `ψ ∈ ℝ/(2πℤ)` steers `0` to `(0, 0, z)` (`z ≠ 0`) along the normal extremal
`expZeroCircle (sign(z) √(π / |z|)) ψ` at time `√(4π |z|) = Heisenberg.ccDist 0 (0, 0, z)`. -/
theorem expZeroCircle_vertical_cutSet {z : ℝ} (hz : z ≠ 0) (ψ : AddCircle (2 * Real.pi)) :
    expZeroCircle (Real.sign z * Real.sqrt (Real.pi / |z|)) ψ (Real.sqrt (4 * Real.pi * |z|)) =
      (0, 0, z) := by
  induction ψ using QuotientAddGroup.induction_on with | H φ =>
  rw [expZeroCircle_coe]
  set c := Real.sign z * Real.sqrt (Real.pi / |z|)
  set r := Real.sqrt (4 * Real.pi * |z|)
  have habs : 0 < |z| := abs_pos.mpr hz
  obtain ⟨hsz, has⟩ := sign_mul_abs_and_abs_sign hz
  have hcr : c * r = Real.sign z * (2 * Real.pi) := vertical_cut_freq_mul_dist hz
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hcr0 := hcr
    rw [h0, zero_mul] at hcr0
    have := congrArg abs hcr0.symm
    rw [abs_mul, has, one_mul, abs_of_pos Real.two_pi_pos, abs_zero] at this
    exact Real.two_pi_pos.ne' this
  have hc_sq : c ^ 2 = Real.pi / |z| := by
    dsimp [c]; rw [mul_pow, ← sq_abs (Real.sign z), has, one_pow, one_mul,
      Real.sq_sqrt (by positivity)]
  have htrig : Real.sin (c * r) = 0 ∧ Real.sin (φ + c * r) = Real.sin φ ∧
      Real.cos (φ + c * r) = Real.cos φ := by
    rw [hcr]; rcases lt_or_gt_of_ne hz with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul, Real.sin_neg, Real.sin_two_pi, neg_zero,
        show φ + -(2 * Real.pi) = φ - 2 * Real.pi by ring, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
      exact ⟨rfl, rfl, rfl⟩
    · rw [Real.sign_of_pos hp, one_mul, Real.sin_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi]
      exact ⟨rfl, rfl, rfl⟩
  rw [expZero_of_ne_zero hc_ne φ r, htrig.1, htrig.2.1, htrig.2.2]
  simp only [sub_self, zero_div, sub_zero]
  rw [hcr, hc_sq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc Real.sign z * (2 * Real.pi) / (2 * (Real.pi / |z|))
      = Real.sign z * |z| := by field_simp [habs.ne', hpi]
    _ = z := hsz

/-- For every cut point `q ∈ cutSetFamily 0` and every `ψ ∈ ℝ/(2πℤ)`, the normal extremal
`expZeroCircle (sign(q_z) √(π / |q_z|)) ψ` steers `0` to `q` time-optimally in time
`Heisenberg.ccDist 0 q`. -/
theorem isSubRiemannianTimeOptimal_vertical_cutSet {q : ℝ × ℝ × ℝ} (hq : q ∈ cutSetFamily 0)
    (ψ : AddCircle (2 * Real.pi)) :
    let c := Real.sign q.2.2 * Real.sqrt (Real.pi / |q.2.2|)
    Heisenberg.ccDist 0 q * |c| = 2 * Real.pi ∧
      expZeroCircle c ψ (Heisenberg.ccDist 0 q) = q ∧
      IsSubRiemannianTimeOptimal (expZeroCircle c ψ) (expZeroControlCircle c ψ) q
        (Heisenberg.ccDist 0 q) := by
  intro c; obtain ⟨hq1, hq2, hqz⟩ := mem_cutSetFamily_zero_iff.mp hq
  have hq_eq : q = (0, 0, q.2.2) := Prod.ext hq1 (Prod.ext hq2 rfl)
  have hr_eq : Heisenberg.ccDist 0 q = Real.sqrt (4 * Real.pi * |q.2.2|) := by
    rw [hq_eq, ccDist_zero_vertical]
  have hr_pos : 0 < Heisenberg.ccDist 0 q := by
    rw [hr_eq]; exact Real.sqrt_pos.mpr (mul_pos (by positivity) (abs_pos.mpr hqz))
  have hrc : Heisenberg.ccDist 0 q * |c| = 2 * Real.pi := by
    rw [hr_eq, mul_comm, ← abs_of_nonneg (Real.sqrt_nonneg (4 * Real.pi * |q.2.2|)), ← abs_mul,
      vertical_cut_freq_mul_dist hqz, abs_mul, (sign_mul_abs_and_abs_sign hqz).2, one_mul,
      abs_of_pos Real.two_pi_pos]
  have hexp : expZeroCircle c ψ (Heisenberg.ccDist 0 q) = q := by
    rw [hr_eq, expZeroCircle_vertical_cutSet hqz ψ, ← hq_eq]
  have hadm := isSubRiemannianAdmissible_expZeroCircle c ψ hr_pos
  rw [hexp] at hadm
  exact ⟨hrc, hexp, isSubRiemannianTimeOptimal_iff_ccDist_eq.mpr ⟨hadm, rfl⟩⟩

/-- Along `cutSetFamily 0`, the midpoint map `ψ ↦ expZeroCircle c ψ (Heisenberg.ccDist 0 q / 2)`
is injective on `AddCircle (2 * Real.pi)`. -/
theorem injective_midpoint_expZeroCircle_vertical_cutSet {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cutSetFamily 0) :
    let c := Real.sign q.2.2 * Real.sqrt (Real.pi / |q.2.2|)
    Function.Injective
      (fun ψ : AddCircle (2 * Real.pi) ↦ expZeroCircle c ψ (Heisenberg.ccDist 0 q / 2)) := by
  intro c; obtain ⟨hq1, hq2, hqz⟩ := mem_cutSetFamily_zero_iff.mp hq
  have hq_eq : q = (0, 0, q.2.2) := Prod.ext hq1 (Prod.ext hq2 rfl)
  have hr_eq : Heisenberg.ccDist 0 q = Real.sqrt (4 * Real.pi * |q.2.2|) := by
    rw [hq_eq, ccDist_zero_vertical]
  have hr_pos : 0 < Heisenberg.ccDist 0 q := by
    rw [hr_eq]; exact Real.sqrt_pos.mpr (mul_pos (by positivity) (abs_pos.mpr hqz))
  have hhalf_lt : |c * (Heisenberg.ccDist 0 q / 2)| < 2 * Real.pi := by
    rw [hr_eq, ← mul_div_assoc, vertical_cut_freq_mul_dist hqz, mul_div_assoc, abs_mul,
      (sign_mul_abs_and_abs_sign hqz).2, one_mul, show 2 * Real.pi / 2 = Real.pi by ring,
      abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  exact expZeroCircle_inj_angle (half_pos hr_pos) hhalf_lt

/-- Explicit midpoint non-uniqueness for `q ∈ cutSetFamily 0`: the optimal extremals at `ψ = 0`
and `ψ = π` have distinct midpoints at `t = Heisenberg.ccDist 0 q / 2`. -/
theorem expZeroCircle_vertical_midpoint_zero_ne_pi {q : ℝ × ℝ × ℝ} (hq : q ∈ cutSetFamily 0) :
    let c := Real.sign q.2.2 * Real.sqrt (Real.pi / |q.2.2|)
    let r := Heisenberg.ccDist 0 q
    expZeroCircle c 0 (r / 2) ≠ expZeroCircle c (Real.pi : AddCircle (2 * Real.pi)) (r / 2) := by
  intro c r heq
  have h0_ne_pi : (0 : AddCircle (2 * Real.pi)) ≠ (Real.pi : AddCircle (2 * Real.pi)) := fun h ↦ by
    rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq, neg_zero, zero_add,
      AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h; rw [zsmul_eq_mul] at hk
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
  exact h0_ne_pi (injective_midpoint_expZeroCircle_vertical_cutSet hq heq)

/-- Unique normal-extremal parameters off the cut locus: for `q ∉ cutSetFamily 0` with `q ≠ 0`,
there exist unique `(c, ψ) ∈ ℝ × ℝ/(2πℤ)` with `Heisenberg.ccDist 0 q * |c| ≤ 2π` and
`expZeroCircle c ψ (Heisenberg.ccDist 0 q) = q`. -/
theorem existsUnique_expZeroCircle_eq_of_notMem_cutSetFamily_zero {q : ℝ × ℝ × ℝ}
    (hq_cut : q ∉ cutSetFamily 0) (hq_ne : q ≠ 0) :
    ∃! p : ℝ × AddCircle (2 * Real.pi),
      Heisenberg.ccDist 0 q * |p.1| ≤ 2 * Real.pi ∧
        expZeroCircle p.1 p.2 (Heisenberg.ccDist 0 q) = q := by
  set r := Heisenberg.ccDist 0 q
  have hr_pos : 0 < r := lt_of_le_of_ne (Heisenberg.ccDist_nonneg 0 q)
    fun h0 ↦ hq_ne (Heisenberg.ccDist_eq_zero.mp h0.symm).symm
  have hxy_pos : 0 < q.1 ^ 2 + q.2.1 ^ 2 := by
    by_contra hle
    have hx0 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
    have hy0 : q.2.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
    exact hq_cut (mem_cutSetFamily_zero_iff.mpr
      ⟨hx0, hy0, fun hz0 ↦ hq_ne (Prod.ext hx0 (Prod.ext hy0 hz0))⟩)
  have hmem : q ∈ sphereParamZero r := by
    rw [← ccSphereSet_eq_sphereParamZero hr_pos, mem_ccSphereSet_iff]
  obtain ⟨c₀, ψ₀, hrc₀, hexp₀⟩ := mem_sphereParamZero_iff.mp hmem
  have hprof (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (hrc : r * |c| ≤ 2 * Real.pi)
      (hexp : expZeroCircle c ψ r = q) :
      |c * r| < 2 * Real.pi ∧ (q.1 ^ 2 + q.2.1 ^ 2) * heisenbergProfile (c * r) = q.2.2 := by
    induction ψ using QuotientAddGroup.induction_on with | H φ =>
    rw [expZeroCircle_coe] at hexp
    obtain ⟨hx, hy⟩ := expZero_horiz_polar c φ r
    have hsq : q.1 ^ 2 + q.2.1 ^ 2 = r ^ 2 * Real.sinc (c * r / 2) ^ 2 := by
      rw [← hexp, hx, hy]
      linear_combination (r * Real.sinc (c * r / 2)) ^ 2 * Real.cos_sq_add_sin_sq (φ + c * r / 2)
    have habs_lt : |c * r| < 2 * Real.pi :=
      lt_of_le_of_ne (by rwa [abs_mul, abs_of_pos hr_pos, mul_comm]) fun heq ↦ by
        have hs0 : Real.sinc (c * r / 2) = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
          · rw [hpos, show 2 * Real.pi / 2 = Real.pi by ring,
              Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
          · rw [hneg, show -(2 * Real.pi) / 2 = -Real.pi by ring, Real.sinc_neg,
              Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
        rw [hs0, zero_pow two_ne_zero, mul_zero] at hsq; exact hxy_pos.ne' hsq
    have hsinc_ne : Real.sinc (c * r / 2) ≠ 0 := (sinc_half_pos_of_abs_lt_two_pi habs_lt).ne'
    have hden_ne : 2 * Real.sinc (c * r / 2) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hsinc_ne)
    refine ⟨habs_lt, ?_⟩
    rw [hsq, heisenbergProfile_eq_subSinDivSq_div_sinc, ← hexp, expZero_snd_snd,
      ← mul_div_assoc, div_eq_iff hden_ne]
    ring
  refine ⟨(c₀, ψ₀), ⟨hrc₀, hexp₀⟩, fun ⟨c₁, ψ₁⟩ ⟨hrc₁, hexp₁⟩ ↦ ?_⟩
  obtain ⟨hlt₀, hz₀⟩ := hprof c₀ ψ₀ hrc₀ hexp₀
  obtain ⟨hlt₁, hz₁⟩ := hprof c₁ ψ₁ hrc₁ hexp₁
  have hc_eq : c₁ = c₀ := mul_right_cancel₀ hr_pos.ne' (strictMonoOn_heisenbergProfile_symm.injOn
    (abs_lt.mp hlt₁) (abs_lt.mp hlt₀) (mul_left_cancel₀ hxy_pos.ne' (hz₁.trans hz₀.symm)))
  subst hc_eq
  exact Prod.ext rfl (expZeroCircle_inj_angle hr_pos hlt₀ (hexp₁.trans hexp₀.symm))

/-- Geometric characterization of `cutSetFamily 0`: a nonzero point `q ≠ 0` lies in
`cutSetFamily 0` iff at least two distinct parameter pairs `(c, ψ)` with
`Heisenberg.ccDist 0 q * |c| ≤ 2π` steer `0` to `q` at optimal time `Heisenberg.ccDist 0 q`. -/
theorem mem_cutSetFamily_zero_iff_exists_ne_expZeroCircle {q : ℝ × ℝ × ℝ} (hq_ne : q ≠ 0) :
    q ∈ cutSetFamily 0 ↔
      ∃ p₁ p₂ : ℝ × AddCircle (2 * Real.pi), p₁ ≠ p₂ ∧
        Heisenberg.ccDist 0 q * |p₁.1| ≤ 2 * Real.pi ∧
        expZeroCircle p₁.1 p₁.2 (Heisenberg.ccDist 0 q) = q ∧
        Heisenberg.ccDist 0 q * |p₂.1| ≤ 2 * Real.pi ∧
        expZeroCircle p₂.1 p₂.2 (Heisenberg.ccDist 0 q) = q := by
  refine ⟨fun hq ↦ ?_, fun ⟨p₁, p₂, hne, h1, he1, h2, he2⟩ ↦ ?_⟩
  · let c := Real.sign q.2.2 * Real.sqrt (Real.pi / |q.2.2|)
    obtain ⟨hrc0, hexp0, -⟩ := isSubRiemannianTimeOptimal_vertical_cutSet hq 0
    obtain ⟨hrcπ, hexpπ, -⟩ :=
      isSubRiemannianTimeOptimal_vertical_cutSet hq (Real.pi : AddCircle (2 * Real.pi))
    have hne : ((c, (0 : AddCircle (2 * Real.pi))) : ℝ × AddCircle (2 * Real.pi)) ≠
        (c, (Real.pi : AddCircle (2 * Real.pi))) := fun heq ↦ by
      have h0π : (0 : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) :=
        congrArg Prod.snd heq
      exact expZeroCircle_vertical_midpoint_zero_ne_pi hq (by rw [h0π])
    exact ⟨(c, 0), (c, (Real.pi : AddCircle (2 * Real.pi))), hne, hrc0.le, hexp0, hrcπ.le, hexpπ⟩
  · by_contra hnot
    obtain ⟨_, -, huniq⟩ := existsUnique_expZeroCircle_eq_of_notMem_cutSetFamily_zero hnot hq_ne
    exact hne ((huniq p₁ ⟨h1, he1⟩).trans (huniq p₂ ⟨h2, he2⟩).symm)

end SubRiemannianOptimalityAndCutSet

/-! ### 3. Cut-Locus Convergence and Kuratowski Continuity on Canonical Metric Carriers -/

section CanonicalCutLocusAndMetricSpheres

/-- Coordinate cut-locus family from `0`: `ofHeisenberg ε hε '' TauCeti.Manifold.cutLocus ... 0`
for `ε > 0`, and `cutSetFamily 0` for `ε ≤ 0`. -/
@[nolint defsWithUnderscore]
def cutLocusCoordFamily (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  if hε : 0 < ε then
    ofHeisenberg ε hε ''
      TauCeti.Manifold.cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
  else cutSetFamily 0

theorem cutLocusCoordFamily_def (ε : ℝ) :
    cutLocusCoordFamily ε =
      if hε : 0 < ε then
        ofHeisenberg ε hε ''
          TauCeti.Manifold.cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
      else cutSetFamily 0 := by rfl

@[simp, grind =] theorem cutLocusCoordFamily_zero :
    cutLocusCoordFamily 0 = cutSetFamily 0 := by simp [cutLocusCoordFamily_def]

/-- Evaluation of `cutLocusCoordFamily ε` for `ε > 0`. -/
theorem cutLocusCoordFamily_of_pos {ε : ℝ} (hε : 0 < ε) :
    cutLocusCoordFamily ε =
      ofHeisenberg ε hε ''
        TauCeti.Manifold.cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0) := by simp [cutLocusCoordFamily_def, hε]

/-- Identification `cutLocusCoordFamily ε = cutSetFamily ε` for all `0 ≤ ε`. -/
theorem cutLocusCoordFamily_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    cutLocusCoordFamily ε = cutSetFamily ε := by
  rcases hε.eq_or_lt with rfl | hpos
  · exact cutLocusCoordFamily_zero
  · rw [cutLocusCoordFamily_of_pos hpos, image_ofHeisenberg_cutLocus_zero hpos]

/-- Antitonicity `cutLocusCoordFamily ε₂ ⊆ cutLocusCoordFamily ε₁` for `0 ≤ ε₁ ≤ ε₂`. -/
theorem cutLocusCoordFamily_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    cutLocusCoordFamily ε₂ ⊆ cutLocusCoordFamily ε₁ := by
  rw [cutLocusCoordFamily_of_nonneg (hε₁.trans h₁₂), cutLocusCoordFamily_of_nonneg hε₁]
  exact cutSetFamily_anti hε₁ h₁₂

/-- Strict nesting `cutLocusCoordFamily ε₂ ⊂ cutLocusCoordFamily ε₁` for `0 ≤ ε₁ < ε₂`. -/
theorem cutLocusCoordFamily_ssubset {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ < ε₂) :
    cutLocusCoordFamily ε₂ ⊂ cutLocusCoordFamily ε₁ := by
  rw [cutLocusCoordFamily_of_nonneg (hε₁.trans h₁₂.le), cutLocusCoordFamily_of_nonneg hε₁]
  exact cutSetFamily_ssubset hε₁ h₁₂

/-- Pointwise convergence of the cut-locus indicator function `χ_{Cut_ε}(q) → χ_{Cut_0}(q)` as
`ε → 0⁺` on `TauCeti.Manifold.cutLocus`. -/
theorem tendsto_indicator_cutLocusCoordFamily (q : ℝ × ℝ × ℝ) :
    Tendsto (fun ε ↦ (cutLocusCoordFamily ε).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) q) (𝓝[>] 0)
      (𝓝 ((cutLocusCoordFamily 0).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) q)) := by
  rw [cutLocusCoordFamily_zero]
  refine (tendsto_indicator_cutSetFamily q).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; rw [cutLocusCoordFamily_of_nonneg hε.le]

/-- Unified family of true metric spheres centered at `0`: `riemannianSphereSet ε hε r` for
`ε > 0` and `ccSphereSet r` for `ε ≤ 0`. -/
@[nolint defsWithUnderscore]
def metricSphereFamily (r ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  if hε : 0 < ε then riemannianSphereSet ε hε r else ccSphereSet r

theorem metricSphereFamily_def (r ε : ℝ) :
    metricSphereFamily r ε =
      if hε : 0 < ε then riemannianSphereSet ε hε r else ccSphereSet r := by rfl

@[simp, grind =] theorem metricSphereFamily_zero (r : ℝ) :
    metricSphereFamily r 0 = ccSphereSet r := by simp [metricSphereFamily_def]

/-- Evaluation of `metricSphereFamily r ε` for `ε > 0`. -/
theorem metricSphereFamily_of_pos (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    metricSphereFamily r ε = riemannianSphereSet ε hε r := by simp [metricSphereFamily_def, hε]

@[simp, grind =] theorem mem_metricSphereFamily_iff {r ε : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ metricSphereFamily r ε ↔ riemannianDistFamily ε 0 q = r := by
  rw [metricSphereFamily_def, riemannianDistFamily_def]; split_ifs with hε
  · exact mem_riemannianSphereSet_iff
  · exact mem_ccSphereSet_iff

/-- Exact agreement `metricSphereFamily r ε = sphereFamilyParam r ε` for `r > 0` and `ε ≥ 0`. -/
theorem metricSphereFamily_eq_sphereFamilyParam_of_nonneg {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    metricSphereFamily r ε = sphereFamilyParam r ε := by
  rcases hε.eq_or_lt with rfl | hpos
  · rw [metricSphereFamily_zero, sphereFamilyParam_zero, ccSphereSet_eq_sphereParamZero hr]
  · rw [metricSphereFamily_of_pos r hpos, sphereFamilyParam_of_ne_zero r hpos.ne',
      riemannianSphereSet_eq_sphereParamEps hpos hr]

/-- Congruence of `kuratowskiLiminfAtZero` under eventual equality on `𝓝[>] 0`. -/
theorem kuratowskiLiminfAtZero_congr_nhdsGT {X : Type*} [MetricSpace X] {A B : ℝ → Set X}
    (h : A =ᶠ[𝓝[>] 0] B) : kuratowskiLiminfAtZero A = kuratowskiLiminfAtZero B := by
  ext q; rw [mem_kuratowskiLiminfAtZero_iff, mem_kuratowskiLiminfAtZero_iff]
  exact and_congr (Filter.eventually_congr (h.mono fun ε hε ↦ by rw [hε]))
    (tendsto_congr' (h.mono fun ε hε ↦ by dsimp only; rw [hε]))

/-- Congruence of `kuratowskiLimsupAtZero` under eventual equality on `𝓝[>] 0`. -/
theorem kuratowskiLimsupAtZero_congr_nhdsGT {X : Type*} [MetricSpace X] {A B : ℝ → Set X}
    (h : A =ᶠ[𝓝[>] 0] B) : kuratowskiLimsupAtZero A = kuratowskiLimsupAtZero B := by
  ext q; rw [mem_kuratowskiLimsupAtZero_iff, mem_kuratowskiLimsupAtZero_iff]
  exact forall₂_congr fun δ _ ↦ Filter.frequently_congr (h.mono fun ε hε ↦ by rw [hε])

private lemma metricSphereFamily_eventuallyEq_sphereFamilyParam {r : ℝ} (hr : 0 < r) :
    metricSphereFamily r =ᶠ[𝓝[>] 0] sphereFamilyParam r :=
  eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
    metricSphereFamily_eq_sphereFamilyParam_of_nonneg hr hε.le

/-- Kuratowski lower semicontinuity of `metricSphereFamily r` at `ε = 0⁺` for every `r > 0`. -/
theorem isKuratowskiLowerSemicontinuousAtZero_metricSphereFamily {r : ℝ} (hr : 0 < r) :
    IsKuratowskiLowerSemicontinuousAtZero (metricSphereFamily r) := by
  rw [isKuratowskiLowerSemicontinuousAtZero_def,
    metricSphereFamily_eq_sphereFamilyParam_of_nonneg hr le_rfl,
    kuratowskiLiminfAtZero_congr_nhdsGT (metricSphereFamily_eventuallyEq_sphereFamilyParam hr),
    ← isKuratowskiLowerSemicontinuousAtZero_def]
  exact isKuratowskiLowerSemicontinuousAtZero_sphereFamilyParam hr

/-- Kuratowski upper semicontinuity of `metricSphereFamily r` at `ε = 0⁺` for every `r > 0`. -/
theorem isKuratowskiUpperSemicontinuousAtZero_metricSphereFamily {r : ℝ} (hr : 0 < r) :
    IsKuratowskiUpperSemicontinuousAtZero (metricSphereFamily r) := by
  rw [isKuratowskiUpperSemicontinuousAtZero_def,
    metricSphereFamily_eq_sphereFamilyParam_of_nonneg hr le_rfl,
    kuratowskiLimsupAtZero_congr_nhdsGT (metricSphereFamily_eventuallyEq_sphereFamilyParam hr),
    ← isKuratowskiUpperSemicontinuousAtZero_def]
  exact isKuratowskiUpperSemicontinuousAtZero_sphereFamilyParam hr

/-- Full Kuratowski continuity of `metricSphereFamily r` at `ε = 0⁺` for every `r > 0`. -/
theorem isKuratowskiContinuousAtZero_metricSphereFamily {r : ℝ} (hr : 0 < r) :
    IsKuratowskiContinuousAtZero (metricSphereFamily r) :=
  (isKuratowskiContinuousAtZero_def (metricSphereFamily r)).mpr
    ⟨isKuratowskiLowerSemicontinuousAtZero_metricSphereFamily hr,
      isKuratowskiUpperSemicontinuousAtZero_metricSphereFamily hr⟩

end CanonicalCutLocusAndMetricSpheres

end Papers.arxiv_2511_20491
