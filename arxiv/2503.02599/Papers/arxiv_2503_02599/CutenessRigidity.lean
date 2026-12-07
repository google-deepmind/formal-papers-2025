module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Artstein-Avidan, Arnon Chor, Dan
   Florentin, "Isometries of the class of ball-bodies", arXiv:2503.02599v2,
   https://arxiv.org/abs/2503.02599v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02599.SupportingPoints

/-!
# Non-Cuteness of Proper Lens Translates and Cuteness Rigidity

Formalizes Lemma 11 (`lem:nocuteles`) of Artstein-Avidan, Chor, and Florentin, *Isometries of the
class of ball-bodies* (`arXiv:2503.02599`), together with the segment double $c$-transform
midpoint construction $M = [-y, y]^{cc} \in \mathcal{S}_n$, smooth- and parallel-direction
non-cuteness in dimensions $n \ge 2$, and planar circle-isometry alignment used for point rigidity
in dimension $n = 2$. All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.02599».segDualBody`: the ball-body $[-y, y]^{cc} \in \mathcal{S}_n$ for
  $\|y\| \le 1$, realized as `(symmLens y hy).cDual`.
- `Papers.«arxiv-2503.02599».dist_symmLens_translate_cDual_supportPt`: for $L = (x + B_2^n) \cap
  (-x + B_2^n)$ with $\|x\| \le 1 < \|z\|$ and $y = x_L(z / \|z\|)$, the ball-body
  $M = [-y, y]^{cc}$ satisfies $\delta(L + z, M) = \|z\|$ and $\delta(L - z, M) = \|z\|$.
- `Papers.«arxiv-2503.02599».not_isSnCute_symmLens_translate_of_exists_orth`: if $0 < \|x\| < 1 <
  \|z\|$ and a unit vector $v$ is orthogonal to both $x$ and $x_L(z / \|z\|)$, then $(L + z,
  L - z)$ is not $\mathcal{S}_n$-cute.
- `Papers.«arxiv-2503.02599».not_isSnCute_symmLens_translate_of_smooth_dir`: for $n \ge 2$ and
  $\|x\| < 1 < \|z\|$, if $\|x\|^2 < |\langle z / \|z\|, x \rangle|$ (smooth supporting point on
  $\partial L$), then $(L + z, L - z)$ is not $\mathcal{S}_n$-cute.
- `Papers.«arxiv-2503.02599».not_isSnCute_symmLens_translate_of_parallel`: for $n \ge 2$,
  $0 < \|x\| < 1$, and $|r| > 1$, opposite translates of `symmLens x` by $\pm (r / \|x\|) x$ are
  not $\mathcal{S}_n$-cute.
- `Papers.«arxiv-2503.02599».isSnCute_symmLens_translate_iff`: Lemma 11 (`lem:nocuteles`, for
  $n \neq 1$ and $n \neq 2$), characterizing $\mathcal{S}_n$-cuteness of $(L + z, L - z)$ when
  $\|x\| \le 1 < \|z\|$ by $x = 0 \lor \|x\| = 1$.
- `Papers.«arxiv-2503.02599».exists_dist_eq_parallel_of_circle_isometry_eucl_two`: planar
  circle-isometry alignment producing a point $q$ on $\{q \in \mathbb{R}^2 \mid \|q - p\| = R\}$
  whose image displacement $c(q) - c(p)$ is parallel to any prescribed nonzero
  $x \in \mathbb{R}^2$.

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Lemma 11 (`\label{lem:nocuteles}`, lines 342–366):
    `isSnCute_symmLens_translate_of_eq_zero_or_norm_eq_one`,
    `dist_symmLens_translate_cDual_supportPt`,
    `not_isSnCute_symmLens_translate_of_exists_orth`,
    `not_isSnCute_symmLens_translate_of_smooth_dir`,
    `not_isSnCute_symmLens_translate_of_parallel`,
    `isSnCute_symmLens_translate_iff`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### Central symmetry and norm bounds for `symmLens` -/

/-- Replacing $x$ by $-x$ leaves the origin-symmetric lens `symmLens x hx` unchanged. -/
theorem symmLens_neg_eq {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) (hnx : ‖-x‖ ≤ 1) :
    symmLens (-x) hnx = symmLens x hx := by
  ext y
  simp [coe_symmLens, inter_comm]

/-- Every origin-symmetric lens `symmLens x hx` is centrally symmetric: `-L = L`. -/
@[simp]
theorem neg_symmLens {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) :
    (symmLens x hx).neg = symmLens x hx := by
  ext y
  rw [BallBody.coe_neg, mem_neg, coe_symmLens, mem_inter_iff, mem_inter_iff,
    Metric.mem_closedBall, Metric.mem_closedBall, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h1 : ‖-y - x‖ = ‖y - (-x)‖ := by
    rw [← norm_neg (-y - x)]
    congr 1
    abel
  have h2 : ‖-y - (-x)‖ = ‖y - x‖ := by
    rw [← norm_neg (-y - (-x))]
    congr 1
    abel
  rw [h1, h2, and_comm]

/-- Membership in `symmLens x hx` is invariant under negation. -/
theorem neg_mem_symmLens_iff {n : ℕ} {x y : Eucl n} {hx : ‖x‖ ≤ 1} :
    -y ∈ (symmLens x hx).1 ↔ y ∈ (symmLens x hx).1 := by
  change -y ∈ ((symmLens x hx).1 : Set (Eucl n)) ↔ y ∈ ((symmLens x hx).1 : Set (Eucl n))
  rw [← mem_neg, ← BallBody.coe_neg, neg_symmLens]

/-- By central symmetry of $L = (x + B_2^n) \cap (-x + B_2^n)$, the supporting point in direction
$-u$ equals $-x_L(u)$ for every $u \in \mathbb{R}^n$. -/
theorem supportPt_symmLens_neg {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) (u : Eucl n) :
    (symmLens x hx).supportPt (-u) = -(symmLens x hx).supportPt u := by
  by_cases hu : ‖u‖ = 1
  · have hnu : ‖-u‖ = 1 := by simpa using hu
    have h := (symmLens x hx).supportPt_neg hnu
    rw [neg_symmLens, neg_neg] at h
    exact h
  · rw [BallBody.supportPt_def, BallBody.supportPt_def]
    simp [hu]

/-- Parallelogram norm bound on `symmLens x hx`: every $y \in (x + B_2^n) \cap (-x + B_2^n)$
satisfies $\|y\|^2 \le 1 - \|x\|^2$. -/
theorem norm_sq_le_one_sub_of_mem_symmLens {n : ℕ} {x y : Eucl n} {hx : ‖x‖ ≤ 1}
    (hy : y ∈ (symmLens x hx).1) :
    ‖y‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 := by
  have hy_set : y ∈ ((symmLens x hx).1 : Set (Eucl n)) := hy
  rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm,
    dist_eq_norm, sub_neg_eq_add] at hy_set
  have hsq1 : ‖y - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - x), hy_set.1]
  have hsq2 : ‖y + x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y + x), hy_set.2]
  have hpara : ‖y - x‖ ^ 2 + ‖y + x‖ ^ 2 = 2 * ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  linarith

/-- Every point $y \in (x + B_2^n) \cap (-x + B_2^n)$ has Euclidean norm $\|y\| \le 1$. -/
theorem norm_le_one_of_mem_symmLens {n : ℕ} {x y : Eucl n} {hx : ‖x‖ ≤ 1}
    (hy : y ∈ (symmLens x hx).1) :
    ‖y‖ ≤ 1 := by
  have hsq := norm_sq_le_one_sub_of_mem_symmLens hy
  nlinarith [sq_nonneg ‖x‖, norm_nonneg y]

/-- For $\|u\| = 1$, the supporting point $y = x_L(u)$ of $L = \mathrm{symmLens}(x)$ satisfies
$\|y\|^2 \le 1 - \|x\|^2$. -/
theorem norm_sq_supportPt_symmLens_le {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1)
    {u : Eucl n} (hu : ‖u‖ = 1) :
    ‖(symmLens x hx).supportPt u‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 :=
  norm_sq_le_one_sub_of_mem_symmLens ((symmLens x hx).supportPt_mem hu)

/-- For every $u \in \mathbb{R}^n$, the supporting point `(symmLens x hx).supportPt u` has norm at
most $1$. -/
theorem norm_supportPt_symmLens_le_one {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) (u : Eucl n) :
    ‖(symmLens x hx).supportPt u‖ ≤ 1 := by
  by_cases hu : ‖u‖ = 1
  · exact norm_le_one_of_mem_symmLens ((symmLens x hx).supportPt_mem hu)
  · rw [BallBody.supportPt_def]
    simp [hu]

/-! ### Segment double $c$-transforms `[-y, y]^{cc}` and midpoint distances -/

/-- The set-level $c$-transform of a symmetric segment $[-y, y]$ is the symmetric lens
$(y + B_2^n) \cap (-y + B_2^n)$. -/
theorem cDualSet_segment_neg_self {n : ℕ} (y : Eucl n) :
    cDualSet (segment ℝ (-y) y) = Metric.closedBall y 1 ∩ Metric.closedBall (-y) 1 := by
  ext c
  simp only [mem_cDualSet, mem_inter_iff, Metric.mem_closedBall]
  refine ⟨fun hc ↦ ?_, fun ⟨hy1, hy2⟩ p hp ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [dist_comm]
      exact hc y (right_mem_segment ℝ (-y) y)
    · rw [dist_comm]
      exact hc (-y) (left_mem_segment ℝ (-y) y)
  · have hsub : segment ℝ (-y) y ⊆ Metric.closedBall c 1 :=
      (convex_closedBall c 1).segment_subset
        (by rwa [Metric.mem_closedBall, dist_comm])
        (by rwa [Metric.mem_closedBall, dist_comm])
    exact Metric.mem_closedBall.mp (hsub hp)

/-- The ball-body $[-y, y]^{cc} \in \mathcal{S}_n$ generated by the symmetric segment $[-y, y]$
for $\|y\| \le 1$, realized as `(symmLens y hy).cDual`. -/
noncomputable def segDualBody {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) : BallBody n :=
  (symmLens y hy).cDual

/-- Definitional unfolding of `segDualBody`. -/
theorem segDualBody_def {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    segDualBody y hy = (symmLens y hy).cDual := (rfl)

/-- The $c$-dual of `segDualBody y hy` is `symmLens y hy`. -/
@[simp, grind =]
theorem cDual_segDualBody {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    (segDualBody y hy).cDual = symmLens y hy :=
  (symmLens y hy).cDual_cDual

/-- The underlying set of `(symmLens y hy).cDual` equals `cDualSet (cDualSet (segment ℝ (-y) y))`,
i.e., $[-y, y]^{cc}$. -/
theorem coe_cDual_symmLens {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    (((symmLens y hy).cDual).1 : Set (Eucl n)) = cDualSet (cDualSet (segment ℝ (-y) y)) := by
  rw [BallBody.coe_cDual, coe_symmLens, ← cDualSet_segment_neg_self]

/-- The underlying set of `segDualBody y hy` is $[-y, y]^{cc}$. -/
@[simp, grind =]
theorem coe_segDualBody {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    ((segDualBody y hy).1 : Set (Eucl n)) = cDualSet (cDualSet (segment ℝ (-y) y)) :=
  coe_cDual_symmLens y hy

/-- The segment $[-y, y]$ is contained in `(symmLens y hy).cDual`. -/
theorem segment_subset_cDual_symmLens {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    segment ℝ (-y) y ⊆ (((symmLens y hy).cDual).1 : Set (Eucl n)) := by
  rw [coe_cDual_symmLens]
  exact subset_cDualSet_cDualSet (segment ℝ (-y) y)

/-- The endpoint $y$ belongs to `(symmLens y hy).cDual`. -/
theorem mem_cDual_symmLens_self {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    y ∈ (symmLens y hy).cDual.1 :=
  segment_subset_cDual_symmLens y hy (right_mem_segment ℝ (-y) y)

/-- The opposite endpoint $-y$ belongs to `(symmLens y hy).cDual`. -/
theorem neg_mem_cDual_symmLens_self {n : ℕ} (y : Eucl n) (hy : ‖y‖ ≤ 1) :
    -y ∈ (symmLens y hy).cDual.1 :=
  segment_subset_cDual_symmLens y hy (left_mem_segment ℝ (-y) y)

/-- Minimal hull property of $[-y, y]^{cc}$: if a ball-body $K \in \mathcal{S}_n$ contains both
$y$ and $-y$ (with $\|y\| \le 1$), then `(symmLens y hy).cDual ⊆ K`. -/
theorem cDual_symmLens_subset_of_mem {n : ℕ} {K : BallBody n} {y : Eucl n} (hy : ‖y‖ ≤ 1)
    (hyK : y ∈ K.1) (hnyK : -y ∈ K.1) :
    (((symmLens y hy).cDual).1 : Set (Eucl n)) ⊆ (K.1 : Set (Eucl n)) := by
  have hseg : segment ℝ (-y) y ⊆ (K.1 : Set (Eucl n)) :=
    K.1.convex.segment_subset hnyK hyK
  rw [coe_cDual_symmLens, ((isBallBody_iff_cDualSet K.1).mp K.2).2]
  exact cDualSet_anti (cDualSet_anti hseg)

/-- Normalizing a vector of norm greater than $1$ produces a unit vector. -/
private lemma norm_inv_smul_eq_one {n : ℕ} {z : Eucl n} (hz : 1 < ‖z‖) :
    ‖‖z‖⁻¹ • z‖ = 1 := by
  have hznorm_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hznorm_pos.le),
    inv_mul_cancel₀ hznorm_pos.ne']

/-- If $M \subseteq L$ and $x_L(z / \|z\|) \in M$ for $\|z\| > 1$, then
$\delta(L + z, M) \le \|z\|$. -/
private lemma dist_translate_cDual_supportPt_le {n : ℕ} {x z : Eucl n}
    (hx : ‖x‖ ≤ 1) (hz : 1 < ‖z‖) {M : BallBody n}
    (hML : (M.1 : Set (Eucl n)) ⊆ ((symmLens x hx).1 : Set (Eucl n)))
    (hyM : (symmLens x hx).supportPt (‖z‖⁻¹ • z) ∈ M.1) :
    dist ((symmLens x hx).translate z) M ≤ ‖z‖ := by
  set L : BallBody n := symmLens x hx
  set u : Eucl n := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hz
  set y : Eucl n := L.supportPt u
  have hy_cDual : y - u ∈ cDualSet (L.1 : Set (Eucl n)) := by
    simpa only [BallBody.coe_cDual] using
      (show y - u ∈ (L.cDual.1 : Set (Eucl n)) from L.supportPt_sub_mem_cDual hu)
  change dist ((L.translate z).1) M.1 ≤ ‖z‖
  rw [← ConvexBody.hausdorffDist_coe]
  refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg z) ?_ ?_
  · intro p hp
    have hq_mem : p - z ∈ L.1 := BallBody.mem_translate.mp hp
    refine ⟨y, hyM, ?_⟩
    have hd_qu : ‖(p - z) - (y - u)‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact mem_cDualSet.mp hy_cDual (p - z) hq_mem
    have hzu : z = ‖z‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hz).ne']
    have hrew : p - y = ((p - z) - (y - u)) + (‖z‖ - 1) • u := by
      calc p - y = (p - z) - (y - u) + (z - u) := by abel
        _ = ((p - z) - (y - u)) + (‖z‖ - 1) • u := by
            congr 1
            conv_lhs => rw [hzu]
            rw [sub_smul, one_smul]
    rw [dist_eq_norm, hrew]
    calc ‖((p - z) - (y - u)) + (‖z‖ - 1) • u‖
      _ ≤ ‖(p - z) - (y - u)‖ + ‖(‖z‖ - 1) • u‖ := norm_add_le _ _
      _ = ‖(p - z) - (y - u)‖ + (‖z‖ - 1) := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hz.le), hu, mul_one]
      _ ≤ 1 + (‖z‖ - 1) := add_le_add hd_qu le_rfl
      _ = ‖z‖ := by ring
  · intro m hm
    have hmL : m ∈ L.1 := hML hm
    have hp_mem : m + z ∈ (L.translate z).1 := by
      rw [BallBody.mem_translate, add_sub_cancel_right]
      exact hmL
    refine ⟨m + z, hp_mem, ?_⟩
    rw [dist_eq_norm, show m - (m + z) = -z by abel, norm_neg]

/-- For $L = (x + B_2^n) \cap (-x + B_2^n)$ with $\|x\| \le 1 < \|z\|$ and supporting point
$y = x_L(z / \|z\|)$, the ball-body $M = [-y, y]^{cc}$ (`(symmLens y hy).cDual`) satisfies
$\delta(L + z, M) = \|z\|$ and $\delta(L - z, M) = \|z\|$. -/
theorem dist_symmLens_translate_cDual_supportPt {n : ℕ} {x z : Eucl n}
    (hx : ‖x‖ ≤ 1) (hz : 1 < ‖z‖)
    (hy : ‖(symmLens x hx).supportPt (‖z‖⁻¹ • z)‖ ≤ 1) :
    dist ((symmLens x hx).translate z)
        (symmLens ((symmLens x hx).supportPt (‖z‖⁻¹ • z)) hy).cDual = ‖z‖ ∧
      dist ((symmLens x hx).translate (-z))
        (symmLens ((symmLens x hx).supportPt (‖z‖⁻¹ • z)) hy).cDual = ‖z‖ := by
  set L : BallBody n := symmLens x hx
  set u : Eucl n := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hz
  set y : Eucl n := L.supportPt u
  set M : BallBody n := (symmLens y hy).cDual
  have hyL : y ∈ L.1 := L.supportPt_mem hu
  have hnyL : -y ∈ L.1 := neg_mem_symmLens_iff.mpr hyL
  have hML : (M.1 : Set (Eucl n)) ⊆ (L.1 : Set (Eucl n)) :=
    cDual_symmLens_subset_of_mem hy hyL hnyL
  have hd_pos : dist (L.translate z) M ≤ ‖z‖ :=
    dist_translate_cDual_supportPt_le hx hz hML (mem_cDual_symmLens_self y hy)
  have hnz : 1 < ‖-z‖ := by simpa using hz
  have hy_neg : L.supportPt (‖-z‖⁻¹ • (-z)) ∈ M.1 := by
    have hdir : ‖-z‖⁻¹ • (-z) = -u := by simp [u]
    rw [hdir, supportPt_symmLens_neg]
    exact neg_mem_cDual_symmLens_self y hy
  have hd_neg : dist (L.translate (-z)) M ≤ ‖z‖ := by
    simpa only [norm_neg] using dist_translate_cDual_supportPt_le hx hnz hML hy_neg
  have hd_pair : dist (L.translate z) (L.translate (-z)) = 2 * ‖z‖ := by
    rw [BallBody.dist_translate_self, dist_eq_norm,
      show z - (-z) = (2 : ℝ) • z by module, norm_smul]
    norm_num
  have htri : dist (L.translate z) (L.translate (-z)) ≤
      dist (L.translate z) M + dist (L.translate (-z)) M := by
    calc dist (L.translate z) (L.translate (-z))
      _ ≤ dist (L.translate z) M + dist M (L.translate (-z)) := dist_triangle _ _ _
      _ = dist (L.translate z) M + dist (L.translate (-z)) M := by
          rw [dist_comm M (L.translate (-z))]
  rw [hd_pair] at htri
  exact ⟨by linarith, by linarith⟩

/-- Reformulation of `dist_symmLens_translate_cDual_supportPt` using `segDualBody`. -/
theorem dist_symmLens_translate_segDualBody_supportPt {n : ℕ} {x z : Eucl n}
    (hx : ‖x‖ ≤ 1) (hz : 1 < ‖z‖)
    (hy : ‖(symmLens x hx).supportPt (‖z‖⁻¹ • z)‖ ≤ 1) :
    dist ((symmLens x hx).translate z)
        (segDualBody ((symmLens x hx).supportPt (‖z‖⁻¹ • z)) hy) = ‖z‖ ∧
      dist ((symmLens x hx).translate (-z))
        (segDualBody ((symmLens x hx).supportPt (‖z‖⁻¹ • z)) hy) = ‖z‖ :=
  dist_symmLens_translate_cDual_supportPt hx hz hy

/-- Whenever $[-y, y]^{cc} \neq L$ for $y = x_L(z / \|z\|)$ and $\|x\| \le 1 < \|z\|$, the pair
$(L + z, L - z)$ has at least two distinct midpoints in $\mathcal{S}_n$ ($L$ and $[-y, y]^{cc}$)
and hence is not $\mathcal{S}_n$-cute. -/
theorem not_isSnCute_symmLens_translate_of_cDual_supportPt_ne {n : ℕ} {x z : Eucl n}
    (hx : ‖x‖ ≤ 1) (hz : 1 < ‖z‖)
    (hy : ‖(symmLens x hx).supportPt (‖z‖⁻¹ • z)‖ ≤ 1)
    (hne : (symmLens ((symmLens x hx).supportPt (‖z‖⁻¹ • z)) hy).cDual ≠ symmLens x hx) :
    ¬ IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) := by
  intro hcute
  set L : BallBody n := symmLens x hx
  set M : BallBody n := (symmLens (L.supportPt (‖z‖⁻¹ • z)) hy).cDual
  obtain ⟨hd1, hd2⟩ := dist_symmLens_translate_cDual_supportPt hx hz hy
  have hhalf : (1 / 2 : ℝ) * dist (L.translate z) (L.translate (-z)) = ‖z‖ := by
    rw [BallBody.dist_translate_self, dist_eq_norm,
      show z - (-z) = (2 : ℝ) • z by module, norm_smul]
    norm_num
    ring
  have hMeq : M = BallBody.avg (L.translate z) (L.translate (-z)) :=
    isSnCute_iff.mp hcute M (hd1.trans hhalf.symm) (hd2.trans hhalf.symm)
  rw [BallBody.avg_translate_sub] at hMeq
  exact hne hMeq

/-! ### Orthogonal-direction and smooth-direction non-cuteness -/

/-- Pythagorean identity for a linear combination of two orthonormal vectors in `Eucl n`. -/
private lemma norm_linComb_orthonormal_sq {n : ℕ} {u₁ u₂ : Eucl n}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) (α β : ℝ) :
    ‖α • u₁ + β • u₂‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hu₁, hu₂, one_pow, mul_one, mul_one,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero, mul_zero,
    mul_zero, add_zero]

/-- Given two orthonormal vectors $u_1, u_2 \in \mathbb{R}^n$ and any vector $z \in \mathbb{R}^n$,
there exists a unit vector in $\mathrm{span}\{u_1, u_2\}$ orthogonal to $z$. -/
private lemma orth_unit_in_span {n : ℕ} {u₁ u₂ : Eucl n}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) (z : Eucl n) :
    ∃ w : Eucl n, (∃ α β : ℝ, w = α • u₁ + β • u₂) ∧ ‖w‖ = 1 ∧ inner ℝ w z = 0 := by
  set a : ℝ := inner ℝ u₁ z
  set b : ℝ := inner ℝ u₂ z
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨u₁, ⟨1, 0, by simp⟩, hu₁, hab.1⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨(b / r) • u₁ + (-(a / r)) • u₂, ⟨b / r, -(a / r), rfl⟩, ?_, ?_⟩
    · have hw_sq : ‖(b / r) • u₁ + (-(a / r)) • u₂‖ ^ 2 = 1 := by
        rw [norm_linComb_orthonormal_sq hu₁ hu₂ h12]
        calc (b / r) ^ 2 + (-(a / r)) ^ 2 = (a ^ 2 + b ^ 2) / r ^ 2 := by ring
          _ = 1 := by rw [hr_sq, div_self hpos.ne']
      nlinarith [norm_nonneg ((b / r) • u₁ + (-(a / r)) • u₂)]
    · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      change b / r * a + -(a / r) * b = 0
      ring

/-- In dimension $n \ge 2$, every vector $x \in \mathbb{R}^n$ admits a unit orthogonal vector. -/
private lemma exists_unit_orth {n : ℕ} (hn : 2 ≤ n) (x : Eucl n) :
    ∃ v : Eucl n, ‖v‖ = 1 ∧ inner ℝ v x = 0 := by
  let e₀ : Eucl n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Eucl n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h01 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  obtain ⟨v, _, hv, hvx⟩ := orth_unit_in_span he₀ he₁ h01 x
  exact ⟨v, hv, hvx⟩

/-- In dimension $n \ge 3$, any two vectors $x, y \in \mathbb{R}^n$ admit a common unit orthogonal
vector. -/
private lemma exists_unit_orth_two {n : ℕ} (hn : 3 ≤ n) (x y : Eucl n) :
    ∃ v : Eucl n, ‖v‖ = 1 ∧ inner ℝ v x = 0 ∧ inner ℝ v y = 0 := by
  let e₀ : Eucl n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Eucl n := EuclideanSpace.single ⟨1, by omega⟩ 1
  let e₂ : Eucl n := EuclideanSpace.single ⟨2, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have h01 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have h02 : inner ℝ e₀ e₂ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_right]
  have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_right]
  obtain ⟨w₁, ⟨α₁, β₁, hw₁_eq⟩, hw₁, hw₁x⟩ := orth_unit_in_span he₀ he₁ h01 x
  obtain ⟨u₁, ⟨α₂, β₂, hu₁_eq⟩, hu₁, hu₁w₁⟩ := orth_unit_in_span he₀ he₁ h01 w₁
  have hw₁e₂ : inner ℝ e₂ w₁ = 0 := by
    rw [hw₁_eq, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm e₀ e₂, h02, real_inner_comm e₁ e₂, h12]
    ring
  have hu₁e₂ : inner ℝ u₁ e₂ = 0 := by
    rw [hu₁_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, h02, h12]
    ring
  obtain ⟨w₂, ⟨α₃, β₃, hw₂_eq⟩, hw₂, hw₂x⟩ := orth_unit_in_span hu₁ he₂ hu₁e₂ x
  have hw₁w₂ : inner ℝ w₁ w₂ = 0 := by
    rw [hw₂_eq, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm u₁ w₁, hu₁w₁, real_inner_comm e₂ w₁, hw₁e₂]
    ring
  obtain ⟨v, ⟨α₄, β₄, hv_eq⟩, hv, hvy⟩ := orth_unit_in_span hw₁ hw₂ hw₁w₂ y
  have hvx : inner ℝ v x = 0 := by
    rw [hv_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hw₁x, hw₂x]
    ring
  exact ⟨v, hv, hvx, hvy⟩

/-- If $v$ is a unit vector orthogonal to $x$ (with $\|x\| \le 1$), then the boundary ridge point
$\sqrt{1 - \|x\|^2}\,v$ belongs to `symmLens x hx`. -/
private lemma sqrt_smul_orth_mem_symmLens {n : ℕ} {x v : Eucl n} (hx : ‖x‖ ≤ 1)
    (hv : ‖v‖ = 1) (hvx : inner ℝ v x = 0) :
    Real.sqrt (1 - ‖x‖ ^ 2) • v ∈ (symmLens x hx).1 := by
  have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt h1x
  change s • v ∈ ((symmLens x hx).1 : Set (Eucl n))
  rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm,
    dist_eq_norm, sub_neg_eq_add]
  have hsq1 : ‖s • v - x‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
      inner_smul_left, RCLike.conj_to_real, hvx, mul_zero, mul_zero, sub_zero, hs_sq]
    ring
  have hsq2 : ‖s • v + x‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
      inner_smul_left, RCLike.conj_to_real, hvx, mul_zero, mul_zero, add_zero, hs_sq]
    ring
  exact ⟨by nlinarith [norm_nonneg (s • v - x)], by nlinarith [norm_nonneg (s • v + x)]⟩

/-- In dimension $n \ge 2$, every point $c$ in the $c$-dual `(symmLens x hx).cDual` satisfies
$\|c\|^2 \le \|x\|^2$. -/
theorem norm_sq_le_of_mem_cDual_symmLens {n : ℕ} (hn : 2 ≤ n) {x c : Eucl n} {hx : ‖x‖ ≤ 1}
    (hc : c ∈ (symmLens x hx).cDual.1) :
    ‖c‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨v, hv, hvx⟩ := exists_unit_orth hn x
  have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt h1x
  have hp_pos : s • v ∈ (symmLens x hx).1 := sqrt_smul_orth_mem_symmLens hx hv hvx
  have hp_neg : -(s • v) ∈ (symmLens x hx).1 := neg_mem_symmLens_iff.mpr hp_pos
  have hc_set : c ∈ (((symmLens x hx).cDual).1 : Set (Eucl n)) := hc
  rw [BallBody.coe_cDual] at hc_set
  have hd1 : ‖c - s • v‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact mem_cDualSet.mp hc_set (s • v) hp_pos
  have hd2 : ‖c + s • v‖ ≤ 1 := by
    have hd := mem_cDualSet.mp hc_set (-(s • v)) hp_neg
    rwa [dist_comm, dist_eq_norm, sub_neg_eq_add] at hd
  have hsq1 : ‖c - s • v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c - s • v)]
  have hsq2 : ‖c + s • v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c + s • v)]
  have hpara : ‖c - s • v‖ ^ 2 + ‖c + s • v‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖s • v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have hsv_sq : ‖s • v‖ ^ 2 = 1 - ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one, hs_sq]
  linarith

/-- If $0 < \|x\| < 1 < \|z\|$ and there exists a unit vector $v \in \mathbb{R}^n$ orthogonal to
both $x$ and $y = x_L(z / \|z\|)$, then $(L + z, L - z)$ is not $\mathcal{S}_n$-cute. -/
theorem not_isSnCute_symmLens_translate_of_exists_orth {n : ℕ} {x z : Eucl n}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) (hz : 1 < ‖z‖) {v : Eucl n}
    (hv : ‖v‖ = 1) (hvx : inner ℝ v x = 0)
    (hvy : inner ℝ v ((symmLens x hx1.le).supportPt (‖z‖⁻¹ • z)) = 0) :
    ¬ IsSnCute ((symmLens x hx1.le).translate z) ((symmLens x hx1.le).translate (-z)) := by
  set L : BallBody n := symmLens x hx1.le
  set u : Eucl n := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hz
  set y : Eucl n := L.supportPt u
  have hy : ‖y‖ ≤ 1 := norm_supportPt_symmLens_le_one x hx1.le u
  refine not_isSnCute_symmLens_translate_of_cDual_supportPt_ne hx1.le hz hy ?_
  intro hEq
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
  have hy_sq : ‖y‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 := norm_sq_le_one_sub_of_mem_symmLens (L.supportPt_mem hu)
  have h1y_pos : 0 < 1 - ‖y‖ ^ 2 := by linarith [sq_pos_of_pos hx_pos]
  set s : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)
  set b : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr h1y_pos
  have hx_le_b : ‖x‖ ≤ b := by
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc_mem : b • v ∈ (symmLens y hy).1 := sqrt_smul_orth_mem_symmLens hy hv hvy
  have hw_mem : -(s • v) ∈ L.1 :=
    neg_mem_symmLens_iff.mpr (sqrt_smul_orth_mem_symmLens hx1.le hv hvx)
  have hw_set : -(s • v) ∈ (((symmLens y hy).cDual).1 : Set (Eucl n)) := by
    rw [hEq]
    exact hw_mem
  rw [BallBody.coe_cDual] at hw_set
  have hd_le : dist (b • v) (-(s • v)) ≤ 1 := mem_cDualSet.mp hw_set (b • v) hc_mem
  have hd_eq : dist (b • v) (-(s • v)) = b + s := by
    rw [dist_eq_norm, show b • v - -(s • v) = (b + s) • v by module, norm_smul,
      Real.norm_of_nonneg (add_pos hb_pos hs_pos).le, hv, mul_one]
  have hs_sq : s ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt h1x_pos.le
  have hsum_gt : 1 < (‖x‖ + s) ^ 2 := by
    calc 1 < 1 + 2 * (‖x‖ * s) := by linarith [mul_pos hx_pos hs_pos]
      _ = ‖x‖ ^ 2 + 2 * ‖x‖ * s + s ^ 2 := by rw [hs_sq]; ring
      _ = (‖x‖ + s) ^ 2 := by ring
  have hxs_gt1 : 1 < ‖x‖ + s := by nlinarith [add_pos hx_pos hs_pos]
  linarith

/-- Smooth-point formula for `symmLens`: if $\|x\| \le 1$, $\|u\| = 1$, and
$\|x\|^2 < \langle u, x \rangle$, then $x_L(u) = u - x$. -/
theorem supportPt_symmLens_of_norm_sq_lt_inner {n : ℕ} {x u : Eucl n}
    (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) (h : ‖x‖ ^ 2 < inner ℝ u x) :
    (symmLens x hx).supportPt u = u - x := by
  symm
  refine (symmLens x hx).eq_supportPt_of_forall_inner_le hu ?_ fun q hq ↦ ?_
  · change u - x ∈ ((symmLens x hx).1 : Set (Eucl n))
    rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm,
      dist_eq_norm, sub_neg_eq_add, sub_add_cancel, hu]
    refine ⟨?_, le_rfl⟩
    have hsq : ‖(u - x) - x‖ ^ 2 < 1 := by
      have hrew : (u - x) - x = u - (2 : ℝ) • x := by module
      rw [hrew, norm_sub_sq_real, hu, one_pow, inner_smul_right, norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    nlinarith [norm_nonneg ((u - x) - x)]
  · have hq_set : q ∈ ((symmLens x hx).1 : Set (Eucl n)) := hq
    rw [coe_symmLens] at hq_set
    have hqx : ‖q + x‖ ≤ 1 := by
      have hd := Metric.mem_closedBall.mp hq_set.2
      rwa [dist_eq_norm, sub_neg_eq_add] at hd
    have hcs : inner ℝ (q + x) u ≤ 1 := by
      calc inner ℝ (q + x) u ≤ ‖q + x‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hqx hu.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [inner_add_left] at hcs
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
    linarith

/-- In dimension $n \ge 2$, for $L = \mathrm{symmLens}(x)$ with $\|x\| < 1$ and $\|z\| > 1$, if
the unit direction $u = z / \|z\|$ satisfies $\|x\|^2 < |\langle u, x \rangle|$ (so $x_L(u)$ is a
smooth boundary point of $\partial L$), then $(L + z, L - z)$ is not $\mathcal{S}_n$-cute. -/
theorem not_isSnCute_symmLens_translate_of_smooth_dir {n : ℕ} (hn : 2 ≤ n) {x z : Eucl n}
    (hx1 : ‖x‖ < 1) (hz : 1 < ‖z‖)
    (hsmooth : ‖x‖ ^ 2 < |inner ℝ (‖z‖⁻¹ • z) x|) :
    ¬ IsSnCute ((symmLens x hx1.le).translate z) ((symmLens x hx1.le).translate (-z)) := by
  set L : BallBody n := symmLens x hx1.le
  set u : Eucl n := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hz
  set y : Eucl n := L.supportPt u
  have hy : ‖y‖ ≤ 1 := norm_supportPt_symmLens_le_one x hx1.le u
  have hy_lt : ‖y‖ ^ 2 < 1 - ‖x‖ ^ 2 := by
    rcases lt_abs.mp hsmooth with hpos | hneg
    · have hy_eq : y = u - x := supportPt_symmLens_of_norm_sq_lt_inner hx1.le hu hpos
      rw [hy_eq, norm_sub_sq_real, hu, one_pow]
      linarith
    · have hnu : ‖-u‖ = 1 := by simpa using hu
      have hpos' : ‖x‖ ^ 2 < inner ℝ (-u) x := by
        rw [inner_neg_left]
        linarith
      have hny_eq : L.supportPt (-u) = -u - x :=
        supportPt_symmLens_of_norm_sq_lt_inner hx1.le hnu hpos'
      have hy_eq : y = u + x := by
        have h1 := supportPt_symmLens_neg x hx1.le u
        rw [hny_eq] at h1
        calc y = -(-y) := (neg_neg y).symm
          _ = -(-u - x) := by rw [← h1]
          _ = u + x := by abel
      rw [hy_eq, norm_add_sq_real, hu, one_pow]
      linarith
  refine not_isSnCute_symmLens_translate_of_cDual_supportPt_ne hx1.le hz hy ?_
  intro hEq
  have hDualEq : symmLens y hy = L.cDual := by
    have hcongr := congr_arg BallBody.cDual hEq
    rwa [BallBody.cDual_cDual] at hcongr
  obtain ⟨v, hv, hvy⟩ := exists_unit_orth hn y
  have h1y_nonneg : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
  set b : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
  have hb_sq : b ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt h1y_nonneg
  have hc_mem : b • v ∈ (symmLens y hy).1 := sqrt_smul_orth_mem_symmLens hy hv hvy
  have hc_dual : b • v ∈ L.cDual.1 := by
    rw [← hDualEq]
    exact hc_mem
  have hc_le : ‖b • v‖ ^ 2 ≤ ‖x‖ ^ 2 := norm_sq_le_of_mem_cDual_symmLens hn hc_dual
  have hc_eq : ‖b • v‖ ^ 2 = 1 - ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one, hb_sq]
  linarith

/-- Parallel-direction non-cuteness in dimension $n \ge 2$: for $0 < \|x\| < 1$ and $|r| > 1$,
opposite translates of `symmLens x` by $\pm (r \|x\|^{-1}) x$ are not $\mathcal{S}_n$-cute. -/
theorem not_isSnCute_symmLens_translate_of_parallel {n : ℕ} (hn : 2 ≤ n) {x : Eucl n}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) {r : ℝ} (hr : 1 < |r|) :
    ¬ IsSnCute ((symmLens x hx1.le).translate ((r * ‖x‖⁻¹) • x))
      ((symmLens x hx1.le).translate (-((r * ‖x‖⁻¹) • x))) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set z : Eucl n := (r * ‖x‖⁻¹) • x
  have hz_norm : ‖z‖ = |r| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos),
      mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
  have hz : 1 < ‖z‖ := hz_norm.symm ▸ hr
  refine not_isSnCute_symmLens_translate_of_smooth_dir hn hx1 hz ?_
  have hr_ne : r ≠ 0 := by
    intro hr0
    simp only [hr0, abs_zero] at hr
    linarith
  have hinner : |inner ℝ (‖z‖⁻¹ • z) x| = ‖x‖ := by
    rw [hz_norm, show |r|⁻¹ • ((r * ‖x‖⁻¹) • x) = (|r|⁻¹ * r * ‖x‖⁻¹) • x by
        simp [smul_smul, mul_assoc],
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, abs_mul, abs_mul,
      abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hr_ne), one_mul,
      abs_of_pos (inv_pos.mpr hx_pos), abs_of_nonneg (sq_nonneg ‖x‖)]
    field_simp [hx_pos.ne']
  rw [hinner]
  nlinarith

/-! ### Cuteness rigidity of opposite lens translates and planar circle-isometry alignment -/

/-- In every dimension $n \ge 0$, if $x = 0$ (unit ball) or $\|x\| = 1$ (singleton), then
$(L + z, L - z)$ is $\mathcal{S}_n$-cute for every $z \in \mathbb{R}^n$. -/
theorem isSnCute_symmLens_translate_of_eq_zero_or_norm_eq_one {n : ℕ} {x z : Eucl n}
    (hx : ‖x‖ ≤ 1) (h : x = 0 ∨ ‖x‖ = 1) :
    IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) := by
  rcases h with rfl | hx1
  · have hL : symmLens (0 : Eucl n) hx = BallBody.translatedUnitBall 0 := symmLens_zero
    rw [hL, BallBody.translatedUnitBall_translate, BallBody.translatedUnitBall_translate]
    exact isSnCute_translatedUnitBall _ _
  · have hL : symmLens x hx = BallBody.singleton 0 := symmLens_of_norm_eq_one hx1
    rw [hL, BallBody.singleton_translate, BallBody.singleton_translate]
    exact isSnCute_singleton _ _

/-- For $n \neq 1$, $n \neq 2$, and $x, z \in \mathbb{R}^n$ with $\|x\| \le 1 < \|z\|$ and
$L = (x + B_2^n) \cap (-x + B_2^n)$, the pair $(L + z, L - z)$ is $\mathcal{S}_n$-cute if and
only if $x = 0$ or $\|x\| = 1$. -/
theorem isSnCute_symmLens_translate_iff {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    {x z : Eucl n} (hx : ‖x‖ ≤ 1) (hz : 1 < ‖z‖) :
    IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) ↔
      x = 0 ∨ ‖x‖ = 1 := by
  refine ⟨fun hcute ↦ ?_, isSnCute_symmLens_translate_of_eq_zero_or_norm_eq_one hx⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl (Subsingleton.elim x 0)
  · have hn3 : 3 ≤ n := by omega
    by_contra! hproper
    obtain ⟨hx0, hx_ne1⟩ := hproper
    have hx_lt1 : ‖x‖ < 1 := lt_of_le_of_ne hx hx_ne1
    obtain ⟨v, hv, hvx, hvy⟩ :=
      exists_unit_orth_two hn3 x ((symmLens x hx).supportPt (‖z‖⁻¹ • z))
    exact not_isSnCute_symmLens_translate_of_exists_orth hx0 hx_lt1 hz hv hvx hvy hcute

/-- Coordinate expansion of the Euclidean inner product on `Eucl 2`. -/
private lemma eucl_two_inner_eq (a b : Eucl 2) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Coordinate expansion of the squared Euclidean norm on `Eucl 2`. -/
private lemma eucl_two_norm_sq_eq (a : Eucl 2) :
    ‖a‖ ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, eucl_two_inner_eq]
  ring

/-- If a vector $u \in \mathbb{R}^2$ is orthogonal to two orthonormal vectors $v_1, v_2$, then
$u = 0$. -/
private lemma eq_zero_of_orth_orthonormal_two {v₁ v₂ u : Eucl 2}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : inner ℝ v₁ v₂ = 0)
    (hu1 : inner ℝ v₁ u = 0) (hu2 : inner ℝ v₂ u = 0) :
    u = 0 := by
  have h1 : v₁.ofLp 0 ^ 2 + v₁.ofLp 1 ^ 2 = 1 := by
    rw [← eucl_two_norm_sq_eq, hv₁, one_pow]
  have h2 : v₂.ofLp 0 ^ 2 + v₂.ofLp 1 ^ 2 = 1 := by
    rw [← eucl_two_norm_sq_eq, hv₂, one_pow]
  have h12' : v₁.ofLp 0 * v₂.ofLp 0 + v₁.ofLp 1 * v₂.ofLp 1 = 0 := by
    rwa [← eucl_two_inner_eq]
  have hu1' : v₁.ofLp 0 * u.ofLp 0 + v₁.ofLp 1 * u.ofLp 1 = 0 := by
    rwa [← eucl_two_inner_eq]
  have hu2' : v₂.ofLp 0 * u.ofLp 0 + v₂.ofLp 1 * u.ofLp 1 = 0 := by
    rwa [← eucl_two_inner_eq]
  set det : ℝ := v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0
  have hdet_sq : det ^ 2 = 1 := by
    calc det ^ 2
      _ = (v₁.ofLp 0 ^ 2 + v₁.ofLp 1 ^ 2) * (v₂.ofLp 0 ^ 2 + v₂.ofLp 1 ^ 2) -
            (v₁.ofLp 0 * v₂.ofLp 0 + v₁.ofLp 1 * v₂.ofLp 1) ^ 2 := by
          simp only [det]; ring
      _ = 1 * 1 - 0 ^ 2 := by rw [h1, h2, h12']
      _ = 1 := by ring
  have hdet_ne : det ≠ 0 := by
    intro h0
    simp [h0] at hdet_sq
  have hdet_u0 : det * u.ofLp 0 = 0 := by
    calc det * u.ofLp 0
      _ = v₂.ofLp 1 * (v₁.ofLp 0 * u.ofLp 0 + v₁.ofLp 1 * u.ofLp 1) -
            v₁.ofLp 1 * (v₂.ofLp 0 * u.ofLp 0 + v₂.ofLp 1 * u.ofLp 1) := by
          simp only [det]; ring
      _ = 0 := by rw [hu1', hu2']; ring
  have hdet_u1 : det * u.ofLp 1 = 0 := by
    calc det * u.ofLp 1
      _ = v₁.ofLp 0 * (v₂.ofLp 0 * u.ofLp 0 + v₂.ofLp 1 * u.ofLp 1) -
            v₂.ofLp 0 * (v₁.ofLp 0 * u.ofLp 0 + v₁.ofLp 1 * u.ofLp 1) := by
          simp only [det]; ring
      _ = 0 := by rw [hu1', hu2']; ring
  have hu0 : u.ofLp 0 = 0 := (mul_eq_zero.mp hdet_u0).resolve_left hdet_ne
  have hu1_zero : u.ofLp 1 = 0 := (mul_eq_zero.mp hdet_u1).resolve_left hdet_ne
  have hu_norm_sq : ‖u‖ ^ 2 = 0 := by
    rw [eucl_two_norm_sq_eq, hu0, hu1_zero]
    ring
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg u])

/-- Any pair of orthonormal vectors $v_1, v_2 \in \mathbb{R}^2$ forms an orthonormal basis: every
$w \in \mathbb{R}^2$ expands as $\langle v_1, w \rangle v_1 + \langle v_2, w \rangle v_2$. -/
private lemma orthonormal_two_basis_eq {v₁ v₂ : Eucl 2}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : inner ℝ v₁ v₂ = 0) (w : Eucl 2) :
    w = inner ℝ v₁ w • v₁ + inner ℝ v₂ w • v₂ := by
  have hu1 : inner ℝ v₁ (w - (inner ℝ v₁ w • v₁ + inner ℝ v₂ w • v₂)) = 0 := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv₁, h12, one_pow, mul_one, mul_zero, add_zero, sub_self]
  have hu2 : inner ℝ v₂ (w - (inner ℝ v₁ w • v₁ + inner ℝ v₂ w • v₂)) = 0 := by
    have h21 : inner ℝ v₂ v₁ = 0 := by rwa [real_inner_comm]
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv₂, h21, one_pow, mul_one, mul_zero, zero_add, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_orth_orthonormal_two hv₁ hv₂ h12 hu1 hu2)

/-- Right-triangle coordinate determination in $\mathbb{R}^2$: if $v_1, v_2 \in \mathbb{R}^2$ are
orthonormal, $R > 0$, $a^2 + b^2 = R^2$, $\|w\|^2 = R^2$, $\|w - R v_1\|^2 = (a - R)^2 + b^2$, and
$\|w - R v_2\|^2 = a^2 + (b - R)^2$, then $w = a v_1 + b v_2$. -/
private lemma orthonormal_two_eq_of_norm_sq {v₁ v₂ w : Eucl 2}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : inner ℝ v₁ v₂ = 0)
    {R a b : ℝ} (hR : 0 < R) (hab : a ^ 2 + b ^ 2 = R ^ 2) (hw : ‖w‖ ^ 2 = R ^ 2)
    (hw1 : ‖w - R • v₁‖ ^ 2 = (a - R) ^ 2 + b ^ 2)
    (hw2 : ‖w - R • v₂‖ ^ 2 = a ^ 2 + (b - R) ^ 2) :
    w = a • v₁ + b • v₂ := by
  have hv1w : inner ℝ v₁ w = a := by
    have hexp : ‖w - R • v₁‖ ^ 2 = 2 * R ^ 2 - 2 * R * inner ℝ v₁ w := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_of_nonneg hR.le, hv₁, mul_one,
        inner_smul_right, real_inner_comm w v₁]
      ring
    nlinarith
  have hv2w : inner ℝ v₂ w = b := by
    have hexp : ‖w - R • v₂‖ ^ 2 = 2 * R ^ 2 - 2 * R * inner ℝ v₂ w := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_of_nonneg hR.le, hv₂, mul_one,
        inner_smul_right, real_inner_comm w v₂]
      ring
    nlinarith
  calc w = inner ℝ v₁ w • v₁ + inner ℝ v₂ w • v₂ := orthonormal_two_basis_eq hv₁ hv₂ h12 w
    _ = a • v₁ + b • v₂ := by rw [hv1w, hv2w]

/-- Planar circle-isometry alignment: if a map $c : \mathbb{R}^2 \to \mathbb{R}^2$ preserves
distances from $p$ to points on the circle $\{q \in \mathbb{R}^2 \mid \mathrm{dist}(p, q) = R\}$
($R > 0$) as well as pairwise distances along that circle, then for every nonzero
$x \in \mathbb{R}^2$ there exists $q$ with $\mathrm{dist}(p, q) = R$ such that
$c(q) - c(p) = (R \|x\|^{-1}) x$. -/
theorem exists_dist_eq_parallel_of_circle_isometry_eucl_two
    (p : Eucl 2) {R : ℝ} (hR : 0 < R) {x : Eucl 2} (hx0 : x ≠ 0)
    (c : Eucl 2 → Eucl 2)
    (hdist_p : ∀ q : Eucl 2, dist p q = R → dist (c p) (c q) = R)
    (hdist_pair : ∀ q₁ q₂ : Eucl 2, dist p q₁ = R → dist p q₂ = R →
      dist (c q₁) (c q₂) = dist q₁ q₂) :
    ∃ q : Eucl 2, dist p q = R ∧ c q - c p = (R * ‖x‖⁻¹) • x := by
  let e₀ : Eucl 2 := EuclideanSpace.single 0 1
  let e₁ : Eucl 2 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  obtain ⟨q₁, hq₁_def⟩ : ∃ q₁ : Eucl 2, q₁ = p + R • e₀ := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂_def⟩ : ∃ q₂ : Eucl 2, q₂ = p + R • e₁ := ⟨_, rfl⟩
  have hdp1 : dist p q₁ = R := by
    rw [dist_eq_norm, show p - q₁ = -(R • e₀) by rw [hq₁_def]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hR.le, he₀, mul_one]
  have hdp2 : dist p q₂ = R := by
    rw [dist_eq_norm, show p - q₂ = -(R • e₁) by rw [hq₂_def]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hR.le, he₁, mul_one]
  obtain ⟨v₁, hv₁_def⟩ : ∃ v₁ : Eucl 2, v₁ = R⁻¹ • (c q₁ - c p) := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂_def⟩ : ∃ v₂ : Eucl 2, v₂ = R⁻¹ • (c q₂ - c p) := ⟨_, rfl⟩
  have hcp1 : ‖c q₁ - c p‖ = R := by
    rw [← dist_eq_norm, dist_comm]
    exact hdist_p q₁ hdp1
  have hcp2 : ‖c q₂ - c p‖ = R := by
    rw [← dist_eq_norm, dist_comm]
    exact hdist_p q₂ hdp2
  have hv₁ : ‖v₁‖ = 1 := by
    rw [hv₁_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hcp1,
      inv_mul_cancel₀ hR.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    rw [hv₂_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hcp2,
      inv_mul_cancel₀ hR.ne']
  have hRv₁ : R • v₁ = c q₁ - c p := by rw [hv₁_def, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hRv₂ : R • v₂ = c q₂ - c p := by rw [hv₂_def, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hv12 : inner ℝ v₁ v₂ = 0 := by
    have hd12 := hdist_pair q₁ q₂ hdp1 hdp2
    have hsq_lhs : dist (c q₁) (c q₂) ^ 2 = 2 * R ^ 2 - 2 * R ^ 2 * inner ℝ v₁ v₂ := by
      rw [dist_eq_norm, show c q₁ - c q₂ = R • v₁ - R • v₂ by rw [hRv₁, hRv₂]; abel,
        norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hR.le, hv₁, hv₂, mul_one,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hsq_rhs : dist q₁ q₂ ^ 2 = 2 * R ^ 2 := by
      rw [dist_eq_norm, show q₁ - q₂ = R • e₀ + (-R) • e₁ by rw [hq₁_def, hq₂_def]; module,
        norm_linComb_orthonormal_sq he₀ he₁ he01]
      ring
    have heq_sq : 2 * R ^ 2 - 2 * R ^ 2 * inner ℝ v₁ v₂ = 2 * R ^ 2 := by
      rw [← hsq_lhs, hd12, hsq_rhs]
    nlinarith [sq_pos_of_pos hR]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨ux, hux_def⟩ : ∃ ux : Eucl 2, ux = ‖x‖⁻¹ • x := ⟨_, rfl⟩
  have hux : ‖ux‖ = 1 := by
    rw [hux_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hux_exp : ux = inner ℝ v₁ ux • v₁ + inner ℝ v₂ ux • v₂ :=
    orthonormal_two_basis_eq hv₁ hv₂ hv12 ux
  have hux_pyth : inner ℝ v₁ ux ^ 2 + inner ℝ v₂ ux ^ 2 = 1 := by
    have hsq : ‖ux‖ ^ 2 = ‖inner ℝ v₁ ux • v₁ + inner ℝ v₂ ux • v₂‖ ^ 2 := by
      rw [← hux_exp]
    rw [hux, one_pow, norm_linComb_orthonormal_sq hv₁ hv₂ hv12] at hsq
    exact hsq.symm
  set a : ℝ := R * inner ℝ v₁ ux
  set b : ℝ := R * inner ℝ v₂ ux
  have hab_sq : a ^ 2 + b ^ 2 = R ^ 2 := by
    calc a ^ 2 + b ^ 2 = R ^ 2 * (inner ℝ v₁ ux ^ 2 + inner ℝ v₂ ux ^ 2) := by
          simp only [a, b]; ring
      _ = R ^ 2 := by rw [hux_pyth, mul_one]
  obtain ⟨q, hq_def⟩ : ∃ q : Eucl 2, q = p + (a • e₀ + b • e₁) := ⟨_, rfl⟩
  have hdpq : dist p q = R := by
    have hsq : ‖p - q‖ ^ 2 = R ^ 2 := by
      rw [show p - q = -(a • e₀ + b • e₁) by rw [hq_def]; abel, norm_neg,
        norm_linComb_orthonormal_sq he₀ he₁ he01, hab_sq]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (p - q)]
  refine ⟨q, hdpq, ?_⟩
  obtain ⟨w, hw_def⟩ : ∃ w : Eucl 2, w = c q - c p := ⟨_, rfl⟩
  rw [← hw_def]
  have hw_sq : ‖w‖ ^ 2 = R ^ 2 := by
    have hw_norm : ‖w‖ = R := by
      rw [hw_def, ← dist_eq_norm, dist_comm]
      exact hdist_p q hdpq
    rw [hw_norm]
  have hw1 : ‖w - R • v₁‖ ^ 2 = (a - R) ^ 2 + b ^ 2 := by
    have hd := hdist_pair q₁ q hdp1 hdpq
    have hlhs : ‖w - R • v₁‖ = dist (c q₁) (c q) := by
      rw [dist_comm, dist_eq_norm, show c q - c q₁ = w - R • v₁ by rw [hw_def, hRv₁]; abel]
    have hrhs : dist q₁ q ^ 2 = (a - R) ^ 2 + b ^ 2 := by
      rw [dist_comm, dist_eq_norm, show q - q₁ = (a - R) • e₀ + b • e₁ by
          rw [hq_def, hq₁_def]; module,
        norm_linComb_orthonormal_sq he₀ he₁ he01]
    rw [hlhs, hd, hrhs]
  have hw2 : ‖w - R • v₂‖ ^ 2 = a ^ 2 + (b - R) ^ 2 := by
    have hd := hdist_pair q₂ q hdp2 hdpq
    have hlhs : ‖w - R • v₂‖ = dist (c q₂) (c q) := by
      rw [dist_comm, dist_eq_norm, show c q - c q₂ = w - R • v₂ by rw [hw_def, hRv₂]; abel]
    have hrhs : dist q₂ q ^ 2 = a ^ 2 + (b - R) ^ 2 := by
      rw [dist_comm, dist_eq_norm, show q - q₂ = a • e₀ + (b - R) • e₁ by
          rw [hq_def, hq₂_def]; module,
        norm_linComb_orthonormal_sq he₀ he₁ he01]
    rw [hlhs, hd, hrhs]
  calc w = a • v₁ + b • v₂ :=
        orthonormal_two_eq_of_norm_sq hv₁ hv₂ hv12 hR hab_sq hw_sq hw1 hw2
    _ = R • (inner ℝ v₁ ux • v₁ + inner ℝ v₂ ux • v₂) := by
        simp only [a, b, smul_add, smul_smul]
    _ = R • ux := by rw [← hux_exp]
    _ = (R * ‖x‖⁻¹) • x := by rw [hux_def, smul_smul]

end Papers.arxiv_2503_02599
