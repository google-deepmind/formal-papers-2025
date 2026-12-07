module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty and Arijit Ghosh,
   "No Infinite (p,q)-Theorem for Piercing Compact Convex Sets in R^3 with Lines",
   arXiv:2509.06731 (v2), https://arxiv.org/abs/2509.06731v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06731.Defs

import PaperLib.Topology.Dimension.GeneralPosition
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Background Properties, Helly Base Case, and Moment-Curve Separation

Background geometric properties, the Helly base case ($p = q = d + 1$), and moment-curve
constructions separating the $(\aleph_0, q)$-property from the $(p, q)$-property and uniform
transversal bounds, adapted from Section 1 of Sutanoya Chakraborty and Arijit Ghosh, *No Infinite
$(p,q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines*
(`arXiv:2509.06731v2`).

## Main declarations

* **Closed-ball collapse and near-ball inequality reversal witness (`intro.tex` line 47)**:
  * `Papers.arxiv_2509_06731.le_of_closedBall_subset_closedBall`,
    `Papers.arxiv_2509_06731.eq_of_closedBall_eq_closedBall`, and
    `Papers.arxiv_2509_06731.eq_closedBall_of_closedBall_subset_of_ge`: under the reversed radius
    inequality $R \le r$, any set sandwiched between `Metric.closedBall b r` and
    `Metric.closedBall b R` collapses to the Euclidean ball `Metric.closedBall b r`.
  * `Papers.arxiv_2509_06731.unitSquareFin2`,
    `Papers.arxiv_2509_06731.isCompact_unitSquareFin2`,
    `Papers.arxiv_2509_06731.convex_unitSquareFin2`,
    `Papers.arxiv_2509_06731.isNearBall_unitSquareFin2`,
    `Papers.arxiv_2509_06731.not_exists_closedBall_subset_of_ge_unitSquareFin2`, and
    `Papers.arxiv_2509_06731.exists_compact_convex_isNearBall_not_closedBall_ge`: the planar
    square $[-1, 1]^2 \subset \mathbb{R}^2$ is a compact convex $2$-near-ball that cannot be
    sandwiched with $R \le r$, witnessing the typographical reversal $0 < r_B \ge R_B$ in
    `intro.tex` line 47.
* **Helly's theorem ($p = q = d + 1$ base case)**:
  * `Papers.arxiv_2509_06731.hasKTransversalOfCardLE_one_of_forall_le_inter_nonempty`,
    `Papers.arxiv_2509_06731.hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self`, and
    `Papers.arxiv_2509_06731.hasKTransversalOfCardLE_max_one_dim_of_hasFlatPQProperty_self`:
    point transversal existence (`HasKTransversalOfCardLE d 0 1` when $(d + 1 : \mathbb{N}_\infty)
    \le |\mathcal{F}|$, and `HasKTransversalOfCardLE d 0 (max 1 d)` for arbitrary nonempty
    families) for compact convex families in $\mathbb{R}^d$ when every subfamily of size at
    most $d + 1$ has nonempty intersection or when `HasFlatPQProperty d 0 (d + 1) (d + 1)` holds.
* **Moment-curve construction and separation of $(\aleph_0, q)$ vs $(p, q)$**:
  * `EuclideanSpace.momentCurve` (`PaperLib.Topology.Dimension.GeneralPosition`): the standard
    moment curve $t \mapsto (t, t^2, \dots, t^d)$ in `EuclideanSpace ℝ (Fin d)`.
  * `Papers.arxiv_2509_06731.exists_closedBall_family_aleph0_without_pq_or_card_le`,
    `Papers.arxiv_2509_06731.exists_nearBall_family_not_hasKTransversalOfCardLE`, and
    `Papers.arxiv_2509_06731.exists_nearBall_family_hasFlatAleph0Property_not_hasFlatPQProperty`:
    for every $k < d$, arbitrarily large finite sets of small balls along the moment curve combined
    with a sequence of nested balls centered at the origin yield infinite families of closed balls
    (hence compact, convex, $\rho$-near-balls and $\rho$-fat sets for every $\rho \ge 1$) that
    satisfy `HasFlatAleph0Property d k t` for all $t$ and admit finite $k$-transversals, yet
    require arbitrarily large $k$-transversals and fail `HasFlatPQProperty d k p q` for all
    $q \ge k + 2$ and $p \le N$.

## Formalization Notes

* **Section 1 near-ball inequality reversal (`intro.tex`, line 47, `arXiv:2509.06731v2`)**:
  In `intro.tex` (line 47), the background definition of
  $\rho$-near-balls prints the reversed radius inequality $0 < r_B \ge R_B$ in place of the intended
  $0 < r_B \le R_B$ (compare the parallel $\rho$-fat set definition on line 66). Under $R_B \le r_B$
  in dimension $d \ge 1$, any sandwiched set collapses to an exact closed Euclidean ball
  (`Papers.arxiv_2509_06731.le_of_closedBall_subset_closedBall`,
  `Papers.arxiv_2509_06731.eq_closedBall_of_closedBall_subset_of_ge`), whereas the compact convex
  planar square `Papers.arxiv_2509_06731.unitSquareFin2` ($[-1, 1]^2 \subset \mathbb{R}^2$) is
  a $2$-near-ball under the intended definition `Papers.arxiv_2509_06731.IsNearBall` that admits
  no closed-ball sandwich with $R \le r$
  (`Papers.arxiv_2509_06731.not_exists_closedBall_subset_of_ge_unitSquareFin2`,
  `Papers.arxiv_2509_06731.exists_compact_convex_isNearBall_not_closedBall_ge`).
-/

public section

namespace Papers.arxiv_2509_06731

/-! ### Closed-Ball Collapse and Planar Square Near-Ball Witness -/

section FatSetsAndNearBalls

/-- In Euclidean `d`-space with `1 ≤ d`, if `Metric.closedBall b₁ r ⊆ Metric.closedBall b₂ R` for
`0 ≤ r`, then `r ≤ R`. -/
theorem le_of_closedBall_subset_closedBall {d : ℕ} {b₁ b₂ : EuclideanSpace ℝ (Fin d)} {r R : ℝ}
    (hd : 1 ≤ d) (hr : 0 ≤ r) (hsub : Metric.closedBall b₁ r ⊆ Metric.closedBall b₂ R) :
    r ≤ R := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hxpos : b₁ + r • e₀ ∈ Metric.closedBall b₁ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr,
      he₀, mul_one]
  have hxneg : b₁ - r • e₀ ∈ Metric.closedBall b₁ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, he₀, mul_one]
  have hposR : dist (b₁ + r • e₀) b₂ ≤ R := Metric.mem_closedBall.mp (hsub hxpos)
  have hnegR : dist b₂ (b₁ - r • e₀) ≤ R := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hsub hxneg)
  have hdiam : 2 * r = dist (b₁ + r • e₀) (b₁ - r • e₀) := by
    have hdiff : (b₁ + r • e₀) - (b₁ - r • e₀) = (2 * r) • e₀ := by
      ext i
      simp
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have htri : dist (b₁ + r • e₀) (b₁ - r • e₀) ≤
      dist (b₁ + r • e₀) b₂ + dist b₂ (b₁ - r • e₀) :=
    dist_triangle _ _ _
  linarith

/-- In Euclidean `d`-space with `1 ≤ d`, two closed balls of nonnegative radii `r₁, r₂` are equal
only if `r₁ = r₂`. -/
theorem eq_of_closedBall_eq_closedBall {d : ℕ} {b₁ b₂ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hd : 1 ≤ d) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (heq : Metric.closedBall b₁ r₁ = Metric.closedBall b₂ r₂) :
    r₁ = r₂ :=
  le_antisymm
    (le_of_closedBall_subset_closedBall hd hr₁ heq.subset)
    (le_of_closedBall_subset_closedBall hd hr₂ heq.symm.subset)

/-- In Euclidean `d`-space with `1 ≤ d`, if `Metric.closedBall b r ⊆ B` and
`B ⊆ Metric.closedBall b R` with `0 ≤ r` and `R ≤ r`, then `r = R` and
`B = Metric.closedBall b r`. -/
theorem eq_closedBall_of_closedBall_subset_of_ge {d : ℕ} {b : EuclideanSpace ℝ (Fin d)}
    {r R : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hr : 0 ≤ r) (hRr : R ≤ r)
    (hsub₁ : Metric.closedBall b r ⊆ B) (hsub₂ : B ⊆ Metric.closedBall b R) :
    r = R ∧ B = Metric.closedBall b r := by
  have hrR : r ≤ R := le_of_closedBall_subset_closedBall hd hr (hsub₁.trans hsub₂)
  have heq : r = R := le_antisymm hrR hRr
  subst heq
  exact ⟨rfl, Set.Subset.antisymm hsub₂ hsub₁⟩

/-- The closed axis-aligned square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding equation for `unitSquareFin2`. -/
theorem unitSquareFin2_def :
    unitSquareFin2 = {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitSquareFin2`. -/
@[simp, grind =]
theorem mem_unitSquareFin2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareFin2 ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

private lemma unitSquareFin2_subset_closedBall :
    unitSquareFin2 ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := hx 0
  have hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 := hx 1
  rw [Set.mem_Icc] at hx0 hx1
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

/-- The planar square `unitSquareFin2` is compact. -/
theorem isCompact_unitSquareFin2 : IsCompact unitSquareFin2 := by
  have hclosed : IsClosed unitSquareFin2 := by
    have heq : unitSquareFin2 =
        ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp [unitSquareFin2]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) hclosed
    unitSquareFin2_subset_closedBall

/-- The planar square `unitSquareFin2` is convex over `ℝ`. -/
theorem convex_unitSquareFin2 : Convex ℝ unitSquareFin2 := by
  intro x hx y hy a b ha hb hab i
  simpa using convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The planar square `unitSquareFin2` is a `2`-near-ball in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isNearBall_unitSquareFin2 : IsNearBall 2 2 unitSquareFin2 := by
  rw [isNearBall_iff]
  refine ⟨0, ?_, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    unitSquareFin2_subset_closedBall⟩
  · intro i
    simp
  · intro x hx i
    have hnorm : ‖x‖ ≤ 1 := by simpa using hx
    have hcoord : |x i| ≤ 1 := by
      calc
        |x i| = ‖x i‖ := (Real.norm_eq_abs (x i)).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ ≤ 1 := hnorm
    exact abs_le.mp hcoord

/-- No center `b ∈ unitSquareFin2` and radii `0 < r` and `R ≤ r` satisfy
`Metric.closedBall b r ⊆ unitSquareFin2 ⊆ Metric.closedBall b R`. -/
theorem not_exists_closedBall_subset_of_ge_unitSquareFin2 :
    ¬ ∃ b ∈ unitSquareFin2, ∃ r R : ℝ,
      0 < r ∧ R ≤ r ∧ Metric.closedBall b r ⊆ unitSquareFin2 ∧
        unitSquareFin2 ⊆ Metric.closedBall b R := by
  rintro ⟨b, -, r, R, hr, hRr, hsub₁, hsub₂⟩
  have hBeq : unitSquareFin2 = Metric.closedBall b r :=
    (eq_closedBall_of_closedBall_subset_of_ge (by decide) hr.le hRr hsub₁ hsub₂).2
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  have hp₁ : p₁ ∈ Metric.closedBall b r := by
    rw [← hBeq, mem_unitSquareFin2_iff]
    intro i
    fin_cases i <;> simp [p₁]
  have hp₂ : p₂ ∈ Metric.closedBall b r := by
    rw [← hBeq, mem_unitSquareFin2_iff]
    intro i
    fin_cases i <;> simp [p₂]
  have hdist_le : ‖p₁ - p₂‖ ≤ 2 * r := by
    calc
      ‖p₁ - p₂‖ = dist p₁ p₂ := (dist_eq_norm p₁ p₂).symm
      _ ≤ dist p₁ b + dist b p₂ := dist_triangle p₁ b p₂
      _ = dist p₁ b + dist p₂ b := by rw [dist_comm b p₂]
      _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hp₁) (Metric.mem_closedBall.mp hp₂)
      _ = 2 * r := by ring
  have hnorm_sq : ‖p₁ - p₂‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [p₁, p₂]
    norm_num
  have hr_sq_ge : 2 ≤ r ^ 2 := by
    have hsq : ‖p₁ - p₂‖ ^ 2 ≤ (2 * r) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist_le
    nlinarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hxpos : b + r • e₀ ∈ unitSquareFin2 := by
    apply hsub₁
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, he₀, mul_one]
  have hxneg : b - r • e₀ ∈ unitSquareFin2 := by
    apply hsub₁
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le, he₀, mul_one]
  have hpos0 : b 0 + r ≤ 1 := by
    have h := (hxpos 0).2
    simpa [e₀] using h
  have hneg0 : -1 ≤ b 0 - r := by
    have h := (hxneg 0).1
    simpa [e₀] using h
  nlinarith

/-- There exists a compact convex `2`-near-ball in `EuclideanSpace ℝ (Fin 2)` for which no center
`b ∈ B` and radii `0 < r` and `R ≤ r` satisfy `Metric.closedBall b r ⊆ B ⊆ Metric.closedBall b R`.
-/
theorem exists_compact_convex_isNearBall_not_closedBall_ge :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact B ∧ Convex ℝ B ∧ IsNearBall 2 2 B ∧
        ¬ ∃ b ∈ B, ∃ r R : ℝ,
          0 < r ∧ R ≤ r ∧ Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R :=
  ⟨unitSquareFin2, isCompact_unitSquareFin2, convex_unitSquareFin2, isNearBall_unitSquareFin2,
    not_exists_closedBall_subset_of_ge_unitSquareFin2⟩

end FatSetsAndNearBalls

/-! ### Helly's Theorem (`p = q = d + 1` Base Case of Alon–Kleitman) -/

section HellyBaseCase

/-- **Helly's theorem** formulated in terms of `HasKTransversalOfCardLE d 0 1`: if `ℱ` is a family
of compact convex sets in `EuclideanSpace ℝ (Fin d)` such that every finite subfamily of size at
most `d + 1` has nonempty intersection, then `ℱ` has a point transversal of cardinality at most `1`.
-/
theorem hasKTransversalOfCardLE_one_of_forall_le_inter_nonempty {d : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ C ∈ ℱ, Convex ℝ C) (hcomp : ∀ C ∈ ℱ, IsCompact C)
    (hinter : ∀ 𝒬 ⊆ ℱ, 𝒬.Finite → 𝒬.ncard ≤ d + 1 → (⋂ C ∈ 𝒬, C).Nonempty) :
    HasKTransversalOfCardLE d 0 1 ℱ := by
  have hsInter : (⋂₀ ℱ).Nonempty := by
    refine Convex.helly_theorem_set_compact' (𝕜 := ℝ) hconv hcomp fun G hGsub hGcard ↦ ?_
    have hGcard' : (G : Set (Set (EuclideanSpace ℝ (Fin d)))).ncard ≤ d + 1 := by
      simpa [Set.ncard_coe_finset, finrank_euclideanSpace_fin] using hGcard
    have hbi := hinter G hGsub G.finite_toSet hGcard'
    rwa [← Set.sInter_eq_biInter] at hbi
  obtain ⟨p, hp⟩ := hsInter
  refine hasKTransversalOfCardLE_zero_iff_exists_finset_points.mpr ⟨{p}, by simp, ?_⟩
  intro C hC
  exact ⟨p, Finset.mem_singleton_self p, Set.mem_sInter.mp hp C hC⟩

/-- **Helly's theorem** (`p = q = d + 1` base case of the Alon–Kleitman `(p, q)`-theorem): if `ℱ`
is a family of compact convex sets in `EuclideanSpace ℝ (Fin d)` of extended cardinality at least
`d + 1` satisfying `HasFlatPQProperty d 0 (d + 1) (d + 1) ℱ`, then `ℱ` has a point transversal of
cardinality at most `1`. -/
theorem hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self {d : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcard : (d + 1 : ENat) ≤ ℱ.encard)
    (hconv : ∀ C ∈ ℱ, Convex ℝ C) (hcomp : ∀ C ∈ ℱ, IsCompact C)
    (hpq : HasFlatPQProperty d 0 (d + 1) (d + 1) ℱ) :
    HasKTransversalOfCardLE d 0 1 ℱ := by
  have hsInter : (⋂₀ ℱ).Nonempty := by
    refine Convex.helly_theorem_set_compact (𝕜 := ℝ)
      (by simpa [finrank_euclideanSpace_fin] using hcard) hconv hcomp fun G hGsub hGcard ↦ ?_
    have hGcard' : G.card = d + 1 := by simpa [finrank_euclideanSpace_fin] using hGcard
    obtain ⟨𝒬, h𝒬G, h𝒬card, K, hK, hpierce⟩ :=
      hasFlatPQProperty_iff_finset.mp hpq G hGsub hGcard'
    have h𝒬eq : 𝒬 = G := Finset.eq_of_subset_of_card_le h𝒬G (by omega)
    subst h𝒬eq
    obtain ⟨p, hp⟩ := isKFlat_zero_iff_coe_eq_singleton.mp hK
    refine ⟨p, Set.mem_sInter.mpr fun C hC ↦ ?_⟩
    have hC' := hpierce C hC
    rwa [hp, pierces_singleton_left] at hC'
  obtain ⟨p, hp⟩ := hsInter
  refine hasKTransversalOfCardLE_zero_iff_exists_finset_points.mpr ⟨{p}, by simp, ?_⟩
  intro C hC
  exact ⟨p, Finset.mem_singleton_self p, Set.mem_sInter.mp hp C hC⟩

/-- Companion to `hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self` for arbitrary families
of nonempty compact convex sets in `EuclideanSpace ℝ (Fin d)` without an `encard` lower bound: if
`ℱ` satisfies `HasFlatPQProperty d 0 (d + 1) (d + 1) ℱ`, then `ℱ` admits a point transversal of
cardinality at most `max 1 d`. -/
theorem hasKTransversalOfCardLE_max_one_dim_of_hasFlatPQProperty_self {d : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hconv : ∀ C ∈ ℱ, Convex ℝ C) (hcomp : ∀ C ∈ ℱ, IsCompact C)
    (hpq : HasFlatPQProperty d 0 (d + 1) (d + 1) ℱ) :
    HasKTransversalOfCardLE d 0 (max 1 d) ℱ := by
  classical
  by_cases hcard : (d + 1 : ENat) ≤ ℱ.encard
  · exact (hasKTransversalOfCardLE_one_of_hasFlatPQProperty_self hcard hconv hcomp hpq).mono_card
      (le_max_left 1 d)
  · have hlt : ℱ.encard < (d + 1 : ENat) := lt_of_not_ge hcard
    have hfin : ℱ.Finite := Set.encard_lt_top_iff.mp (hlt.trans (ENat.natCast_lt_top (d + 1)))
    have htoFinset_card : hfin.toFinset.card ≤ d := by
      have henc : (hfin.toFinset.card : ENat) < (d + 1 : ENat) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
        exact hlt
      have hnat : hfin.toFinset.card < d + 1 := Nat.cast_lt.mp henc
      omega
    let P : Finset (EuclideanSpace ℝ (Fin d)) :=
      hfin.toFinset.attach.image fun C ↦ (hne C.1 ((hfin.mem_toFinset).mp C.2)).choose
    refine hasKTransversalOfCardLE_zero_iff_exists_finset_points.mpr ⟨P, ?_, ?_⟩
    · calc
        P.card ≤ hfin.toFinset.attach.card := Finset.card_image_le
        _ = hfin.toFinset.card := Finset.card_attach
        _ ≤ d := htoFinset_card
        _ ≤ max 1 d := le_max_right 1 d
    · intro C hC
      let Csub : hfin.toFinset := ⟨C, (hfin.mem_toFinset).mpr hC⟩
      refine ⟨(hne Csub.1 ((hfin.mem_toFinset).mp Csub.2)).choose,
        Finset.mem_image.mpr ⟨Csub, Finset.mem_attach _ _, rfl⟩, ?_⟩
      exact (hne Csub.1 ((hfin.mem_toFinset).mp Csub.2)).choose_spec

end HellyBaseCase

/-! ### Moment-Curve Balls and Non-Existence of Universal Transversal Bounds -/

section MomentCurveConstruction

private def momentTestMatrix {d k : ℕ} (hk : k < d)
    (y : Fin (k + 2) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun m ↦ Fin.cases 1 (fun j : Fin (k + 1) ↦ y m ⟨j.1, by omega⟩)

private lemma momentTestMatrix_momentCurve {d k : ℕ} (hk : k < d) (v : Fin (k + 2) → ℝ) :
    momentTestMatrix hk (fun m ↦ EuclideanSpace.momentCurve d (v m)) = Matrix.vandermonde v := by
  ext m c
  refine Fin.cases ?_ (fun j ↦ ?_) c
  · simp [momentTestMatrix]
  · simp [momentTestMatrix]

private lemma continuous_det_momentTestMatrix {d k : ℕ} (hk : k < d) :
    Continuous (fun y : Fin (k + 2) → EuclideanSpace ℝ (Fin d) ↦ (momentTestMatrix hk y).det) := by
  refine (continuous_matrix fun m c ↦ ?_).matrix_det
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · exact continuous_const
  · have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨j.1, by omega⟩) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin d)).continuous
    exact hproj.comp (continuous_apply m)

private lemma det_momentTestMatrix_eq_zero_of_mem_isKFlat {d k : ℕ} (hk : k < d)
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hK : IsKFlat d k K)
    {y : Fin (k + 2) → EuclideanSpace ℝ (Fin d)} (hy : ∀ m, y m ∈ K) :
    (momentTestMatrix hk y).det = 0 := by
  by_contra hdet
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin (k + 2) → ℝ) :=
    { toFun := fun x ↦ Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (k + 1) ↦ x ⟨j.1, by omega⟩)
      map_add' := fun x z ↦ by
        ext c
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;> simp
      map_smul' := fun r x ↦ by
        ext c
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;> simp }
  let r₀ : Fin (k + 2) → ℝ := momentTestMatrix hk y 0
  let W : Submodule ℝ (Fin (k + 2) → ℝ) := (ℝ ∙ r₀) ⊔ K.direction.map φ
  have hrow_mem : ∀ m : Fin (k + 2), momentTestMatrix hk y m ∈ W := by
    intro m
    have hdecomp : momentTestMatrix hk y m = r₀ + φ (y m - y 0) := by
      ext c
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;> simp [r₀, φ, momentTestMatrix]
    rw [hdecomp]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton_self r₀) ?_
    refine Submodule.mem_map_of_mem ?_
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hy m) (hy 0)
  have hli_ambient : LinearIndependent ℝ (fun m : Fin (k + 2) ↦ momentTestMatrix hk y m) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : Matrix.vecMul g (momentTestMatrix hk y) = 0 := by
      ext c
      have hc := congrFun hg c
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hvec)
  let rowsW : Fin (k + 2) → W := fun m ↦ ⟨momentTestMatrix hk y m, hrow_mem m⟩
  have hli_W : LinearIndependent ℝ rowsW :=
    LinearIndependent.of_comp W.subtype hli_ambient
  have hcard_le : k + 2 ≤ Module.finrank ℝ W := by
    simpa using hli_W.fintype_card_le_finrank
  dsimp only [W] at hcard_le
  have hspan_le : Module.finrank ℝ (ℝ ∙ r₀) ≤ 1 := by
    by_cases hr₀ : r₀ = 0
    · rw [hr₀, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hr₀]
  have hmap_le : Module.finrank ℝ (K.direction.map φ) ≤ k :=
    (Submodule.finrank_map_le φ K.direction).trans_eq hK.finrank_direction
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ r₀) (K.direction.map φ)
  omega

private lemma exists_momentBall_radius (d k N : ℕ) (hk : k < d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧
      ∀ idx : Fin (k + 2) → Fin N, Function.Injective idx →
        ∀ y : Fin (k + 2) → EuclideanSpace ℝ (Fin d),
          (∀ m, y m ∈
            Metric.closedBall (EuclideanSpace.momentCurve d ((idx m : ℕ) + 1 : ℝ)) r) →
            (momentTestMatrix hk y).det ≠ 0 := by
  classical
  let S : Finset (Fin (k + 2) → Fin N) := Finset.univ.filter Function.Injective
  suffices ∀ s : Finset (Fin (k + 2) → Fin N), s ⊆ S →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧
        ∀ idx ∈ s, ∀ y : Fin (k + 2) → EuclideanSpace ℝ (Fin d),
          (∀ m, y m ∈
            Metric.closedBall (EuclideanSpace.momentCurve d ((idx m : ℕ) + 1 : ℝ)) r) →
            (momentTestMatrix hk y).det ≠ 0 by
    obtain ⟨r, hr0, hr1, hrprop⟩ := this S Finset.Subset.rfl
    refine ⟨r, hr0, hr1, fun idx hidx ↦ hrprop idx ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1 / 3, by norm_num, le_rfl, by simp⟩
  | @insert idx₀ s hnotmem ih =>
    intro hsub
    obtain ⟨r₁, hr₁0, hr₁le, hr₁prop⟩ := ih ((Finset.subset_insert idx₀ s).trans hsub)
    have hidx₀ : Function.Injective idx₀ :=
      (Finset.mem_filter.mp (hsub (Finset.mem_insert_self idx₀ s))).2
    let c₀ : Fin (k + 2) → EuclideanSpace ℝ (Fin d) :=
      fun m ↦ EuclideanSpace.momentCurve d ((idx₀ m : ℕ) + 1 : ℝ)
    have hv_inj : Function.Injective (fun m : Fin (k + 2) ↦ ((idx₀ m : ℕ) + 1 : ℝ)) := by
      intro m₁ m₂ hm
      have hnat : (idx₀ m₁ : ℕ) = (idx₀ m₂ : ℕ) := by exact_mod_cast add_right_cancel hm
      exact hidx₀ (Fin.ext hnat)
    have hdet₀ : (momentTestMatrix hk c₀).det ≠ 0 := by
      rw [momentTestMatrix_momentCurve]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
    have hopen : IsOpen
        {y : Fin (k + 2) → EuclideanSpace ℝ (Fin d) | (momentTestMatrix hk y).det ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_det_momentTestMatrix hk)
    obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hopen c₀ hdet₀
    let r : ℝ := min r₁ (ε / 2)
    have hr0 : 0 < r := lt_min hr₁0 (half_pos hε0)
    refine ⟨r, hr0, (min_le_left _ _).trans hr₁le, fun idx hidx y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hidx with rfl | hidx_s
    · refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hε0]
      intro m
      have hym : dist (y m) (c₀ m) ≤ r := Metric.mem_closedBall.mp (hy m)
      have hrlt : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε0)
      exact hym.trans_lt hrlt
    · refine hr₁prop idx hidx_s y fun m ↦ ?_
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) (hy m)

private lemma card_pierced_momentBalls_le {d k N : ℕ} (hk : k < d) {r : ℝ}
    (hrprop : ∀ idx : Fin (k + 2) → Fin N, Function.Injective idx →
      ∀ y : Fin (k + 2) → EuclideanSpace ℝ (Fin d),
        (∀ m, y m ∈
          Metric.closedBall (EuclideanSpace.momentCurve d ((idx m : ℕ) + 1 : ℝ)) r) →
          (momentTestMatrix hk y).det ≠ 0)
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hK : IsKFlat d k K) :
    ∀ I : Finset (Fin N),
      (∀ a ∈ I, Pierces (K : Set (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ)) r)) →
      I.card ≤ k + 1 := by
  intro I hI
  by_contra hlt
  have hle : k + 2 ≤ I.card := by omega
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hle
  let e : Fin (k + 2) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
  let idx : Fin (k + 2) → Fin N := fun m ↦ (e m).1
  have hidx : Function.Injective idx := Subtype.val_injective.comp e.injective
  have hpierce : ∀ m : Fin (k + 2), ∃ x : EuclideanSpace ℝ (Fin d),
      x ∈ K ∧ x ∈ Metric.closedBall (EuclideanSpace.momentCurve d ((idx m : ℕ) + 1 : ℝ)) r :=
    fun m ↦ pierces_iff_exists.mp (hI (idx m) (hJI (e m).2))
  let y : Fin (k + 2) → EuclideanSpace ℝ (Fin d) := fun m ↦ (hpierce m).choose
  have hyK : ∀ m, y m ∈ K := fun m ↦ (hpierce m).choose_spec.1
  have hyB : ∀ m, y m ∈
      Metric.closedBall (EuclideanSpace.momentCurve d ((idx m : ℕ) + 1 : ℝ)) r :=
    fun m ↦ (hpierce m).choose_spec.2
  exact hrprop idx hidx y hyB (det_momentTestMatrix_eq_zero_of_mem_isKFlat hk hK hyK)

/-- Master moment-curve and concentric-ball construction: for any `k < d` and `N : ℕ`, there exists
an infinite family `ℱ` of closed Euclidean balls of positive radius in `EuclideanSpace ℝ (Fin d)`
(hence nonempty, compact, convex, `1`-near-balls, and `1`-fat sets) such that:
1. `ℱ` satisfies `HasFlatAleph0Property d k t ℱ` for every `t : ℕ`;
2. `ℱ` has a `k`-transversal of cardinality at most `N + 1` (hence `HasFiniteKTransversal d k ℱ`);
3. for every `c : ℕ` with `c * (k + 1) < N`, `¬ HasKTransversalOfCardLE d k c ℱ`;
4. for every `p q : ℕ` with `k + 2 ≤ q` and `p ≤ N`, `¬ HasFlatPQProperty d k p q ℱ`. -/
theorem exists_closedBall_family_aleph0_without_pq_or_card_le {d k : ℕ} (hk : k < d) (N : ℕ) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Infinite ∧
      (∀ C ∈ ℱ, ∃ x : EuclideanSpace ℝ (Fin d), ∃ rad : ℝ,
        0 < rad ∧ C = Metric.closedBall x rad) ∧
      (∀ t : ℕ, HasFlatAleph0Property d k t ℱ) ∧
      HasKTransversalOfCardLE d k (N + 1) ℱ ∧
      (∀ c : ℕ, c * (k + 1) < N → ¬ HasKTransversalOfCardLE d k c ℱ) ∧
      (∀ p q : ℕ, k + 2 ≤ q → p ≤ N → ¬ HasFlatPQProperty d k p q ℱ) := by
  classical
  have hd : 1 ≤ d := by omega
  have hkd : k ≤ d := Nat.le_of_lt hk
  obtain ⟨r, hr0, hrle, hrprop⟩ := exists_momentBall_radius d k N hk
  let B : Fin N → Set (EuclideanSpace ℝ (Fin d)) :=
    fun a ↦ Metric.closedBall (EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ)) r
  let G : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ Metric.closedBall 0 (r / ((n : ℝ) + 2))
  let ℱ : Set (Set (EuclideanSpace ℝ (Fin d))) := Set.range B ∪ Set.range G
  have hGrad_pos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n ↦ div_pos hr0 (by positivity)
  have hG_inj : Function.Injective G := by
    intro n₁ n₂ hn
    have hrad_eq : r / ((n₁ : ℝ) + 2) = r / ((n₂ : ℝ) + 2) :=
      eq_of_closedBall_eq_closedBall hd (hGrad_pos n₁).le (hGrad_pos n₂).le hn
    have hmul : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := by
      have h1 : ((n₁ : ℝ) + 2) ≠ 0 := by positivity
      have h2 : ((n₂ : ℝ) + 2) ≠ 0 := by positivity
      field_simp at hrad_eq
      nlinarith
    exact_mod_cast add_right_cancel hmul
  have hB_inj : Function.Injective B := by
    intro a₁ a₂ hBa
    by_contra hne
    have hcoord_diff : 1 ≤ |(((a₁ : ℕ) + 1 : ℝ) - ((a₂ : ℕ) + 1 : ℝ))| := by
      have hnat_ne : (a₁ : ℕ) ≠ (a₂ : ℕ) := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
      · have hle : ((a₁ : ℕ) : ℝ) + 1 ≤ ((a₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : ((a₂ : ℕ) : ℝ) + 1 ≤ ((a₁ : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    let i₀ : Fin d := ⟨0, hd⟩
    have hdist_ge : 1 ≤ dist (EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ))
        (EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)) := by
      calc
        (1 : ℝ) ≤ |(((a₁ : ℕ) + 1 : ℝ) - ((a₂ : ℕ) + 1 : ℝ))| := hcoord_diff
        _ = ‖(EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ) -
              EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)) i₀‖ := by
          rw [PiLp.sub_apply, EuclideanSpace.momentCurve_apply, EuclideanSpace.momentCurve_apply]
          simp [i₀]
        _ ≤ ‖EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ) -
              EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)‖ :=
          PiLp.norm_apply_le (EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ) -
            EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)) i₀
        _ = dist (EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ))
              (EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)) :=
          (dist_eq_norm _ _).symm
    have hmem₁ : EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ) ∈ B a₂ := by
      rw [← hBa]
      exact Metric.mem_closedBall_self hr0.le
    have hdist_le : dist (EuclideanSpace.momentCurve d ((a₁ : ℕ) + 1 : ℝ))
        (EuclideanSpace.momentCurve d ((a₂ : ℕ) + 1 : ℝ)) ≤ r :=
      Metric.mem_closedBall.mp hmem₁
    linarith
  refine ⟨ℱ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.infinite_range_of_injective hG_inj).mono Set.subset_union_right
  · rintro C (⟨a, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ), r, hr0, rfl⟩
    · exact ⟨0, r / ((n : ℝ) + 2), hGrad_pos n, rfl⟩
  · intro t
    rw [hasFlatAleph0Property_iff]
    intro 𝒮 h𝒮 hinf
    have hdiff_inf : (𝒮 \ Set.range B).Infinite := hinf.sdiff (Set.finite_range B)
    obtain ⟨𝒬₀, h𝒬₀sub, h𝒬₀card⟩ := hdiff_inf.exists_subset_card_eq t
    obtain ⟨K₀, hK₀, h0K₀⟩ := exists_isKFlat_mem hkd 0
    refine ⟨𝒬₀, ?_, 𝒬₀.finite_toSet, by simpa [Set.ncard_coe_finset] using h𝒬₀card, K₀, hK₀, ?_⟩
    · intro C hC
      exact (h𝒬₀sub hC).1
    · intro C hC
      have hC_in_ℱ : C ∈ ℱ := h𝒮 (h𝒬₀sub hC).1
      have hC_not_B : C ∉ Set.range B := (h𝒬₀sub hC).2
      rcases hC_in_ℱ with hCB | ⟨n, rfl⟩
      · exact False.elim (hC_not_B hCB)
      · exact pierces_iff_exists.mpr ⟨0, h0K₀, Metric.mem_closedBall_self (hGrad_pos n).le⟩
  · obtain ⟨K₀, hK₀, h0K₀⟩ := exists_isKFlat_mem hkd 0
    have hKa : ∀ a : Fin N, ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsKFlat d k K ∧ EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ) ∈ K :=
      fun a ↦ exists_isKFlat_mem hkd (EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ))
    let 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
      insert K₀ (Finset.univ.image fun a : Fin N ↦ (hKa a).choose)
    rw [hasKTransversalOfCardLE_iff]
    refine ⟨𝒦, ?_, isKTransversal_iff.mpr ⟨?_, ?_⟩⟩
    · calc
        𝒦.card ≤ (Finset.univ.image fun a : Fin N ↦ (hKa a).choose).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin N)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ = N + 1 := by simp
    · intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKimg
      · exact hK₀
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hKimg
        exact (hKa a).choose_spec.1
    · rintro C (⟨a, rfl⟩ | ⟨n, rfl⟩)
      · refine ⟨(hKa a).choose,
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩), ?_⟩
        exact pierces_iff_exists.mpr
          ⟨EuclideanSpace.momentCurve d ((a : ℕ) + 1 : ℝ), (hKa a).choose_spec.2,
            Metric.mem_closedBall_self hr0.le⟩
      · exact ⟨K₀, Finset.mem_insert_self _ _,
          pierces_iff_exists.mpr ⟨0, h0K₀, Metric.mem_closedBall_self (hGrad_pos n).le⟩⟩
  · intro c hc htr
    obtain ⟨𝒦, h𝒦card, h𝒦tr⟩ := hasKTransversalOfCardLE_iff.mp htr
    obtain ⟨h𝒦flats, h𝒦pierce⟩ := isKTransversal_iff.mp h𝒦tr
    let hits : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) → Finset (Fin N) :=
      fun K ↦ Finset.univ.filter (fun a : Fin N ↦ Pierces (K : Set _) (B a))
    have huniv_sub : (Finset.univ : Finset (Fin N)) ⊆ 𝒦.biUnion hits := by
      intro a _
      obtain ⟨K, hKmem, hKB⟩ := h𝒦pierce (B a) (Or.inl ⟨a, rfl⟩)
      exact Finset.mem_biUnion.mpr ⟨K, hKmem, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hKB⟩⟩
    have hhits_le : ∀ K ∈ 𝒦, (hits K).card ≤ k + 1 := by
      intro K hK
      exact card_pierced_momentBalls_le hk hrprop (h𝒦flats K hK) (hits K)
        fun a ha ↦ (Finset.mem_filter.mp ha).2
    have hN_le : N ≤ c * (k + 1) := by
      calc
        N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ (𝒦.biUnion hits).card := Finset.card_le_card huniv_sub
        _ ≤ ∑ K ∈ 𝒦, (hits K).card := Finset.card_biUnion_le
        _ ≤ ∑ _K ∈ 𝒦, (k + 1) := Finset.sum_le_sum hhits_le
        _ = 𝒦.card * (k + 1) := by simp
        _ ≤ c * (k + 1) := Nat.mul_le_mul_right (k + 1) h𝒦card
    omega
  · intro p q hq hpN hpq
    let emb : Fin p → Fin N := Fin.castLE hpN
    have hemb_inj : Function.Injective emb := Fin.castLE_injective hpN
    let 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin d))) := Finset.univ.image (B ∘ emb)
    have h𝒮sub : (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ℱ := by
      intro C hC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
      exact Or.inl ⟨emb i, rfl⟩
    have h𝒮card : 𝒮.card = p := by
      dsimp only [𝒮]
      rw [Finset.card_image_of_injective _ (hB_inj.comp hemb_inj), Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨𝒬, h𝒬𝒮, h𝒬card, K, hK, hpierce⟩ :=
      hasFlatPQProperty_iff_finset.mp hpq 𝒮 h𝒮sub h𝒮card
    let I : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ B a ∈ 𝒬)
    have h𝒬_eq_image : 𝒬 = I.image B := by
      ext C
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hC ↦ ?_, ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (h𝒬𝒮 hC)
        exact ⟨emb i, hC, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    have hIcard : I.card = q := by
      rw [← Finset.card_image_of_injective I hB_inj, ← h𝒬_eq_image, h𝒬card]
    have hIle : I.card ≤ k + 1 :=
      card_pierced_momentBalls_le hk hrprop hK I fun a ha ↦
        hpierce (B a) (Finset.mem_filter.mp ha).2
    omega

/-- Non-existence of universal transversal size bounds in `(ℵ₀, q)`-theorems: for any `k < d` and
any target bound `c : ℕ`, there exists an infinite family `ℱ` of nonempty compact convex sets in
`EuclideanSpace ℝ (Fin d)` — every member of which is both a `ρ`-near-ball and `ρ`-fat for every
`1 ≤ ρ` (in particular for `ρ = 1`) — such that `ℱ` satisfies `HasFlatAleph0Property d k q ℱ` for
every `q : ℕ` and admits a finite `k`-transversal, yet `¬ HasKTransversalOfCardLE d k c ℱ`. -/
theorem exists_nearBall_family_not_hasKTransversalOfCardLE {d k : ℕ} (hk : k < d) (c : ℕ) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Infinite ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
        ∀ ρ : ℝ, 1 ≤ ρ → IsNearBall d ρ C ∧ IsFatSet d ρ C) ∧
      (∀ q : ℕ, HasFlatAleph0Property d k q ℱ) ∧
      HasFiniteKTransversal d k ℱ ∧
      ¬ HasKTransversalOfCardLE d k c ℱ := by
  obtain ⟨ℱ, hinf, hballs, haleph0, hfin_le, hnot_le, -⟩ :=
    exists_closedBall_family_aleph0_without_pq_or_card_le hk (c * (k + 1) + 1)
  refine ⟨ℱ, hinf, ?_, haleph0, hfin_le.hasFiniteKTransversal, hnot_le c (Nat.lt_succ_self _)⟩
  intro C hC
  obtain ⟨x, rad, hrad, rfl⟩ := hballs C hC
  refine ⟨isCompact_closedBall x rad, convex_closedBall x rad,
    ⟨x, Metric.mem_closedBall_self hrad.le⟩, fun ρ hρ ↦
      ⟨isNearBall_closedBall x hrad hρ, isFatSet_closedBall x hrad hρ⟩⟩

/-- Failure of the converse to `HasFlatPQProperty.hasFlatAleph0Property` on compact convex
near-balls and fat sets: for any `k < d`, `q ≥ k + 2`, and `p : ℕ`, there exists an infinite family
`ℱ` of nonempty compact convex sets in `EuclideanSpace ℝ (Fin d)` — every member of which is both a
`ρ`-near-ball and `ρ`-fat for every `1 ≤ ρ` — such that `ℱ` satisfies
`HasFlatAleph0Property d k t ℱ` for every `t : ℕ` (in particular for `t = q` and `t = k + 2`) and
admits a finite `k`-transversal, yet `¬ HasFlatPQProperty d k p q ℱ`. -/
theorem exists_nearBall_family_hasFlatAleph0Property_not_hasFlatPQProperty {d k p q : ℕ}
    (hk : k < d) (hq : k + 2 ≤ q) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Infinite ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
        ∀ ρ : ℝ, 1 ≤ ρ → IsNearBall d ρ C ∧ IsFatSet d ρ C) ∧
      (∀ t : ℕ, HasFlatAleph0Property d k t ℱ) ∧
      HasFiniteKTransversal d k ℱ ∧
      ¬ HasFlatPQProperty d k p q ℱ := by
  obtain ⟨ℱ, hinf, hballs, haleph0, hfin_le, -, hnot_pq⟩ :=
    exists_closedBall_family_aleph0_without_pq_or_card_le hk p
  refine ⟨ℱ, hinf, ?_, haleph0, hfin_le.hasFiniteKTransversal, hnot_pq p q hq le_rfl⟩
  intro C hC
  obtain ⟨x, rad, hrad, rfl⟩ := hballs C hC
  refine ⟨isCompact_closedBall x rad, convex_closedBall x rad,
    ⟨x, Metric.mem_closedBall_self hrad.le⟩, fun ρ hρ ↦
      ⟨isNearBall_closedBall x hrad hρ, isFatSet_closedBall x hrad hρ⟩⟩

end MomentCurveConstruction

end Papers.arxiv_2509_06731
