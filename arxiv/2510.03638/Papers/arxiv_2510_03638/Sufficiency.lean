module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03638.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sufficiency: Every Locally Lipschitz Map is the Equilibrium of a Regular Implicit Operator

This module formalizes Section 2 (Theorem 2.4, `thm:lip`) and Appendix A.1 (Theorem A.1 `thm:eps`,
Lemma A.2 `lemma:local-lip-closed`, Lemma A.3 `lemma:local-Lip`, and Theorem A.4 `thm:eps-unbdd`)
of `arXiv:2510.03638v4`:

* `exists_lipschitzOnWith_and_bound_of_isCompact`: Lemma A.3 (`lemma:local-Lip`), proving that any
  map locally Lipschitz on a compact set `K ⊆ ℝ^d` is globally Lipschitz and norm-bounded on `K`.
* `singularSet`: the singular / blow-up boundary locus `D(F) ⊆ closure X \ X` where `F` fails to
  have a Lipschitz neighborhood relative to `X`, together with closedness and positive distance
  from `X` (Lemma A.2, `lemma:local-lip-closed`).
* `exists_damping_of_isBounded`: Theorem A.1 (`thm:eps`), constructing an adaptive step-size
  damping profile `ε : ℝ^d → ℝ` on bounded domains `X` such that `0 < ε(x) < 1` on `X` and both
  `ε` and `x ↦ ε(x) • F(x)` are globally Lipschitz on `X`.
* `exists_damping_of_locallyLipschitzOn` (and scalar `exists_damping_real_of_locallyLipschitzOn`):
  Theorem A.4 (`thm:eps-unbdd`), extending the damping construction to arbitrary (possibly
  unbounded, disconnected, non-closed) domains `X ⊆ ℝ^d` via a `2ℤ^d` grid partition of unity.
* `exists_isRegularImplicitOp_of_locallyLipschitzOn`: Theorem 2.4 (`thm:lip`), realizing any
  locally Lipschitz map `F` on `X` as the unique equilibrium of a regular implicit operator
  `G(y, x) = F(x) + (1 - ε(x))(y - F(x))` (`eq:g-definition`).
* Concrete singular unbounded witness `F(x) = 1 / x` on `ℝ \ {0}` (`singularSet = {0}`).

## Source correspondence

* Section 2, Theorem 2.4 (`thm:lip`) & Appendix A.1 (`thm:eps`, `lemma:local-lip-closed`,
  `lemma:local-Lip`, `thm:eps-unbdd`, `eq:g-definition`):
  `exists_lipschitzOnWith_and_bound_of_isCompact`, `singularSet`,
  `isClosed_not_locallyLipschitzAt_of_isClosed`, `exists_damping_of_isBounded`,
  `exists_damping_of_locallyLipschitzOn`, `exists_damping_real_of_locallyLipschitzOn`,
  `adaptiveImplicitOp`, `exists_isRegularImplicitOp_of_locallyLipschitzOn`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology Metric Set Finset
open scoped NNReal

namespace Papers.arxiv_2510_03638

/-! ### 1. Compactness, Singular Locus, and Lemmas A.2–A.3 -/

/-- Finite-subcover globalization helper: if `U ⊆ X`, `closure U` is compact, and every point of
`closure U` has an open ball on which `F` is Lipschitz relative to `X`, then `F` is globally
Lipschitz and norm-bounded on `U`. -/
private theorem exists_lipschitzOnWith_and_bound_of_closure_cover {d n : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hUX : U ⊆ X) (hcomp : IsCompact (closure U))
    (hcover : ∀ z ∈ closure U, ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (X ∩ Metric.ball z δ)) :
    ∃ (L : ℝ≥0) (M : ℝ), 0 ≤ M ∧ LipschitzOnWith L F U ∧ ∀ x ∈ U, ‖F x‖ ≤ M := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨0, 0, le_rfl, lipschitzOnWith_empty 0 F, fun _ hx ↦ False.elim hx⟩
  choose δ hδ_pos L hL using fun z : closure U ↦ hcover z.1 z.2
  have hopen_cover : closure U ⊆ ⋃ z : closure U, Metric.ball z.1 (δ z / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨x, hx⟩))⟩
  obtain ⟨I, hI⟩ := hcomp.elim_finite_subcover (fun z : closure U ↦ Metric.ball z.1 (δ z / 2))
    (fun _ ↦ Metric.isOpen_ball) hopen_cover
  let I' : Finset (closure U) := I.filter fun z ↦ (U ∩ Metric.ball z.1 (δ z / 2)).Nonempty
  have hU_cover : ∀ x ∈ U, ∃ z ∈ I', x ∈ Metric.ball z.1 (δ z / 2) := by
    intro x hx
    have hx_cl : x ∈ closure U := subset_closure hx
    obtain ⟨z, hzI, hxz⟩ := mem_iUnion₂.mp (hI hx_cl)
    exact ⟨z, Finset.mem_filter.mpr ⟨hzI, ⟨x, hx, hxz⟩⟩, hxz⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨z₀, hz₀, _⟩ := hU_cover x₀ hx₀
  have hI'_ne : I'.Nonempty := ⟨z₀, hz₀⟩
  choose u hu using fun z : {z // z ∈ I'} ↦ (Finset.mem_filter.mp z.2).2
  let B : {z // z ∈ I'} → ℝ := fun z ↦ ‖F (u z)‖ + (L z.1 : ℝ) * δ z.1
  have hI'_attach : I'.attach.Nonempty := Finset.attach_nonempty_iff.mpr hI'_ne
  let M : ℝ := I'.attach.sup' hI'_attach B
  have hM_nonneg : 0 ≤ M := by
    have hB0 : 0 ≤ B ⟨z₀, hz₀⟩ := by
      have := hδ_pos z₀
      positivity
    exact hB0.trans (Finset.le_sup' B (Finset.mem_attach I' ⟨z₀, hz₀⟩))
  have hM_bound : ∀ x ∈ U, ‖F x‖ ≤ M := by
    intro x hx
    obtain ⟨z, hzI', hxz⟩ := hU_cover x hx
    let z' : {z // z ∈ I'} := ⟨z, hzI'⟩
    have hx_ball : x ∈ X ∩ Metric.ball z.1 (δ z) :=
      ⟨hUX hx, Metric.ball_subset_ball (by linarith [hδ_pos z]) hxz⟩
    have hu_ball : u z' ∈ X ∩ Metric.ball z.1 (δ z) :=
      ⟨hUX (hu z').1, Metric.ball_subset_ball (by linarith [hδ_pos z]) (hu z').2⟩
    have hdist : ‖x - u z'‖ ≤ δ z := by
      have h1 : dist x z.1 < δ z / 2 := hxz
      have h2 : dist (u z') z.1 < δ z / 2 := (hu z').2
      have h3 : dist x (u z') ≤ dist x z.1 + dist (u z') z.1 := dist_triangle_right _ _ _
      rw [← dist_eq_norm]
      linarith
    have hFx : ‖F x‖ ≤ B z' := by
      calc
        ‖F x‖ ≤ ‖F (u z')‖ + ‖F x - F (u z')‖ := by
          simpa [sub_eq_add_neg, add_comm] using norm_add_le (F (u z')) (F x - F (u z'))
        _ ≤ ‖F (u z')‖ + (L z : ℝ) * ‖x - u z'‖ := by
          gcongr
          exact lipschitzOnWith_iff_norm_sub_le.mp (hL z) x hx_ball (u z') hu_ball
        _ ≤ ‖F (u z')‖ + (L z : ℝ) * δ z := by gcongr
    exact hFx.trans (Finset.le_sup' B (Finset.mem_attach I' z'))
  let δ_min : ℝ := I'.attach.inf' hI'_attach (fun z ↦ δ z.1 / 2)
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hI'_attach).mpr fun z _ ↦ half_pos (hδ_pos z.1)
  let L_max : ℝ := I'.attach.sup' hI'_attach (fun z ↦ (L z.1 : ℝ))
  have hL_max_nonneg : 0 ≤ L_max :=
    (L z₀).coe_nonneg.trans (Finset.le_sup' (fun z : {z // z ∈ I'} ↦ (L z.1 : ℝ))
      (Finset.mem_attach I' ⟨z₀, hz₀⟩))
  let K_real : ℝ := L_max + 2 * M / δ_min
  have hK_nonneg : 0 ≤ K_real := by positivity
  refine ⟨Real.toNNReal K_real, M, hM_nonneg, ?_, hM_bound⟩
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hK_nonneg]
  by_cases hxy : dist x y < δ_min
  · obtain ⟨z, hzI', hxz⟩ := hU_cover x hx
    have hδ_le : δ_min ≤ δ z / 2 :=
      Finset.inf'_le (fun w : {z // z ∈ I'} ↦ δ w.1 / 2) (Finset.mem_attach I' ⟨z, hzI'⟩)
    have hyz : y ∈ Metric.ball z.1 (δ z) := by
      rw [Metric.mem_ball]
      have hxz' : dist x z.1 < δ z / 2 := hxz
      have htri : dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle _ _ _
      rw [dist_comm y x] at htri
      linarith
    have hxz_full : x ∈ X ∩ Metric.ball z.1 (δ z) :=
      ⟨hUX hx, Metric.ball_subset_ball (by linarith [hδ_pos z]) hxz⟩
    have hyz_full : y ∈ X ∩ Metric.ball z.1 (δ z) := ⟨hUX hy, hyz⟩
    have hLz_le : (L z : ℝ) ≤ K_real := by
      have h1 : (L z : ℝ) ≤ L_max :=
        Finset.le_sup' (fun w : {z // z ∈ I'} ↦ (L w.1 : ℝ)) (Finset.mem_attach I' ⟨z, hzI'⟩)
      have h2 : 0 ≤ 2 * M / δ_min := by positivity
      linarith
    calc
      ‖F x - F y‖ ≤ (L z : ℝ) * ‖x - y‖ :=
        lipschitzOnWith_iff_norm_sub_le.mp (hL z) x hxz_full y hyz_full
      _ ≤ K_real * ‖x - y‖ := by gcongr
  · push Not at hxy
    rw [dist_eq_norm] at hxy
    have h1 : 1 ≤ ‖x - y‖ / δ_min := (one_le_div hδ_min_pos).mpr hxy
    calc
      ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM_bound x hx) (hM_bound y hy)
      _ = 2 * M * 1 := by ring
      _ ≤ 2 * M * (‖x - y‖ / δ_min) := by gcongr
      _ = (2 * M / δ_min) * ‖x - y‖ := by ring
      _ ≤ K_real * ‖x - y‖ := by
        gcongr
        linarith

/-- Any map `F : ℝ^d → ℝ^n` that is locally Lipschitz on a compact set `K ⊆ ℝ^d` is globally
Lipschitz and norm-bounded on `K`. -/
theorem exists_lipschitzOnWith_and_bound_of_isCompact {d n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hK : IsCompact K) (hF : LocallyLipschitzOn K F) :
    (∃ L : ℝ≥0, LipschitzOnWith L F K) ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖F x‖ ≤ M) := by
  have hcl : closure K = K := hK.isClosed.closure_eq
  obtain ⟨L, M, hM₀, hLip, hBdd⟩ :=
    exists_lipschitzOnWith_and_bound_of_closure_cover Set.Subset.rfl (hcl.symm ▸ hK)
      (fun z hz ↦ locallyLipschitzOn_iff_forall_ball.mp hF z (hcl ▸ hz))
  exact ⟨⟨L, hLip⟩, ⟨M, hM₀, hBdd⟩⟩

/-- The singular boundary locus `D(F)` of `F` relative to `X`: points `xBar ∈ closure X`
possessing no open ball `B(xBar, δ)` on which `F` is Lipschitz on `X ∩ B(xBar, δ)`. -/
def singularSet {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {xBar ∈ closure X | ¬ ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (X ∩ Metric.ball xBar δ)}

/-- When `F` is locally Lipschitz on `X`, `singularSet X F` is disjoint from `X` and contained in
`closure X \ X`. -/
theorem singularSet_subset_diff {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn X F) :
    singularSet X F ⊆ closure X \ X := by
  rintro xBar ⟨hxBar_cl, hxBar_not⟩
  refine ⟨hxBar_cl, fun hxBar_in ↦ hxBar_not ?_⟩
  exact locallyLipschitzOn_iff_forall_ball.mp hF xBar hxBar_in

/-- The singular locus `singularSet X F` is closed in `ℝ^d`. -/
theorem isClosed_singularSet {d n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsClosed (singularSet X F) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (X ∩ Metric.ball z δ)}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro z ⟨δ, hδ, L, hL⟩
    refine ⟨δ / 2, half_pos hδ, fun z' hz' ↦ ⟨δ / 2, half_pos hδ, L, ?_⟩⟩
    refine hL.mono (Set.inter_subset_inter_right X ?_)
    intro w hw
    rw [Metric.mem_ball] at hw hz' ⊢
    linarith [dist_triangle w z' z]
  have heq : singularSet X F = closure X ∩ Uᶜ := by
    ext z
    simp [singularSet, U]
  rw [heq]
  exact isClosed_closure.inter hU_open.isClosed_compl

/-- For any closed set `T ⊆ ℝ^d`, the subset of points `x ∈ T` at which `F` is not locally
Lipschitz relative to `T` is closed in `ℝ^d`. -/
theorem isClosed_not_locallyLipschitzAt_of_isClosed {d n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsClosed T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsClosed {x ∈ T | ¬ ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (T ∩ Metric.ball x δ)} := by
  have heq :
      {x ∈ T | ¬ ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (T ∩ Metric.ball x δ)} =
        singularSet T F := by
    ext x
    simp [singularSet]
  rw [heq]
  exact isClosed_singularSet T F

/-- If `F` is locally Lipschitz on `X` and `singularSet X F` is nonempty, every point `x ∈ X`
has strictly positive distance `0 < Metric.infDist x (singularSet X F)` to the singular set. -/
theorem infDist_singularSet_pos {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn X F) (hD : (singularSet X F).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    0 < Metric.infDist x (singularSet X F) := by
  have hx_not : x ∉ singularSet X F := fun hmem ↦ (singularSet_subset_diff hF hmem).2 hx
  exact (isClosed_singularSet X F).notMem_iff_infDist_pos hD |>.mp hx_not

/-! ### 2. Theorem A.1 (`thm:eps`): Bounded-Domain Adaptive Damping -/

/-- Dyadic ramp function `g_k(x) = max 0 (min 1 ((infDist x D - r) / r))` vanishing for
`infDist x D ≤ r` and equal to `1` for `infDist x D ≥ 2 r`. -/
private noncomputable def shellRamp {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 ((Metric.infDist x D - r) / r))

private theorem shellRamp_nonneg {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ shellRamp D r x :=
  le_max_left 0 _

private theorem shellRamp_le_one {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shellRamp D r x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private theorem shellRamp_eq_zero_of_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : Metric.infDist x D ≤ r) :
    shellRamp D r x = 0 := by
  unfold shellRamp
  have hdiv : (Metric.infDist x D - r) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le
  rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private theorem shellRamp_eq_one_of_ge {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * r ≤ Metric.infDist x D) :
    shellRamp D r x = 1 := by
  unfold shellRamp
  have hdiv : 1 ≤ (Metric.infDist x D - r) / r := by
    rw [one_le_div hr]
    linarith
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

private theorem lipschitzWith_shellRamp {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal r⁻¹) (shellRamp D r) := by
  have hdist : LipschitzWith 1 (fun x ↦ Metric.infDist x D - r) := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    simpa [Real.dist_eq] using
      (lipschitzWith_iff_dist_le_mul.mp (Metric.lipschitz_infDist_pt (s := D)) x y)
  have hdiv : LipschitzWith (Real.toNNReal r⁻¹) (fun x ↦ (Metric.infDist x D - r) / r) := by
    refine LipschitzWith.of_dist_le' fun x y ↦ ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr, div_eq_inv_mul]
    gcongr
    simpa [Real.dist_eq] using hdist.dist_le_mul x y
  exact (hdiv.const_min 1).const_max 0

/-- Normalized bounded-domain damping: on any bounded domain `X ⊆ ℝ^d` where `F` is locally
Lipschitz, there exists a `1`-Lipschitz profile `ε : ℝ^d → ℝ` with values in `(0, 1/2]` on `X` such
that `x ↦ ε(x) • F(x)` is `1`-Lipschitz on `X` and bounded in norm by `1` on `X`. -/
private theorem exists_normalized_damping_of_isBounded {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hX : Bornology.IsBounded X) (hF : LocallyLipschitzOn X F) :
    ∃ ε : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ X, 0 < ε x ∧ ε x ≤ 1 / 2) ∧
      LipschitzWith 1 ε ∧
      LipschitzOnWith 1 (fun x ↦ ε x • F x) X ∧
      (∀ x ∈ X, ‖ε x • F x‖ ≤ 1) := by
  let D := singularSet X F
  rcases D.eq_empty_or_nonempty with hD_empty | hD_ne
  · -- Case 1: `singularSet X F = ∅`. Then `F` is globally Lipschitz and bounded on `X`.
    have hcover : ∀ z ∈ closure X, ∃ δ > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L F (X ∩ Metric.ball z δ) := by
      intro z hz
      by_contra hnot
      have hzD : z ∈ D := ⟨hz, hnot⟩
      rw [hD_empty] at hzD
      exact hzD
    obtain ⟨L, M, hM₀, hLipF, hBddF⟩ :=
      exists_lipschitzOnWith_and_bound_of_closure_cover Set.Subset.rfl hX.isCompact_closure hcover
    let c : ℝ := 1 / (2 * (1 + (L : ℝ) + M))
    have hc_pos : 0 < c := by positivity
    have hc_half : c ≤ 1 / 2 := by
      dsimp [c]
      have hden : (2 : ℝ) ≤ 2 * (1 + (L : ℝ) + M) := by linarith [L.coe_nonneg]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    have hcL_le : c * (L : ℝ) ≤ 1 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [L.coe_nonneg]
    have hcM_le : c * M ≤ 1 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [L.coe_nonneg]
    refine ⟨fun _ ↦ c, fun _ _ ↦ ⟨hc_pos, hc_half⟩,
      (LipschitzWith.const c).weaken zero_le_one, ?_, ?_⟩
    · refine LipschitzOnWith.mk_one fun x hx y hy ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
      calc
        c * ‖F x - F y‖ ≤ c * ((L : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (lipschitzOnWith_iff_norm_sub_le.mp hLipF x hx y hy) hc_pos.le
        _ = (c * (L : ℝ)) * ‖x - y‖ := by ring
        _ ≤ 1 * ‖x - y‖ := by gcongr
        _ = ‖x - y‖ := one_mul _
    · intro x hx
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left (hBddF x hx) hc_pos.le).trans hcM_le
  · -- Case 2: `(singularSet X F).Nonempty`. Sum normalized dyadic shell ramps.
    let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
    let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ {x ∈ X | r k ≤ Metric.infDist x D}
    have hS_props : ∀ k, ∃ (Lk : ℝ≥0) (Mk : ℝ), 0 ≤ Mk ∧
        LipschitzOnWith Lk F (S k) ∧ (∀ x ∈ S k, ‖F x‖ ≤ Mk) := by
      intro k
      have hSk_sub : S k ⊆ X := fun _ hx ↦ hx.1
      have hSk_comp : IsCompact (closure (S k)) :=
        hX.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hSk_sub)
      have hSk_closed_dist : closure (S k) ⊆ {x | r k ≤ Metric.infDist x D} :=
        closure_minimal (fun _ hx ↦ hx.2)
          (isClosed_le continuous_const (Metric.lipschitz_infDist_pt (s := D)).continuous)
      refine exists_lipschitzOnWith_and_bound_of_closure_cover hSk_sub hSk_comp fun z hz ↦ ?_
      have hz_clX : z ∈ closure X := closure_mono hSk_sub hz
      have hz_dist : r k ≤ Metric.infDist z D := hSk_closed_dist hz
      by_contra hnot
      have hzD : z ∈ D := ⟨hz_clX, hnot⟩
      have hzero : Metric.infDist z D = 0 := Metric.infDist_zero_of_mem hzD
      linarith [hr_pos k]
    choose L M hM₀ hLipS hBddS using hS_props
    -- For each `k`, `x ↦ shellRamp D (r k) x • F x` is globally Lipschitz and bounded on `X`.
    let C : ℕ → ℝ := fun k ↦
      (L (k + 1) : ℝ) + (r k)⁻¹ * M (k + 1) + 4 * (r k)⁻¹ * M (k + 1)
    have hC_nonneg : ∀ k, 0 ≤ C k := fun k ↦ by
      have := hr_pos k
      have := hM₀ (k + 1)
      positivity
    have hgF_bound : ∀ k, ∀ x ∈ X, ‖shellRamp D (r k) x • F x‖ ≤ M (k + 1) := by
      intro k x hx
      by_cases hle : Metric.infDist x D ≤ r k
      · rw [shellRamp_eq_zero_of_le (hr_pos k) hle, zero_smul, norm_zero]
        exact hM₀ (k + 1)
      · push Not at hle
        have hxS : x ∈ S (k + 1) := by
          refine ⟨hx, ?_⟩
          have hr_step : r (k + 1) ≤ r k := by
            dsimp [r]
            rw [pow_succ]
            linarith [hr_pos k]
          exact hr_step.trans hle.le
        rw [norm_smul, Real.norm_of_nonneg (shellRamp_nonneg D (r k) x)]
        calc
          shellRamp D (r k) x * ‖F x‖ ≤ 1 * M (k + 1) :=
            mul_le_mul (shellRamp_le_one D (r k) x) (hBddS (k + 1) x hxS)
              (norm_nonneg _) zero_le_one
          _ = M (k + 1) := one_mul _
    have hgF_lip : ∀ k, ∀ x ∈ X, ∀ y ∈ X,
        ‖shellRamp D (r k) x • F x - shellRamp D (r k) y • F y‖ ≤ C k * ‖x - y‖ := by
      intro k x hx y hy
      by_cases hboth : Metric.infDist x D ≤ r k ∧ Metric.infDist y D ≤ r k
      · rw [shellRamp_eq_zero_of_le (hr_pos k) hboth.1,
          shellRamp_eq_zero_of_le (hr_pos k) hboth.2, zero_smul, zero_smul, sub_self, norm_zero]
        have := hC_nonneg k
        positivity
      · by_cases hfar : r k / 2 ≤ ‖x - y‖
        · have h1 : 1 ≤ 2 * (r k)⁻¹ * ‖x - y‖ := by
            have hrk := hr_pos k
            have hdiv : 1 ≤ ‖x - y‖ / (r k / 2) := (one_le_div (half_pos hrk)).mpr hfar
            calc
              1 ≤ ‖x - y‖ / (r k / 2) := hdiv
              _ = 2 * (r k)⁻¹ * ‖x - y‖ := by field_simp [hrk.ne']
          calc
            ‖shellRamp D (r k) x • F x - shellRamp D (r k) y • F y‖
                ≤ ‖shellRamp D (r k) x • F x‖ + ‖shellRamp D (r k) y • F y‖ := norm_sub_le _ _
            _ ≤ M (k + 1) + M (k + 1) := add_le_add (hgF_bound k x hx) (hgF_bound k y hy)
            _ = 2 * M (k + 1) * 1 := by ring
            _ ≤ 2 * M (k + 1) * (2 * (r k)⁻¹ * ‖x - y‖) := by
              have := hM₀ (k + 1)
              gcongr
            _ = (4 * (r k)⁻¹ * M (k + 1)) * ‖x - y‖ := by ring
            _ ≤ C k * ‖x - y‖ := by
              have hrk := hr_pos k
              have hMk := hM₀ (k + 1)
              have hnonneg_extra : 0 ≤ (L (k + 1) : ℝ) + (r k)⁻¹ * M (k + 1) := by positivity
              have hleC : 4 * (r k)⁻¹ * M (k + 1) ≤ C k := by dsimp [C]; linarith
              exact mul_le_mul_of_nonneg_right hleC (norm_nonneg _)
        · push Not at hfar
          have hS_mem : x ∈ S (k + 1) ∧ y ∈ S (k + 1) := by
            have hrk := hr_pos k
            have hr_half : r (k + 1) = r k / 2 := by
              dsimp [r]
              ring
            have hlip_d : |Metric.infDist x D - Metric.infDist y D| ≤ ‖x - y‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using
                (lipschitzWith_iff_dist_le_mul.mp (Metric.lipschitz_infDist_pt (s := D)) x y)
            by_cases hdx : r k < Metric.infDist x D
            · refine ⟨⟨hx, by linarith⟩, ⟨hy, ?_⟩⟩
              have := (abs_sub_le_iff.mp hlip_d).1
              linarith
            · push Not at hdx
              have hdy : r k < Metric.infDist y D := by
                by_contra hdy_le
                push Not at hdy_le
                exact hboth ⟨hdx, hdy_le⟩
              refine ⟨⟨hx, ?_⟩, ⟨hy, by linarith⟩⟩
              have := (abs_sub_le_iff.mp hlip_d).2
              linarith
          have hdecomp : shellRamp D (r k) x • F x - shellRamp D (r k) y • F y =
              shellRamp D (r k) x • (F x - F y) +
              (shellRamp D (r k) x - shellRamp D (r k) y) • F y := by
            rw [smul_sub, sub_smul]
            abel
          have hramp_lip : |shellRamp D (r k) x - shellRamp D (r k) y| ≤ (r k)⁻¹ * ‖x - y‖ := by
            have h := (lipschitzWith_shellRamp D (hr_pos k)).dist_le_mul x y
            simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr (hr_pos k)).le]
              using h
          rw [hdecomp]
          calc
            ‖shellRamp D (r k) x • (F x - F y) +
                (shellRamp D (r k) x - shellRamp D (r k) y) • F y‖
                ≤ ‖shellRamp D (r k) x • (F x - F y)‖ +
                  ‖(shellRamp D (r k) x - shellRamp D (r k) y) • F y‖ := norm_add_le _ _
            _ = shellRamp D (r k) x * ‖F x - F y‖ +
                  |shellRamp D (r k) x - shellRamp D (r k) y| * ‖F y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (shellRamp_nonneg D (r k) x),
                Real.norm_eq_abs]
            _ ≤ 1 * ((L (k + 1) : ℝ) * ‖x - y‖) +
                  ((r k)⁻¹ * ‖x - y‖) * M (k + 1) := by
              refine add_le_add
                (mul_le_mul (shellRamp_le_one D (r k) x)
                  (lipschitzOnWith_iff_norm_sub_le.mp (hLipS (k + 1)) x hS_mem.1 y hS_mem.2)
                  (norm_nonneg _) zero_le_one)
                (mul_le_mul hramp_lip (hBddS (k + 1) y hS_mem.2) (norm_nonneg _)
                  (by have := hr_pos k; positivity))
            _ = ((L (k + 1) : ℝ) + (r k)⁻¹ * M (k + 1)) * ‖x - y‖ := by ring
            _ ≤ C k * ‖x - y‖ := by
              have hrk := hr_pos k
              have hMk := hM₀ (k + 1)
              have hnonneg_extra : 0 ≤ 4 * (r k)⁻¹ * M (k + 1) := by positivity
              have hleC : (L (k + 1) : ℝ) + (r k)⁻¹ * M (k + 1) ≤ C k := by dsimp [C]; linarith
              exact mul_le_mul_of_nonneg_right hleC (norm_nonneg _)
    -- Normalize weights `w k` so each summand is bounded and Lipschitz by `(1/2)^(k+2)`.
    let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
    have hb_pos : ∀ k, 0 < b k := fun k ↦ by positivity
    have hb_sum : HasSum b (1 / 2) := by
      have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := hasSum_geometric_two
      convert hgeom.mul_left ((1 / 2 : ℝ) ^ 2) using 1
      · ext k
        dsimp [b]
        ring
      · norm_num
    have hb_summable : Summable b := hb_sum.summable
    let denom : ℕ → ℝ := fun k ↦ 1 + (r k)⁻¹ + C k + M (k + 1)
    have hdenom_pos : ∀ k, 0 < denom k := fun k ↦ by
      have := hr_pos k
      have := hC_nonneg k
      have := hM₀ (k + 1)
      positivity
    let w : ℕ → ℝ := fun k ↦ b k / denom k
    have hw_pos : ∀ k, 0 < w k := fun k ↦ div_pos (hb_pos k) (hdenom_pos k)
    have hw_le_b : ∀ k, w k ≤ b k := fun k ↦
      div_le_self (hb_pos k).le (by
        dsimp [denom]
        have := inv_pos.mpr (hr_pos k)
        have := hC_nonneg k
        have := hM₀ (k + 1)
        linarith)
    have hw_rinv_le : ∀ k, w k * (r k)⁻¹ ≤ b k := fun k ↦ by
      dsimp [w]
      rw [div_mul_eq_mul_div]
      refine div_le_of_le_mul₀ (hdenom_pos k).le (hb_pos k).le ?_
      dsimp [denom]
      nlinarith [hb_pos k, hC_nonneg k, hM₀ (k + 1)]
    have hw_C_le : ∀ k, w k * C k ≤ b k := fun k ↦ by
      dsimp [w]
      rw [div_mul_eq_mul_div]
      refine div_le_of_le_mul₀ (hdenom_pos k).le (hb_pos k).le ?_
      dsimp [denom]
      nlinarith [hb_pos k, inv_pos.mpr (hr_pos k), hM₀ (k + 1)]
    have hw_M_le : ∀ k, w k * M (k + 1) ≤ b k := fun k ↦ by
      dsimp [w]
      rw [div_mul_eq_mul_div]
      refine div_le_of_le_mul₀ (hdenom_pos k).le (hb_pos k).le ?_
      dsimp [denom]
      nlinarith [hb_pos k, inv_pos.mpr (hr_pos k), hC_nonneg k]
    let ε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑' k : ℕ, w k * shellRamp D (r k) x
    have hterm_nonneg : ∀ x k, 0 ≤ w k * shellRamp D (r k) x := fun x k ↦
      mul_nonneg (hw_pos k).le (shellRamp_nonneg D (r k) x)
    have hterm_le_b : ∀ x k, ‖w k * shellRamp D (r k) x‖ ≤ b k := fun x k ↦ by
      rw [Real.norm_of_nonneg (hterm_nonneg x k)]
      calc
        w k * shellRamp D (r k) x ≤ b k * 1 :=
          mul_le_mul (hw_le_b k) (shellRamp_le_one D (r k) x)
            (shellRamp_nonneg D (r k) x) (hb_pos k).le
        _ = b k := mul_one _
    have hterm_summable : ∀ x, Summable (fun k ↦ w k * shellRamp D (r k) x) := fun x ↦
      Summable.of_norm_bounded hb_summable (hterm_le_b x)
    refine ⟨ε, ?_, ?_, ?_, ?_⟩
    · -- `0 < ε x ≤ 1 / 2` on `X`
      intro x hx
      have hd_pos : 0 < Metric.infDist x D := infDist_singularSet_pos hF hD_ne hx
      obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : (1 / 2 : ℝ) < 1)
      have hge_2r : 2 * r k₀ ≤ Metric.infDist x D := by
        have h2r : 2 * r k₀ = (1 / 2 : ℝ) ^ k₀ := by
          dsimp [r]
          ring
        linarith
      have hramp_one : shellRamp D (r k₀) x = 1 := shellRamp_eq_one_of_ge (hr_pos k₀) hge_2r
      have hpos : 0 < ε x := by
        have hle_tsum : w k₀ * shellRamp D (r k₀) x ≤ ε x :=
          (hterm_summable x).le_tsum k₀ fun j _ ↦ hterm_nonneg x j
        rw [hramp_one, mul_one] at hle_tsum
        exact (hw_pos k₀).trans_le hle_tsum
      have hle_half : ε x ≤ 1 / 2 := by
        calc
          ε x ≤ ∑' k, b k :=
            (hterm_summable x).tsum_le_tsum
              (fun k ↦ by simpa [Real.norm_of_nonneg (hterm_nonneg x k)] using hterm_le_b x k)
              hb_summable
          _ = 1 / 2 := hb_sum.tsum_eq
      exact ⟨hpos, hle_half⟩
    · -- `LipschitzWith 1 ε`
      refine LipschitzWith.mk_one fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      have hdiff_eq : ε x - ε y =
          ∑' k, (w k * shellRamp D (r k) x - w k * shellRamp D (r k) y) :=
        (hterm_summable x).tsum_sub (hterm_summable y) |>.symm
      have hdiff_bound : ∀ k,
          ‖w k * shellRamp D (r k) x - w k * shellRamp D (r k) y‖ ≤ b k * ‖x - y‖ := by
        intro k
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos k)]
        have hramp_lip : |shellRamp D (r k) x - shellRamp D (r k) y| ≤ (r k)⁻¹ * ‖x - y‖ := by
          have h := (lipschitzWith_shellRamp D (hr_pos k)).dist_le_mul x y
          simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr (hr_pos k)).le]
            using h
        calc
          w k * |shellRamp D (r k) x - shellRamp D (r k) y|
              ≤ w k * ((r k)⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left hramp_lip (hw_pos k).le
          _ = (w k * (r k)⁻¹) * ‖x - y‖ := by ring
          _ ≤ b k * ‖x - y‖ := by gcongr; exact hw_rinv_le k
      have hdiff_summable :
          Summable (fun k ↦ w k * shellRamp D (r k) x - w k * shellRamp D (r k) y) :=
        Summable.of_norm_bounded (hb_summable.mul_right ‖x - y‖) hdiff_bound
      rw [← Real.norm_eq_abs, hdiff_eq]
      calc
        ‖∑' k, (w k * shellRamp D (r k) x - w k * shellRamp D (r k) y)‖
            ≤ ∑' k, ‖w k * shellRamp D (r k) x - w k * shellRamp D (r k) y‖ :=
          norm_tsum_le_tsum_norm hdiff_summable.norm
        _ ≤ ∑' k, b k * ‖x - y‖ :=
          hdiff_summable.norm.tsum_le_tsum hdiff_bound (hb_summable.mul_right ‖x - y‖)
        _ = (∑' k, b k) * ‖x - y‖ := tsum_mul_right
        _ = (1 / 2) * ‖x - y‖ := by rw [hb_sum.tsum_eq]
        _ ≤ 1 * ‖x - y‖ := by gcongr; norm_num
        _ = ‖x - y‖ := one_mul _
    · -- `LipschitzOnWith 1 (fun x ↦ ε x • F x) X`
      let fv : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
        fun k z ↦ w k • (shellRamp D (r k) z • F z)
      have hfv_eq : ∀ z, ε z • F z = ∑' k, fv k z := by
        intro z
        have h := ((hterm_summable z).hasSum.smul_const (F z)).tsum_eq.symm
        simpa [ε, fv, mul_smul] using h
      have hfv_norm : ∀ z ∈ X, ∀ k, ‖fv k z‖ ≤ b k := by
        intro z hz k
        dsimp [fv]
        rw [norm_smul, Real.norm_of_nonneg (hw_pos k).le]
        exact (mul_le_mul_of_nonneg_left (hgF_bound k z hz) (hw_pos k).le).trans (hw_M_le k)
      have hfv_summable : ∀ z ∈ X, Summable (fun k ↦ fv k z) := fun z hz ↦
        Summable.of_norm_bounded hb_summable (hfv_norm z hz)
      refine LipschitzOnWith.mk_one fun x hx y hy ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, hfv_eq x, hfv_eq y,
        ← (hfv_summable x hx).tsum_sub (hfv_summable y hy)]
      have hfv_lip : ∀ k, ‖fv k x - fv k y‖ ≤ b k * ‖x - y‖ := by
        intro k
        dsimp [fv]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_pos k).le]
        calc
          w k * ‖shellRamp D (r k) x • F x - shellRamp D (r k) y • F y‖
              ≤ w k * (C k * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hgF_lip k x hx y hy) (hw_pos k).le
          _ = (w k * C k) * ‖x - y‖ := by ring
          _ ≤ b k * ‖x - y‖ := by gcongr; exact hw_C_le k
      have hsub_summable : Summable (fun k ↦ fv k x - fv k y) :=
        Summable.of_norm_bounded (hb_summable.mul_right ‖x - y‖) hfv_lip
      calc
        ‖∑' k, (fv k x - fv k y)‖ ≤ ∑' k, ‖fv k x - fv k y‖ :=
          norm_tsum_le_tsum_norm hsub_summable.norm
        _ ≤ ∑' k, b k * ‖x - y‖ :=
          hsub_summable.norm.tsum_le_tsum hfv_lip (hb_summable.mul_right ‖x - y‖)
        _ = (∑' k, b k) * ‖x - y‖ := tsum_mul_right
        _ = (1 / 2) * ‖x - y‖ := by rw [hb_sum.tsum_eq]
        _ ≤ 1 * ‖x - y‖ := by gcongr; norm_num
        _ = ‖x - y‖ := one_mul _
    · -- `‖ε x • F x‖ ≤ 1` on `X`
      intro x hx
      let fv : ℕ → EuclideanSpace ℝ (Fin n) :=
        fun k ↦ w k • (shellRamp D (r k) x • F x)
      have hfv_eq : ε x • F x = ∑' k, fv k := by
        have h := ((hterm_summable x).hasSum.smul_const (F x)).tsum_eq.symm
        simpa [ε, fv, mul_smul] using h
      have hfv_norm : ∀ k, ‖fv k‖ ≤ b k := by
        intro k
        dsimp [fv]
        rw [norm_smul, Real.norm_of_nonneg (hw_pos k).le]
        exact (mul_le_mul_of_nonneg_left (hgF_bound k x hx) (hw_pos k).le).trans (hw_M_le k)
      have hfv_summable : Summable fv := Summable.of_norm_bounded hb_summable hfv_norm
      rw [hfv_eq]
      calc
        ‖∑' k, fv k‖ ≤ ∑' k, ‖fv k‖ := norm_tsum_le_tsum_norm hfv_summable.norm
        _ ≤ ∑' k, b k := hfv_summable.norm.tsum_le_tsum hfv_norm hb_summable
        _ = 1 / 2 := hb_sum.tsum_eq
        _ ≤ 1 := by norm_num

/-- Bounded-domain adaptive damping: for any bounded `X ⊆ ℝ^d` and locally Lipschitz `F` on `X`,
there exists `ε : ℝ^d → ℝ` with `0 < ε(x) < 1` on `X` such that both `ε` and `x ↦ ε(x) • F(x)` are
globally Lipschitz on `X` (and `ε` is globally Lipschitz on `closure X`). -/
theorem exists_damping_of_isBounded {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hX : Bornology.IsBounded X) (hF : LocallyLipschitzOn X F) :
    ∃ ε : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ X, 0 < ε x ∧ ε x < 1) ∧
      (∃ L_ε : ℝ≥0, LipschitzOnWith L_ε ε (closure X)) ∧
      (∃ L_ε : ℝ≥0, LipschitzOnWith L_ε ε X) ∧
      (∃ L_εF : ℝ≥0, LipschitzOnWith L_εF (fun x ↦ ε x • F x) X) := by
  obtain ⟨ε, hε_bdd, hε_lip, hεF_lip, _⟩ := exists_normalized_damping_of_isBounded hX hF
  refine ⟨ε, fun x hx ↦ ⟨(hε_bdd x hx).1, by linarith [(hε_bdd x hx).2]⟩,
    ⟨1, hε_lip.lipschitzOnWith⟩, ⟨1, hε_lip.lipschitzOnWith⟩, ⟨1, hεF_lip⟩⟩

/-! ### 3. Theorem A.4 (`thm:eps-unbdd`): Unbounded-Domain Grid Partition of Unity -/

/-- 1D flat-top tent function `ρ(t) = min 1 (max 0 (3/2 - |t|))` for grid partitions of unity.
-/
private noncomputable def gridTent1D (t : ℝ) : ℝ :=
  min 1 (max 0 (3 / 2 - |t|))

private theorem gridTent1D_nonneg (t : ℝ) : 0 ≤ gridTent1D t :=
  le_min zero_le_one (le_max_left 0 _)

private theorem gridTent1D_le_one (t : ℝ) : gridTent1D t ≤ 1 :=
  min_le_left 1 _

private theorem gridTent1D_eq_zero_of_ge {t : ℝ} (ht : 3 / 2 ≤ |t|) : gridTent1D t = 0 := by
  unfold gridTent1D
  have hle : 3 / 2 - |t| ≤ 0 := by linarith
  rw [max_eq_left hle, min_eq_right zero_le_one]

private theorem lipschitzWith_gridTent1D : LipschitzWith 1 gridTent1D := by
  have habs : LipschitzWith 1 (fun t : ℝ ↦ 3 / 2 - |t|) := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    have hsub : (3 / 2 - |x|) - (3 / 2 - |y|) = -(|x| - |y|) := by ring
    rw [Real.dist_eq, Real.dist_eq, hsub, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x y
  exact (habs.const_max 0).const_min 1

/-- Active 2-element integer index set `{⌊(t + 1/2)/2⌋, ⌊(t + 1/2)/2⌋ + 1}` containing all `m ∈ ℤ`
with `gridTent1D (t - 2 * m) ≠ 0`. -/
private noncomputable def activeIdx1D (t : ℝ) : Finset ℤ :=
  {⌊(t + 1 / 2) / 2⌋, ⌊(t + 1 / 2) / 2⌋ + 1}

private theorem card_activeIdx1D_le (t : ℝ) : (activeIdx1D t).card ≤ 2 :=
  Finset.card_le_two

private theorem gridTent1D_eq_zero_of_notMem_activeIdx1D (t : ℝ) {m : ℤ}
    (hm : m ∉ activeIdx1D t) :
    gridTent1D (t - 2 * (m : ℝ)) = 0 := by
  simp only [activeIdx1D, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  set k := ⌊(t + 1 / 2) / 2⌋
  have hk_lo : (k : ℝ) ≤ (t + 1 / 2) / 2 := Int.floor_le _
  have hk_hi : (t + 1 / 2) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  apply gridTent1D_eq_zero_of_ge
  rcases lt_or_gt_of_ne hm.1 with hlt | hgt
  · have hm_le : m ≤ k - 1 := Int.le_sub_one_of_lt hlt
    have hm_real : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hm_le
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm_ge : k + 2 ≤ m := by omega
    have hm_real : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem sum_activeIdx1D_gridTent1D (t : ℝ) :
    ∑ m ∈ activeIdx1D t, gridTent1D (t - 2 * (m : ℝ)) = 1 := by
  set k := ⌊(t + 1 / 2) / 2⌋
  have hne : k ≠ k + 1 := by omega
  have hmem : k ∉ ({k + 1} : Finset ℤ) := by simp [hne]
  change ∑ m ∈ insert k ({k + 1} : Finset ℤ), gridTent1D (t - 2 * (m : ℝ)) = 1
  rw [Finset.sum_insert hmem, Finset.sum_singleton]
  have hk_lo : (k : ℝ) ≤ (t + 1 / 2) / 2 := Int.floor_le _
  have hk_hi : (t + 1 / 2) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set u := t - 2 * (k : ℝ)
  have hu_lo : -1 / 2 ≤ u := by linarith
  have hu_hi : u < 3 / 2 := by linarith
  have hshift : t - 2 * ((k + 1 : ℤ) : ℝ) = u - 2 := by push_cast; linarith
  rw [hshift]
  by_cases hu_mid : u ≤ 1 / 2
  · have h1 : gridTent1D u = 1 := by
      unfold gridTent1D
      have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hu_mid⟩
      have hge1 : 1 ≤ 3 / 2 - |u| := by linarith
      rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    have h2 : gridTent1D (u - 2) = 0 :=
      gridTent1D_eq_zero_of_ge (by rw [abs_of_nonpos (by linarith)]; linarith)
    linarith
  · push Not at hu_mid
    have h1 : gridTent1D u = 3 / 2 - u := by
      unfold gridTent1D
      rw [abs_of_pos (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
    have h2 : gridTent1D (u - 2) = u - 1 / 2 := by
      unfold gridTent1D
      rw [abs_of_neg (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    linarith

/-- `d`-dimensional grid tent function `ρ^{(d)}_k(x) = ∏ i, gridTent1D (x_i - 2 k_i)`. -/
private noncomputable def gridTent {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gridTent1D (x i - 2 * (k i : ℝ))

private noncomputable def activeGrid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ activeIdx1D (x i)

private theorem card_activeGrid_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (activeGrid x).card ≤ 2 ^ d := by
  unfold activeGrid
  rw [Fintype.card_piFinset]
  calc
    ∏ i : Fin d, (activeIdx1D (x i)).card ≤ ∏ _i : Fin d, 2 :=
      Finset.prod_le_prod fun i _ ↦ card_activeIdx1D_le (x i)
    _ = 2 ^ d := by simp

private theorem gridTent_nonneg {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gridTent k x :=
  Finset.prod_nonneg fun _ _ ↦ gridTent1D_nonneg _

private theorem gridTent_eq_zero_of_notMem_activeGrid {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℤ} (hk : k ∉ activeGrid x) :
    gridTent k x = 0 := by
  simp only [activeGrid, Fintype.mem_piFinset, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  exact Finset.prod_eq_zero (Finset.mem_univ i) (gridTent1D_eq_zero_of_notMem_activeIdx1D (x i) hi)

private theorem sum_activeGrid_gridTent {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ activeGrid x, gridTent k x = 1 := by
  unfold activeGrid gridTent
  have hfin := (Finset.prod_univ_sum (t := fun i : Fin d ↦ activeIdx1D (x i))
    (f := fun (i : Fin d) (m : ℤ) ↦ gridTent1D (x i - 2 * (m : ℝ)))).symm
  rw [hfin]
  simp [sum_activeIdx1D_gridTent1D]

private theorem coord_sub_le_of_gridTent_ne_zero {d : ℕ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (h : gridTent k x ≠ 0) (i : Fin d) :
    |x i - 2 * (k i : ℝ)| ≤ 3 / 2 := by
  by_contra hgt
  push Not at hgt
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (gridTent1D_eq_zero_of_ge hgt.le)

/-- Telescoping bound for products of `[0, 1]`-valued factors. -/
private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1)
    (hb₀ : ∀ i ∈ s, 0 ≤ b i) (hb₁ : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  have hprod_le_one : ∀ (t : Finset ι), (∀ i ∈ t, 0 ≤ a i) → (∀ i ∈ t, a i ≤ 1) →
      ∏ i ∈ t, a i ≤ 1 := by
    intro t
    induction t using Finset.induction with
    | empty => intros; simp
    | insert j t hj iht =>
      intro h0 h1
      rw [Finset.prod_insert hj]
      have hj0 := h0 j (Finset.mem_insert_self j t)
      have hj1 := h1 j (Finset.mem_insert_self j t)
      have hp0 := Finset.prod_nonneg fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk)
      have hp1 := iht (fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ h1 k (Finset.mem_insert_of_mem hk))
      nlinarith
  induction s using Finset.induction with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀, Finset.sum_insert hi₀]
    have hpa₀ : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj ↦ ha₀ j (Finset.mem_insert_of_mem hj)
    have hpa₁ : ∏ j ∈ s, a j ≤ 1 := hprod_le_one s
      (fun j hj ↦ ha₀ j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha₁ j (Finset.mem_insert_of_mem hj))
    have hbi₀_₀ : 0 ≤ b i₀ := hb₀ i₀ (Finset.mem_insert_self i₀ s)
    have hbi₀_₁ : b i₀ ≤ 1 := hb₁ i₀ (Finset.mem_insert_self i₀ s)
    have hsplit : a i₀ * ∏ j ∈ s, a j - b i₀ * ∏ j ∈ s, b j =
        (a i₀ - b i₀) * (∏ j ∈ s, a j) + b i₀ * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [hsplit]
    calc
      |(a i₀ - b i₀) * ∏ j ∈ s, a j + b i₀ * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
          ≤ |(a i₀ - b i₀) * ∏ j ∈ s, a j| + |b i₀ * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| :=
        abs_add_le _ _
      _ = |a i₀ - b i₀| * (∏ j ∈ s, a j) + b i₀ * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpa₀, abs_of_nonneg hbi₀_₀]
      _ ≤ |a i₀ - b i₀| * 1 + 1 * ∑ j ∈ s, |a j - b j| := by
        refine add_le_add (mul_le_mul_of_nonneg_left hpa₁ (abs_nonneg _))
          (mul_le_mul hbi₀_₁ (ih (fun j hj ↦ ha₀ j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ ha₁ j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hb₀ j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hb₁ j (Finset.mem_insert_of_mem hj))) (abs_nonneg _) zero_le_one)
      _ = |a i₀ - b i₀| + ∑ j ∈ s, |a j - b j| := by ring

private theorem abs_gridTent_sub_le {d : ℕ} (k : Fin d → ℤ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |gridTent k x - gridTent k y| ≤ (d : ℝ) * ‖x - y‖ := by
  unfold gridTent
  calc
    |∏ i : Fin d, gridTent1D (x i - 2 * (k i : ℝ)) -
        ∏ i : Fin d, gridTent1D (y i - 2 * (k i : ℝ))|
        ≤ ∑ i : Fin d,
            |gridTent1D (x i - 2 * (k i : ℝ)) - gridTent1D (y i - 2 * (k i : ℝ))| :=
      abs_prod_sub_prod_le Finset.univ _ _
        (fun _ _ ↦ gridTent1D_nonneg _) (fun _ _ ↦ gridTent1D_le_one _)
        (fun _ _ ↦ gridTent1D_nonneg _) (fun _ _ ↦ gridTent1D_le_one _)
    _ ≤ ∑ i : Fin d, |x i - y i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := lipschitzWith_gridTent1D.dist_le_mul (x i - 2 * (k i : ℝ)) (y i - 2 * (k i : ℝ))
      simpa [Real.dist_eq, sub_sub_sub_cancel_right] using h
    _ ≤ ∑ _i : Fin d, ‖x - y‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    _ = (d : ℝ) * ‖x - y‖ := by simp

/-- General-domain adaptive damping: for any domain `X ⊆ ℝ^d` and locally Lipschitz mapping
`F : ℝ^d → ℝ^n` on `X`, there exists `ε : ℝ^d → ℝ` with `0 < ε(x) < 1` on `X` such that both `ε`
and `x ↦ ε(x) • F(x)` are globally Lipschitz on `X`. -/
theorem exists_damping_of_locallyLipschitzOn {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn X F) :
    ∃ ε : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ X, 0 < ε x ∧ ε x < 1) ∧
      (∃ L_ε : ℝ≥0, LipschitzOnWith L_ε ε X) ∧
      (∃ L_εF : ℝ≥0, LipschitzOnWith L_εF (fun x ↦ ε x • F x) X) := by
  classical
  -- Closed cubes `Q k = {x | ∀ i, |x_i - 2 k_i| ≤ 2}` containing `supp(gridTent k)` (`1/2` margin).
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {x | ∀ i : Fin d, |x i - 2 * (k i : ℝ)| ≤ 2}
  have hQ_bdd : ∀ k, Bornology.IsBounded (X ∩ Q k) := by
    intro k
    refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mpr ?_
    refine ⟨Real.sqrt (∑ i : Fin d, (2 * |(k i : ℝ)| + 2) ^ 2), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
    have hxi := hx.2 i
    have htri : |x i| ≤ 2 * |(k i : ℝ)| + 2 := by
      have h1 : |x i| ≤ |x i - 2 * (k i : ℝ)| + |2 * (k i : ℝ)| := by
        simpa using abs_add_le (x i - 2 * (k i : ℝ)) (2 * (k i : ℝ))
      rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)] at h1
      linarith
    have hpos : 0 ≤ 2 * |(k i : ℝ)| + 2 := by positivity
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hLocal : ∀ k,
      ∃ εk : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ X ∩ Q k, 0 < εk x ∧ εk x ≤ 1 / 2) ∧
        LipschitzWith 1 εk ∧
        LipschitzOnWith 1 (fun x ↦ εk x • F x) (X ∩ Q k) ∧
        (∀ x ∈ X ∩ Q k, ‖εk x • F x‖ ≤ 1) :=
    fun k ↦ exists_normalized_damping_of_isBounded (hQ_bdd k) (hF.mono Set.inter_subset_left)
  choose εk hεk_bdd hεk_lip hεkF_lip hεkF_norm using hLocal
  let ε : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ k ∈ activeGrid x, gridTent k x * εk k x
  have hε_sum_superset : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : Finset (Fin d → ℤ)),
      activeGrid x ⊆ T → ε x = ∑ k ∈ T, gridTent k x * εk k x := by
    intro x T hT
    refine Finset.sum_subset hT fun k _ hk_not ↦ ?_
    rw [gridTent_eq_zero_of_notMem_activeGrid hk_not, zero_mul]
  have hεF_sum_superset : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : Finset (Fin d → ℤ)),
      activeGrid x ⊆ T → ε x • F x = ∑ k ∈ T, gridTent k x • (εk k x • F x) := by
    intro x T hT
    rw [hε_sum_superset x T hT, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]
  have hmem_Q_of_tent_ne_zero : ∀ {x : EuclideanSpace ℝ (Fin d)} {k : Fin d → ℤ},
      gridTent k x ≠ 0 → x ∈ Q k := by
    intro x k hne i
    exact (coord_sub_le_of_gridTent_ne_zero hne i).trans (by norm_num)
  have hmem_Q_of_near : ∀ {x y : EuclideanSpace ℝ (Fin d)} {k : Fin d → ℤ},
      ‖x - y‖ < 1 / 2 → (gridTent k x ≠ 0 ∨ gridTent k y ≠ 0) → x ∈ Q k ∧ y ∈ Q k := by
    intro x y k hxy htent
    have hcoord : ∀ i : Fin d, |x i - y i| < 1 / 2 := fun i ↦ by
      have hle : |x i - y i| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      exact hle.trans_lt hxy
    rcases htent with hx_ne | hy_ne
    · refine ⟨hmem_Q_of_tent_ne_zero hx_ne, fun i ↦ ?_⟩
      have hxi := coord_sub_le_of_gridTent_ne_zero hx_ne i
      have hd := hcoord i
      have htri : |y i - 2 * (k i : ℝ)| ≤ |y i - x i| + |x i - 2 * (k i : ℝ)| := by
        simpa using abs_add_le (y i - x i) (x i - 2 * (k i : ℝ))
      rw [abs_sub_comm] at hd
      linarith
    · refine ⟨fun i ↦ ?_, hmem_Q_of_tent_ne_zero hy_ne⟩
      have hyi := coord_sub_le_of_gridTent_ne_zero hy_ne i
      have hd := hcoord i
      have htri : |x i - 2 * (k i : ℝ)| ≤ |x i - y i| + |y i - 2 * (k i : ℝ)| := by
        simpa using abs_add_le (x i - y i) (y i - 2 * (k i : ℝ))
      linarith
  have hε_bounds : ∀ x ∈ X, 0 < ε x ∧ ε x ≤ 1 / 2 := by
    intro x hx
    have hsum1 := sum_activeGrid_gridTent x
    have hexists_pos : ∃ k ∈ activeGrid x, 0 < gridTent k x := by
      by_contra hall
      push Not at hall
      have hzero : ∑ k ∈ activeGrid x, gridTent k x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ le_antisymm (hall k hk) (gridTent_nonneg k x)
      linarith
    obtain ⟨k₀, hk₀_mem, hk₀_pos⟩ := hexists_pos
    have hxQk₀ : x ∈ X ∩ Q k₀ := ⟨hx, hmem_Q_of_tent_ne_zero hk₀_pos.ne'⟩
    have hpos : 0 < ε x := by
      have hterm_pos : 0 < gridTent k₀ x * εk k₀ x :=
        mul_pos hk₀_pos (hεk_bdd k₀ x hxQk₀).1
      have hnonneg : ∀ k ∈ activeGrid x, 0 ≤ gridTent k x * εk k x := by
        intro k _
        by_cases htent : gridTent k x = 0
        · simp [htent]
        · exact mul_nonneg (gridTent_nonneg k x)
            (hεk_bdd k x ⟨hx, hmem_Q_of_tent_ne_zero htent⟩).1.le
      exact hterm_pos.trans_le (Finset.single_le_sum hnonneg hk₀_mem)
    have hle : ε x ≤ 1 / 2 := by
      calc
        ε x = ∑ k ∈ activeGrid x, gridTent k x * εk k x := rfl
        _ ≤ ∑ k ∈ activeGrid x, gridTent k x * (1 / 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases htent : gridTent k x = 0
          · simp [htent]
          · exact mul_le_mul_of_nonneg_left
              (hεk_bdd k x ⟨hx, hmem_Q_of_tent_ne_zero htent⟩).2 (gridTent_nonneg k x)
        _ = (∑ k ∈ activeGrid x, gridTent k x) * (1 / 2) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 2 := by rw [hsum1, one_mul]
    exact ⟨hpos, hle⟩
  have hεF_global_norm : ∀ x ∈ X, ‖ε x • F x‖ ≤ 1 := by
    intro x hx
    rw [hεF_sum_superset x (activeGrid x) Set.Subset.rfl]
    calc
      ‖∑ k ∈ activeGrid x, gridTent k x • (εk k x • F x)‖
          ≤ ∑ k ∈ activeGrid x, ‖gridTent k x • (εk k x • F x)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ activeGrid x, gridTent k x * 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases htent : gridTent k x = 0
        · simp [htent]
        · rw [norm_smul, Real.norm_of_nonneg (gridTent_nonneg k x)]
          exact mul_le_mul_of_nonneg_left
            (hεkF_norm k x ⟨hx, hmem_Q_of_tent_ne_zero htent⟩) (gridTent_nonneg k x)
      _ = 1 := by simp [sum_activeGrid_gridTent]
  let K_lip : ℝ := 4 + 1 + 2 * (2 ^ d : ℝ) * (d : ℝ)
  have hK_nonneg : 0 ≤ K_lip := by positivity
  refine ⟨ε, fun x hx ↦ ⟨(hε_bounds x hx).1, by linarith [(hε_bounds x hx).2]⟩,
    ⟨Real.toNNReal K_lip, ?_⟩, ⟨Real.toNNReal K_lip, ?_⟩⟩
  · -- Global Lipschitzness of `ε` on `X`
    refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    by_cases hxy : 1 / 2 ≤ ‖x - y‖
    · have h1 : |ε x| ≤ 1 := by
        rw [abs_of_pos (hε_bounds x hx).1]
        linarith [(hε_bounds x hx).2]
      have h2 : |ε y| ≤ 1 := by
        rw [abs_of_pos (hε_bounds y hy).1]
        linarith [(hε_bounds y hy).2]
      calc
        |ε x - ε y| ≤ |ε x| + |ε y| := abs_sub _ _
        _ ≤ 2 := by linarith
        _ ≤ 4 * ‖x - y‖ := by linarith
        _ ≤ K_lip * ‖x - y‖ := by
          dsimp [K_lip]
          have hd_nonneg : 0 ≤ 1 + 2 * (2 ^ d : ℝ) * (d : ℝ) := by positivity
          gcongr
          linarith
    · push Not at hxy
      let T := activeGrid x ∪ activeGrid y
      have hT_card : (T.card : ℝ) ≤ 2 * (2 ^ d : ℝ) := by
        have hnat : T.card ≤ 2 ^ d + 2 ^ d :=
          (Finset.card_union_le _ _).trans
            (add_le_add (card_activeGrid_le x) (card_activeGrid_le y))
        have hcast : (T.card : ℝ) ≤ (2 ^ d : ℝ) + (2 ^ d : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hε_sum_superset x T Finset.subset_union_left,
        hε_sum_superset y T Finset.subset_union_right, ← Finset.sum_sub_distrib]
      have hsplit : ∀ k, gridTent k x * εk k x - gridTent k y * εk k y =
          gridTent k x * (εk k x - εk k y) + (gridTent k x - gridTent k y) * εk k y := by
        intro k; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsum1 : |∑ k ∈ T, gridTent k x * (εk k x - εk k y)| ≤ ‖x - y‖ := by
        calc
          |∑ k ∈ T, gridTent k x * (εk k x - εk k y)|
              ≤ ∑ k ∈ T, |gridTent k x * (εk k x - εk k y)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ T, gridTent k x * ‖x - y‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (gridTent_nonneg k x)]
            refine mul_le_mul_of_nonneg_left ?_ (gridTent_nonneg k x)
            simpa [Real.dist_eq, dist_eq_norm] using (hεk_lip k).dist_le_mul x y
          _ = (∑ k ∈ T, gridTent k x) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
          _ = 1 * ‖x - y‖ := by
            have hT_tent : ∑ k ∈ T, gridTent k x = ∑ k ∈ activeGrid x, gridTent k x :=
              (Finset.sum_subset Finset.subset_union_left fun k _ hk_not ↦
                gridTent_eq_zero_of_notMem_activeGrid hk_not).symm
            rw [hT_tent, sum_activeGrid_gridTent]
          _ = ‖x - y‖ := one_mul _
      have hsum2 : |∑ k ∈ T, (gridTent k x - gridTent k y) * εk k y| ≤
          (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by
        calc
          |∑ k ∈ T, (gridTent k x - gridTent k y) * εk k y|
              ≤ ∑ k ∈ T, |(gridTent k x - gridTent k y) * εk k y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ T, (d : ℝ) * ‖x - y‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hboth0 : gridTent k x = 0 ∧ gridTent k y = 0
            · rw [hboth0.1, hboth0.2, sub_self, zero_mul, abs_zero]
              positivity
            · have hor : gridTent k x ≠ 0 ∨ gridTent k y ≠ 0 := by tauto
              have hyQ : y ∈ X ∩ Q k := ⟨hy, (hmem_Q_of_near hxy hor).2⟩
              have hεky : |εk k y| ≤ 1 := by
                rw [abs_of_pos (hεk_bdd k y hyQ).1]
                linarith [(hεk_bdd k y hyQ).2]
              rw [abs_mul]
              calc
                |gridTent k x - gridTent k y| * |εk k y|
                    ≤ ((d : ℝ) * ‖x - y‖) * 1 :=
                  mul_le_mul (abs_gridTent_sub_le k x y) hεky (abs_nonneg _) (by positivity)
                _ = (d : ℝ) * ‖x - y‖ := mul_one _
          _ = (T.card : ℝ) * ((d : ℝ) * ‖x - y‖) := by simp
          _ ≤ (2 * (2 ^ d : ℝ)) * ((d : ℝ) * ‖x - y‖) := by gcongr
          _ = (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by ring
      calc
        |∑ k ∈ T, gridTent k x * (εk k x - εk k y) +
            ∑ k ∈ T, (gridTent k x - gridTent k y) * εk k y|
            ≤ |∑ k ∈ T, gridTent k x * (εk k x - εk k y)| +
              |∑ k ∈ T, (gridTent k x - gridTent k y) * εk k y| := abs_add_le _ _
        _ ≤ ‖x - y‖ + (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := add_le_add hsum1 hsum2
        _ = (1 + 2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by ring
        _ ≤ K_lip * ‖x - y‖ := by
          dsimp [K_lip]
          gcongr
          linarith
  · -- Global Lipschitzness of `x ↦ ε x • F x` on `X`
    refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hxy : 1 / 2 ≤ ‖x - y‖
    · calc
        ‖ε x • F x - ε y • F y‖ ≤ ‖ε x • F x‖ + ‖ε y • F y‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hεF_global_norm x hx) (hεF_global_norm y hy)
        _ ≤ 4 * ‖x - y‖ := by linarith
        _ ≤ K_lip * ‖x - y‖ := by
          dsimp [K_lip]
          have hd_nonneg : 0 ≤ 1 + 2 * (2 ^ d : ℝ) * (d : ℝ) := by positivity
          gcongr
          linarith
    · push Not at hxy
      let T := activeGrid x ∪ activeGrid y
      have hT_card : (T.card : ℝ) ≤ 2 * (2 ^ d : ℝ) := by
        have hnat : T.card ≤ 2 ^ d + 2 ^ d :=
          (Finset.card_union_le _ _).trans
            (add_le_add (card_activeGrid_le x) (card_activeGrid_le y))
        have hcast : (T.card : ℝ) ≤ (2 ^ d : ℝ) + (2 ^ d : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hεF_sum_superset x T Finset.subset_union_left,
        hεF_sum_superset y T Finset.subset_union_right, ← Finset.sum_sub_distrib]
      have hsplit : ∀ k, gridTent k x • (εk k x • F x) - gridTent k y • (εk k y • F y) =
          gridTent k x • (εk k x • F x - εk k y • F y) +
          (gridTent k x - gridTent k y) • (εk k y • F y) := by
        intro k
        rw [smul_sub, sub_smul]
        abel
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsum1 : ‖∑ k ∈ T, gridTent k x • (εk k x • F x - εk k y • F y)‖ ≤ ‖x - y‖ := by
        calc
          ‖∑ k ∈ T, gridTent k x • (εk k x • F x - εk k y • F y)‖
              ≤ ∑ k ∈ T, ‖gridTent k x • (εk k x • F x - εk k y • F y)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ T, gridTent k x * ‖x - y‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases htent : gridTent k x = 0
            · simp [htent]
            · have hbothQ := hmem_Q_of_near hxy (Or.inl htent)
              rw [norm_smul, Real.norm_of_nonneg (gridTent_nonneg k x)]
              refine mul_le_mul_of_nonneg_left ?_ (gridTent_nonneg k x)
              simpa [dist_eq_norm] using
                (hεkF_lip k).dist_le_mul x ⟨hx, hbothQ.1⟩ y ⟨hy, hbothQ.2⟩
          _ = (∑ k ∈ T, gridTent k x) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
          _ = 1 * ‖x - y‖ := by
            have hT_tent : ∑ k ∈ T, gridTent k x = ∑ k ∈ activeGrid x, gridTent k x :=
              (Finset.sum_subset Finset.subset_union_left fun k _ hk_not ↦
                gridTent_eq_zero_of_notMem_activeGrid hk_not).symm
            rw [hT_tent, sum_activeGrid_gridTent]
          _ = ‖x - y‖ := one_mul _
      have hsum2 : ‖∑ k ∈ T, (gridTent k x - gridTent k y) • (εk k y • F y)‖ ≤
          (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by
        calc
          ‖∑ k ∈ T, (gridTent k x - gridTent k y) • (εk k y • F y)‖
              ≤ ∑ k ∈ T, ‖(gridTent k x - gridTent k y) • (εk k y • F y)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ T, (d : ℝ) * ‖x - y‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hboth0 : gridTent k x = 0 ∧ gridTent k y = 0
            · rw [hboth0.1, hboth0.2, sub_self, zero_smul, norm_zero]
              positivity
            · have hor : gridTent k x ≠ 0 ∨ gridTent k y ≠ 0 := by tauto
              have hyQ : y ∈ X ∩ Q k := ⟨hy, (hmem_Q_of_near hxy hor).2⟩
              rw [norm_smul, Real.norm_eq_abs]
              calc
                |gridTent k x - gridTent k y| * ‖εk k y • F y‖
                    ≤ ((d : ℝ) * ‖x - y‖) * 1 :=
                  mul_le_mul (abs_gridTent_sub_le k x y) (hεkF_norm k y hyQ)
                    (norm_nonneg _) (by positivity)
                _ = (d : ℝ) * ‖x - y‖ := mul_one _
          _ = (T.card : ℝ) * ((d : ℝ) * ‖x - y‖) := by simp
          _ ≤ (2 * (2 ^ d : ℝ)) * ((d : ℝ) * ‖x - y‖) := by gcongr
          _ = (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by ring
      calc
        ‖∑ k ∈ T, gridTent k x • (εk k x • F x - εk k y • F y) +
            ∑ k ∈ T, (gridTent k x - gridTent k y) • (εk k y • F y)‖
            ≤ ‖∑ k ∈ T, gridTent k x • (εk k x • F x - εk k y • F y)‖ +
              ‖∑ k ∈ T, (gridTent k x - gridTent k y) • (εk k y • F y)‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + (2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := add_le_add hsum1 hsum2
        _ = (1 + 2 * (2 ^ d : ℝ) * (d : ℝ)) * ‖x - y‖ := by ring
        _ ≤ K_lip * ‖x - y‖ := by
          dsimp [K_lip]
          gcongr
          linarith

/-- Scalar `ℝ`-valued adaptive damping: for any `X ⊆ ℝ^d` and locally Lipschitz `F : ℝ^d → ℝ` on
`X`, there exists `ε : ℝ^d → ℝ` with `0 < ε(x) < 1` on `X` such that both `ε` and
`x ↦ ε(x) * F(x)` are globally Lipschitz on `X`. -/
theorem exists_damping_real_of_locallyLipschitzOn {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LocallyLipschitzOn X F) :
    ∃ ε : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ X, 0 < ε x ∧ ε x < 1) ∧
      (∃ L_ε : ℝ≥0, LipschitzOnWith L_ε ε X) ∧
      (∃ L_εF : ℝ≥0, LipschitzOnWith L_εF (fun x ↦ ε x * F x) X) := by
  let e := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hF_vec : LocallyLipschitzOn X (fun x ↦ e (fun _ ↦ F x)) := by
    rw [locallyLipschitzOn_iff_forall_ball] at hF ⊢
    intro x hx
    obtain ⟨δ, hδ, L, hL⟩ := hF x hx
    refine ⟨δ, hδ, L, lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ ?_⟩
    have huv := lipschitzOnWith_iff_norm_sub_le.mp hL u hu v hv
    simpa [e, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using huv
  obtain ⟨ε, hε_bdd, hε_lip, ⟨L_εF, hεF_lip⟩⟩ := exists_damping_of_locallyLipschitzOn hF_vec
  refine ⟨ε, hε_bdd, hε_lip, ⟨L_εF, ?_⟩⟩
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hvec := lipschitzOnWith_iff_norm_sub_le.mp hεF_lip x₁ hx₁ x₂ hx₂
  simpa [e, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hvec

/-! ### 4. Theorem 2.4 (`thm:lip`): Sufficiency of Locally Lipschitz Expressivity -/

/-- Dynamic-interpolation implicit operator `G(y, x) = F(x) + (1 - ε(x))(y - F(x))`. -/
def adaptiveImplicitOp {d n : ℕ}
    (ε : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  F x + (1 - ε x) • (y - F x)

theorem adaptiveImplicitOp_eq_combo {d n : ℕ}
    (ε : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveImplicitOp ε F y x = (1 - ε x) • y + ε x • F x := by
  simp only [adaptiveImplicitOp, smul_sub, sub_smul, one_smul]
  abel

/-- Sufficiency of regular implicit expressivity: every locally Lipschitz mapping `F : ℝ^d → ℝ^n`
on an arbitrary domain `X ⊆ ℝ^d` is the unique equilibrium map of a regular implicit operator `G`,
and Picard iterates `implicitIterate G y₀ x` converge globally to `F x` for all `x ∈ X` and
`y₀ ∈ ℝ^n`. -/
theorem exists_isRegularImplicitOp_of_locallyLipschitzOn {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn X F) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
      IsRegularImplicitOp X G ∧
      (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin n), G y x = y ↔ y = F x) ∧
      (∀ x ∈ X, ∀ y₀ : EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (implicitIterate G y₀ x) Filter.atTop (nhds (F x))) := by
  obtain ⟨ε, hε_bdd, ⟨L_ε, hε_lip⟩, ⟨L_εF, hεF_lip⟩⟩ := exists_damping_of_locallyLipschitzOn hF
  let G := adaptiveImplicitOp ε F
  have hReg : IsRegularImplicitOp X G := by
    refine ⟨⟨L_εF, L_ε, fun y ↦ ?_⟩,
      ⟨fun x ↦ 1 - ε x, continuousOn_const.sub hε_lip.continuousOn,
        fun x hx ↦ ⟨by linarith [(hε_bdd x hx).2], by linarith [(hε_bdd x hx).1]⟩,
        fun x hx y₁ y₂ ↦ ?_⟩⟩
    · refine lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      have hdiff : G y x₁ - G y x₂ =
          (ε x₂ - ε x₁) • y + (ε x₁ • F x₁ - ε x₂ • F x₂) := by
        simp only [G, adaptiveImplicitOp_eq_combo, sub_smul, one_smul]
        abel
      rw [hdiff]
      have h1 : |ε x₂ - ε x₁| ≤ (L_ε : ℝ) * ‖x₁ - x₂‖ := by
        rw [abs_sub_comm]
        simpa [Real.norm_eq_abs] using lipschitzOnWith_iff_norm_sub_le.mp hε_lip x₁ hx₁ x₂ hx₂
      have h2 : ‖ε x₁ • F x₁ - ε x₂ • F x₂‖ ≤ (L_εF : ℝ) * ‖x₁ - x₂‖ :=
        lipschitzOnWith_iff_norm_sub_le.mp hεF_lip x₁ hx₁ x₂ hx₂
      calc
        ‖(ε x₂ - ε x₁) • y + (ε x₁ • F x₁ - ε x₂ • F x₂)‖
            ≤ ‖(ε x₂ - ε x₁) • y‖ + ‖ε x₁ • F x₁ - ε x₂ • F x₂‖ := norm_add_le _ _
        _ = |ε x₂ - ε x₁| * ‖y‖ + ‖ε x₁ • F x₁ - ε x₂ • F x₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ((L_ε : ℝ) * ‖x₁ - x₂‖) * ‖y‖ + (L_εF : ℝ) * ‖x₁ - x₂‖ := by
          gcongr
        _ = ((L_εF + L_ε * ‖y‖₊ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
          push_cast
          ring
    · have hsub : G y₁ x - G y₂ x = (1 - ε x) • (y₁ - y₂) := by
        simp only [G, adaptiveImplicitOp, add_sub_add_left_eq_sub, ← smul_sub,
          sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [(hε_bdd x hx).2])]
  have hFix : ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin n), G y x = y ↔ y = F x := by
    intro x hx y
    constructor
    · intro hGy
      have h0 : ε x • (y - F x) = 0 := by
        have hcalc : G y x - y = -(ε x • (y - F x)) := by
          simp only [G, adaptiveImplicitOp, sub_smul, one_smul]
          abel
        have : -(ε x • (y - F x)) = 0 := by rw [← hcalc, hGy, sub_self]
        exact neg_eq_zero.mp this
      rcases smul_eq_zero.mp h0 with hε0 | hyF
      · exfalso; exact (hε_bdd x hx).1.ne' hε0
      · exact sub_eq_zero.mp hyF
    · rintro rfl
      simp [G, adaptiveImplicitOp]
  refine ⟨G, hReg, hFix, fun x hx y₀ ↦ ?_⟩
  have hfp : F x = implicitFixedPoint hReg x :=
    eq_implicitFixedPoint_of_fixedPt hReg hx ((hFix x hx (F x)).mpr rfl)
  rw [hfp]
  exact tendsto_implicitIterate_implicitFixedPoint hReg hx y₀

/-! ### 5. Intended-Domain Unbounded Singular Witness (`1 / x` on `ℝ \ {0}`) -/

/-- Unbounded punctured line domain `X = {x ∈ ℝ¹ | x₀ ≠ 0}`. -/
def puncturedLineDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ≠ 0}

/-- Reciprocal mapping `F(x) = 1 / x₀` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def invEuclideanMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (x 0)⁻¹)

/-- `puncturedLineDomain` is unbounded in `ℝ¹`. -/
theorem not_isBounded_puncturedLineDomain : ¬ Bornology.IsBounded puncturedLineDomain := by
  intro hbdd
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
  let x : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ max R 0 + 1)
  have hx : x ∈ puncturedLineDomain := by
    have : 0 < max R 0 + 1 := by positivity
    simpa [puncturedLineDomain, x, EuclideanSpace.equiv] using this.ne'
  have hx_ball := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
  have hnorm : ‖x‖ = max R 0 + 1 := by
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    simp [x, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]
  linarith [le_max_left R 0]

/-- `invEuclideanMap` is *not* globally Lipschitz on `puncturedLineDomain`. -/
theorem not_exists_lipschitzOnWith_invEuclideanMap :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L invEuclideanMap puncturedLineDomain := by
  rintro ⟨L, hL⟩
  refine not_exists_lipschitzOnWith_inv_Ioc ⟨L, hL.mono fun x hx ↦ ?_⟩
  exact hx.1.ne'

/-- `invEuclideanMap` *is* locally Lipschitz on `puncturedLineDomain`. -/
theorem locallyLipschitzOn_invEuclideanMap :
    LocallyLipschitzOn puncturedLineDomain invEuclideanMap := by
  rw [locallyLipschitzOn_iff_forall_ball]
  intro x hx
  have hx0_pos : 0 < |x 0| := abs_pos.mpr hx
  let δ := |x 0| / 2
  let K : ℝ := 4 / |x 0| ^ 2
  refine ⟨δ, half_pos hx0_pos, Real.toNNReal K, ?_⟩
  refine LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_
  have hu_abs : |x 0| / 2 ≤ |u 0| := by
    have hd : |u 0 - x 0| < |x 0| / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, δ]
        using hu.2
    have htri : |x 0| ≤ |x 0 - u 0| + |u 0| := by
      simpa using abs_add_le (x 0 - u 0) (u 0)
    rw [abs_sub_comm] at htri
    linarith
  have hv_abs : |x 0| / 2 ≤ |v 0| := by
    have hd : |v 0 - x 0| < |x 0| / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, δ]
        using hv.2
    have htri : |x 0| ≤ |x 0 - v 0| + |v 0| := by
      simpa using abs_add_le (x 0 - v 0) (v 0)
    rw [abs_sub_comm] at htri
    linarith
  have hu_nz : u 0 ≠ 0 := hu.1
  have hv_nz : v 0 ≠ 0 := hv.1
  rw [dist_eq_norm, dist_eq_norm]
  have hnorm_uv : ‖u - v‖ = |u 0 - v 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hnorm_F : ‖invEuclideanMap u - invEuclideanMap v‖ = |(u 0)⁻¹ - (v 0)⁻¹| := by
    simp [invEuclideanMap, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm_F, hnorm_uv]
  have hdiff : |(u 0)⁻¹ - (v 0)⁻¹| = |u 0 - v 0| / (|u 0| * |v 0|) := by
    have hfrac : (u 0)⁻¹ - (v 0)⁻¹ = -(u 0 - v 0) / (u 0 * v 0) := by
      field_simp [hu_nz, hv_nz]
      ring
    rw [hfrac, abs_div, abs_neg, abs_mul]
  rw [hdiff]
  have hprod : |x 0| ^ 2 / 4 ≤ |u 0| * |v 0| := by nlinarith
  calc
    |u 0 - v 0| / (|u 0| * |v 0|)
        ≤ |u 0 - v 0| / (|x 0| ^ 2 / 4) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    _ = K * |u 0 - v 0| := by
      dsimp [K]
      field_simp [hx0_pos.ne']

/-- The singular set of `1 / x` on `ℝ \ {0}` is `{0}`. -/
theorem singularSet_invEuclideanMap :
    singularSet puncturedLineDomain invEuclideanMap = {0} := by
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne0
    have hz_in : z ∈ puncturedLineDomain := by
      intro hz0
      apply hne0
      ext i
      fin_cases i
      simpa using hz0
    exact (singularSet_subset_diff locallyLipschitzOn_invEuclideanMap hz).2 hz_in
  · rintro rfl
    change (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure puncturedLineDomain ∧ _
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro r hr
      let w : EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r / 2)
      refine ⟨w, ?_, ?_⟩
      · simp [puncturedLineDomain, w, hr.ne']
      · rw [dist_zero_left]
        have hnorm : ‖w‖ = r / 2 := by
          simp [w, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
        linarith
    · rintro ⟨δ, hδ, L, hL⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (max ((L : ℝ) + 1) (δ⁻¹ + 1))
      have hm_pos : (0 : ℝ) < m + 2 := by positivity
      have hm_gt_inv : δ⁻¹ < (m : ℝ) + 2 := by
        have := le_max_right ((L : ℝ) + 1) (δ⁻¹ + 1)
        linarith
      have h1_lt_δ : ((m : ℝ) + 2)⁻¹ < δ := (inv_lt_comm₀ hδ hm_pos).mp hm_gt_inv
      let x₁ : EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ((m : ℝ) + 2)⁻¹)
      let x₂ : EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (2 * ((m : ℝ) + 2))⁻¹)
      have hx₁ : x₁ ∈ puncturedLineDomain ∩ Metric.ball 0 δ := by
        refine ⟨by simp [puncturedLineDomain, x₁, hm_pos.ne'], ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        simpa [x₁, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_pos hm_pos] using h1_lt_δ
      have hx₂ : x₂ ∈ puncturedLineDomain ∩ Metric.ball 0 δ := by
        refine ⟨by simp [puncturedLineDomain, x₂, hm_pos.ne'], ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h2_lt : (2 * ((m : ℝ) + 2))⁻¹ < ((m : ℝ) + 2)⁻¹ :=
          inv_strictAnti₀ hm_pos (by linarith)
        have hx₂_norm : ‖x₂‖ = (2 * ((m : ℝ) + 2))⁻¹ := by
          simp [x₂, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_pos hm_pos]
        rw [hx₂_norm]
        exact h2_lt.trans h1_lt_δ
      have hineq := lipschitzOnWith_iff_norm_sub_le.mp hL x₁ hx₁ x₂ hx₂
      have hcoord : |(x₁ 0)⁻¹ - (x₂ 0)⁻¹| ≤ (L : ℝ) * |x₁ 0 - x₂ 0| := by
        simpa [invEuclideanMap, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hineq
      have hx₁0 : x₁ 0 = ((m : ℝ) + 2)⁻¹ := by simp [x₁]
      have hx₂0 : x₂ 0 = (2 * ((m : ℝ) + 2))⁻¹ := by simp [x₂]
      rw [hx₁0, hx₂0, inv_inv, inv_inv] at hcoord
      have hleft : |((m : ℝ) + 2) - 2 * ((m : ℝ) + 2)| = (m : ℝ) + 2 := by
        rw [show ((m : ℝ) + 2) - 2 * ((m : ℝ) + 2) = -((m : ℝ) + 2) by ring, abs_neg,
          abs_of_pos hm_pos]
      have hright : |((m : ℝ) + 2)⁻¹ - (2 * ((m : ℝ) + 2))⁻¹| = (2 * ((m : ℝ) + 2))⁻¹ := by
        have hdiff : ((m : ℝ) + 2)⁻¹ - (2 * ((m : ℝ) + 2))⁻¹ = (2 * ((m : ℝ) + 2))⁻¹ := by
          field_simp [hm_pos.ne']
          ring
        rw [hdiff, abs_of_pos (by positivity)]
      rw [hleft, hright] at hcoord
      have hmul : 2 * ((m : ℝ) + 2) ^ 2 ≤ (L : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hcoord (by positivity : 0 ≤ 2 * ((m : ℝ) + 2))
        have hcancel : (L : ℝ) * (2 * ((m : ℝ) + 2))⁻¹ * (2 * ((m : ℝ) + 2)) = (L : ℝ) := by
          field_simp [hm_pos.ne']
        nlinarith
      have hm_lt_L : (L : ℝ) < m := by
        have := le_max_left ((L : ℝ) + 1) (δ⁻¹ + 1)
        linarith
      nlinarith

/-- Realization of the unbounded singular target `F(x) = 1 / x` over `ℝ \ {0}` as the unique
equilibrium map of a regular implicit operator with globally convergent Picard iterates. -/
theorem exists_isRegularImplicitOp_invEuclideanMap :
    ∃ G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsRegularImplicitOp puncturedLineDomain G ∧
      (∀ x ∈ puncturedLineDomain, ∀ y, G y x = y ↔ y = invEuclideanMap x) ∧
      (∀ x ∈ puncturedLineDomain, ∀ y₀,
        Filter.Tendsto (implicitIterate G y₀ x) Filter.atTop (nhds (invEuclideanMap x))) :=
  exists_isRegularImplicitOp_of_locallyLipschitzOn locallyLipschitzOn_invEuclideanMap

end Papers.arxiv_2510_03638
