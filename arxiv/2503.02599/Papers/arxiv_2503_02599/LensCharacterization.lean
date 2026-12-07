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

import PaperLib.Geometry.Symmetrization.Basic
import PaperLib.Geometry.Symmetrization.Nikodym
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lens Characterization of Midpoints of Cute Pairs

Formalizes Lemma 8 (`lem:av-is-lens`), Lemma 9 (`lem:average-cap`), and Corollary 10
(`cor:both-are-lens`) of Artstein-Avidan, Chor, and Florentin, *Isometries of the class of
ball-bodies* (`arXiv:2503.02599`), proved under standard Lean axioms:

- **Lemma 8** (`IsSnCute.isLens_avg_of_dist_ge_four`): if $(K_0, K_1)$ is an
  $\mathcal{S}_n$-cute pair at Hausdorff distance $\delta(K_0, K_1) \ge 4$, then its Minkowski
  midpoint $\frac{1}{2}(K_0 + K_1)$ is a lens.
- **Lemma 9** (`exists_translate_cap_subset_frontier`): if $B_2^n$ is a supporting ball of
  $M = \frac{1}{2}(K_0 + K_1)$ and $A \subseteq \partial M$ is a spherically convex subset of
  $\partial B_2^n$, then some $x_0 \in \mathbb{R}^n$ satisfies $A + x_0 \subseteq \partial K_0$
  and $A - x_0 \subseteq \partial K_1$.
- **Corollary 10** (`exists_translate_eq_of_avg_isLens`, repaired for $n \neq 1$): if $n \neq 1$
  and $M = \frac{1}{2}(K_0 + K_1)$ is a lens, then $K_0 = M + x_0$ and $K_1 = M - x_0$ for some
  $x_0 \in \mathbb{R}^n$.

## Main declarations

- `Papers.«arxiv-2503.02599».IsSnCute.isLens_avg_of_dist_ge_four`: Lemma 8 (`lem:av-is-lens`).
- `Papers.«arxiv-2503.02599».IsSupportingUnitBall`: predicate asserting $B_2^n$ is a supporting
  ball of $M \in \mathcal{S}_n$.
- `Papers.«arxiv-2503.02599».IsSphericallyConvex`: cone-convexity predicate on subsets of
  $\partial B_2^n$.
- `Papers.«arxiv-2503.02599».exists_translate_cap_subset_frontier`: Lemma 9
  (`lem:average-cap`).
- `Papers.«arxiv-2503.02599».exists_translate_eq_of_avg_isLens`: Corollary 10
  (`cor:both-are-lens`, for $n \neq 1$).

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Lemma 8 (`\label{lem:av-is-lens}`, lines 253–284): `IsSnCute.isLens_avg_of_dist_ge_four`
  - Lemma 9 (`\label{lem:average-cap}`, lines 288–310): `IsSupportingUnitBall`,
    `IsSphericallyConvex`, `exists_translate_cap_subset_frontier`
  - Corollary 10 (`\label{cor:both-are-lens}`, lines 312–340):
    `exists_translate_eq_of_avg_isLens`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### Private Euclidean and support-function helpers -/

private lemma nontrivial_eucl_of_pos {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Eucl n) := by
  refine ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩
  have h1 : ‖(0 : Eucl n)‖ = ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ :=
    congr_arg norm h
  simp at h1

private lemma sphere_nonempty_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (Metric.sphere (0 : Eucl n) 1).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

private lemma pos_of_pos_dist {n : ℕ} {K₀ K₁ : BallBody n} (hd : 0 < dist K₀ K₁) :
    1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hEq : K₀ = K₁ := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      obtain ⟨a, ha⟩ := K₀.1.nonempty
      obtain ⟨b, hb⟩ := K₁.1.nonempty
      rw [Subsingleton.elim a 0] at ha
      rw [Subsingleton.elim b 0] at hb
      exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
    subst hEq
    simp at hd
  · exact hn

private lemma innerSupportFun_avg {n : ℕ} (K₀ K₁ : BallBody n) (u : Eucl n) :
    (BallBody.avg K₀ K₁).1.innerSupportFun u =
      (1 / 2 : ℝ) * K₀.1.innerSupportFun u + (1 / 2 : ℝ) * K₁.1.innerSupportFun u := by
  rw [BallBody.coe_avg, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
    ← K₀.1.innerSupportFun_eq_supportFun_toDual, ← K₁.1.innerSupportFun_eq_supportFun_toDual]

private lemma eq_of_forall_unit_innerSupportFun_eq {n : ℕ} {A B : BallBody n}
    (h : ∀ u : Eucl n, ‖u‖ = 1 → A.1.innerSupportFun u = B.1.innerSupportFun u) :
    A = B := by
  apply Subtype.ext
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  by_cases hf : f = 0
  · simp [hf]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : Eucl n := ‖f‖⁻¹ • ((InnerProductSpace.toDual ℝ (Eucl n)).symm f)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hfnorm.ne']
    have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ (Eucl n) u := by
      rw [← (InnerProductSpace.toDual ℝ (Eucl n)).apply_symm_apply f]
      change InnerProductSpace.toDual ℝ (Eucl n)
        ((InnerProductSpace.toDual ℝ (Eucl n)).symm f) = _
      simp [u, smul_smul, mul_inv_cancel₀ hfnorm.ne']
    rw [hf_eq, A.1.supportFun_smul_of_nonneg _ hfnorm.le,
      B.1.supportFun_smul_of_nonneg _ hfnorm.le,
      ← A.1.innerSupportFun_eq_supportFun_toDual,
      ← B.1.innerSupportFun_eq_supportFun_toDual, h u hu]

private lemma avg_translate {n : ℕ} (K₀ K₁ : BallBody n) (c : Eucl n) :
    BallBody.avg (K₀.translate c) (K₁.translate c) = (BallBody.avg K₀ K₁).translate c := by
  refine eq_of_forall_unit_innerSupportFun_eq fun u _ ↦ ?_
  rw [innerSupportFun_avg, BallBody.innerSupportFun_translate,
    BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate,
    innerSupportFun_avg]
  ring

private lemma dist_le_one_of_mem_cDual {n : ℕ} {K : BallBody n} {c x : Eucl n}
    (hc : c ∈ K.cDual.1) (hx : x ∈ K.1) : dist x c ≤ 1 := by
  have hc' : c ∈ cDualSet (K.1 : Set (Eucl n)) := by
    simpa only [BallBody.coe_cDual] using (show c ∈ (K.cDual.1 : Set (Eucl n)) from hc)
  exact mem_cDualSet.mp hc' x hx

/-! ### Lemma 8: Midpoint of a far $\mathcal{S}_n$-cute pair is a lens -/

private lemma dist_eq_max_of_isMaxOn_sphere {n : ℕ} (hn : 1 ≤ n) (K₀ K₁ : BallBody n)
    {u w : Eucl n} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hmax₀ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      K₁.1.innerSupportFun θ - K₀.1.innerSupportFun θ ≤
        K₁.1.innerSupportFun u - K₀.1.innerSupportFun u)
    (hmax₁ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      K₀.1.innerSupportFun θ - K₁.1.innerSupportFun θ ≤
        K₀.1.innerSupportFun w - K₁.1.innerSupportFun w) :
    dist K₀ K₁ =
      max (K₁.1.innerSupportFun u - K₀.1.innerSupportFun u)
        (K₀.1.innerSupportFun w - K₁.1.innerSupportFun w) := by
  have : Nontrivial (Eucl n) := nontrivial_eucl_of_pos hn
  set S : Set (Eucl n) := Metric.sphere (0 : Eucl n) 1
  set f : Eucl n → ℝ := fun θ ↦ |K₀.1.innerSupportFun θ - K₁.1.innerSupportFun θ|
  have hS_ne : S.Nonempty := sphere_nonempty_of_pos hn
  have hf_comp : IsCompact (f '' S) :=
    (isCompact_sphere (0 : Eucl n) 1).image
      ((K₀.1.continuous_innerSupportFun.sub K₁.1.continuous_innerSupportFun).abs)
  change dist K₀.1 K₁.1 = _
  rw [ConvexBody.dist_eq_sSup_sphere_abs_innerSupportFun_sub]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image f) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_norm : ‖θ‖ = 1 := by simpa [S] using hθ
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [hmax₀ θ hθ_norm, le_max_left
        (K₁.1.innerSupportFun u - K₀.1.innerSupportFun u)
        (K₀.1.innerSupportFun w - K₁.1.innerSupportFun w)]
    · linarith [hmax₁ θ hθ_norm, le_max_right
        (K₁.1.innerSupportFun u - K₀.1.innerSupportFun u)
        (K₀.1.innerSupportFun w - K₁.1.innerSupportFun w)]
  · refine max_le ?_ ?_
    · have huS : u ∈ S := by simp [S, hu]
      calc K₁.1.innerSupportFun u - K₀.1.innerSupportFun u
        _ ≤ |K₀.1.innerSupportFun u - K₁.1.innerSupportFun u| := by
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ sSup (f '' S) := le_csSup hf_comp.bddAbove ⟨u, huS, rfl⟩
    · have hwS : w ∈ S := by simp [S, hw]
      calc K₀.1.innerSupportFun w - K₁.1.innerSupportFun w
        _ ≤ |K₀.1.innerSupportFun w - K₁.1.innerSupportFun w| := le_abs_self _
        _ ≤ sSup (f '' S) := le_csSup hf_comp.bddAbove ⟨w, hwS, rfl⟩

private lemma pos_of_isMaxOn_sphere_sub {n : ℕ} (hn : 1 ≤ n) {A B : BallBody n}
    {u w : Eucl n} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hmax₀ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      B.1.innerSupportFun θ - A.1.innerSupportFun θ ≤
        B.1.innerSupportFun u - A.1.innerSupportFun u)
    (hmax₁ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      A.1.innerSupportFun θ - B.1.innerSupportFun θ ≤
        A.1.innerSupportFun w - B.1.innerSupportFun w)
    (hd : 2 < dist A B) :
    0 < B.1.innerSupportFun u - A.1.innerSupportFun u := by
  by_contra! hle
  obtain ⟨c, hc⟩ := A.cDual.1.nonempty
  obtain ⟨p, hp⟩ := B.1.nonempty
  have hA_upper : ∀ θ : Eucl n, ‖θ‖ = 1 → A.1.innerSupportFun θ ≤ inner ℝ c θ + 1 := by
    intro θ hθ
    refine A.1.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hdist : dist x c ≤ 1 := dist_le_one_of_mem_cDual hc hx
    have hnorm : ‖x - c‖ ≤ 1 := by rwa [dist_eq_norm] at hdist
    calc inner ℝ x θ = inner ℝ c θ + inner ℝ (x - c) θ := by rw [← inner_add_left]; simp
      _ ≤ inner ℝ c θ + ‖x - c‖ * ‖θ‖ := by linarith [real_inner_le_norm (x - c) θ]
      _ = inner ℝ c θ + ‖x - c‖ := by rw [hθ, mul_one]
      _ ≤ inner ℝ c θ + 1 := by linarith
  have hpc : ‖p - c‖ ≤ 1 := by
    by_cases h0 : p - c = 0
    · simp [h0]
    · have hpos : 0 < ‖p - c‖ := norm_pos_iff.mpr h0
      set θ₀ : Eucl n := ‖p - c‖⁻¹ • (p - c)
      have hθ₀ : ‖θ₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hp_le : inner ℝ p θ₀ ≤ B.1.innerSupportFun θ₀ := B.1.inner_le_innerSupportFun θ₀ hp
      have hBA : B.1.innerSupportFun θ₀ ≤ A.1.innerSupportFun θ₀ := by
        linarith [hmax₀ θ₀ hθ₀]
      have hAc := hA_upper θ₀ hθ₀
      have hdiff : inner ℝ (p - c) θ₀ ≤ 1 := by
        rw [inner_sub_left]; linarith
      have heval : inner ℝ (p - c) θ₀ = ‖p - c‖ := by
        simp only [θ₀, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      linarith
  have hw_le : A.1.innerSupportFun w - B.1.innerSupportFun w ≤ 2 := by
    have hAw := hA_upper w hw
    have hBw : inner ℝ c w - 1 ≤ B.1.innerSupportFun w := by
      have hp_le := B.1.inner_le_innerSupportFun w hp
      have hcp : -1 ≤ inner ℝ (p - c) w := by
        have h1 : inner ℝ (c - p) w ≤ 1 := by
          calc inner ℝ (c - p) w ≤ ‖c - p‖ * ‖w‖ := real_inner_le_norm _ _
            _ = ‖p - c‖ := by rw [norm_sub_rev, hw, mul_one]
            _ ≤ 1 := hpc
        rw [show c - p = -(p - c) by abel, inner_neg_left] at h1
        linarith
      have hsplit : inner ℝ p w = inner ℝ c w + inner ℝ (p - c) w := by
        rw [← inner_add_left]; simp
      linarith
    linarith
  have hd_eq := dist_eq_max_of_isMaxOn_sphere hn A B hu hw hmax₀ hmax₁
  have hmax_le : max (B.1.innerSupportFun u - A.1.innerSupportFun u)
      (A.1.innerSupportFun w - B.1.innerSupportFun w) ≤ 2 := max_le (by linarith) hw_le
  linarith

private lemma supportPt_sub_eq_smul_of_isMaxOn_sphere {n : ℕ} (A B : BallBody n)
    {u : Eucl n} (hu : ‖u‖ = 1)
    (hmax : ∀ θ : Eucl n, ‖θ‖ = 1 →
      B.1.innerSupportFun θ - A.1.innerSupportFun θ ≤
        B.1.innerSupportFun u - A.1.innerSupportFun u)
    (hd₀ : 0 < B.1.innerSupportFun u - A.1.innerSupportFun u) :
    B.supportPt u - A.supportPt u =
      (B.1.innerSupportFun u - A.1.innerSupportFun u) • u := by
  set x₀ : Eucl n := A.supportPt u
  set x₁ : Eucl n := B.supportPt u
  set d₀ : ℝ := B.1.innerSupportFun u - A.1.innerSupportFun u
  have hc₀ : x₀ - u ∈ A.cDual.1 := A.supportPt_sub_mem_cDual hu
  have hx₁ : x₁ ∈ B.1 := B.supportPt_mem hu
  set v : Eucl n := x₁ - x₀ + u
  have hv_le : ∀ θ : Eucl n, ‖θ‖ = 1 → inner ℝ v θ ≤ d₀ + 1 := by
    intro θ hθ
    have hA_le : A.1.innerSupportFun θ ≤ inner ℝ (x₀ - u) θ + 1 := by
      refine A.1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
      have hdist : dist y (x₀ - u) ≤ 1 := dist_le_one_of_mem_cDual hc₀ hy
      have hnorm : ‖y - (x₀ - u)‖ ≤ 1 := by rwa [dist_eq_norm] at hdist
      calc inner ℝ y θ = inner ℝ (x₀ - u) θ + inner ℝ (y - (x₀ - u)) θ := by
            rw [← inner_add_left]; simp
        _ ≤ inner ℝ (x₀ - u) θ + ‖y - (x₀ - u)‖ * ‖θ‖ := by
            linarith [real_inner_le_norm (y - (x₀ - u)) θ]
        _ = inner ℝ (x₀ - u) θ + ‖y - (x₀ - u)‖ := by rw [hθ, mul_one]
        _ ≤ inner ℝ (x₀ - u) θ + 1 := by linarith
    have hB_ge : inner ℝ x₁ θ ≤ B.1.innerSupportFun θ := B.1.inner_le_innerSupportFun θ hx₁
    have hrew : inner ℝ v θ = inner ℝ x₁ θ - inner ℝ (x₀ - u) θ := by
      rw [show v = x₁ - (x₀ - u) by simp only [v]; abel, inner_sub_left]
    linarith [hmax θ hθ]
  have hv_u : inner ℝ v u = d₀ + 1 := by
    simp only [v, d₀, x₀, x₁, inner_add_left, inner_sub_left, B.inner_supportPt hu,
      A.inner_supportPt hu, real_inner_self_eq_norm_sq, hu, one_pow]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hv_u
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_norm_le : ‖v‖ ≤ d₀ + 1 := by
    set θ₀ : Eucl n := ‖v‖⁻¹ • v
    have hθ₀ : ‖θ₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have h1 := hv_le θ₀ hθ₀
    have heval : inner ℝ v θ₀ = ‖v‖ := by
      simp only [θ₀, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    linarith
  have hsq_le : ‖v - (d₀ + 1) • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ d₀ + 1), hu, mul_one, hv_u]
    nlinarith [norm_nonneg v]
  have hsub0 : v - (d₀ + 1) • u = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v - (d₀ + 1) • u)])
  have hv_eq : x₁ - x₀ + u = d₀ • u + u := by
    calc x₁ - x₀ + u = v := rfl
      _ = (d₀ + 1) • u := sub_eq_zero.mp hsub0
      _ = d₀ • u + u := by rw [add_smul, one_smul]
  exact add_right_cancel hv_eq

private lemma dist_le_half_of_avg_subset_of_subset_closedBall {n : ℕ} (hn : 1 ≤ n)
    {A B L : BallBody n} {u : Eucl n} (hu : ‖u‖ = 1) {d d₀ : ℝ}
    (hd_eq : d = dist A B) (hd_ge : 4 ≤ d) (hd₀_pos : 0 < d₀) (hd₀_le : d₀ ≤ d)
    (hM_sub : ((BallBody.avg A B).1 : Set (Eucl n)) ⊆ (L.1 : Set (Eucl n)))
    (hL_sub : (L.1 : Set (Eucl n)) ⊆ Metric.closedBall (A.supportPt u + (d₀ / 2 - 1) • u) 1) :
    dist A L ≤ (1 / 2 : ℝ) * d := by
  have : Nontrivial (Eucl n) := nontrivial_eucl_of_pos hn
  change dist A.1 L.1 ≤ (1 / 2 : ℝ) * d
  rw [ConvexBody.dist_eq_sSup_sphere_abs_innerSupportFun_sub]
  refine csSup_le ((sphere_nonempty_of_pos hn).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hθ_norm : ‖θ‖ = 1 := by simpa using hθ
  dsimp only
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hML : (BallBody.avg A B).1.innerSupportFun θ ≤ L.1.innerSupportFun θ :=
      ConvexBody.innerSupportFun_mono hM_sub θ
    have hAB_θ : |A.1.innerSupportFun θ - B.1.innerSupportFun θ| ≤ d := by
      rw [hd_eq]
      change |A.1.innerSupportFun θ - B.1.innerSupportFun θ| ≤ dist A.1 B.1
      rw [ConvexBody.dist_eq_sSup_sphere_abs_innerSupportFun_sub]
      have hf_comp : IsCompact
          ((fun v : Eucl n ↦ |A.1.innerSupportFun v - B.1.innerSupportFun v|) ''
            Metric.sphere (0 : Eucl n) 1) :=
        (isCompact_sphere (0 : Eucl n) 1).image
          ((A.1.continuous_innerSupportFun.sub B.1.continuous_innerSupportFun).abs)
      exact le_csSup hf_comp.bddAbove ⟨θ, hθ, rfl⟩
    have hAM : A.1.innerSupportFun θ - (BallBody.avg A B).1.innerSupportFun θ ≤
        (1 / 2 : ℝ) * d := by
      rw [innerSupportFun_avg]
      linarith [le_abs_self (A.1.innerSupportFun θ - B.1.innerSupportFun θ)]
    linarith
  · have habs_rad : |d₀ / 2 - 1| + 1 ≤ (1 / 2 : ℝ) * d := by
      have h1 : |d₀ / 2 - 1| ≤ d / 2 - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hL_le : L.1.innerSupportFun θ ≤ A.1.innerSupportFun θ + (1 / 2 : ℝ) * d := by
      refine L.1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
      set c₀ : Eucl n := A.supportPt u + (d₀ / 2 - 1) • u
      have hyc : ‖y - c₀‖ ≤ 1 := by
        have hd_yc : dist y c₀ ≤ 1 := Metric.mem_closedBall.mp (hL_sub hy)
        rwa [dist_eq_norm] at hd_yc
      have hsplit : inner ℝ y θ =
          inner ℝ (A.supportPt u) θ + (d₀ / 2 - 1) * inner ℝ u θ + inner ℝ (y - c₀) θ := by
        have hy_eq : y = A.supportPt u + (d₀ / 2 - 1) • u + (y - c₀) := by
          simp only [c₀]; abel
        conv_lhs => rw [hy_eq]
        rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hpt_le : inner ℝ (A.supportPt u) θ ≤ A.1.innerSupportFun θ :=
        A.1.inner_le_innerSupportFun θ (A.supportPt_mem hu)
      have hmid_le : (d₀ / 2 - 1) * inner ℝ u θ ≤ |d₀ / 2 - 1| := by
        have hcs : |inner ℝ u θ| ≤ 1 := by
          simpa [hu, hθ_norm] using abs_real_inner_le_norm u θ
        calc (d₀ / 2 - 1) * inner ℝ u θ
          _ ≤ |(d₀ / 2 - 1) * inner ℝ u θ| := le_abs_self _
          _ = |d₀ / 2 - 1| * |inner ℝ u θ| := abs_mul _ _
          _ ≤ |d₀ / 2 - 1| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          _ = |d₀ / 2 - 1| := mul_one _
      have hrem_le : inner ℝ (y - c₀) θ ≤ 1 := by
        calc inner ℝ (y - c₀) θ ≤ ‖y - c₀‖ * ‖θ‖ := real_inner_le_norm _ _
          _ = ‖y - c₀‖ := by rw [hθ_norm, mul_one]
          _ ≤ 1 := hyc
      linarith
    linarith

/-- If $(K_0, K_1) \in \mathcal{S}_n \times \mathcal{S}_n$ is an $\mathcal{S}_n$-cute pair with
$\delta(K_0, K_1) \ge 4$, then its Minkowski midpoint $\frac{1}{2}(K_0 + K_1)$ is a lens. -/
theorem IsSnCute.isLens_avg_of_dist_ge_four {n : ℕ} {K₀ K₁ : BallBody n}
    (hcute : IsSnCute K₀ K₁) (hd : 4 ≤ dist K₀ K₁) :
    IsLens (BallBody.avg K₀ K₁).1 := by
  have hn : 1 ≤ n := pos_of_pos_dist (by linarith)
  set S : Set (Eucl n) := Metric.sphere (0 : Eucl n) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : Eucl n) 1
  have hS_ne : S.Nonempty := sphere_nonempty_of_pos hn
  have hcont₀ :
      ContinuousOn (fun θ : Eucl n ↦ K₁.1.innerSupportFun θ - K₀.1.innerSupportFun θ) S :=
    (K₁.1.continuous_innerSupportFun.sub K₀.1.continuous_innerSupportFun).continuousOn
  have hcont₁ :
      ContinuousOn (fun θ : Eucl n ↦ K₀.1.innerSupportFun θ - K₁.1.innerSupportFun θ) S :=
    (K₀.1.continuous_innerSupportFun.sub K₁.1.continuous_innerSupportFun).continuousOn
  obtain ⟨u, huS, hu_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont₀
  obtain ⟨w, hwS, hw_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont₁
  have hu : ‖u‖ = 1 := by simpa [S] using huS
  have hw : ‖w‖ = 1 := by simpa [S] using hwS
  have hmax₀ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      K₁.1.innerSupportFun θ - K₀.1.innerSupportFun θ ≤
        K₁.1.innerSupportFun u - K₀.1.innerSupportFun u :=
    fun θ hθ ↦ isMaxOn_iff.mp hu_max θ (by simp [S, hθ])
  have hmax₁ : ∀ θ : Eucl n, ‖θ‖ = 1 →
      K₀.1.innerSupportFun θ - K₁.1.innerSupportFun θ ≤
        K₀.1.innerSupportFun w - K₁.1.innerSupportFun w :=
    fun θ hθ ↦ isMaxOn_iff.mp hw_max θ (by simp [S, hθ])
  set d : ℝ := dist K₀ K₁
  set d₀ : ℝ := K₁.1.innerSupportFun u - K₀.1.innerSupportFun u
  set d₁ : ℝ := K₀.1.innerSupportFun w - K₁.1.innerSupportFun w
  have hd_max : d = max d₀ d₁ := dist_eq_max_of_isMaxOn_sphere hn K₀ K₁ hu hw hmax₀ hmax₁
  have hd₀_le : d₀ ≤ d := hd_max ▸ le_max_left d₀ d₁
  have hd₁_le : d₁ ≤ d := hd_max ▸ le_max_right d₀ d₁
  have hd₀_pos : 0 < d₀ := pos_of_isMaxOn_sphere_sub hn hu hw hmax₀ hmax₁ (by linarith)
  have hd₁_pos : 0 < d₁ :=
    pos_of_isMaxOn_sphere_sub hn hw hu hmax₁ hmax₀ (by rw [dist_comm]; linarith)
  have halign₀ : K₁.supportPt u - K₀.supportPt u = d₀ • u :=
    supportPt_sub_eq_smul_of_isMaxOn_sphere K₀ K₁ hu hmax₀ hd₀_pos
  have halign₁ : K₀.supportPt w - K₁.supportPt w = d₁ • w :=
    supportPt_sub_eq_smul_of_isMaxOn_sphere K₁ K₀ hw hmax₁ hd₁_pos
  set M : BallBody n := BallBody.avg K₀ K₁
  set c₀ : Eucl n := M.supportPt u - u
  set c₁ : Eucl n := M.supportPt w - w
  have hc₀_eq : c₀ = K₀.supportPt u + (d₀ / 2 - 1) • u := by
    have hx₁ : K₁.supportPt u = K₀.supportPt u + d₀ • u := sub_eq_iff_eq_add'.mp halign₀
    simp only [c₀, M, BallBody.supportPt_avg K₀ K₁ hu, hx₁]
    module
  have hc₁_eq : c₁ = K₁.supportPt w + (d₁ / 2 - 1) • w := by
    have hx₀ : K₀.supportPt w = K₁.supportPt w + d₁ • w := sub_eq_iff_eq_add'.mp halign₁
    simp only [c₁, M, BallBody.supportPt_avg K₀ K₁ hw, hx₀]
    module
  have hM_sub_inter : (M.1 : Set (Eucl n)) ⊆ Metric.closedBall c₀ 1 ∩ Metric.closedBall c₁ 1 := by
    intro x hx
    have hc₀_dual : c₀ ∈ M.cDual.1 := M.supportPt_sub_mem_cDual hu
    have hc₁_dual : c₁ ∈ M.cDual.1 := M.supportPt_sub_mem_cDual hw
    exact ⟨Metric.mem_closedBall.mpr (dist_le_one_of_mem_cDual hc₀_dual hx),
      Metric.mem_closedBall.mpr (dist_le_one_of_mem_cDual hc₁_dual hx)⟩
  let L_body : ConvexBody (Eucl n) :=
    { carrier := Metric.closedBall c₀ 1 ∩ Metric.closedBall c₁ 1
      convex' := (convex_closedBall c₀ 1).inter (convex_closedBall c₁ 1)
      isCompact' := (isCompact_closedBall c₀ 1).inter_right Metric.isClosed_closedBall
      nonempty' := M.1.nonempty.mono hM_sub_inter }
  have hL_lens : IsLens L_body := isLens_iff.mpr ⟨c₀, c₁, rfl⟩
  let L : BallBody n := ⟨L_body, hL_lens.isBallBody⟩
  have hdist₀_le : dist K₀ L ≤ (1 / 2 : ℝ) * d :=
    dist_le_half_of_avg_subset_of_subset_closedBall hn hu rfl hd hd₀_pos hd₀_le hM_sub_inter
      (hc₀_eq ▸ inter_subset_left)
  have hM_comm : BallBody.avg K₁ K₀ = M := by
    refine eq_of_forall_unit_innerSupportFun_eq fun θ _ ↦ ?_
    rw [innerSupportFun_avg, innerSupportFun_avg, add_comm]
  have hdist₁_le : dist K₁ L ≤ (1 / 2 : ℝ) * d :=
    dist_le_half_of_avg_subset_of_subset_closedBall hn hw (dist_comm K₀ K₁) hd hd₁_pos hd₁_le
      (hM_comm.symm ▸ hM_sub_inter) (hc₁_eq ▸ inter_subset_right)
  have htri : d ≤ dist K₀ L + dist K₁ L := by
    calc d = dist K₀ K₁ := rfl
      _ ≤ dist K₀ L + dist L K₁ := dist_triangle _ _ _
      _ = dist K₀ L + dist K₁ L := by rw [dist_comm L K₁]
  have hdist₀_eq : dist K₀ L = (1 / 2 : ℝ) * d := by linarith
  have hdist₁_eq : dist K₁ L = (1 / 2 : ℝ) * d := by linarith
  have hL_eq : L = M := isSnCute_iff.mp hcute L hdist₀_eq hdist₁_eq
  exact hL_eq ▸ hL_lens

/-! ### Lemma 9: Supporting unit ball and spherically convex boundary cap -/

/-- The closed unit ball $B_2^n$ is a *supporting ball* of $M \in \mathcal{S}_n$ if
$M \subseteq B_2^n$ and $\partial M \cap \partial B_2^n \neq \emptyset$. -/
def IsSupportingUnitBall {n : ℕ} (M : BallBody n) : Prop :=
  (M.1 : Set (Eucl n)) ⊆ (unitBall n : Set (Eucl n)) ∧
    (frontier (M.1 : Set (Eucl n)) ∩
      frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n))).Nonempty

/-- Definitional unfolding of `IsSupportingUnitBall`. -/
theorem isSupportingUnitBall_def {n : ℕ} (M : BallBody n) :
    IsSupportingUnitBall M =
      ((M.1 : Set (Eucl n)) ⊆ (unitBall n : Set (Eucl n)) ∧
        (frontier (M.1 : Set (Eucl n)) ∩
          frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n))).Nonempty) := (rfl)

/-- Membership/nonemptiness characterization of `IsSupportingUnitBall`. -/
@[simp, grind =]
theorem isSupportingUnitBall_iff {n : ℕ} {M : BallBody n} :
    IsSupportingUnitBall M ↔
      (M.1 : Set (Eucl n)) ⊆ (unitBall n : Set (Eucl n)) ∧
        (frontier (M.1 : Set (Eucl n)) ∩
          frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n))).Nonempty := Iff.rfl

/-- A subset $A \subseteq \partial B_2^n$ of the unit sphere is *spherically convex* (in the
sense of Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, §6.5) if $A \subseteq
\partial B_2^n$ and its positive hull is convex, i.e., for all $u, v \in A$ and $a, b \ge 0$ with
$a u + b v \neq 0$, the radial projection $\|a u + b v\|^{-1}(a u + b v)$ belongs to $A$. -/
def IsSphericallyConvex {n : ℕ} (A : Set (Eucl n)) : Prop :=
  A ⊆ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) ∧
    ∀ u ∈ A, ∀ v ∈ A, ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b →
      a • u + b • v ≠ 0 → ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ A

/-- Definitional unfolding of `IsSphericallyConvex`. -/
theorem isSphericallyConvex_def {n : ℕ} (A : Set (Eucl n)) :
    IsSphericallyConvex A =
      (A ⊆ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) ∧
        ∀ u ∈ A, ∀ v ∈ A, ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b →
          a • u + b • v ≠ 0 → ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ A) := (rfl)

/-- Characterization of `IsSphericallyConvex`. -/
@[simp, grind =]
theorem isSphericallyConvex_iff {n : ℕ} {A : Set (Eucl n)} :
    IsSphericallyConvex A ↔
      A ⊆ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) ∧
        ∀ u ∈ A, ∀ v ∈ A, ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b →
          a • u + b • v ≠ 0 → ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ A := Iff.rfl

/-- Let $K_0, K_1 \in \mathcal{S}_n$ and $M = \frac{1}{2}(K_0 + K_1)$. If $B_2^n$ is a supporting
ball of $M$ and $A \subseteq \partial M$ is a spherically convex subset of $\partial B_2^n$, then
there exists $x_0 \in \mathbb{R}^n$ such that $A + x_0 \subseteq \partial K_0$ and
$A - x_0 \subseteq \partial K_1$. -/
theorem exists_translate_cap_subset_frontier {n : ℕ} {K₀ K₁ : BallBody n}
    (hsupp : IsSupportingUnitBall (BallBody.avg K₀ K₁))
    {A : Set (Eucl n)}
    (hA_front : A ⊆ frontier ((BallBody.avg K₀ K₁).1 : Set (Eucl n)))
    (hA_conv : IsSphericallyConvex A) :
    ∃ x₀ : Eucl n,
      (· + x₀) '' A ⊆ frontier (K₀.1 : Set (Eucl n)) ∧
      (· - x₀) '' A ⊆ frontier (K₁.1 : Set (Eucl n)) := by
  set M : BallBody n := BallBody.avg K₀ K₁
  have hM_sub : (M.1 : Set (Eucl n)) ⊆ (unitBall n : Set (Eucl n)) := hsupp.1
  have hA_sphere : A ⊆ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) := hA_conv.1
  rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, by simp, by simp⟩
  · have hM_self : ∀ u ∈ A, ‖u‖ = 1 ∧ M.supportPt u = u := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := mem_frontier_unitBall_iff.mp (hA_sphere hu)
      have hu_mem : u ∈ M.1 := M.1.isCompact.isClosed.frontier_subset (hA_front hu)
      refine ⟨hu_norm, (M.eq_supportPt_of_forall_inner_le hu_norm hu_mem fun y hy ↦ ?_).symm⟩
      have hy_norm : ‖y‖ ≤ 1 := mem_unitBall.mp (hM_sub hy)
      calc inner ℝ y u ≤ ‖y‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hy_norm hu_norm.le (norm_nonneg _) zero_le_one
        _ = inner ℝ u u := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hsum_supp : ∀ u ∈ A, K₁.supportPt u - u = -(K₀.supportPt u - u) := by
      intro u hu
      obtain ⟨hu_norm, hu_eq⟩ := hM_self u hu
      have havg_pt : (1 / 2 : ℝ) • K₀.supportPt u + (1 / 2 : ℝ) • K₁.supportPt u = u := by
        rw [← BallBody.supportPt_avg K₀ K₁ hu_norm]; exact hu_eq
      have h2 := congr_arg ((2 : ℝ) • ·) havg_pt
      simp only [smul_add, smul_smul] at h2
      norm_num at h2
      calc K₁.supportPt u - u = (K₀.supportPt u + K₁.supportPt u) - K₀.supportPt u - u := by
            abel
        _ = (2 : ℝ) • u - K₀.supportPt u - u := by rw [h2]
        _ = -(K₀.supportPt u - u) := by module
    obtain ⟨hu₀_norm, hu₀_eq⟩ := hM_self u₀ hu₀
    have hnorm_zero : M.cDual.1.IsOuterNormal 0 (-u₀) := by
      have h := M.supportPt_sub_mem_frontier_cDual hu₀_norm
      rwa [hu₀_eq, sub_self] at h
    have hzero_le : ∀ z ∈ M.cDual.1, inner ℝ z (-u₀) ≤ 0 := by
      intro z hz
      rw [real_inner_comm]
      simpa only [inner_zero_right] using hnorm_zero.inner_le hz
    have hzero_supp : M.cDual.1.innerSupportFun (-u₀) = 0 :=
      le_antisymm (M.cDual.1.innerSupportFun_le_iff.mpr hzero_le)
        (by simpa only [inner_zero_left] using
          M.cDual.1.inner_le_innerSupportFun (-u₀) hnorm_zero.mem)
    set x₀ : Eucl n := K₀.supportPt u₀ - u₀
    have hconst : ∀ u ∈ A, K₀.supportPt u - u = x₀ := by
      intro u hu
      obtain ⟨hu_norm, _⟩ := hM_self u hu
      set a : Eucl n := K₀.supportPt u - u
      have ha_c0 : a ∈ K₀.cDual.1 := K₀.supportPt_sub_mem_cDual hu_norm
      have hx₀_c0 : x₀ ∈ K₀.cDual.1 := K₀.supportPt_sub_mem_cDual hu₀_norm
      have hna_c1 : -a ∈ K₁.cDual.1 := by
        rw [← hsum_supp u hu]; exact K₁.supportPt_sub_mem_cDual hu_norm
      have hnx₀_c1 : -x₀ ∈ K₁.cDual.1 := by
        rw [← hsum_supp u₀ hu₀]; exact K₁.supportPt_sub_mem_cDual hu₀_norm
      set p : Eucl n := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-x₀)
      set q : Eucl n := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-a)
      have hq_eq : q = -p := by simp only [p, q]; module
      have hp_mem : p ∈ M.cDual.1 := by
        change p ∈ ((M.cDual).1 : Set (Eucl n))
        rw [BallBody.cDual_avg, BallBody.coe_avg]
        exact ⟨_, ⟨a, ha_c0, rfl⟩, _, ⟨-x₀, hnx₀_c1, rfl⟩, rfl⟩
      have hq_mem : q ∈ M.cDual.1 := by
        change q ∈ ((M.cDual).1 : Set (Eucl n))
        rw [BallBody.cDual_avg, BallBody.coe_avg]
        exact ⟨_, ⟨x₀, hx₀_c0, rfl⟩, _, ⟨-a, hna_c1, rfl⟩, rfl⟩
      have hp_le : inner ℝ p (-u₀) ≤ 0 := hzero_le p hp_mem
      have hq_le : inner ℝ q (-u₀) ≤ 0 := hzero_le q hq_mem
      have hp_zero : inner ℝ p (-u₀) = 0 := by
        rw [hq_eq, inner_neg_left] at hq_le
        linarith
      have hneg_u₀_norm : ‖-u₀‖ = 1 := by simpa using hu₀_norm
      have hp_eq_supp : p = M.cDual.supportPt (-u₀) :=
        M.cDual.eq_supportPt_of_inner_eq hneg_u₀_norm hp_mem (hp_zero.trans hzero_supp.symm)
      have h0_eq_supp : (0 : Eucl n) = M.cDual.supportPt (-u₀) :=
        M.cDual.eq_supportPt_of_inner_eq hneg_u₀_norm hnorm_zero.mem
          (by simpa only [inner_zero_left] using hzero_supp.symm)
      have hp_eq0 : p = 0 := hp_eq_supp.trans h0_eq_supp.symm
      have hdiff : (1 / 2 : ℝ) • (a - x₀) = 0 := by
        calc (1 / 2 : ℝ) • (a - x₀) = p := by simp only [p]; module
          _ = 0 := hp_eq0
      have ha_sub : a - x₀ = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
      exact sub_eq_zero.mp ha_sub
    refine ⟨x₀, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only
      obtain ⟨hu_norm, _⟩ := hM_self u hu
      have heq : u + x₀ = K₀.supportPt u := by
        rw [← hconst u hu]; abel
      rw [heq]
      exact K₀.supportPt_mem_frontier hu_norm
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only
      obtain ⟨hu_norm, _⟩ := hM_self u hu
      have heq : u - x₀ = K₁.supportPt u := by
        have h1 : K₁.supportPt u - u = -x₀ := by rw [hsum_supp u hu, hconst u hu]
        calc u - x₀ = u + (K₁.supportPt u - u) := by rw [h1]; abel
          _ = K₁.supportPt u := by abel
      rw [heq]
      exact K₁.supportPt_mem_frontier hu_norm

/-! ### Corollary 10: Opposite lens translates when the midpoint is a lens -/

private lemma eq_translate_of_avg_eq_singleton_zero {n : ℕ} {A B : BallBody n}
    (h : BallBody.avg A B = BallBody.singleton 0) :
    ∃ x₀ : Eucl n,
      A = (BallBody.singleton 0).translate x₀ ∧
      B = (BallBody.singleton 0).translate (-x₀) := by
  obtain ⟨a₀, ha₀⟩ := A.1.nonempty
  obtain ⟨b₀, hb₀⟩ := B.1.nonempty
  have hmem_zero : ∀ a ∈ A.1, ∀ b ∈ B.1, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
    intro a ha b hb
    have hmem : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ ((BallBody.avg A B).1 : Set (Eucl n)) := by
      rw [BallBody.coe_avg]
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [h, BallBody.coe_singleton, mem_singleton_iff] at hmem
    exact hmem
  have hb₀_eq : b₀ = -a₀ := by
    have h0 := congr_arg ((2 : ℝ) • ·) (hmem_zero a₀ ha₀ b₀ hb₀)
    simp only [smul_add, smul_smul, smul_zero] at h0
    norm_num at h0
    calc b₀ = (a₀ + b₀) - a₀ := by abel
      _ = 0 - a₀ := by rw [h0]
      _ = -a₀ := zero_sub a₀
  refine ⟨a₀, ?_, ?_⟩
  · ext a
    simp only [BallBody.singleton_translate, zero_add, BallBody.coe_singleton, mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ ha₀⟩
    have h0 := congr_arg ((2 : ℝ) • ·) (hmem_zero a ha b₀ hb₀)
    simp only [hb₀_eq, smul_add, smul_smul, smul_neg, smul_zero] at h0
    norm_num at h0
    have hsub : a - a₀ = 0 := by simpa [sub_eq_add_neg] using h0
    exact sub_eq_zero.mp hsub
  · ext b
    simp only [BallBody.singleton_translate, zero_add, BallBody.coe_singleton, mem_singleton_iff]
    refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ hb₀_eq ▸ hb₀⟩
    have h0 := congr_arg ((2 : ℝ) • ·) (hmem_zero a₀ ha₀ b hb)
    simp only [smul_add, smul_smul, smul_zero] at h0
    norm_num at h0
    calc b = (a₀ + b) - a₀ := by abel
      _ = 0 - a₀ := by rw [h0]
      _ = -a₀ := zero_sub a₀

private lemma symmLens_neg {n : ℕ} (z : Eucl n) (hz : ‖z‖ ≤ 1) :
    symmLens (-z) (by simpa using hz) = symmLens z hz := by
  ext y
  simp [coe_symmLens, inter_comm]

private lemma mem_frontier_symmLens_iff {n : ℕ} (hn : 1 ≤ n) {z x : Eucl n} (hz : ‖z‖ ≤ 1) :
    x ∈ frontier ((symmLens z hz).1 : Set (Eucl n)) ↔
      (‖x - z‖ ≤ 1 ∧ ‖x + z‖ ≤ 1) ∧ (‖x - z‖ = 1 ∨ ‖x + z‖ = 1) := by
  have : Nontrivial (Eucl n) := nontrivial_eucl_of_pos hn
  have hcl : closure ((symmLens z hz).1 : Set (Eucl n)) = ((symmLens z hz).1 : Set (Eucl n)) :=
    (symmLens z hz).1.isCompact.isClosed.closure_eq
  have hint : interior ((symmLens z hz).1 : Set (Eucl n)) =
      Metric.ball z 1 ∩ Metric.ball (-z) 1 := by
    rw [coe_symmLens, interior_inter, interior_closedBall z one_ne_zero,
      interior_closedBall (-z) one_ne_zero]
  rw [frontier, hcl, hint, coe_symmLens]
  simp only [mem_sdiff, mem_inter_iff, Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm,
    sub_neg_eq_add]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, hor⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩⟩
  · by_cases hlt1 : ‖x - z‖ < 1
    · right
      have hge2 : 1 ≤ ‖x + z‖ := not_lt.mp fun hlt2 ↦ hnot ⟨hlt1, hlt2⟩
      exact le_antisymm h2 hge2
    · left
      exact le_antisymm h1 (not_lt.mp hlt1)
  · rintro ⟨hlt1, hlt2⟩
    rcases hor with heq1 | heq2 <;> linarith

private lemma mem_neg_cap_symmLens_iff {n : ℕ} (hn : 1 ≤ n) {z x : Eucl n} (hz : ‖z‖ ≤ 1) :
    (x ∈ frontier ((symmLens z hz).1 : Set (Eucl n)) ∧ inner ℝ x z ≤ 0) ↔
      ‖x - z‖ = 1 ∧ inner ℝ x z ≤ 0 := by
  rw [mem_frontier_symmLens_iff hn hz]
  have hdiff : ‖x + z‖ ^ 2 - ‖x - z‖ ^ 2 = 4 * inner ℝ x z := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  refine ⟨fun ⟨⟨⟨h1, _⟩, hor⟩, hin⟩ ↦ ⟨?_, hin⟩,
    fun ⟨heq1, hin⟩ ↦ ⟨⟨⟨heq1.le, ?_⟩, Or.inl heq1⟩, hin⟩⟩
  · rcases hor with heq1 | heq2
    · exact heq1
    · have hsq : 1 ≤ ‖x - z‖ ^ 2 := by rw [heq2, one_pow] at hdiff; linarith
      have hge1 : 1 ≤ ‖x - z‖ := by nlinarith [norm_nonneg (x - z)]
      exact le_antisymm h1 hge1
  · have hsq : ‖x + z‖ ^ 2 ≤ 1 := by rw [heq1, one_pow] at hdiff; linarith
    nlinarith [norm_nonneg (x + z)]

private lemma image_add_frontier_ballBody {n : ℕ} (K : BallBody n) (c : Eucl n) :
    (· + c) '' frontier (K.1 : Set (Eucl n)) = frontier ((K.translate c).1 : Set (Eucl n)) := by
  rw [BallBody.coe_translate]
  have hcoe : (Homeomorph.addRight c : Eucl n → Eucl n) = (· + c) := by
    ext x; rfl
  rw [← hcoe]
  exact (Homeomorph.addRight c).image_frontier (K.1 : Set (Eucl n))

private lemma exists_translate_neg_cap_symmLens {n : ℕ} (hn : 1 ≤ n) {K₀ K₁ : BallBody n}
    {z : Eucl n} (hz_ne : z ≠ 0) (hz_lt : ‖z‖ < 1)
    (havg : BallBody.avg K₀ K₁ = symmLens z hz_lt.le) :
    ∃ x₁ : Eucl n,
      (· + x₁) '' {x ∈ frontier ((symmLens z hz_lt.le).1 : Set (Eucl n)) | inner ℝ x z ≤ 0} ⊆
        frontier (K₀.1 : Set (Eucl n)) ∧
      (· - x₁) '' {x ∈ frontier ((symmLens z hz_lt.le).1 : Set (Eucl n)) | inner ℝ x z ≤ 0} ⊆
        frontier (K₁.1 : Set (Eucl n)) := by
  set L : BallBody n := symmLens z hz_lt.le
  set A₁ : Set (Eucl n) := {x ∈ frontier (L.1 : Set (Eucl n)) | inner ℝ x z ≤ 0}
  set C₁ : Set (Eucl n) := (· + (-z)) '' A₁
  have hmem_C₁ : ∀ u : Eucl n, u ∈ C₁ ↔ ‖u‖ = 1 ∧ inner ℝ u z ≤ -‖z‖ ^ 2 := by
    intro u
    constructor
    · rintro ⟨x, hxA, rfl⟩
      have hx' : ‖x - z‖ = 1 ∧ inner ℝ x z ≤ 0 :=
        (mem_neg_cap_symmLens_iff hn hz_lt.le).mp hxA
      refine ⟨by simpa [sub_eq_add_neg] using hx'.1, ?_⟩
      have hexp : inner ℝ (x + -z) z = inner ℝ x z - ‖z‖ ^ 2 := by
        rw [inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq]; ring
      linarith
    · rintro ⟨hu_norm, hu_in⟩
      refine ⟨u + z, ?_, add_neg_cancel_right u z⟩
      refine (mem_neg_cap_symmLens_iff hn hz_lt.le).mpr ⟨by simpa using hu_norm, ?_⟩
      rw [inner_add_left, real_inner_self_eq_norm_sq]
      linarith
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set K₀' : BallBody n := K₀.translate (-z)
  set K₁' : BallBody n := K₁.translate (-z)
  have havg' : BallBody.avg K₀' K₁' = L.translate (-z) := by
    rw [avg_translate, havg]
  have hC₁_front : C₁ ⊆ frontier ((BallBody.avg K₀' K₁').1 : Set (Eucl n)) := by
    rw [havg', ← image_add_frontier_ballBody L (-z)]
    exact image_mono fun _ hx ↦ hx.1
  have hC₁_ne : C₁.Nonempty := by
    refine ⟨-(‖z‖⁻¹ • z), (hmem_C₁ _).mpr ⟨?_, ?_⟩⟩
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    · rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have h1 : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp [hz_pos.ne']
      rw [h1]
      nlinarith
  have hC₁_conv : IsSphericallyConvex C₁ := by
    rw [isSphericallyConvex_iff]
    refine ⟨fun u hu ↦ mem_frontier_unitBall_iff.mpr ((hmem_C₁ u).mp hu).1, ?_⟩
    intro u hu v hv a ha b hb hw_ne
    obtain ⟨hu_norm, hu_in⟩ := (hmem_C₁ u).mp hu
    obtain ⟨hv_norm, hv_in⟩ := (hmem_C₁ v).mp hv
    set w : Eucl n := a • u + b • v
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_le_ab : ‖w‖ ≤ a + b := by
      calc ‖w‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ = a + b := by rw [hu_norm, hv_norm, mul_one, mul_one]
    refine (hmem_C₁ _).mpr ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [inner_smul_left, RCLike.conj_to_real]
      have hw_in : inner ℝ w z ≤ -(a + b) * ‖z‖ ^ 2 := by
        simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        nlinarith
      have hab_w : -(a + b) * ‖z‖ ^ 2 ≤ -‖w‖ * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
      have hle_mul : inner ℝ w z ≤ ‖w‖ * (-‖z‖ ^ 2) := by linarith
      calc ‖w‖⁻¹ * inner ℝ w z
        _ ≤ ‖w‖⁻¹ * (‖w‖ * (-‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle_mul (inv_nonneg.mpr hw_pos.le)
        _ = -‖z‖ ^ 2 := by field_simp [hw_pos.ne']
  have hsupp' : IsSupportingUnitBall (BallBody.avg K₀' K₁') := by
    rw [isSupportingUnitBall_iff]
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [havg'] at hy
      have hyL : y - (-z) ∈ L.1 := BallBody.mem_translate.mp hy
      have hy_dist : dist (y + z) z ≤ 1 := by
        have hy_inter : y + z ∈ Metric.closedBall z 1 ∩ Metric.closedBall (-z) 1 := by
          simpa [L, coe_symmLens, sub_neg_eq_add] using
            (show y - (-z) ∈ (L.1 : Set (Eucl n)) from hyL)
        exact Metric.mem_closedBall.mp hy_inter.1
      rw [coe_unitBall, Metric.mem_closedBall]
      simpa [dist_eq_norm] using hy_dist
    · obtain ⟨u₀, hu₀⟩ := hC₁_ne
      exact ⟨u₀, hC₁_front hu₀, hC₁_conv.1 hu₀⟩
  obtain ⟨x₁, hx₁_0, hx₁_1⟩ := exists_translate_cap_subset_frontier hsupp' hC₁_front hC₁_conv
  refine ⟨x₁, ?_, ?_⟩
  · rintro _ ⟨x, hxA, rfl⟩
    have hmem' : (x + -z) + x₁ ∈ frontier (K₀'.1 : Set (Eucl n)) :=
      hx₁_0 ⟨x + -z, ⟨x, hxA, rfl⟩, rfl⟩
    have himg : ((x + -z) + x₁) + z ∈ (· + z) '' frontier (K₀'.1 : Set (Eucl n)) :=
      ⟨(x + -z) + x₁, hmem', rfl⟩
    rw [image_add_frontier_ballBody K₀' z] at himg
    have htr : K₀'.translate z = K₀ := by
      simp [K₀', BallBody.translate_translate]
    rw [htr] at himg
    have heq : ((x + -z) + x₁) + z = x + x₁ := by abel
    rwa [heq] at himg
  · rintro _ ⟨x, hxA, rfl⟩
    have hmem' : (x + -z) - x₁ ∈ frontier (K₁'.1 : Set (Eucl n)) :=
      hx₁_1 ⟨x + -z, ⟨x, hxA, rfl⟩, rfl⟩
    have himg : ((x + -z) - x₁) + z ∈ (· + z) '' frontier (K₁'.1 : Set (Eucl n)) :=
      ⟨(x + -z) - x₁, hmem', rfl⟩
    rw [image_add_frontier_ballBody K₁' z] at himg
    have htr : K₁'.translate z = K₁ := by
      simp [K₁', BallBody.translate_translate]
    rw [htr] at himg
    have heq : ((x + -z) - x₁) + z = x - x₁ := by abel
    rwa [heq] at himg

private lemma exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n) (z : Eucl n) :
    ∃ v : Eucl n, ‖v‖ = 1 ∧ inner ℝ v z = 0 := by
  let e0 : Eucl n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e1 : Eucl n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he10_orth : inner ℝ e1 e0 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_right]
  by_cases hz0 : z = 0
  · exact ⟨e0, he0_norm, by simp [hz0]⟩
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set u : Eucl n := ‖z‖⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    set w : Eucl n := e0 - inner ℝ e0 u • u
    by_cases hw : w = 0
    · have hu_par : e0 = inner ℝ e0 u • u := sub_eq_zero.mp hw
      have ha_abs : |inner ℝ e0 u| = 1 := by
        have h1 := congr_arg norm hu_par
        rwa [he0_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, eq_comm] at h1
      have he1_u : inner ℝ e1 u = 0 := by
        have h2 := congr_arg (inner ℝ e1) hu_par
        rw [he10_orth, inner_smul_right] at h2
        rcases eq_or_eq_neg_of_abs_eq ha_abs with ha | ha <;> nlinarith
      refine ⟨e1, he1_norm, ?_⟩
      have hz_eq : z = ‖z‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hzn.ne']
      rw [hz_eq, inner_smul_right, he1_u, mul_zero]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      · have hwu : inner ℝ w u = 0 := by
          simp [w, inner_sub_left, inner_smul_left, hu_norm]
        have hz_eq : z = ‖z‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hzn.ne']
        rw [hz_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hwu, mul_zero,
          mul_zero]

private lemma exists_translate_eq_of_avg_eq_symmLens {n : ℕ} (hn : n ≠ 1) {K₀ K₁ : BallBody n}
    {z : Eucl n} (hz : ‖z‖ ≤ 1) (havg : BallBody.avg K₀ K₁ = symmLens z hz) :
    ∃ x₀ : Eucl n,
      K₀ = (symmLens z hz).translate x₀ ∧
      K₁ = (symmLens z hz).translate (-x₀) := by
  by_cases hz0 : z = 0
  · subst hz0
    have havg_ball : BallBody.avg K₀ K₁ = BallBody.translatedUnitBall 0 := by
      rwa [symmLens_zero] at havg
    have havg_dual : BallBody.avg K₀.cDual K₁.cDual = BallBody.singleton 0 := by
      rw [← BallBody.cDual_avg, havg_ball, BallBody.cDual_translatedUnitBall]
    obtain ⟨x₀, hx₀_0, hx₀_1⟩ := eq_translate_of_avg_eq_singleton_zero havg_dual
    refine ⟨x₀, ?_, ?_⟩
    · rw [symmLens_zero, ← BallBody.cDual_cDual K₀, hx₀_0, BallBody.cDual_translate,
        BallBody.cDual_singleton]
    · rw [symmLens_zero, ← BallBody.cDual_cDual K₁, hx₀_1, BallBody.cDual_translate,
        BallBody.cDual_singleton]
  · rcases hz.eq_or_lt with hz1 | hz_lt
    · have havg_sing : BallBody.avg K₀ K₁ = BallBody.singleton 0 := by
        rwa [symmLens_of_norm_eq_one hz1] at havg
      obtain ⟨x₀, hx₀_0, hx₀_1⟩ := eq_translate_of_avg_eq_singleton_zero havg_sing
      refine ⟨x₀, ?_, ?_⟩
      · rwa [symmLens_of_norm_eq_one hz1]
      · rwa [symmLens_of_norm_eq_one hz1]
    · have hn0 : n ≠ 0 := by
        rintro rfl
        exact hz0 (Subsingleton.elim z 0)
      have hn2 : 2 ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      set L : BallBody n := symmLens z hz_lt.le
      set A₁ : Set (Eucl n) := {x ∈ frontier (L.1 : Set (Eucl n)) | inner ℝ x z ≤ 0}
      set A₂ : Set (Eucl n) := {x ∈ frontier (L.1 : Set (Eucl n)) | 0 ≤ inner ℝ x z}
      obtain ⟨x₁, hx₁_0, hx₁_1⟩ := exists_translate_neg_cap_symmLens hn1 hz0 hz_lt havg
      have havg_neg : BallBody.avg K₀ K₁ = symmLens (-z) (by simpa using hz_lt.le) := by
        rwa [symmLens_neg z hz_lt.le]
      obtain ⟨x₂, hx₂_0, hx₂_1⟩ :=
        exists_translate_neg_cap_symmLens hn1 (neg_ne_zero.mpr hz0) (by simpa using hz_lt)
          havg_neg
      have hA₂_eq : {x ∈ frontier ((symmLens (-z) (by simpa using hz_lt.le)).1 : Set (Eucl n)) |
          inner ℝ x (-z) ≤ 0} = A₂ := by
        ext x
        rw [symmLens_neg z hz_lt.le]
        change (x ∈ frontier (L.1 : Set (Eucl n)) ∧ inner ℝ x (-z) ≤ 0) ↔
          (x ∈ frontier (L.1 : Set (Eucl n)) ∧ 0 ≤ inner ℝ x z)
        rw [inner_neg_right, neg_nonpos]
      rw [hA₂_eq] at hx₂_0 hx₂_1
      obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_orthogonal hn2 z
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      set r : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h1z_pos
      have hr_sq : r ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1z_pos.le
      set z₀ : Eucl n := r • v
      have hz₀_in : inner ℝ z₀ z = 0 := by
        simp [z₀, inner_smul_left, hv_orth]
      have hz₀_dist : ‖z₀ - z‖ = 1 := by
        have hsq : ‖z₀ - z‖ ^ 2 = 1 := by
          rw [norm_sub_sq_real, hz₀_in]
          have hzv : ‖z₀‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hv_norm, mul_one]
          rw [hzv, hr_sq]
          ring
        nlinarith [norm_nonneg (z₀ - z)]
      have hz₀_front : z₀ ∈ frontier (L.1 : Set (Eucl n)) :=
        ((mem_neg_cap_symmLens_iff hn1 hz_lt.le).mpr ⟨hz₀_dist, hz₀_in.le⟩).1
      have hz₀_A₁ : z₀ ∈ A₁ := ⟨hz₀_front, hz₀_in.le⟩
      have hz₀_A₂ : z₀ ∈ A₂ := ⟨hz₀_front, hz₀_in.ge⟩
      have hL_supp_v : L.1.innerSupportFun v = r := by
        refine le_antisymm ?_ ?_
        · refine L.1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
          have hy_inter : y ∈ Metric.closedBall z 1 ∩ Metric.closedBall (-z) 1 := by
            simpa only [L, coe_symmLens] using (show y ∈ (L.1 : Set (Eucl n)) from hy)
          have hy1 : ‖y - z‖ ≤ 1 := by simpa [dist_eq_norm] using hy_inter.1
          have hy2 : ‖y + z‖ ≤ 1 := by
            simpa [dist_eq_norm, sub_neg_eq_add] using hy_inter.2
          have hpara : 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 = ‖y - z‖ ^ 2 + ‖y + z‖ ^ 2 := by
            rw [norm_sub_sq_real, norm_add_sq_real]; ring
          have hy_sq : ‖y‖ ^ 2 ≤ r ^ 2 := by
            rw [hr_sq]
            nlinarith [norm_nonneg (y - z), norm_nonneg (y + z)]
          have hy_norm : ‖y‖ ≤ r := by nlinarith [norm_nonneg y]
          calc inner ℝ y v ≤ ‖y‖ * ‖v‖ := real_inner_le_norm _ _
            _ = ‖y‖ := by rw [hv_norm, mul_one]
            _ ≤ r := hy_norm
        · have hz₀_mem : z₀ ∈ L.1 := L.1.isCompact.isClosed.frontier_subset hz₀_front
          have hz₀_v : inner ℝ z₀ v = r := by
            simp [z₀, inner_smul_left, hv_norm]
          exact hz₀_v ▸ L.1.inner_le_innerSupportFun v hz₀_mem
      have hpin_v : ∀ xᵢ : Eucl n, z₀ + xᵢ ∈ K₀.1 → z₀ - xᵢ ∈ K₁.1 →
          z₀ + xᵢ = K₀.supportPt v := by
        intro xᵢ h0_mem h1_mem
        have h0_le : inner ℝ (z₀ + xᵢ) v ≤ K₀.1.innerSupportFun v :=
          K₀.1.inner_le_innerSupportFun v h0_mem
        have h1_le : inner ℝ (z₀ - xᵢ) v ≤ K₁.1.innerSupportFun v :=
          K₁.1.inner_le_innerSupportFun v h1_mem
        have hsum_v : (1 / 2 : ℝ) * K₀.1.innerSupportFun v +
            (1 / 2 : ℝ) * K₁.1.innerSupportFun v = r := by
          rw [← innerSupportFun_avg, havg, hL_supp_v]
        have hmid_v : (1 / 2 : ℝ) * inner ℝ (z₀ + xᵢ) v +
            (1 / 2 : ℝ) * inner ℝ (z₀ - xᵢ) v = r := by
          rw [inner_add_left, inner_sub_left]
          have hz₀_v : inner ℝ z₀ v = r := by
            simp [z₀, inner_smul_left, hv_norm]
          linarith
        exact K₀.eq_supportPt_of_inner_eq hv_norm h0_mem (by linarith)
      have hx₁_eq : z₀ + x₁ = K₀.supportPt v :=
        hpin_v x₁ (K₀.1.isCompact.isClosed.frontier_subset (hx₁_0 ⟨z₀, hz₀_A₁, rfl⟩))
          (K₁.1.isCompact.isClosed.frontier_subset (hx₁_1 ⟨z₀, hz₀_A₁, rfl⟩))
      have hx₂_eq : z₀ + x₂ = K₀.supportPt v :=
        hpin_v x₂ (K₀.1.isCompact.isClosed.frontier_subset (hx₂_0 ⟨z₀, hz₀_A₂, rfl⟩))
          (K₁.1.isCompact.isClosed.frontier_subset (hx₂_1 ⟨z₀, hz₀_A₂, rfl⟩))
      have hx₁₂ : x₁ = x₂ := add_left_cancel (hx₁_eq.trans hx₂_eq.symm)
      have hfront_all : ∀ p ∈ frontier (L.1 : Set (Eucl n)),
          p + x₁ ∈ K₀.1 ∧ p - x₁ ∈ K₁.1 := by
        intro p hp
        rcases le_total (inner ℝ p z) 0 with hle | hge
        · exact ⟨K₀.1.isCompact.isClosed.frontier_subset (hx₁_0 ⟨p, ⟨hp, hle⟩, rfl⟩),
            K₁.1.isCompact.isClosed.frontier_subset (hx₁_1 ⟨p, ⟨hp, hle⟩, rfl⟩)⟩
        · rw [hx₁₂]
          exact ⟨K₀.1.isCompact.isClosed.frontier_subset (hx₂_0 ⟨p, ⟨hp, hge⟩, rfl⟩),
            K₁.1.isCompact.isClosed.frontier_subset (hx₂_1 ⟨p, ⟨hp, hge⟩, rfl⟩)⟩
      have hsupp_eq : ∀ w : Eucl n, ‖w‖ = 1 →
          K₀.1.innerSupportFun w = (L.translate x₁).1.innerSupportFun w ∧
          K₁.1.innerSupportFun w = (L.translate (-x₁)).1.innerSupportFun w := by
        intro w hw
        obtain ⟨h0_mem, h1_mem⟩ := hfront_all (L.supportPt w) (L.supportPt_mem_frontier hw)
        have h0_ge : L.1.innerSupportFun w + inner ℝ x₁ w ≤ K₀.1.innerSupportFun w := by
          calc L.1.innerSupportFun w + inner ℝ x₁ w
            _ = inner ℝ (L.supportPt w + x₁) w := by
                rw [inner_add_left, L.inner_supportPt hw]
            _ ≤ K₀.1.innerSupportFun w := K₀.1.inner_le_innerSupportFun w h0_mem
        have h1_ge : L.1.innerSupportFun w - inner ℝ x₁ w ≤ K₁.1.innerSupportFun w := by
          calc L.1.innerSupportFun w - inner ℝ x₁ w
            _ = inner ℝ (L.supportPt w - x₁) w := by
                rw [inner_sub_left, L.inner_supportPt hw]
            _ ≤ K₁.1.innerSupportFun w := K₁.1.inner_le_innerSupportFun w h1_mem
        have havg_w : (1 / 2 : ℝ) * K₀.1.innerSupportFun w +
            (1 / 2 : ℝ) * K₁.1.innerSupportFun w = L.1.innerSupportFun w := by
          rw [← innerSupportFun_avg, havg]
        rw [BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate,
          inner_neg_left]
        exact ⟨by linarith, by linarith⟩
      exact ⟨x₁, eq_of_forall_unit_innerSupportFun_eq fun w hw ↦ (hsupp_eq w hw).1,
        eq_of_forall_unit_innerSupportFun_eq fun w hw ↦ (hsupp_eq w hw).2⟩

/-- For $n \neq 1$ and $K_0, K_1 \in \mathcal{S}_n$, if $M = \frac{1}{2}(K_0 + K_1)$ is a lens,
then there exists $x_0 \in \mathbb{R}^n$ such that $K_0 = M + x_0$ and $K_1 = M - x_0$. -/
theorem exists_translate_eq_of_avg_isLens {n : ℕ} (hn : n ≠ 1) {K₀ K₁ : BallBody n}
    (hM : IsLens (BallBody.avg K₀ K₁).1) :
    ∃ x₀ : Eucl n,
      K₀ = (BallBody.avg K₀ K₁).translate x₀ ∧
      K₁ = (BallBody.avg K₀ K₁).translate (-x₀) := by
  obtain ⟨z, c, hz, hM_eq⟩ := IsLens.exists_eq_translate_symmLens hM
  have havg_tr : BallBody.avg (K₀.translate (-c)) (K₁.translate (-c)) = symmLens z hz := by
    rw [avg_translate, hM_eq, BallBody.translate_translate, add_neg_cancel,
      BallBody.translate_zero]
  obtain ⟨x₀, hx₀_0, hx₀_1⟩ := exists_translate_eq_of_avg_eq_symmLens hn hz havg_tr
  refine ⟨x₀, ?_, ?_⟩
  · calc K₀ = (K₀.translate (-c)).translate c := by
          rw [BallBody.translate_translate, neg_add_cancel, BallBody.translate_zero]
      _ = ((symmLens z hz).translate x₀).translate c := by rw [hx₀_0]
      _ = ((symmLens z hz).translate c).translate x₀ := by
          rw [BallBody.translate_translate, BallBody.translate_translate, add_comm]
      _ = (BallBody.avg K₀ K₁).translate x₀ := by rw [← hM_eq]
  · calc K₁ = (K₁.translate (-c)).translate c := by
          rw [BallBody.translate_translate, neg_add_cancel, BallBody.translate_zero]
      _ = ((symmLens z hz).translate (-x₀)).translate c := by rw [hx₀_1]
      _ = ((symmLens z hz).translate c).translate (-x₀) := by
          rw [BallBody.translate_translate, BallBody.translate_translate, add_comm]
      _ = (BallBody.avg K₀ K₁).translate (-x₀) := by rw [← hM_eq]

end Papers.arxiv_2503_02599
