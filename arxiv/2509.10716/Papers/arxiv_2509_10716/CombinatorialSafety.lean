module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Rademacher
public import Papers.arxiv_2509_10716.SortingAndCombinatorialCBF

/-!
# Section III (Part 2): Combinatorial Safety (Theorem 1) and Order-Statistic Chain Rule

Formalizes the nonsmooth subgradient and order-statistic chain-rule proof of Theorem 1
(Combinatorial Safety), almost-everywhere differentiability for Eq. (17) via Rademacher's theorem,
the extended class-$\mathcal{K}$ Dini comparison lemma, and closed-loop forward invariance from
Section III of Ong, Lee, Molnar, Panagou, and Ames (`arXiv:2509.10716v2`):

1. **Nonsmooth Subgradient and Order-Statistic Chain Rule (Proof of Theorem 1, p. 3)**:
   - Active gradient convex hull (`activeGradConvexHull`) bridged to
     `VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.kthLargest j)`.
   - Directional inner-product chain rule `inner_ctrlAffineSys_mem_convexHull_barrierDeriv`.
   - Trajectory right-Dini and classical-derivative chain rule (`dini_maxR_comp_sandwich`,
     `deriv_maxR_comp_mem_convexHull_barrierDeriv`).
2. **Theorem 1 (Combinatorial Safety, Eqs. (16)–(17))**:
   - Active subgradient and trajectory differential inequality for the top-$r$ order statistics
     ($j \le r$ in 0-indexed `Fin p`): `inner_activeGradConvexHull_ge_neg_alpha`,
     `orderStatistic_dini_and_deriv_ge_neg_alpha`, and almost-everywhere differentiability
     `ae_differentiableAt_and_deriv_maxR_ge_neg_alpha` (Eq. (17)).
   - General Dini comparison principle `nonneg_of_lowerRightDini_ge_neg_extendedClassK`.
   - Closed-loop forward invariance and $p$-choose-$r$ cardinality guarantee
     `combinatorialSafety_isForwardInvariantOn` (Theorem 1).

See `Papers.«arxiv-2509.10716».CombinatorialCBFQP` for the minimum-norm CBF-QP (Eq. (18)), Slater
open-neighborhood well-posedness, and continuity of the CBF-QP controller, and
`Papers.«arxiv-2509.10716».SurveillanceAndErrata` for the $j > r$ errata counterexample and
Example 2 (multi-agent circular surveillance).
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ## 1. Nonsmooth Subgradient and Order-Statistic Chain Rule (Proof of Theorem 1) -/

section SubgradientAndChainRule

variable {n m p : ℕ}

/-- Convex hull of the active primitive gradients at state $\mathbf{x}$ for the $(j+1)$-th largest
order statistic (proof of Theorem 1, p. 3):
$\mathrm{co} \bigcup_{k \in \mathcal{K}_j(\mathbf{x})}
\left\{\frac{\partial h_k}{\partial \mathbf{x}}(\mathbf{x})\right\}$. -/
def activeGradConvexHull (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ ((fun k : Fin p ↦ gradient (h k) x) '' (activeCBFIndices j h x : Set (Fin p)))

theorem activeGradConvexHull_def (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeGradConvexHull j h x =
      convexHull ℝ ((fun k : Fin p ↦ gradient (h k) x) ''
        (activeCBFIndices j h x : Set (Fin p))) := by
  rfl

/-- Bridge between `activeGradConvexHull` and `VariationalAnalysis.clarkeGradSubdiff` of
`VariationalAnalysis.kthLargest j`: `activeGradConvexHull j h x` is the image of
`clarkeGradSubdiff (kthLargest j) (h(x))` under the transpose Jacobian map
$d \mapsto \sum_{k=1}^p d_k \nabla h_k(\mathbf{x})$. -/
theorem activeGradConvexHull_eq_image_clarkeGradSubdiff
    (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let Φ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun d ↦ ∑ k : Fin p, d.ofLp k • gradient (h k) x
        map_add' := fun d₁ d₂ ↦ by
          simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c d ↦ by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum] }
    activeGradConvexHull j h x =
      Φ '' VariationalAnalysis.clarkeGradSubdiff
        (VariationalAnalysis.kthLargest j) (WithLp.toLp 2 (fun k ↦ h k x)) := by
  intro Φ
  rw [activeGradConvexHull_def, activeCBFIndices_def,
    VariationalAnalysis.clarkeGradSubdiff_kthLargest_eq_convexHull,
    Φ.image_convexHull, ← Set.image_comp]
  congr 2
  ext k
  simp only [Function.comp_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- For every
$\xi \in \mathrm{co} \bigcup_{k \in \mathcal{K}_j(\mathbf{x})} \{\nabla h_k(\mathbf{x})\}$
and every control input $\mathbf{u} \in \mathbb{R}^m$, the directional inner product
$\langle \xi, \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u} \rangle$ lies in
$\mathrm{co} \bigcup_{k \in \mathcal{K}_j(\mathbf{x})} \{\dot{h}_k(\mathbf{x}, \mathbf{u})\}$
(proof of Theorem 1, lines 453–454). -/
theorem inner_ctrlAffineSys_mem_convexHull_barrierDeriv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin p) {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ∀ k, DifferentiableAt ℝ (h k) x)
    (u : EuclideanSpace ℝ (Fin m))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ activeGradConvexHull j h x) :
    ⟪ξ, ctrlAffineSys f g x u⟫_ℝ ∈
      convexHull ℝ ((fun k : Fin p ↦ barrierDeriv f g (h k) x u) ''
        (activeCBFIndices j h x : Set (Fin p))) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (innerSL ℝ (ctrlAffineSys f g x u)).toLinearMap
  have himg : L '' activeGradConvexHull j h x =
      convexHull ℝ ((fun k : Fin p ↦ barrierDeriv f g (h k) x u) ''
        (activeCBFIndices j h x : Set (Fin p))) := by
    rw [activeGradConvexHull_def, L.image_convexHull, ← Set.image_comp]
    congr 2
    ext k
    simp only [Function.comp_apply, L, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_comm (ctrlAffineSys f g x u), barrierDeriv_eq_inner_gradient f g (hh k) u]
  rw [← himg]
  refine ⟨ξ, hξ, ?_⟩
  simp [L, real_inner_comm]

/-- **Active barrier inequality for the $r$ largest order statistics ($j \le r$, proof of Theorem 1,
p. 3)**:
If a feedback controller $\mathbf{k}$ satisfies the combinatorial barrier condition (16) at
$\mathbf{x}$ with pivot $h(\mathbf{x}) = \max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$, then for every
rank $j \le r$ and every active index $k \in \mathcal{K}_j(\mathbf{x})$,
$\dot{h}_k(\mathbf{x}, \mathbf{k}(\mathbf{x})) \ge -\alpha(h_k(\mathbf{x})) =
-\alpha(\max^{j+1} \{h_\ell(\mathbf{x})\}_{\ell=1}^p)$. -/
theorem barrierDeriv_ge_neg_alpha_of_mem_activeCBFIndices
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {j r : Fin p} (hjr : j ≤ r) {x : EuclideanSpace ℝ (Fin n)}
    (hBC : ∀ k : Fin p, -α (pivotShift (maxR r h) (h k) x) ≤
      barrierDeriv f g (h k) x (k_ctrl x))
    {k : Fin p} (hk : k ∈ activeCBFIndices j h x) :
    -α (h k x) ≤ barrierDeriv f g (h k) x (k_ctrl x) ∧
    -α (maxR j h x) ≤ barrierDeriv f g (h k) x (k_ctrl x) := by
  obtain ⟨hpiv, hkeq⟩ := pivotShift_maxR_of_mem_activeCBFIndices hjr h x hk
  have h1 : -α (h k x) ≤ barrierDeriv f g (h k) x (k_ctrl x) := by
    simpa only [hpiv] using hBC k
  exact ⟨h1, hkeq ▸ h1⟩

/-- **Subgradient barrier inequality for $j \le r$ (proof of Theorem 1, p. 3)**:
Under the combinatorial barrier condition (16) at $\mathbf{x}$, for every rank $j \le r$ (and in
particular for $j = r$), every subgradient $\xi \in \mathrm{activeGradConvexHull}\ j\ h\ \mathbf{x}$
satisfies
$\langle \xi, \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{k}(\mathbf{x}) \rangle
\ge -\alpha(\max^{j+1} \{h_k(\mathbf{x})\}_{k=1}^p)$. -/
theorem inner_activeGradConvexHull_ge_neg_alpha
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {j r : Fin p} (hjr : j ≤ r) {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ k, DifferentiableAt ℝ (h k) x)
    (hBC : ∀ k : Fin p, -α (pivotShift (maxR r h) (h k) x) ≤
      barrierDeriv f g (h k) x (k_ctrl x))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ activeGradConvexHull j h x) :
    -α (maxR j h x) ≤ ⟪ξ, ctrlAffineSys f g x (k_ctrl x)⟫_ℝ := by
  have hmem := inner_ctrlAffineSys_mem_convexHull_barrierDeriv f g j hh (k_ctrl x) hξ
  have hsub : convexHull ℝ ((fun k : Fin p ↦ barrierDeriv f g (h k) x (k_ctrl x)) ''
      (activeCBFIndices j h x : Set (Fin p))) ⊆ Ici (-α (maxR j h x)) := by
    refine convexHull_min ?_ (convex_Ici _)
    rintro _ ⟨k, hk, rfl⟩
    exact (barrierDeriv_ge_neg_alpha_of_mem_activeCBFIndices hjr hBC hk).2
  exact hsub hmem

private lemma maxR_sandwich_of_active_sep (j : Fin p)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n))
    (hgt : ∀ i ∈ VariationalAnalysis.activeGtIdx j (WithLp.toLp 2 (fun k ↦ h k x)),
      ∀ k ∈ activeCBFIndices j h x, h k y < h i y)
    (hlt : ∀ l ∉ VariationalAnalysis.activeGeIdx j (WithLp.toLp 2 (fun k ↦ h k x)),
      ∀ k ∈ activeCBFIndices j h x, h l y < h k y) :
    (activeCBFIndices j h x).inf' (activeCBFIndices_nonempty j h x) (fun k ↦ h k y) ≤
      maxR j h y ∧
    maxR j h y ≤
      (activeCBFIndices j h x).sup' (activeCBFIndices_nonempty j h x) (fun k ↦ h k y) := by
  set u := WithLp.toLp 2 (fun k ↦ h k x)
  have hne := activeCBFIndices_nonempty j h x
  set m := (activeCBFIndices j h x).inf' hne (fun k ↦ h k y)
  set M := (activeCBFIndices j h x).sup' hne (fun k ↦ h k y)
  obtain ⟨k_min, hk_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ h k y)
  obtain ⟨k_max, hk_max, hmax_eq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ h k y)
  constructor
  · rw [le_maxR_iff_card_ge]
    have hsub : VariationalAnalysis.activeGeIdx j u ⊆
        Finset.univ.filter (fun i : Fin p ↦ m ≤ h i y) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (VariationalAnalysis.mem_activeGeIdx_iff.mp hi).lt_or_eq with hgt_i | heq_i
      · have hiG : i ∈ VariationalAnalysis.activeGtIdx j u :=
          VariationalAnalysis.mem_activeGtIdx_iff.mpr hgt_i
        have := hgt i hiG k_min hk_min
        linarith
      · have hiE : i ∈ activeCBFIndices j h x := by
          rw [mem_activeCBFIndices_iff, maxR_eq_kthLargest]; exact heq_i.symm
        exact Finset.inf'_le (fun k ↦ h k y) hiE
    have hlt_card := VariationalAnalysis.lt_activeGeIdx_card j u
    have hle_card := Finset.card_le_card hsub
    omega
  · by_contra hnot
    push Not at hnot
    have hcard := (le_maxR_iff_card_ge j h y (maxR j h y)).mp le_rfl
    have hsub : Finset.univ.filter (fun i : Fin p ↦ maxR j h y ≤ h i y) ⊆
        VariationalAnalysis.activeGtIdx j u := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hi_notG
      by_cases hiE : i ∈ activeCBFIndices j h x
      · have hle_M : h i y ≤ M := Finset.le_sup' (fun k ↦ h k y) hiE
        linarith
      · have hi_notGe : i ∉ VariationalAnalysis.activeGeIdx j u := by
          intro hiGe
          rcases (VariationalAnalysis.mem_activeGeIdx_iff.mp hiGe).lt_or_eq with h1 | h2
          · exact hi_notG (VariationalAnalysis.mem_activeGtIdx_iff.mpr h1)
          · exact hiE (by rw [mem_activeCBFIndices_iff, maxR_eq_kthLargest]; exact h2.symm)
        have hlt_m : h i y < h k_max y := hlt i hi_notGe k_max hk_max
        linarith
    have hle_gt := (Finset.card_le_card hsub).trans (VariationalAnalysis.activeGtIdx_card_le j u)
    omega

private lemma eventually_maxR_slope_sandwich (j : Fin p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {d : Fin p → ℝ} {t : ℝ}
    (hd : ∀ k : Fin p, HasDerivWithinAt (h k ∘ x) (d k) (Ici t) t) :
    ∀ᶠ y in 𝓝[>] t,
      (activeCBFIndices j h (x t)).inf' (activeCBFIndices_nonempty j h (x t))
        (fun k ↦ slope (h k ∘ x) t y) ≤ slope (maxR j h ∘ x) t y ∧
      slope (maxR j h ∘ x) t y ≤
        (activeCBFIndices j h (x t)).sup' (activeCBFIndices_nonempty j h (x t))
          (fun k ↦ slope (h k ∘ x) t y) := by
  set u := WithLp.toLp 2 (fun k ↦ h k (x t))
  have hcont : ∀ k : Fin p, Tendsto (h k ∘ x) (𝓝[>] t) (𝓝 (h k (x t))) :=
    fun k ↦ ((hd k).mono Ioi_subset_Ici_self).continuousWithinAt.tendsto
  have h1 : ∀ᶠ y in 𝓝[>] t,
      ∀ i ∈ VariationalAnalysis.activeGtIdx j u, ∀ k ∈ activeCBFIndices j h (x t),
        h k (x y) < h i (x y) := by
    rw [Filter.eventually_all_finset]; intro i hi
    rw [Filter.eventually_all_finset]; intro k hk
    have hlt : h k (x t) < h i (x t) := by
      rw [mem_activeCBFIndices_iff.mp hk, maxR_eq_kthLargest]
      exact VariationalAnalysis.mem_activeGtIdx_iff.mp hi
    exact (hcont k).eventually_lt (hcont i) hlt
  have h2 : ∀ᶠ y in 𝓝[>] t,
      ∀ l ∈ Finset.univ.filter (fun l ↦ l ∉ VariationalAnalysis.activeGeIdx j u),
        ∀ k ∈ activeCBFIndices j h (x t), h l (x y) < h k (x y) := by
    rw [Filter.eventually_all_finset]; intro l hl
    rw [Filter.eventually_all_finset]; intro k hk
    have hlt : h l (x t) < h k (x t) := by
      rw [mem_activeCBFIndices_iff.mp hk, maxR_eq_kthLargest]
      exact lt_of_not_ge
        (by simpa [VariationalAnalysis.mem_activeGeIdx_iff] using (Finset.mem_filter.mp hl).2)
    exact (hcont l).eventually_lt (hcont k) hlt
  filter_upwards [h1, h2, self_mem_nhdsWithin] with y hy1 hy2 (hyt : t < y)
  have hsand := maxR_sandwich_of_active_sep j h (x t) (x y) hy1
    (fun l hl k hk ↦ hy2 l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩) k hk)
  have hpos : 0 < y - t := sub_pos.mpr hyt
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf'
    (activeCBFIndices_nonempty j h (x t)) (fun k ↦ h k (x y))
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.exists_mem_eq_sup'
    (activeCBFIndices_nonempty j h (x t)) (fun k ↦ h k (x y))
  constructor
  · refine (Finset.inf'_le (fun k ↦ slope (h k ∘ x) t y) hk₁).trans ?_
    rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right hpos]
    simp only [Function.comp_apply, mem_activeCBFIndices_iff.mp hk₁, ← hk₁_eq]
    exact sub_le_sub_right hsand.1 _
  · refine le_trans ?_ (Finset.le_sup' (fun k ↦ slope (h k ∘ x) t y) hk₂)
    rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right hpos]
    simp only [Function.comp_apply, mem_activeCBFIndices_iff.mp hk₂, ← hk₂_eq]
    exact sub_le_sub_right hsand.2 _

/-- **Right Dini derivative chain rule for $\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p$ (Proof of
Theorem 1, p. 3)**:
Along any trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ where each $h_k \circ \mathbf{x}$
has right derivative $d_k$ at $t$, the lower and upper right Dini derivatives of
$s \mapsto \max^j \{h_k(\mathbf{x}(s))\}_{k=1}^p$ satisfy
$\min_{k \in \mathcal{K}_j(\mathbf{x}(t))} d_k \le D_+(\max^j h \circ \mathbf{x})(t) \le
D^+(\max^j h \circ \mathbf{x})(t) \le \max_{k \in \mathcal{K}_j(\mathbf{x}(t))} d_k$. -/
theorem dini_maxR_comp_sandwich (j : Fin p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {d : Fin p → ℝ} {t : ℝ}
    (hd : ∀ k : Fin p, HasDerivWithinAt (h k ∘ x) (d k) (Ici t) t) :
    (((activeCBFIndices j h (x t)).inf'
        (activeCBFIndices_nonempty j h (x t)) d : ℝ) : EReal) ≤
      Real.lowerRightDini (maxR j h ∘ x) t ∧
    Real.upperRightDini (maxR j h ∘ x) t ≤
      (((activeCBFIndices j h (x t)).sup'
        (activeCBFIndices_nonempty j h (x t)) d : ℝ) : EReal) := by
  have hne := activeCBFIndices_nonempty j h (x t)
  set m := (activeCBFIndices j h (x t)).inf' hne d
  set M := (activeCBFIndices j h (x t)).sup' hne d
  have hslope : ∀ k : Fin p, Tendsto (slope (h k ∘ x) t) (𝓝[>] t) (𝓝 (d k)) := fun k ↦
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp ((hd k).mono Ioi_subset_Ici_self)
  constructor
  · suffices ∀ ε > (0 : ℝ), ((m - ε : ℝ) : EReal) ≤ Real.lowerRightDini (maxR j h ∘ x) t by
      generalize hL : Real.lowerRightDini (maxR j h ∘ x) t = L at this
      induction L using EReal.rec with
      | bot =>
        exact False.elim (not_le.mpr (EReal.bot_lt_coe (m - 1)) (this 1 zero_lt_one))
      | top => exact le_top
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ by
          have h1 := EReal.coe_le_coe_iff.mp (this ε hε)
          linarith
    intro ε hε
    have hall : ∀ᶠ y in 𝓝[>] t, ∀ k ∈ activeCBFIndices j h (x t),
        m - ε < slope (h k ∘ x) t y := by
      rw [Filter.eventually_all_finset]; intro k hk
      have hmk : m - ε < d k := by
        have := Finset.inf'_le d hk; linarith
      exact (hslope k).eventually (Ioi_mem_nhds hmk)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_maxR_slope_sandwich j hd, hall] with y hsand hy
    rw [EReal.coe_le_coe_iff]
    refine le_trans ?_ hsand.1
    exact Finset.le_inf' hne _ fun k hk ↦ (hy k hk).le
  · suffices ∀ ε > (0 : ℝ), Real.upperRightDini (maxR j h ∘ x) t ≤ ((M + ε : ℝ) : EReal) by
      generalize hU : Real.upperRightDini (maxR j h ∘ x) t = U at this
      induction U using EReal.rec with
      | bot => exact bot_le
      | top =>
        exact False.elim (not_le.mpr (EReal.coe_lt_top (M + 1)) (this 1 zero_lt_one))
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (this ε hε)
    intro ε hε
    have hall : ∀ᶠ y in 𝓝[>] t, ∀ k ∈ activeCBFIndices j h (x t),
        slope (h k ∘ x) t y < M + ε := by
      rw [Filter.eventually_all_finset]; intro k hk
      have hkM : d k < M + ε := by
        have := Finset.le_sup' d hk; linarith
      exact (hslope k).eventually (Iio_mem_nhds hkM)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_maxR_slope_sandwich j hd, hall] with y hsand hy
    rw [EReal.coe_le_coe_iff]
    refine hsand.2.trans ?_
    exact Finset.sup'_le hne _ fun k hk ↦ (hy k hk).le

/-- **Classical trajectory derivative inclusion for $\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p$
(Proof of Theorem 1, line 454)**:
If $t \mapsto \mathbf{x}(t)$ satisfies $\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t)) +
\mathbf{g}(\mathbf{x}(t))\mathbf{u}(t)$, each $h_k$ is differentiable at $\mathbf{x}(t)$, and
$s \mapsto \max^j \{h_k(\mathbf{x}(s))\}_{k=1}^p$ has derivative $d_{\max}$ at $t$, then
$d_{\max} \in \mathrm{co} \bigcup_{k \in \mathcal{K}_j(\mathbf{x}(t))}
\{\dot{h}_k(\mathbf{x}(t), \mathbf{u}(t))\}$. -/
theorem deriv_maxR_comp_mem_convexHull_barrierDeriv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin p) {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {t d_max : ℝ} (hh : ∀ k, DifferentiableAt ℝ (h k) (x t))
    (hx : HasDerivWithinAt x (ctrlAffineSys f g (x t) u) (Ici t) t)
    (hmax : HasDerivWithinAt (maxR j h ∘ x) d_max (Ici t) t) :
    d_max ∈ convexHull ℝ ((fun k : Fin p ↦ barrierDeriv f g (h k) (x t) u) ''
      (activeCBFIndices j h (x t) : Set (Fin p))) := by
  have hd : ∀ k : Fin p,
      HasDerivWithinAt (h k ∘ x) (barrierDeriv f g (h k) (x t) u) (Ici t) t :=
    fun k ↦ hasDerivWithinAt_comp_of_ctrlAffineSys f g (hh k) hx
  have hsand := dini_maxR_comp_sandwich j hd
  have hdini := Real.hasDerivWithinAt_Ioi_iff_dini.mp (hmax.mono Ioi_subset_Ici_self)
  rw [hdini.2, EReal.coe_le_coe_iff] at hsand
  have hup : d_max ≤ (activeCBFIndices j h (x t)).sup' (activeCBFIndices_nonempty j h (x t))
      (fun k ↦ barrierDeriv f g (h k) (x t) u) := by
    have h2 := hsand.2; rwa [hdini.1, EReal.coe_le_coe_iff] at h2
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf'
    (activeCBFIndices_nonempty j h (x t)) (fun k ↦ barrierDeriv f g (h k) (x t) u)
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.exists_mem_eq_sup'
    (activeCBFIndices_nonempty j h (x t)) (fun k ↦ barrierDeriv f g (h k) (x t) u)
  have hseg : d_max ∈ segment ℝ (barrierDeriv f g (h k₁) (x t) u)
      (barrierDeriv f g (h k₂) (x t) u) := by
    rw [segment_eq_Icc (by linarith [hsand.1])]
    exact ⟨by linarith [hsand.1], by linarith [hup]⟩
  have hmem₁ : barrierDeriv f g (h k₁) (x t) u ∈
      (fun k : Fin p ↦ barrierDeriv f g (h k) (x t) u) ''
        (activeCBFIndices j h (x t) : Set (Fin p)) := ⟨k₁, hk₁, rfl⟩
  have hmem₂ : barrierDeriv f g (h k₂) (x t) u ∈
      (fun k : Fin p ↦ barrierDeriv f g (h k) (x t) u) ''
        (activeCBFIndices j h (x t) : Set (Fin p)) := ⟨k₂, hk₂, rfl⟩
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hmem₁) (subset_convexHull ℝ _ hmem₂) hseg

end SubgradientAndChainRule

/-! ## 2. Theorem 1: Combinatorial Safety, Eq. (17) a.e., and Continuous CBF-QP -/

section CombinatorialSafetyTheorem

variable {n m p : ℕ}

/-- **Order-statistic differential inequality for the top-$r$ constraints ($j \le r$, Eq. (17) of
Theorem 1)**:
Along any solution $\mathbf{x}(t)$ of the closed-loop system
$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{k}(\mathbf{x})$ in a
domain $\mathcal{D}$ where $\mathbf{k}$ satisfies the combinatorial barrier condition (16), for
every rank $j \le r$ (the $r$ largest order statistics $\max^1, \dots, \max^r$) and every time
$t \ge 0$:
1. $D_+(\max^j \{h_k(\mathbf{x}(\cdot))\}_{k=1}^p)(t) \ge
   -\alpha(\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p)$,
2. Whenever $s \mapsto \max^j \{h_k(\mathbf{x}(s))\}_{k=1}^p$ has right derivative $d$ at $t$,
   $d \ge -\alpha(\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p)$. -/
theorem orderStatistic_dini_and_deriv_ge_neg_alpha
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {j r : Fin p}
    (hh : ∀ z ∈ D, ∀ k, DifferentiableAt ℝ (h k) z)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (maxR r h) α k_ctrl D)
    (hx : ODE.IsGlobalForwardODESol (closedLoopField f g k_ctrl) D x₀ x)
    (hjr : j ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    ((-α (maxR j h (x t)) : ℝ) : EReal) ≤ Real.lowerRightDini (maxR j h ∘ x) t ∧
    ∀ d : ℝ, HasDerivWithinAt (maxR j h ∘ x) d (Ici t) t → -α (maxR j h (x t)) ≤ d := by
  have hxt : x t ∈ D := hx.mem_domain ht
  have hcl_eq : closedLoopField f g k_ctrl (x t) = ctrlAffineSys f g (x t) (k_ctrl (x t)) := by
    rw [closedLoopField_def, ctrlAffineSys_def]
  have hd : ∀ k : Fin p,
      HasDerivWithinAt (h k ∘ x) (barrierDeriv f g (h k) (x t) (k_ctrl (x t))) (Ici t) t :=
    fun k ↦ hasDerivWithinAt_comp_of_ctrlAffineSys f g (hh (x t) hxt k)
      (hcl_eq ▸ (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht))
  have hsand := (dini_maxR_comp_sandwich j hd).1
  have hBC' : ∀ k : Fin p, -α (pivotShift (maxR r h) (h k) (x t)) ≤
      barrierDeriv f g (h k) (x t) (k_ctrl (x t)) := by
    rw [satisfiesCombinatorialBarrierCondOn_def] at hBC
    exact hBC (x t) hxt
  have hle_inf : -α (maxR j h (x t)) ≤
      (activeCBFIndices j h (x t)).inf' (activeCBFIndices_nonempty j h (x t))
        (fun k ↦ barrierDeriv f g (h k) (x t) (k_ctrl (x t))) :=
    Finset.le_inf' (activeCBFIndices_nonempty j h (x t)) _ fun k hk ↦
      (barrierDeriv_ge_neg_alpha_of_mem_activeCBFIndices hjr hBC' hk).2
  have hdini : ((-α (maxR j h (x t)) : ℝ) : EReal) ≤ Real.lowerRightDini (maxR j h ∘ x) t :=
    (EReal.coe_le_coe_iff.mpr hle_inf).trans hsand
  refine ⟨hdini, fun d hd_max ↦ ?_⟩
  have h1 := (Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd_max.mono Ioi_subset_Ici_self)).2
  rw [h1, EReal.coe_le_coe_iff] at hdini
  exact hdini

/-- **Almost-everywhere differentiability and Eq. (17) bound for $j \le r$ (Theorem 1, p. 3)**:
Under continuous dynamics $\mathbf{f}, \mathbf{g}_i$, a continuous feedback controller
$\mathbf{k}$ on $\mathcal{D}$ satisfying (16), and $C^1$ primitive barriers $\{h_k\}_{k=1}^p$,
along any forward solution $\mathbf{x}(t)$ in $\mathcal{D}$ the function
$t \mapsto \max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p$ is locally Lipschitz on $[0, \infty)$, hence
differentiable at almost every $t \ge 0$ (by Rademacher's theorem), and satisfies Eq. (17):
$$\frac{d}{dt} \bigl(\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p\bigr) \ge
-\alpha\bigl(\max^j \{h_k(\mathbf{x}(t))\}_{k=1}^p\bigr)$$
for all $j \le r$ at almost every $t \ge 0$. -/
theorem ae_differentiableAt_and_deriv_maxR_ge_neg_alpha
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {j r : Fin p}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hk_cont : ContinuousOn k_ctrl D) (hh : ∀ k, ContDiff ℝ 1 (h k))
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (maxR r h) α k_ctrl D)
    (hx : ODE.IsGlobalForwardODESol (closedLoopField f g k_ctrl) D x₀ x)
    (hjr : j ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      DifferentiableAt ℝ (maxR j h ∘ x) t ∧
      -α (maxR j h (x t)) ≤ deriv (maxR j h ∘ x) t := by
  have hcl_cont : ContinuousOn (closedLoopField f g k_ctrl) D := by
    have heq : closedLoopField f g k_ctrl =
        fun z ↦ f z + ∑ i : Fin m, (k_ctrl z).ofLp i • g i z :=
      funext fun z ↦ closedLoopField_def f g k_ctrl z
    rw [heq]
    have hsum : ∀ s : Finset (Fin m),
        ContinuousOn (fun z ↦ ∑ i ∈ s, (k_ctrl z).ofLp i • g i z) D := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have h1 : (fun z ↦ ∑ i ∈ insert a s, (k_ctrl z).ofLp i • g i z) =
            fun z ↦ (k_ctrl z).ofLp a • g a z + ∑ i ∈ s, (k_ctrl z).ofLp i • g i z :=
          funext fun z ↦ Finset.sum_insert ha
        rw [h1]
        exact (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) a).comp_continuousOn hk_cont).smul
          (hg a).continuousOn).add ih
    exact hf.continuousOn.add (hsum Finset.univ)
  have hIoo_ae : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) ((N : ℝ) + 1)),
      DifferentiableAt ℝ (maxR j h ∘ x) t := by
    intro N
    set T : ℝ := (N : ℝ) + 1
    have hT_pos : 0 < T := by positivity
    have hx_cont_Icc : ContinuousOn x (Icc 0 T) :=
      hx.continuousOn.mono Icc_subset_Ici_self
    have hx_maps : MapsTo x (Icc 0 T) D := fun t ht ↦ hx.mem_domain ht.1
    have hbd_each : ∀ k : Fin p, ∃ C : NNReal,
        LipschitzOnWith C (h k ∘ x) (Icc 0 T) := by
      intro k
      have hd_cont : ContinuousOn (fun t ↦ barrierDeriv f g (h k) (x t) (k_ctrl (x t)))
          (Icc 0 T) := by
        have heq : (fun t ↦ barrierDeriv f g (h k) (x t) (k_ctrl (x t))) =
            fun t ↦ fderiv ℝ (h k) (x t) (closedLoopField f g k_ctrl (x t)) := by
          ext t
          rw [barrierDeriv_eq_fderiv_ctrlAffineSys, ctrlAffineSys_def, ← closedLoopField_def]
        rw [heq]
        exact ((hh k).continuous_fderiv one_ne_zero).continuousOn.comp hx_cont_Icc
          (mapsTo_univ _ _) |>.clm_apply (hcl_cont.comp hx_cont_Icc hx_maps)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
      refine ⟨Real.toNNReal (max M 0), lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
      rw [Real.coe_toNNReal _ (le_max_right M 0), dist_eq_norm, dist_eq_norm]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := h k ∘ x) (f' := fun r ↦ barrierDeriv f g (h k) (x r) (k_ctrl (x r)))
        (C := max M 0)
        (fun r hr ↦ by
          have hcl_r : closedLoopField f g k_ctrl (x r) =
              ctrlAffineSys f g (x r) (k_ctrl (x r)) := by
            rw [closedLoopField_def, ctrlAffineSys_def]
          exact (hasDerivWithinAt_comp_of_ctrlAffineSys f g
            ((hh k).differentiable one_ne_zero (x r))
            (hcl_r ▸ hx.hasDerivWithinAt hr.1)).mono Icc_subset_Ici_self)
        (fun r hr ↦ (hM r hr).trans (le_max_left M 0)) (convex_Icc (0 : ℝ) T) ht hs
      simpa only [Function.comp_apply] using hmvt
    choose Ck hCk using hbd_each
    let Cmax : NNReal := Finset.univ.sup Ck
    have hCmax : ∀ k : Fin p, LipschitzOnWith Cmax (h k ∘ x) (Icc 0 T) :=
      fun k ↦ (hCk k).weaken (Finset.le_sup (Finset.mem_univ k))
    have hvec_lip : LipschitzOnWith (p * Cmax)
        (fun t ↦ WithLp.toLp 2 (fun k : Fin p ↦ h k (x t))) (Icc 0 T) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      have hdist_le : dist (WithLp.toLp 2 (fun k : Fin p ↦ h k (x s)))
          (WithLp.toLp 2 (fun k : Fin p ↦ h k (x t))) ≤
          ∑ k : Fin p, dist (h k (x s)) (h k (x t)) := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsub : ∀ k : Fin p,
            ‖(WithLp.toLp 2 (fun k : Fin p ↦ h k (x s)) -
              WithLp.toLp 2 (fun k : Fin p ↦ h k (x t))).ofLp k‖ =
            dist (h k (x s)) (h k (x t)) := fun k ↦ by
          rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Real.norm_eq_abs,
            Real.dist_eq]
        simp_rw [hsub]
        refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ dist_nonneg, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ dist_nonneg
      have hsum_le : ∑ k : Fin p, dist (h k (x s)) (h k (x t)) ≤
          ∑ _k : Fin p, (Cmax : ℝ) * dist s t :=
        Finset.sum_le_sum fun k _ ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hCmax k)) s hs t ht
      calc dist (WithLp.toLp 2 (fun k : Fin p ↦ h k (x s)))
            (WithLp.toLp 2 (fun k : Fin p ↦ h k (x t)))
          ≤ ∑ _k : Fin p, (Cmax : ℝ) * dist s t := hdist_le.trans hsum_le
        _ = ((p * Cmax : NNReal) : ℝ) * dist s t := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hmax_lip : LipschitzOnWith (p * Cmax) (maxR j h ∘ x) (Icc 0 T) := by
      have hcomp : maxR j h ∘ x =
          VariationalAnalysis.kthLargest j ∘ fun t ↦ WithLp.toLp 2 (fun k ↦ h k (x t)) := by
        ext t; exact maxR_eq_kthLargest j h (x t)
      rw [hcomp]
      simpa using (VariationalAnalysis.lipschitzWith_one_kthLargest j).comp_lipschitzOnWith
        hvec_lip
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc 0 T := fun t ↦
      ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
    have hclamp_lip : LipschitzWith 1 clamp := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      simp only [clamp, NNReal.coe_one, one_mul, Real.dist_eq]
      have hstep : ∀ a b : ℝ, max 0 (min T a) - max 0 (min T b) ≤ |a - b| := by
        intro a b
        have h1 : 0 ≤ |a - b| + max 0 (min T b) := by
          linarith [le_max_left 0 (min T b), abs_nonneg (a - b)]
        have h2 : min T a ≤ |a - b| + max 0 (min T b) := by
          have hmb : min T b ≤ max 0 (min T b) := le_max_right 0 (min T b)
          rcases le_total T b with htb | htb
          · have hTb : T ≤ max 0 (min T b) := by linarith [min_eq_left htb]
            linarith [min_le_left T a, abs_nonneg (a - b)]
          · have hbb : b ≤ max 0 (min T b) := by linarith [min_eq_right htb]
            linarith [min_le_right T a, le_abs_self (a - b)]
        exact sub_le_iff_le_add.mpr (max_le h1 h2)
      rw [abs_le]
      exact ⟨by have := hstep t s; rw [abs_sub_comm] at this; linarith, hstep s t⟩
    have hφ_lip : LipschitzWith (p * Cmax) ((maxR j h ∘ x) ∘ clamp) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      calc dist ((maxR j h ∘ x) (clamp s)) ((maxR j h ∘ x) (clamp t))
          ≤ ((p * Cmax : NNReal) : ℝ) * dist (clamp s) (clamp t) :=
            (lipschitzOnWith_iff_dist_le_mul.mp hmax_lip) (clamp s) (hclamp_mem s)
              (clamp t) (hclamp_mem t)
        _ ≤ ((p * Cmax : NNReal) : ℝ) * dist s t := by
            have h1 := (lipschitzWith_iff_dist_le_mul.mp hclamp_lip) s t
            simp only [NNReal.coe_one, one_mul] at h1
            exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
    have hae := hφ_lip.ae_differentiableAt (μ := volume)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t hdiff ht
    have hev : ((maxR j h ∘ x) ∘ clamp) =ᶠ[𝓝 t] (maxR j h ∘ x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [Function.comp_apply, clamp, min_eq_right hs.2.le, max_eq_right hs.1.le]
    exact hev.differentiableAt_iff.mp hdiff
  have hIoi_ae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), DifferentiableAt ℝ (maxR j h ∘ x) t := by
    have hcov : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (0 : ℝ) ((N : ℝ) + 1) := by
      ext t; simp only [Set.mem_Ioi, mem_iUnion, Set.mem_Ioo]
      exact ⟨fun ht ↦ ⟨Nat.floor t, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcov, ae_restrict_iUnion_iff]
    exact hIoo_ae
  have hIci_ae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), DifferentiableAt ℝ (maxR j h ∘ x) t := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  filter_upwards [hIci_ae, ae_restrict_mem measurableSet_Ici] with t hdiff ht
  refine ⟨hdiff, ?_⟩
  exact (orderStatistic_dini_and_deriv_ge_neg_alpha
    (fun z _ k ↦ (hh k).differentiable one_ne_zero z) hBC hx hjr ht).2
    (deriv (maxR j h ∘ x) t) hdiff.hasDerivAt.hasDerivWithinAt

/-- **General Extended Class-$\mathcal{K}$ Dini Comparison Lemma**:
If $\phi : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, \infty)$ with $\phi(0) \ge 0$,
$\alpha \in \mathcal{K}^{\rm e}$, and $D_+ \phi(t) \ge -\alpha(\phi(t))$ for all $t \ge 0$ with
$\phi(t) < 0$, then $\phi(t) \ge 0$ for all $t \ge 0$. -/
theorem nonneg_of_lowerRightDini_ge_neg_extendedClassK
    {φ α : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) (hα : ODE.IsExtendedClassK α)
    (hφ0 : 0 ≤ φ 0)
    (hdini : ∀ t, 0 ≤ t → φ t < 0 → ((-α (φ t) : ℝ) : EReal) ≤ Real.lowerRightDini φ t)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := by
  by_contra hlt
  push Not at hlt
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have hA_closed : IsClosed A :=
    (hφ.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hφ0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
  have hneg_after : ∀ s ∈ Ioc t₀ t, φ s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt hs.1 (le_csSup hA_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have hmono : MonotoneOn φ (Icc t₀ t) := by
    refine Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Icc t₀ t)
      (hφ.mono (fun s hs ↦ ht₀_mem.1.1.trans hs.1)) (countable_singleton t₀) fun s hs ↦ ?_
    have hs_gt : t₀ < s := lt_of_le_of_ne hs.1.1 (Ne.symm (by simpa using hs.2))
    have hφs_neg : φ s < 0 := hneg_after s ⟨hs_gt, hs.1.2⟩
    have hα_pos : 0 < -α (φ s) := neg_pos.mpr (hα.neg_of_neg hφs_neg)
    exact (EReal.coe_nonneg.mpr hα_pos.le).trans
      ((hdini s (ht₀_mem.1.1.trans hs.1.1) hφs_neg).trans
        (Real.lowerRightDini_le_upperRightDini φ s))
  have hle : φ t₀ ≤ φ t := hmono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  linarith [ht₀_mem.2]

/-- **Theorem 1 (Combinatorial Safety — Forward Invariance and $p$-choose-$r$ Satisfaction,
Eqs. (16)–(17))**:
Let $h(\mathbf{x}) = \max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ be constructed from primitive $C^1$
functions $\{h_k\}_{k=1}^p$ via (11) and let $\alpha \in \mathcal{K}^{\rm e}$. Any state-feedback
controller $\mathbf{k} : \mathbb{R}^n \to \mathbb{R}^m$ satisfying the combinatorial barrier
condition (16) on a domain $\mathcal{D}$ renders the safe set
$\mathcal{C} = \{\max^r h \ge 0\}$ forward invariant on $\mathcal{D}$, and for every initial state
$\mathbf{x}_0 \in \mathcal{C}$ and every time $t \ge 0$, at least $r + 1$ indices $k \in [p]$
satisfy $h_k(\mathbf{x}(t)) \ge 0$. -/
theorem combinatorialSafety_isForwardInvariantOn
    (r : Fin p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hα : ODE.IsExtendedClassK α)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (maxR r h) α k_ctrl D) :
    ODE.IsForwardInvariantOn (closedLoopField f g k_ctrl) D (ODE.superlevelSafeSet (maxR r h)) ∧
    (∀ x₀ ∈ ODE.superlevelSafeSet (maxR r h), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalForwardODESol (closedLoopField f g k_ctrl) D x₀ x →
      ∀ t, 0 ≤ t →
        r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ 0 ≤ h k (x t)).card) := by
  have hinv : ODE.IsForwardInvariantOn (closedLoopField f g k_ctrl) D
      (ODE.superlevelSafeSet (maxR r h)) := by
    intro x₀ hx₀ x hx t ht
    rw [ODE.mem_superlevelSafeSet_iff] at hx₀ ⊢
    have hcont : ContinuousOn (maxR r h ∘ x) (Ici 0) :=
      (continuous_maxR r fun k ↦ (hh k).continuous).continuousOn.comp hx.continuousOn
        (mapsTo_univ _ _)
    refine nonneg_of_lowerRightDini_ge_neg_extendedClassK hcont hα
      (by simpa [hx.apply_zero] using hx₀) (fun s hs _ ↦ ?_) ht
    exact (orderStatistic_dini_and_deriv_ge_neg_alpha
      (fun z _ k ↦ (hh k).differentiable one_ne_zero z) hBC hx le_rfl hs).1
  refine ⟨hinv, fun x₀ hx₀ x hx t ht ↦ ?_⟩
  rw [← mem_safeSet_maxR_iff]
  exact hinv x₀ hx₀ x hx t ht

end CombinatorialSafetyTheorem

end

end Papers.arxiv_2509_10716
