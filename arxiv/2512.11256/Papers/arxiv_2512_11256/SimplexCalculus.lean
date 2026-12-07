module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.MulAction

/-!
# Unit Simplex, Taylor-Remainder Bounds, and Euclidean Pair Calculus

Shared simplex geometry, Taylor-remainder estimates, Euclidean pair equivalences, inner-product
simplex variance bounds, and $C^2$ Lipschitz-derivative helpers for Villanueva, Oravec, Paulen,
and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control Lyapunov Functions*
(`arXiv:2512.11256v2`).

## Main declarations

- `Papers.arxiv_2512_11256.UnitSimplex`, `Papers.arxiv_2512_11256.unitSimplex_eq`,
  `Papers.arxiv_2512_11256.mem_unitSimplex_iff`: unit simplex $\Delta_n \subset \mathbb{R}^n$.
- `Papers.arxiv_2512_11256.simplexPairDiameter`,
  `Papers.arxiv_2512_11256.simplexPairDiameter_nonneg`,
  `Papers.arxiv_2512_11256.norm_sub_convexComb_le_simplexPairDiameter`: pairwise diameter on
  $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$.
- `Papers.arxiv_2512_11256.norm_sub_fderiv_le_of_lipschitz_fderiv`,
  `Papers.arxiv_2512_11256.norm_sub_fderiv_le_half_mul_of_lipschitz_fderiv`,
  `Papers.arxiv_2512_11256.sum_smul_sub_eq_zero`,
  `Papers.arxiv_2512_11256.sum_sub_fderiv_le_sum_sq`,
  `Papers.arxiv_2512_11256.norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv`,
  `Papers.arxiv_2512_11256.sum_mul_sq_le_simplexPairDiameter_sq`,
  `Papers.arxiv_2512_11256.stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv`: Taylor
  remainder and quadratic simplex Jensen / concavity-defect bounds.
- `Papers.arxiv_2512_11256.euclidPairEquiv`,
  `Papers.arxiv_2512_11256.norm_pair_le_norm_euclidPairEquiv`,
  `Papers.arxiv_2512_11256.euclidPairEquiv_sum_simplex`: linear equivalence identifying
  $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$ with
  $\mathbb{R}^{n_{\mathrm{x}} + n_{\mathrm{u}}}$ in the Euclidean norm.
- `Papers.arxiv_2512_11256.sum_mul_norm_sq_sub_le_max`,
  `Papers.arxiv_2512_11256.sum_mul_norm_sub_le_max`,
  `Papers.arxiv_2512_11256.sum_mul_norm_sq_sub_le_euclid`,
  `Papers.arxiv_2512_11256.norm_simplex_jensen_euclid_le_of_lipschitz_fderiv`: inner-product
  simplex variance and tight Euclidean simplex Jensen bounds.
- `Papers.arxiv_2512_11256.exists_lipschitz_fderiv_of_contDiff_isCompact`,
  `Papers.arxiv_2512_11256.exists_lipschitz_fderiv_euclid_of_contDiff_isCompact`: Lipschitz
  Fréchet derivative constants on compact convex domains for $C^2$ maps.
-/

public section

namespace Papers.arxiv_2512_11256

/-! ### Unit Simplex and Pairwise Diameter -/

/-- Unit simplex
$\Delta_n = \{ \theta \in \mathbb{R}^n \mid \theta \ge 0,\; \sum_{i=1}^n \theta_i = 1 \}$
(`CLF.tex` Section 2 Notation), realized as the canonical weight-vector range of
`Convexity.StdSimplex ℝ (Fin n)`. -/
abbrev UnitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ))

@[simp]
theorem unitSimplex_eq (n : ℕ) :
    UnitSimplex n = {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1} := by
  ext θ
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

theorem mem_unitSimplex_iff {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ UnitSimplex n ↔ (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Pairwise diameter of $(v_1, u_1), \ldots, (v_{n_{\mathrm{x}}+1}, u_{n_{\mathrm{x}}+1})$ in the
product norm on $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$. -/
noncomputable def simplexPairDiameter {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)

theorem simplexPairDiameter_def {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) :
    simplexPairDiameter v u =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖) := by
  unfold simplexPairDiameter
  rfl

theorem simplexPairDiameter_nonneg {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) :
    0 ≤ simplexPairDiameter v u := by
  have h0 : (0 : ℝ) = ‖(v 0 - v 0, u 0 - u 0)‖ := by simp
  rw [h0]
  exact Finset.le_sup'
    (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
    (Finset.mem_univ (0, 0))

theorem norm_sub_convexComb_le_simplexPairDiameter {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ))
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) (i : Fin (n_x + 1)) :
    ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖ ≤ simplexPairDiameter v u := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hv_eq : (∑ j, θ j • v j) - v i = ∑ j, θ j • (v j - v i) := by
    calc
      (∑ j, θ j • v j) - v i = (∑ j, θ j • v j) - (∑ j, θ j) • v i := by rw [hθ_sum, one_smul]
      _ = ∑ j, θ j • (v j - v i) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]
  have hu_eq : (∑ j, θ j • u j) - u i = ∑ j, θ j • (u j - u i) := by
    calc
      (∑ j, θ j • u j) - u i = (∑ j, θ j • u j) - (∑ j, θ j) • u i := by rw [hθ_sum, one_smul]
      _ = ∑ j, θ j • (u j - u i) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]
  have hpair :
      ((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i) =
        ∑ j, θ j • (v j - v i, u j - u i) := by
    rw [hv_eq, hu_eq]
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hpair]
  calc
    ‖∑ j, θ j • (v j - v i, u j - u i)‖
      ≤ ∑ j, ‖θ j • (v j - v i, u j - u i)‖ := norm_sum_le _ _
    _ = ∑ j, θ j * ‖(v j - v i, u j - u i)‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg j)]
    _ ≤ ∑ j, θ j * simplexPairDiameter v u := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hθ_nonneg j)
      exact Finset.le_sup'
        (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
        (Finset.mem_univ (j, i))
    _ = simplexPairDiameter v u := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]

/-! ### Taylor-Remainder and Quadratic Simplex Jensen Bounds -/

/-- Taylor-remainder bound on a convex set `S`: if `F : E → G` is differentiable along segments in
`S` with `M`-Lipschitz Fréchet derivative `DF` on `S`, then
`‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ ^ 2` for all `p, q ∈ S`. -/
theorem norm_sub_fderiv_le_of_lipschitz_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {DF : E → E →L[ℝ] G} {S : Set E} (hS : Convex ℝ S)
    (hF : ∀ z ∈ S, HasFDerivAt F (DF z) z)
    {M : ℝ} (hDF : ∀ z ∈ S, ∀ w ∈ S, ‖DF z - DF w‖ ≤ M * ‖z - w‖)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ ^ 2 := by
  let g : E → G := fun z ↦ F z - DF q z
  have hg : ∀ z ∈ S, HasFDerivWithinAt g (DF z - DF q) S z := fun z hz ↦
    ((hF z hz).sub (DF q).hasFDerivAt).hasFDerivWithinAt
  have hseg_sub : segment ℝ q p ⊆ S := hS.segment_subset hq hp
  have hg_seg : ∀ z ∈ segment ℝ q p, HasFDerivWithinAt g (DF z - DF q) (segment ℝ q p) z :=
    fun z hz ↦ (hg z (hseg_sub hz)).mono hseg_sub
  have hbound : ∀ z ∈ segment ℝ q p, ‖DF z - DF q‖ ≤ M * ‖p - q‖ := by
    intro z hz
    by_cases hpq : p = q
    · subst hpq
      rw [segment_same] at hz
      rcases hz with rfl
      simp
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      have hM_nn : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hDF p hp q hq)) hpos
      exact (hDF z (hseg_sub hz) q hq).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM_nn)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_seg hbound
    (convex_segment q p) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  have hgeq : ‖g p - g q‖ = ‖F p - F q - DF q (p - q)‖ := by
    congr 1
    simp only [g, map_sub]
    abel
  rw [hgeq] at hmv
  calc
    ‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ * ‖p - q‖ := hmv
    _ = M * ‖p - q‖ ^ 2 := by ring

/-- Sharp factor-`1/2` Taylor-remainder bound on a convex set `S`: if `F : E → G` has
`M`-Lipschitz Fréchet derivative `DF` on `S`, then
`‖F p - F q - DF q (p - q)‖ ≤ (1 / 2) * M * ‖p - q‖ ^ 2` for all `p, q ∈ S`. -/
theorem norm_sub_fderiv_le_half_mul_of_lipschitz_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {DF : E → E →L[ℝ] G} {S : Set E} (hS : Convex ℝ S)
    (hF : ∀ z ∈ S, HasFDerivAt F (DF z) z)
    {M : ℝ} (hDF : ∀ z ∈ S, ∀ w ∈ S, ‖DF z - DF w‖ ≤ M * ‖z - w‖)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖F p - F q - DF q (p - q)‖ ≤ (1 / 2) * M * ‖p - q‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ q + t • (p - q)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    have hcombo : γ t = (1 - t) • q + t • p := by
      dsimp [γ]
      module
    rw [hcombo]
    exact hS hq hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (p - q) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (p - q)).const_add q
  let ψ : ℝ → G := fun t ↦ F (γ t) - F q - t • DF q (p - q)
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ ((DF (γ t) - DF q) (p - q)) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun s ↦ F (γ s)) (DF (γ t) (p - q)) t := by
      simpa [Function.comp_def] using
        ((hF (γ t) (hγ_mem t ht)).comp t (hγ_deriv t).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ F (γ s) - F q) (DF (γ t) (p - q)) t :=
      hcomp.sub_const (F q)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • DF q (p - q)) (DF q (p - q)) t := by
      simpa using (hasDerivAt_id' t).smul_const (DF q (p - q))
    convert h1.sub h2 using 1
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ_right : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt ψ ((DF (γ t) - DF q) (p - q)) (Set.Ici t) t :=
    fun t ht ↦ (hψ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  let B : ℝ → ℝ := fun t ↦ (1 / 2) * (M * ‖p - q‖ ^ 2) * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ M * ‖p - q‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    have hmul := hsq.const_mul ((1 / 2) * (M * ‖p - q‖ ^ 2))
    convert hmul using 1
    · ext s; dsimp [B]; ring
    · dsimp [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(DF (γ t) - DF q) (p - q)‖ ≤ B' t := by
    intro t ht
    have hγq : ‖γ t - q‖ = t * ‖p - q‖ := by
      have hsub : γ t - q = t • (p - q) := by dsimp [γ]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      ‖(DF (γ t) - DF q) (p - q)‖ ≤ ‖DF (γ t) - DF q‖ * ‖p - q‖ :=
        (DF (γ t) - DF q).le_opNorm _
      _ ≤ (M * ‖γ t - q‖) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_right
          (hDF (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht)) q hq) (norm_nonneg _)
      _ = B' t := by rw [hγq]; dsimp [B']; ring
  have ha : ‖ψ 0‖ ≤ B 0 := by simp [ψ, γ, B]
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hψ_cont hψ_right ha hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hψ1 : ψ 1 = F p - F q - DF q (p - q) := by
    have hγ1 : γ 1 = p := by dsimp [γ]; rw [one_smul]; abel
    dsimp [ψ]
    rw [hγ1, one_smul]
  have hB1 : B 1 = (1 / 2) * M * ‖p - q‖ ^ 2 := by dsimp [B]; ring
  rwa [hψ1, hB1] at h1

theorem sum_smul_sub_eq_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : Fin (n + 1) → ℝ) (hθ_sum : ∑ i, θ i = 1) (p : Fin (n + 1) → E) :
    ∑ i : Fin (n + 1), θ i • (p i - ∑ j, θ j • p j) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul, sub_self]

/-- First-order cancellation and quadratic Taylor-remainder bound for simplex averages of maps
with `M`-Lipschitz Fréchet derivative on `𝕏 ×ˢ 𝕌`. -/
theorem sum_sub_fderiv_le_sum_sq {n_x n_u : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) × (Fin n_u → ℝ) → G}
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] G}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hF : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt F (DF p) p)
    {M : ℝ} (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    let q : (Fin n_x → ℝ) × (Fin n_u → ℝ) := (∑ j, θ j • v j, ∑ j, θ j • u j)
    let r : Fin (n_x + 1) → G := fun i ↦ F (v i, u i) - F q - DF q ((v i, u i) - q)
    (∑ i : Fin (n_x + 1), θ i • (F (v i, u i) - F q) = ∑ i : Fin (n_x + 1), θ i • r i) ∧
      (∑ i : Fin (n_x + 1), θ i * ‖r i‖ ≤
        ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2)) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set q : (Fin n_x → ℝ) × (Fin n_u → ℝ) := (∑ j, θ j • v j, ∑ j, θ j • u j)
  have hq_mem : q ∈ 𝕏 ×ˢ 𝕌 := Set.mk_mem_prod
    (h𝕏.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hv i))
    (h𝕌.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hu i))
  have hq_eq : q = ∑ j, θ j • (v j, u j) := by
    ext k <;> simp [q, Prod.fst_sum, Prod.snd_sum]
  have harg : ∑ i : Fin (n_x + 1), θ i • ((v i, u i) - q) = 0 := by
    rw [hq_eq]
    exact sum_smul_sub_eq_zero θ hθ_sum (fun i ↦ (v i, u i))
  have hsum_zero : ∑ i : Fin (n_x + 1), θ i • DF q ((v i, u i) - q) = 0 := by
    have hlin :
        ∑ i : Fin (n_x + 1), θ i • DF q ((v i, u i) - q) =
          DF q (∑ i : Fin (n_x + 1), θ i • ((v i, u i) - q)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul (DF q) (θ i) _).symm
    rw [hlin, harg, map_zero]
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (norm_sub_fderiv_le_of_lipschitz_fderiv (h𝕏.prod h𝕌) hF hDF
      (Set.mk_mem_prod (hv i) (hu i)) hq_mem) (hθ_nonneg i)⟩
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, sub_sub_self]
  exact hsum_zero

/-- Weighted simplex Jensen defect bound for maps `f` whose uncurried Fréchet derivative is
`M`-Lipschitz on `𝕏 ×ˢ 𝕌`. -/
theorem norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    {M : ℝ} (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
      ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  obtain ⟨hlin_eq, hquad⟩ := sum_sub_fderiv_le_sum_sq h𝕏 h𝕌 hf hDF v hv u hu hθ
  have hdiff :
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i) =
        ∑ i : Fin (n_x + 1), θ i •
          (Function.uncurry f (v i, u i) -
            Function.uncurry f (∑ j, θ j • v j, ∑ j, θ j • u j)) := by
    calc
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)
        = (∑ i, θ i • f (v i) (u i)) -
            (∑ i, θ i) • f (∑ j, θ j • v j) (∑ j, θ j • u j) := by rw [hθ_sum, one_smul]
      _ = ∑ i, θ i • (Function.uncurry f (v i, u i) -
            Function.uncurry f (∑ j, θ j • v j, ∑ j, θ j • u j)) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_sub]
          rfl
  rw [hdiff, hlin_eq]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hquad
  rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg i)]

/-- Upper bound on the weighted squared deviation from the barycenter in terms of
`simplexPairDiameter`. -/
theorem sum_mul_sq_le_simplexPairDiameter_sq {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ))
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) ≤
      M * (simplexPairDiameter v u) ^ (2 : ℝ) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have h2 : (simplexPairDiameter v u) ^ (2 : ℝ) = (simplexPairDiameter v u) ^ (2 : ℕ) := by
    norm_num
  rw [h2]
  calc
    ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2)
      ≤ ∑ i, θ i * (M * simplexPairDiameter v u ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (hθ_nonneg i)
        have hsymm :
            ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ =
              ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖ := by
          rw [← norm_neg]
          congr 1
          ext k <;> simp
        rw [hsymm]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_convexComb_le_simplexPairDiameter v u hθ i) 2
    _ = M * simplexPairDiameter v u ^ 2 := by
        rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- Weighted simplex concavity-defect bound for stage costs `L` whose uncurried Fréchet
derivative is `M`-Lipschitz on `𝕏 ×ˢ 𝕌`. -/
theorem stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    {M : ℝ} (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) ≤
      ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  obtain ⟨hlin_eq, hquad⟩ := sum_sub_fderiv_le_sum_sq h𝕏 h𝕌 hL hDL v hv u hu hθ
  have hdiff :
      L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) =
        ∑ i : Fin (n_x + 1), θ i *
          (-(Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
            DL (∑ j, θ j • v j, ∑ j, θ j • u j)
              ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)))) := by
    have hsm :
        ∑ i : Fin (n_x + 1), θ i •
          (Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
            DL (∑ j, θ j • v j, ∑ j, θ j • u j)
              ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j))) =
        (∑ i, θ i * L (v i) (u i)) - L (∑ i, θ i • v i) (∑ i, θ i • u i) := by
      have hlin_eq' := hlin_eq
      simp only [Prod.mk_sub_mk] at hlin_eq'
      rw [← hlin_eq']
      calc
        ∑ i : Fin (n_x + 1), θ i • (Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j))
          = (∑ i, θ i * L (v i) (u i)) -
              (∑ i, θ i) * L (∑ j, θ j • v j) (∑ j, θ j • u j) := by
            simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rfl
        _ = (∑ i, θ i * L (v i) (u i)) - L (∑ i, θ i • v i) (∑ i, θ i • u i) := by
            rw [hθ_sum, one_mul]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    change _ = - ∑ i : Fin (n_x + 1), θ i •
      (Function.uncurry L (v i, u i) -
        Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
        DL (∑ j, θ j • v j, ∑ j, θ j • u j)
          ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)))
    rw [hsm]
    ring
  rw [hdiff]
  refine le_trans ?_ hquad
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hθ_nonneg i)

/-! ### Euclidean Pair Equivalence and Inner-Product Simplex Variance -/

/-- Linear equivalence identifying `(Fin n_x → ℝ) × (Fin n_u → ℝ)` with
`EuclideanSpace ℝ (Fin (n_x + n_u))`. -/
def euclidPairEquiv {n_x n_u : ℕ} :
    ((Fin n_x → ℝ) × (Fin n_u → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n_x + n_u)) where
  toFun p := (WithLp.linearEquiv 2 ℝ (Fin (n_x + n_u) → ℝ)).symm (Fin.append p.1 p.2)
  invFun y := (fun i ↦ y (Fin.castAdd n_u i), fun j ↦ y (Fin.natAdd n_x j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv y := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left,
      Fin.append_right]
  map_add' p q := by
    rw [← map_add]; congr 1; ext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c p := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right]

@[simp]
theorem euclidPairEquiv_apply_castAdd {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (i : Fin n_x) :
    euclidPairEquiv (x, u) (Fin.castAdd n_u i) = x i := by
  simp [euclidPairEquiv, Fin.append_left]

@[simp]
theorem euclidPairEquiv_apply_natAdd {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (j : Fin n_u) :
    euclidPairEquiv (x, u) (Fin.natAdd n_x j) = u j := by
  simp [euclidPairEquiv, Fin.append_right]

@[simp]
theorem euclidPairEquiv_symm_apply {n_x n_u : ℕ}
    (y : EuclideanSpace ℝ (Fin (n_x + n_u))) :
    euclidPairEquiv.symm y = (fun i ↦ y (Fin.castAdd n_u i), fun j ↦ y (Fin.natAdd n_x j)) := by
  unfold euclidPairEquiv; rfl

theorem norm_pair_le_norm_euclidPairEquiv {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    ‖(x, u)‖ ≤ ‖euclidPairEquiv (x, u)‖ := by
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    simpa [euclidPairEquiv_apply_castAdd] using
      PiLp.norm_apply_le (euclidPairEquiv (x, u)) (Fin.castAdd n_u i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro j
    simpa [euclidPairEquiv_apply_natAdd] using
      PiLp.norm_apply_le (euclidPairEquiv (x, u)) (Fin.natAdd n_x j)

theorem euclidPairEquiv_sum_simplex {n_x n_u m : ℕ}
    (x : Fin m → Fin n_x → ℝ) (u : Fin m → Fin n_u → ℝ) (θ : Fin m → ℝ) :
    (∑ b, θ b • euclidPairEquiv (x b, u b)) =
      euclidPairEquiv (∑ b, θ b • x b, ∑ b, θ b • u b) := by
  rw [← show (∑ b, θ b • (x b, u b)) = (∑ b, θ b • x b, ∑ b, θ b • u b) from by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum], map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (map_smul euclidPairEquiv (θ b) _).symm

/-- Inner-product simplex variance bound: weighted squared distance to the barycenter is at most
the squared star-radius from any simplex vertex `p a₀`. -/
theorem sum_mul_norm_sq_sub_le_max {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (p : Fin (n + 1) → H)
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n + 1)) (a₀ : Fin (n + 1)) :
    ∑ b : Fin (n + 1), θ b * ‖p b - ∑ a, θ a • p a‖ ^ 2 ≤
      (Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖) ^ 2 := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set p_bar : H := ∑ a, θ a • p a
  set R : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖
  have hsum_diff : ∑ b : Fin (n + 1), θ b • (p b - p a₀) = p_bar - p a₀ := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]; rfl
  have h_id : ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 =
      (∑ b : Fin (n + 1), θ b * ‖p b - p a₀‖ ^ 2) - ‖p_bar - p a₀‖ ^ 2 := by
    have h_exp : ∀ b : Fin (n + 1), ‖p b - p_bar‖ ^ 2 =
        ‖p b - p a₀‖ ^ 2 - 2 * inner ℝ (p b - p a₀) (p_bar - p a₀) + ‖p_bar - p a₀‖ ^ 2 :=
      fun b ↦ by rw [show p b - p_bar = (p b - p a₀) - (p_bar - p a₀) by abel, norm_sub_sq_real]
    simp_rw [h_exp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_cross : ∑ b : Fin (n + 1), θ b * (2 * inner ℝ (p b - p a₀) (p_bar - p a₀)) =
        2 * ‖p_bar - p a₀‖ ^ 2 := by
      calc
        ∑ b : Fin (n + 1), θ b * (2 * inner ℝ (p b - p a₀) (p_bar - p a₀))
          = 2 * ∑ b : Fin (n + 1), inner ℝ (θ b • (p b - p a₀)) (p_bar - p a₀) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left]; ring
        _ = 2 * inner ℝ (∑ b : Fin (n + 1), θ b • (p b - p a₀)) (p_bar - p a₀) := by
          rw [← sum_inner]
        _ = 2 * ‖p_bar - p a₀‖ ^ 2 := by rw [hsum_diff, real_inner_self_eq_norm_sq]
    have h_last : ∑ b : Fin (n + 1), θ b * ‖p_bar - p a₀‖ ^ 2 = ‖p_bar - p a₀‖ ^ 2 := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]
    rw [h_cross, h_last]; ring
  rw [h_id]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  calc
    ∑ b : Fin (n + 1), θ b * ‖p b - p a₀‖ ^ 2
      ≤ ∑ b : Fin (n + 1), θ b * R ^ 2 := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_nonneg b)
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (Finset.le_sup' (fun c ↦ ‖p a₀ - p c‖) (Finset.mem_univ b)) 2
    _ = R ^ 2 := by rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- Cauchy–Schwarz consequence of `sum_mul_norm_sq_sub_le_max`: weighted distance to the
barycenter is at most the star-radius from any simplex vertex `p a₀`. -/
theorem sum_mul_norm_sub_le_max {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (p : Fin (n + 1) → H)
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n + 1)) (a₀ : Fin (n + 1)) :
    ∑ b : Fin (n + 1), θ b * ‖p b - ∑ a, θ a • p a‖ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖ := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set p_bar : H := ∑ a, θ a • p a
  set R : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖
  have hR_nn : 0 ≤ R := (norm_nonneg (p a₀ - p a₀)).trans
    (Finset.le_sup' (fun b ↦ ‖p a₀ - p b‖) (Finset.mem_univ a₀))
  have hsq : (∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖) ^ 2 ≤ R ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b ↦ Real.sqrt (θ b)) (fun b ↦ Real.sqrt (θ b) * ‖p b - p_bar‖)
    have h_lhs : ∑ b : Fin (n + 1), Real.sqrt (θ b) * (Real.sqrt (θ b) * ‖p b - p_bar‖) =
        ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ :=
      Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hθ_nonneg b)]
    have h_rhs1 : ∑ b : Fin (n + 1), (Real.sqrt (θ b)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hθ_nonneg _), hθ_sum]
    have h_rhs2 : ∑ b : Fin (n + 1), (Real.sqrt (θ b) * ‖p b - p_bar‖) ^ 2 =
        ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nonneg b)]
    rw [h_lhs, h_rhs1, one_mul, h_rhs2] at hcs
    exact hcs.trans (sum_mul_norm_sq_sub_le_max p hθ a₀)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hR_nn)

/-- Tight inner-product simplex variance bound in terms of pairwise Euclidean diameter:
for $\theta \in \Delta_{n+1}$ and $\bar{p} = \sum_b \theta_b p_b$,
$$\sum_{b=0}^n \theta_b \|p_b - \bar{p}\|^2 \le \frac{n}{2(n+1)} \max_{a, b} \|p_a - p_b\|^2.$$ -/
theorem sum_mul_norm_sq_sub_le_euclid {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (p : Fin (n + 1) → H)
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n + 1)) :
    ∑ b : Fin (n + 1), θ b * ‖p b - ∑ a, θ a • p a‖ ^ 2 ≤
      ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        (Finset.sup' Finset.univ Finset.univ_nonempty
          fun q : Fin (n + 1) × Fin (n + 1) ↦ ‖p q.1 - p q.2‖) ^ 2 := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set p_bar : H := ∑ a, θ a • p a
  set D : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
    fun q : Fin (n + 1) × Fin (n + 1) ↦ ‖p q.1 - p q.2‖
  have hD_nn : 0 ≤ D := (norm_nonneg (p 0 - p 0)).trans
    (Finset.le_sup' (fun q : Fin (n + 1) × Fin (n + 1) ↦ ‖p q.1 - p q.2‖)
      (Finset.mem_univ (0, 0)))
  have hsum_zero : ∑ b : Fin (n + 1), θ b • (p b - p_bar) = 0 :=
    sum_smul_sub_eq_zero θ hθ_sum p
  have h_id :
      ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p b - p c‖ ^ 2 =
        2 * ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 := by
    have hexp : ∀ b c : Fin (n + 1),
        ‖p b - p c‖ ^ 2 =
          ‖p b - p_bar‖ ^ 2 - 2 * inner ℝ (p b - p_bar) (p c - p_bar) +
            ‖p c - p_bar‖ ^ 2 := fun b c ↦ by
      rw [show p b - p c = (p b - p_bar) - (p c - p_bar) by abel, norm_sub_sq_real]
    simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p b - p_bar‖ ^ 2 =
          ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      calc
        ∑ c : Fin (n + 1), θ b * θ c * ‖p b - p_bar‖ ^ 2
          = (∑ c : Fin (n + 1), θ c) * (θ b * ‖p b - p_bar‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = θ b * ‖p b - p_bar‖ ^ 2 := by rw [hθ_sum, one_mul]
    have h2 :
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
            θ b * θ c * (2 * inner ℝ (p b - p_bar) (p c - p_bar)) = 0 := by
      calc
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
            θ b * θ c * (2 * inner ℝ (p b - p_bar) (p c - p_bar))
          = 2 * ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
              inner ℝ (θ b • (p b - p_bar)) (θ c • (p c - p_bar)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
        _ = 2 * inner ℝ (∑ b : Fin (n + 1), θ b • (p b - p_bar))
              (∑ c : Fin (n + 1), θ c • (p c - p_bar)) := by
            rw [sum_inner]
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ (inner_sum _ _ _).symm
        _ = 0 := by rw [hsum_zero, inner_zero_left, mul_zero]
    have h3 :
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p c - p_bar‖ ^ 2 =
          ∑ c : Fin (n + 1), θ c * ‖p c - p_bar‖ ^ 2 := by
      calc
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p c - p_bar‖ ^ 2
          = ∑ b : Fin (n + 1), θ b * ∑ c : Fin (n + 1), θ c * ‖p c - p_bar‖ ^ 2 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (∑ b : Fin (n + 1), θ b) * ∑ c : Fin (n + 1), θ c * ‖p c - p_bar‖ ^ 2 := by
            rw [← Finset.sum_mul]
        _ = ∑ c : Fin (n + 1), θ c * ‖p c - p_bar‖ ^ 2 := by rw [hθ_sum, one_mul]
    rw [h1, h2, h3]
    ring
  have h_ub :
      ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p b - p c‖ ^ 2 ≤
        (1 - ∑ b : Fin (n + 1), θ b ^ 2) * D ^ 2 := by
    have hsplit :
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * ‖p b - p c‖ ^ 2 ≤
          ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
            (if b = c then 0 else θ b * θ c * D ^ 2) := by
      refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hbc : b = c
      · subst hbc
        simp
      · simp only [hbc, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hθ_nonneg b) (hθ_nonneg c))
        exact pow_le_pow_left₀ (norm_nonneg _)
          (Finset.le_sup' (fun q : Fin (n + 1) × Fin (n + 1) ↦ ‖p q.1 - p q.2‖)
            (Finset.mem_univ (b, c))) 2
    have hid_sum :
        ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), (if b = c then 0 else θ b * θ c * D ^ 2) =
          (1 - ∑ b : Fin (n + 1), θ b ^ 2) * D ^ 2 := by
      have hdiag :
          ∀ b : Fin (n + 1),
            ∑ c : Fin (n + 1), (if b = c then (0 : ℝ) else θ b * θ c * D ^ 2) =
              (∑ c : Fin (n + 1), θ b * θ c * D ^ 2) - θ b ^ 2 * D ^ 2 := fun b ↦ by
        have hsum_ite :
            ∑ c : Fin (n + 1), (if b = c then (θ b ^ 2 * D ^ 2 : ℝ) else 0) =
              θ b ^ 2 * D ^ 2 := by
          simp
        calc
          ∑ c : Fin (n + 1), (if b = c then (0 : ℝ) else θ b * θ c * D ^ 2)
            = ∑ c : Fin (n + 1),
                (θ b * θ c * D ^ 2 - if b = c then θ b ^ 2 * D ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              by_cases hbc : b = c
              · subst hbc
                simp [sq]
              · simp [hbc]
          _ = (∑ c : Fin (n + 1), θ b * θ c * D ^ 2) - θ b ^ 2 * D ^ 2 := by
              rw [Finset.sum_sub_distrib, hsum_ite]
      simp_rw [hdiag, Finset.sum_sub_distrib]
      have htot :
          ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * D ^ 2 = D ^ 2 := by
        calc
          ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), θ b * θ c * D ^ 2
            = ∑ b : Fin (n + 1), θ b * ((∑ c : Fin (n + 1), θ c) * D ^ 2) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
          _ = (∑ b : Fin (n + 1), θ b) * D ^ 2 := by
              rw [Finset.sum_congr rfl fun b _ ↦ by rw [hθ_sum, one_mul], ← Finset.sum_mul]
          _ = D ^ 2 := by rw [hθ_sum, one_mul]
      rw [htot, ← Finset.sum_mul]
      ring
    exact hsplit.trans_eq hid_sum
  have hcs : (1 : ℝ) ≤ ((n : ℝ) + 1) * ∑ b : Fin (n + 1), θ b ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin (n + 1) ↦ (1 : ℝ)) θ
    have h1 : ∑ _b : Fin (n + 1), (1 : ℝ) * θ _b = 1 := by
      simpa using hθ_sum
    have h2 : ∑ _b : Fin (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
      simp
    have h3 : (∑ x : Fin (n + 1), θ x) ^ 2 = 1 := by rw [hθ_sum, one_pow]
    simpa [h1, h2, h3] using hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_le : 1 / ((n : ℝ) + 1) ≤ ∑ b : Fin (n + 1), θ b ^ 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hcoeff : 1 - ∑ b : Fin (n + 1), θ b ^ 2 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    have : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hbound :
      2 * ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * D ^ 2 := by
    rw [← h_id]
    exact h_ub.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D))
  calc
    ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2
      = (2 * ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2) / 2 := by ring
    _ ≤ (((n : ℝ) / ((n : ℝ) + 1)) * D ^ 2) / 2 := by linarith
    _ = ((n : ℝ) / (2 * ((n : ℝ) + 1))) * D ^ 2 := by
        field_simp [hn_pos.ne']

/-- Tight quadratic simplex Jensen error bound in Euclidean pair coordinates: if
`Function.uncurry f ∘ euclidPairEquiv.symm` has `M`-Lipschitz Fréchet derivative on
`euclidPairEquiv '' (𝕏 ×ˢ 𝕌)`, then for every simplex in `𝕏 × 𝕌` with pairwise Euclidean
diameter `D_euclid`,
`‖(∑ b, θ b • f (v b) (u b)) - f (∑ b, θ b • v b) (∑ b, θ b • u b)‖ ≤
  (M * n_x / (4 * (n_x + 1))) * D_euclid ^ 2`. For `n_x = 2`, the factor is `M / 6`. -/
theorem norm_simplex_jensen_euclid_le_of_lipschitz_fderiv {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    {M : ℝ} (hM : 0 ≤ M)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
      (M * (n_x : ℝ) / (4 * ((n_x : ℝ) + 1))) *
        (Finset.sup' Finset.univ Finset.univ_nonempty
          fun q : Fin (n_x + 1) × Fin (n_x + 1) ↦
            ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2 := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let F : EuclideanSpace ℝ (Fin (n_x + n_u)) → (Fin n_x → ℝ) :=
    Function.uncurry f ∘ euclidPairEquiv.symm
  let S : Set (EuclideanSpace ℝ (Fin (n_x + n_u))) := euclidPairEquiv '' (𝕏 ×ˢ 𝕌)
  have hS : Convex ℝ S := (h𝕏.prod h𝕌).linear_image euclidPairEquiv.toLinearMap
  let p : Fin (n_x + 1) → EuclideanSpace ℝ (Fin (n_x + n_u)) :=
    fun b ↦ euclidPairEquiv (v b, u b)
  let p_bar : EuclideanSpace ℝ (Fin (n_x + n_u)) := ∑ a, θ a • p a
  have hp_mem : ∀ b, p b ∈ S := fun b ↦ ⟨(v b, u b), Set.mk_mem_prod (hv b) (hu b), rfl⟩
  have hp_bar_mem : p_bar ∈ S := hS.sum_mem (fun b _ ↦ hθ_nonneg b) hθ_sum (fun b _ ↦ hp_mem b)
  have hp_bar_eq : p_bar = euclidPairEquiv (∑ a, θ a • v a, ∑ a, θ a • u a) := by
    simpa [p_bar, p] using euclidPairEquiv_sum_simplex v u θ
  have hFp : ∀ b, F (p b) = f (v b) (u b) := fun b ↦ by
    simp [F, p]
  have hFp_bar : F p_bar = f (∑ a, θ a • v a) (∑ a, θ a • u a) := by
    simp [F, hp_bar_eq]
  have harg : ∑ b : Fin (n_x + 1), θ b • (p b - p_bar) = 0 :=
    sum_smul_sub_eq_zero θ hθ_sum p
  have hDF_sum : ∑ b : Fin (n_x + 1), θ b • DF p_bar (p b - p_bar) = 0 := by
    have hlin :
        ∑ b : Fin (n_x + 1), θ b • DF p_bar (p b - p_bar) =
          DF p_bar (∑ b : Fin (n_x + 1), θ b • (p b - p_bar)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (map_smul (DF p_bar) (θ b) _).symm
    rw [hlin, harg, map_zero]
  have hdiff :
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i) =
        ∑ b : Fin (n_x + 1), θ b • (F (p b) - F p_bar - DF p_bar (p b - p_bar)) := by
    calc
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)
        = (∑ b, θ b • F (p b)) - (∑ b, θ b) • F p_bar := by
          simp_rw [hFp, hFp_bar, hθ_sum, one_smul]
      _ = ∑ b, θ b • (F (p b) - F p_bar) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [smul_sub]
      _ = ∑ b, θ b • (F (p b) - F p_bar - DF p_bar (p b - p_bar)) := by
          rw [← sub_zero (∑ b, θ b • (F (p b) - F p_bar)), ← hDF_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← smul_sub]
  have hvar := sum_mul_norm_sq_sub_le_euclid p hθ
  have hdiam_eq :
      (Finset.sup' Finset.univ Finset.univ_nonempty
          fun q : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖p q.1 - p q.2‖) =
        Finset.sup' Finset.univ Finset.univ_nonempty
          fun q : Fin (n_x + 1) × Fin (n_x + 1) ↦
            ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖ := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun q _ ↦ ?_
    rw [show p q.1 - p q.2 = euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2) from by
      dsimp [p]; rw [← map_sub]; rfl]
  rw [hdiam_eq] at hvar
  have hn_pos : (0 : ℝ) < (n_x : ℝ) + 1 := by positivity
  calc
    ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖
      = ‖∑ b : Fin (n_x + 1), θ b • (F (p b) - F p_bar - DF p_bar (p b - p_bar))‖ := by
        rw [hdiff]
    _ ≤ ∑ b : Fin (n_x + 1), θ b * ‖F (p b) - F p_bar - DF p_bar (p b - p_bar)‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg b)]
    _ ≤ ∑ b : Fin (n_x + 1), θ b * ((1 / 2) * M * ‖p b - p_bar‖ ^ 2) := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
          (norm_sub_fderiv_le_half_mul_of_lipschitz_fderiv hS hf hDF
            (hp_mem b) hp_bar_mem) (hθ_nonneg b)
    _ = ((1 / 2) * M) * ∑ b : Fin (n_x + 1), θ b * ‖p b - p_bar‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ ((1 / 2) * M) * (((n_x : ℝ) / (2 * ((n_x : ℝ) + 1))) *
          (Finset.sup' Finset.univ Finset.univ_nonempty
            fun q : Fin (n_x + 1) × Fin (n_x + 1) ↦
              ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (M * (n_x : ℝ) / (4 * ((n_x : ℝ) + 1))) *
          (Finset.sup' Finset.univ Finset.univ_nonempty
            fun q : Fin (n_x + 1) × Fin (n_x + 1) ↦
              ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2 := by
        field_simp [hn_pos.ne']
        ring

/-! ### Lipschitz Fréchet Derivative Bounds on Compact Convex Domains -/

/-- Any $C^2$ map `F : E → G` on a real normed space has a globally bounded Hessian norm and hence
a Lipschitz Fréchet derivative on any compact convex subset `K ⊆ E`. -/
theorem exists_lipschitz_fderiv_of_contDiff_isCompact
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ q ∈ K, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ M * ‖p - q‖ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun p hp ↦ False.elim hp⟩
  · let g : E → E →L[ℝ] G := fderiv ℝ F
    have hg : ContDiff ℝ 1 g := (contDiff_succ_iff_fderiv.mp hF).2.2
    have hg_diff : Differentiable ℝ g := ContDiff.differentiable hg one_ne_zero
    have hg_cont : Continuous (fderiv ℝ g) := ContDiff.continuous_fderiv hg one_ne_zero
    have h_bdd : BddAbove ((fun p ↦ ‖fderiv ℝ g p‖) '' K) :=
      (hK_comp.image hg_cont.norm).bddAbove
    refine ⟨max 0 (sSup ((fun p ↦ ‖fderiv ℝ g p‖) '' K)), le_max_left 0 _, fun p hp q hq ↦ ?_⟩
    have hseg_sub : segment ℝ q p ⊆ K := hK_conv.segment_subset hq hp
    have hg_seg : ∀ z ∈ segment ℝ q p,
        HasFDerivWithinAt g (fderiv ℝ g z) (segment ℝ q p) z :=
      fun z _ ↦ (hg_diff z).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ z ∈ segment ℝ q p,
        ‖fderiv ℝ g z‖ ≤ max 0 (sSup ((fun x ↦ ‖fderiv ℝ g x‖) '' K)) :=
      fun z hz ↦ (le_csSup h_bdd ⟨z, hseg_sub hz, rfl⟩).trans (le_max_right 0 _)
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_seg hbound
      (convex_segment q p) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)

/-- Any $C^2$ map `F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G` has a Lipschitz Fréchet derivative in
Euclidean pair coordinates `euclidPairEquiv '' (𝕏 ×ˢ 𝕌)` whenever `𝕏` and `𝕌` are compact
and convex. -/
theorem exists_lipschitz_fderiv_euclid_of_contDiff_isCompact {n_x n_u : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏_comp : IsCompact 𝕏) (h𝕏_conv : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌_comp : IsCompact 𝕌) (h𝕌_conv : Convex ℝ 𝕌) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
        ‖fderiv ℝ (Function.uncurry F ∘ euclidPairEquiv.symm) p -
          fderiv ℝ (Function.uncurry F ∘ euclidPairEquiv.symm) q‖ ≤ M * ‖p - q‖ := by
  have hcomp : ContDiff ℝ 2 (Function.uncurry F ∘ euclidPairEquiv.symm) :=
    euclidPairEquiv.symm.toContinuousLinearEquiv.contDiff_comp_iff.mpr hF
  have hK_comp : IsCompact (euclidPairEquiv '' (𝕏 ×ˢ 𝕌)) :=
    (h𝕏_comp.prod h𝕌_comp).image euclidPairEquiv.toContinuousLinearEquiv.continuous
  have hK_conv : Convex ℝ (euclidPairEquiv '' (𝕏 ×ˢ 𝕌)) :=
    (h𝕏_conv.prod h𝕌_conv).linear_image euclidPairEquiv.toLinearMap
  exact exists_lipschitz_fderiv_of_contDiff_isCompact hcomp hK_comp hK_conv

end Papers.arxiv_2512_11256
