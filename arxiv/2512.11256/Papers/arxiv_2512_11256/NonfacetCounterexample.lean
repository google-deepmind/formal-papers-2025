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

public import Papers.arxiv_2512_11256.DesignCorollary

/-!
# Counterexample to Global Non-Facet Interpolation and Active-Facet Repair

Constructs a 1-dimensional uniform-grid ($N = 8$, $\nv = 9$) polyhedral CLF design instance
satisfying all hypotheses of Corollary 1 in `arXiv:2512.11256v2`,
demonstrating both:
1. A global barycentric weight field $\theta(x) \in \Delta_9$ supported on non-adjacent vertices
   ($t_0 = -1$ and $t_8 = 1$) can yield a feasible input $\mu(0) \in \mathbb{U}$ driving the
   closed-loop state outside $\mathrm{dom}(M_{z^\star}) = [-1, 1]$ and $\mathbb{X} = [-1, 1]$
   (both with rescaled margins $2^\alpha\gamma, 2^\beta\sigma$ and with literal unscaled margins
   $\gamma = 3, \alpha = 2, \sigma = 0, \beta = 2$).
2. The active-facet feedback `simplicialActiveFacetFeedback` restores every guarantee of Corollary 1
   (`SatisfiesDesignCorollary1`) on that exact feasible instance.

## Main declarations

- `Papers.arxiv_2512_11256.exists_global_nonfacet_interpolation_counterexample`: exhibits a
  feasible 9-vertex 1D design instance (rescaled constants) and non-adjacent global weights
  $\theta$ whose closed-loop step from $0$ exits both $\mathrm{dom}(M_{z^\star})$ and
  $\mathbb{X}$.
- `Papers.arxiv_2512_11256.exists_global_nonfacet_interpolation_unscaled_counterexample`:
  verifies the same 9-vertex 1D witness satisfies the literal unscaled feasibility predicate
  `IsDesignProblemFeasible ... 3 2 0 2` while still exiting both $\mathrm{dom}(M_{z^\star})$
  and $\mathbb{X}$ under $\theta$.
- `Papers.arxiv_2512_11256.exists_global_nonfacet_interpolation_repaired_witness`,
  `Papers.arxiv_2512_11256.exists_global_nonfacet_interpolation_unscaled_repaired_witness`: verifies
  `SatisfiesDesignCorollary1` (via `design_problem_corollary1` and `design_problem_corollary1_1d`)
  on the exact same rescaled and literal unscaled feasible witnesses using
  `simplicialActiveFacetFeedback`.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 3.3 Corollary 1 and Eq. (19), `CLF.tex:521-530`;
Section 4, `CLF.tex:624`):
- Corollary 1 item 3, Eq. (19):
  `exists_global_nonfacet_interpolation_counterexample`,
  `exists_global_nonfacet_interpolation_unscaled_counterexample`,
  `exists_global_nonfacet_interpolation_repaired_witness`,
  `exists_global_nonfacet_interpolation_unscaled_repaired_witness`.

## Formalization notes

In `arXiv:2512.11256v2` (`CLF.tex:521-530`), Corollary 1 item 3 still omits the active-facet
restriction on the interpolation weights
$\theta(x) \in \Delta_{\nv}$ in $\mu(x) = \sum_i \theta_i(x) u_i^\star$, whereas Section 4
(`CLF.tex:624`) interpolates the piecewise affine feedback over the induced polytopic partition.
Arbitrary global barycentric weights $\theta(x) \in \Delta_{\nv}$ fail closed-loop invariance even
on a feasible 1D instance (under both rescaled margins $2^\alpha\gamma, 2^\beta\sigma$ and literal
unscaled margins $\gamma = 3, \alpha = 2, \sigma = 0, \beta = 2$), while active-facet support
(`simplicialActiveFacetFeedback`) repairs Corollary 1 and restores all five guarantees.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix

/-! ### 9-Vertex 1D Polyhedral Grid Template -/

private noncomputable def gridPt (i : Fin 9) : ℝ := -1 + (i : ℝ) / 4

private theorem gridPt_mem_Icc (i : Fin 9) : gridPt i ∈ Set.Icc (-1) 1 := by
  have hi : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  constructor <;> simp only [gridPt] <;> linarith

private theorem gridPt_succ (k : Fin 8) : gridPt k.succ = gridPt k.castSucc + 1 / 4 := by
  simp only [gridPt, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

private theorem gridPt_quad_nonneg (i : Fin 9) (j : Fin 8) :
    0 ≤ (gridPt i - gridPt j.castSucc) * (gridPt i - gridPt j.succ) := by
  let m : ℤ := (i : ℤ) - (j : ℤ)
  have hm : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
  rw [show (gridPt i - gridPt j.castSucc) * (gridPt i - gridPt j.succ) =
    ((m * (m - 1) : ℤ) : ℝ) / 16 from by
      simp only [gridPt, Fin.val_castSucc, Fin.val_succ, m]; push_cast; ring]
  positivity

private noncomputable def gridZ0 : Fin (2 + 8) → ℝ :=
  Fin.addCases (fun _ ↦ 1) (fun k : Fin 8 ↦ gridPt k.castSucc * gridPt k.succ)

@[simp] private theorem gridZ0_castAdd (r : Fin 2) : gridZ0 (Fin.castAdd 8 r) = 1 := by
  simp [gridZ0]

@[simp] private theorem gridZ0_natAdd (k : Fin 8) :
    gridZ0 (Fin.natAdd 2 k) = gridPt k.castSucc * gridPt k.succ := by
  simp [gridZ0]

private theorem gridZ0_zero : gridZ0 0 = 1 := gridZ0_castAdd 0

private def gridG₁ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]

private noncomputable def gridG₂ : Matrix (Fin 8) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ gridPt k.castSucc + gridPt k.succ

private def gridh₂ : Fin 8 → ℝ := fun _ ↦ -1

private noncomputable def gridV (i : Fin 9) : Matrix (Fin 1) (Fin (2 + 8)) ℝ :=
  Matrix.of fun _ m ↦ if m = 0 then gridPt i else 0

private noncomputable def grids (i : Fin 9) (m : Fin (2 + 8)) : ℝ :=
  if m = 0 then (gridPt i) ^ 2 else 0

private theorem gridV_mulVec (i : Fin 9) (z : Fin (2 + 8) → ℝ) :
    gridV i *ᵥ z = ![gridPt i * z 0] := by
  ext r; fin_cases r; simp [gridV, mulVec, dotProduct]

private theorem grids_dotProduct (i : Fin 9) (z : Fin (2 + 8) → ℝ) :
    dotProduct (grids i) z = (gridPt i) ^ 2 * z 0 := by
  simp [grids, dotProduct]

private noncomputable def gridE : Matrix (Fin 19) (Fin (2 + 8)) ℝ :=
  Matrix.of fun r m ↦ if r.1 = 0 then (if m = 0 then -1 else 0)
    else if hr1 : r.1 ≤ 9 then let k : Fin 9 := ⟨r.1 - 1, by omega⟩
      (if m = k.succ then 1 else 0) + (if m = 0 then -gridZ0 k.succ else 0)
    else let k : Fin 9 := ⟨r.1 - 10, by omega⟩
      (if m = k.succ then -1 else 0) + (if m = 0 then gridZ0 k.succ else 0)

private theorem gridE_mulVec_pos_eq (z : Fin (2 + 8) → ℝ) (k : Fin 9) :
    (gridE *ᵥ z) ⟨k.1 + 1, by omega⟩ = z k.succ - gridZ0 k.succ * z 0 := by
  have h1 : k.1 + 1 ≠ 0 := by omega
  have h2 : k.1 + 1 ≤ 9 := by omega
  simp only [mulVec, dotProduct, gridE, Matrix.of_apply, h1, ↓reduceDIte, h2, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show (⟨k.1 + 1 - 1, by omega⟩ : Fin 9) = k by ext; simp]; ring

private theorem gridE_mulVec_neg_eq (z : Fin (2 + 8) → ℝ) (k : Fin 9) :
    (gridE *ᵥ z) ⟨k.1 + 10, by omega⟩ = -z k.succ + gridZ0 k.succ * z 0 := by
  have h1 : k.1 + 10 ≠ 0 := by omega
  have h2 : ¬ (k.1 + 10 ≤ 9) := by omega
  simp only [mulVec, dotProduct, gridE, Matrix.of_apply, h1, ↓reduceDIte, h2, add_mul, ite_mul,
    neg_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [show (⟨k.1 + 10 - 10, by omega⟩ : Fin 9) = k by ext; simp]

private theorem gridCone_props {z : Fin (2 + 8) → ℝ} (hz : ∀ r, (gridE *ᵥ z) r ≤ 0) :
    0 ≤ z 0 ∧ ∀ m : Fin (2 + 8), z m = z 0 * gridZ0 m := by
  refine ⟨by have := hz 0; simp [gridE, mulVec, dotProduct] at this; linarith, fun m ↦ ?_⟩
  cases m using Fin.cases with
  | zero => simp [gridZ0_zero]
  | succ k =>
    have hp := hz ⟨k.1 + 1, by omega⟩; rw [gridE_mulVec_pos_eq] at hp
    have hn := hz ⟨k.1 + 10, by omega⟩; rw [gridE_mulVec_neg_eq] at hn; linarith

private theorem gridCone_gridZ0 : ∀ r : Fin 19, (gridE *ᵥ gridZ0) r ≤ 0 := fun r ↦ by
  by_cases hr0 : r.1 = 0
  · rw [show r = 0 by ext; exact hr0]; simp [gridE, mulVec, dotProduct, gridZ0_zero]
  · by_cases hr1 : r.1 ≤ 9
    · rw [show r = ⟨(⟨r.1 - 1, by omega⟩ : Fin 9).1 + 1, by omega⟩ by ext; simp; omega,
        gridE_mulVec_pos_eq, gridZ0_zero, mul_one, sub_self]
    · rw [show r = ⟨(⟨r.1 - 10, by omega⟩ : Fin 9).1 + 10, by omega⟩ by ext; simp; omega,
        gridE_mulVec_neg_eq, gridZ0_zero, mul_one, neg_add_cancel]

private theorem grid_lowerFacet_hull (z : Fin (2 + 8) → ℝ) (hz : ∀ r, (gridE *ᵥ z) r ≤ 0)
    (k : Fin 8) (p : (Fin 1 → ℝ) × ℝ) (hp : p ∈ polyhedralEpigraph gridG₁ gridG₂ gridh₂ z)
    (hact : (gridG₂ *ᵥ p.1) k + gridh₂ k * p.2 = z (Fin.natAdd 2 k)) :
    p ∈ convexHull ℝ ((fun i : Fin 9 ↦ (gridV i *ᵥ z, dotProduct (grids i) z)) ''
      (({k.castSucc, k.succ} : Finset (Fin 9)) : Set (Fin 9))) := by
  obtain ⟨ha_nn, hz_eq⟩ := gridCone_props hz; set a : ℝ := z 0
  rw [mem_polyhedralEpigraph_iff, mem_pwaDomain_iff] at hp
  have hx_ub : p.1 0 ≤ a := by
    have h0 := hp.1 0
    simp only [gridG₁, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, hz_eq] at h0
    simpa [gridZ0_zero] using h0
  have hx_lb : -a ≤ p.1 0 := by
    have h1 := hp.1 1
    simp only [gridG₁, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul, hz_eq] at h1
    have hz1 : gridZ0 (Fin.castAdd 8 1) = 1 := gridZ0_castAdd 1
    rw [hz1, mul_one] at h1
    linarith
  have hepi_all : ∀ j : Fin 8, (gridPt j.castSucc + gridPt j.succ) * p.1 0 - p.2 ≤
      a * (gridPt j.castSucc * gridPt j.succ) := fun j ↦ by
    have h := hp.2 j; simp [gridG₂, gridh₂, mulVec, dotProduct, hz_eq] at h; linarith
  have hact' : (gridPt k.castSucc + gridPt k.succ) * p.1 0 - p.2 =
      a * (gridPt k.castSucc * gridPt k.succ) := by
    simp [gridG₂, gridh₂, mulVec, dotProduct, hz_eq] at hact; linarith
  by_cases ha0 : a = 0
  · have hx0 : p.1 0 = 0 := by linarith
    have hp2 : p.2 = 0 := by simp [ha0, hx0] at hact'; linarith
    rw [show p = (gridV k.castSucc *ᵥ z, dotProduct (grids k.castSucc) z) from by
      ext m <;> [fin_cases m; skip] <;> simp [gridV_mulVec, grids_dotProduct, a, ha0, hx0, hp2]]
    exact subset_convexHull ℝ _ ⟨k.castSucc, by simp, rfl⟩
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have ha_lo : a * gridPt k.castSucc ≤ p.1 0 := by
      by_cases hk0 : k.1 = 0
      · rw [show k.castSucc = 0 by ext; simp [hk0], show gridPt 0 = -1 by simp [gridPt]] at *
        linarith
      · let j : Fin 8 := ⟨k.1 - 1, by omega⟩; have hj_in := hepi_all j
        rw [show gridPt j.succ = gridPt k.castSucc by
          simp [gridPt, j, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)],
          show gridPt j.castSucc = gridPt k.castSucc - 1 / 4 by
          simp only [gridPt, Fin.val_castSucc, j]; rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0)]
          norm_num; ring] at hj_in
        rw [gridPt_succ] at hact'; ring_nf at hj_in hact'; linarith
    have ha_hi : p.1 0 ≤ a * gridPt k.succ := by
      by_cases hk7 : k.1 = 7
      · rw [show k.succ = Fin.last 8 by ext; simp [hk7],
          show gridPt (Fin.last 8) = 1 by simp [gridPt]; norm_num] at *; linarith
      · let j : Fin 8 := ⟨k.1 + 1, by omega⟩; have hj_in := hepi_all j
        rw [show gridPt j.castSucc = gridPt k.succ by simp [gridPt, j],
          show gridPt j.succ = gridPt k.succ + 1 / 4 by
          simp only [gridPt, Fin.val_succ, j, Nat.cast_add, Nat.cast_one]; ring] at hj_in
        rw [gridPt_succ] at hj_in hact' ⊢; ring_nf at hj_in hact' ⊢; linarith
    let θ₀ := (a * gridPt k.succ - p.1 0) / (a / 4)
    let θ₁ := (p.1 0 - a * gridPt k.castSucc) / (a / 4)
    have hθ_sum : θ₀ + θ₁ = 1 := by dsimp [θ₀, θ₁]; rw [gridPt_succ]; field_simp [ha0]; ring
    have hseg : θ₀ • (gridV k.castSucc *ᵥ z, dotProduct (grids k.castSucc) z) +
        θ₁ • (gridV k.succ *ᵥ z, dotProduct (grids k.succ) z) ∈
        segment ℝ (gridV k.castSucc *ᵥ z, dotProduct (grids k.castSucc) z)
          (gridV k.succ *ᵥ z, dotProduct (grids k.succ) z) :=
      ⟨θ₀, θ₁, div_nonneg (sub_nonneg.mpr ha_hi) (by linarith),
        div_nonneg (sub_nonneg.mpr ha_lo) (by linarith), hθ_sum, rfl⟩
    rw [show p = θ₀ • (gridV k.castSucc *ᵥ z, dotProduct (grids k.castSucc) z) +
        θ₁ • (gridV k.succ *ᵥ z, dotProduct (grids k.succ) z) from by
      ext m
      · obtain rfl : m = 0 := Subsingleton.elim m 0
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, gridV_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        have hz0 : z 0 = a := rfl
        dsimp only [θ₀, θ₁]; rw [hz0, gridPt_succ]; field_simp [ha0]; ring
      · have hp2 : p.2 = (gridPt k.castSucc + gridPt k.succ) * p.1 0 -
            a * (gridPt k.castSucc * gridPt k.succ) := by linarith
        simp only [Prod.snd_add, Prod.smul_snd, grids_dotProduct, hp2]
        have hz0 : z 0 = a := rfl
        change _ = θ₀ * (gridPt k.castSucc ^ 2 * z 0) + θ₁ * (gridPt k.succ ^ 2 * z 0)
        dsimp only [θ₀, θ₁]; rw [hz0, gridPt_succ]; field_simp [ha0]; ring]
    refine (convex_convexHull ℝ _).segment_subset ?_ ?_ hseg
    · exact subset_convexHull ℝ _ ⟨k.castSucc, by simp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨k.succ, by simp, rfl⟩

private theorem grid_minkowski_weyl (z : Fin (2 + 8) → ℝ) (hz : ∀ r, (gridE *ᵥ z) r ≤ 0) :
    polyhedralEpigraph gridG₁ gridG₂ gridh₂ z =
      {p | ∃ q t, 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
        q ∈ convexHull ℝ
          (Set.range fun i : Fin 9 ↦ (gridV i *ᵥ z, dotProduct (grids i) z))} := by
  have hh₂ : ∀ i : Fin 8, gridh₂ i < 0 := fun _ ↦ by dsimp [gridh₂]; norm_num
  obtain ⟨ha_nn, hz_eq⟩ := gridCone_props hz; set a : ℝ := z 0
  ext ⟨x, y⟩; constructor
  · intro hmem
    have hy_le := (mem_polyhedralEpigraph_iff_pwaCLF_le hh₂ z (x, y)).mp hmem
    have hx : x ∈ pwaDomain gridG₁ z := (mem_polyhedralEpigraph_iff.mp hmem).1
    rw [pwaCLF_of_mem hx, EReal.coe_le_coe_iff] at hy_le
    let y_low : ℝ := pwaVal gridG₂ gridh₂ z x
    have hy_epi : (x, y_low) ∈ polyhedralEpigraph gridG₁ gridG₂ gridh₂ z := by
      rw [mem_polyhedralEpigraph_iff_pwaCLF_le hh₂ z (x, y_low), pwaCLF_of_mem hx]
    obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 8 ↦ (z (Fin.natAdd 2 j) - (gridG₂ *ᵥ x) j) / gridh₂ j)
    have hact : (gridG₂ *ᵥ x) k + gridh₂ k * y_low = z (Fin.natAdd 2 k) := by
      have hy_eq : y_low = (z (Fin.natAdd 2 k) - (gridG₂ *ᵥ x) k) / gridh₂ k := by
        dsimp [y_low]; rw [pwaVal_def]; exact hk_eq
      rw [hy_eq, mul_div_cancel₀ _ (ne_of_lt (hh₂ k))]; ring
    exact ⟨(x, y_low), y - y_low, by linarith, by ext <;> simp,
      convexHull_mono (Set.image_subset_range _ _)
        (grid_lowerFacet_hull z hz k (x, y_low) hy_epi hact)⟩
  · rintro ⟨q, t, ht, hp_eq, hq⟩
    have hv_epi : Set.range (fun i : Fin 9 ↦ (gridV i *ᵥ z, dotProduct (grids i) z)) ⊆
        polyhedralEpigraph gridG₁ gridG₂ gridh₂ z := by
      rintro _ ⟨i, rfl⟩; dsimp only
      rw [mem_polyhedralEpigraph_iff, mem_pwaDomain_iff, gridV_mulVec, grids_dotProduct]
      have hi_bnd := gridPt_mem_Icc i; refine ⟨fun r₁ ↦ ?_, fun j ↦ ?_⟩
      · have hz0 : z 0 = a := by rw [hz_eq]; simp [gridZ0_zero]
        have hz1 : z 1 = a := by
          change z (Fin.castAdd 8 1) = a; rw [hz_eq (Fin.castAdd 8 1), gridZ0_castAdd 1, mul_one]
        fin_cases r₁ <;> simp [gridG₁, mulVec, dotProduct, hz0, hz1] <;>
          nlinarith [hi_bnd.1, hi_bnd.2]
      · simp [gridG₂, gridh₂, mulVec, dotProduct, show z (Fin.natAdd 2 j) =
          a * (gridPt j.castSucc * gridPt j.succ) by rw [hz_eq]; simp]
        linarith [mul_nonneg ha_nn (gridPt_quad_nonneg i j)]
    have hconv_epi : Convex ℝ (polyhedralEpigraph gridG₁ gridG₂ gridh₂ z) := by
      intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ hsum; rw [mem_polyhedralEpigraph_iff] at hp₁ hp₂ ⊢
      refine ⟨convex_pwaDomain gridG₁ z hp₁.1 hp₂.1 hc₁ hc₂ hsum, fun j ↦ ?_⟩
      have hmv : (gridG₂ *ᵥ (c₁ • p₁.1 + c₂ • p₂.1)) j =
          c₁ * (gridG₂ *ᵥ p₁.1) j + c₂ * (gridG₂ *ᵥ p₂.1) j := by
        simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hp₁.2 j) hc₁
      have h2 := mul_le_mul_of_nonneg_left (hp₂.2 j) hc₂
      have hc_z : c₁ * z (Fin.natAdd 2 j) + c₂ * z (Fin.natAdd 2 j) = z (Fin.natAdd 2 j) := by
        calc c₁ * z (Fin.natAdd 2 j) + c₂ * z (Fin.natAdd 2 j)
            = (c₁ + c₂) * z (Fin.natAdd 2 j) := by ring
          _ = z (Fin.natAdd 2 j) := by rw [hsum, one_mul]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hmv]
      linarith
    have hq_cond := mem_polyhedralEpigraph_iff.mp (convexHull_min hv_epi hconv_epi hq)
    rw [hp_eq, mem_polyhedralEpigraph_iff]
    exact ⟨hq_cond.1, fun j ↦ by have hj := hq_cond.2 j; dsimp [gridh₂] at hj ⊢; linarith⟩

private noncomputable def gridTemplate1D : PolyhedralEpigraphTemplate 1 2 8 9 19 where
  G₁ := gridG₁
  G₂ := gridG₂
  h₂ := gridh₂
  h₂_neg := fun _ ↦ by dsimp [gridh₂]; norm_num
  recession_trivial := fun x hx ↦ by
    have h0 := hx 0; have h1 := hx 1; simp [gridG₁, mulVec, dotProduct] at h0 h1
    ext k; fin_cases k; simp; linarith
  V := gridV
  s := grids
  E := gridE
  facetNbr := fun i ↦ Finset.univ.filter fun j : Fin 9 ↦ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  minkowski_weyl := grid_minkowski_weyl
  facetVerts := fun k ↦ {k.castSucc, k.succ}
  vertex_in_facet := fun i ↦ by
    by_cases hi : i.1 < 8
    · exact ⟨⟨i.1, hi⟩, Finset.mem_insert_self _ _⟩
    · exact ⟨⟨7, by norm_num⟩, Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (by ext; simp; omega))⟩
  facetVerts_nbr := fun k i j hi hj hij ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hj ⊢
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
  facetVerts_active := fun z hz k i hi ↦ by
    obtain ⟨_, hz_eq⟩ := gridCone_props hz
    rw [show z (Fin.natAdd 2 k) = z 0 * (gridPt k.castSucc * gridPt k.succ) by rw [hz_eq]; simp,
      gridV_mulVec, grids_dotProduct]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [gridG₂, gridh₂, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero]
    rcases hi with rfl | rfl <;> ring
  lowerFacet_hull := grid_lowerFacet_hull

private theorem grid_adj_pair_norm (i j : Fin 9) (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    ‖((![gridPt i] : Fin 1 → ℝ) - ![gridPt j],
      (![((gridPt i) ^ 2 - 1) / 16] : Fin 1 → ℝ) - ![((gridPt j) ^ 2 - 1) / 16])‖ ≤ 1 / 4 := by
  have hdx : |gridPt i - gridPt j| = 1 / 4 := by
    simp only [gridPt]; rcases hij with h | h
    · rw [show (j : ℝ) = (i : ℝ) + 1 by exact_mod_cast h.symm]; ring_nf; norm_num
    · rw [show (i : ℝ) = (j : ℝ) + 1 by exact_mod_cast h.symm]; ring_nf; norm_num
  have hi_b := gridPt_mem_Icc i; have hj_b := gridPt_mem_Icc j
  have hdu : |((gridPt i) ^ 2 - 1) / 16 - ((gridPt j) ^ 2 - 1) / 16| ≤ 1 / 4 := by
    rw [show ((gridPt i) ^ 2 - 1) / 16 - ((gridPt j) ^ 2 - 1) / 16 =
      (gridPt i - gridPt j) * (gridPt i + gridPt j) / 16 by ring, abs_div, abs_mul, hdx,
      show |(16 : ℝ)| = 16 by norm_num]
    have hsum_abs : |gridPt i + gridPt j| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hi_b.1, hj_b.1], by linarith [hi_b.2, hj_b.2]⟩
    calc (1 / 4 * |gridPt i + gridPt j|) / 16
        ≤ (1 / 4 * 2) / 16 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  exact max_le (by simp [Pi.norm_def, hdx]) (by simpa [Pi.norm_def] using hdu)

/-! ### Shared 1D Witness Construction -/

private def gridInterval : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1) 1}

private theorem gridInterval_convex : Convex ℝ gridInterval := fun x hx y hy _ _ _ _ _ ↦
  ⟨by simp [gridInterval] at *; nlinarith [hx.1, hy.1],
    by simp [gridInterval] at *; nlinarith [hx.2, hy.2]⟩

private noncomputable def gridCounterexampleSys : DisturbedControlSystem 1 1 where
  f := fun x u ↦ ![24 * (u 0 + 1 / 16) - (3 / 2) * (x 0) ^ 2]
  𝕏 := gridInterval
  𝕌 := gridInterval
  𝕎 := {0}
  isClosed_𝕏 := (Homeomorph.funUnique (Fin 1) ℝ).isClosed_preimage.mpr isClosed_Icc
  convex_𝕏 := gridInterval_convex
  convex_𝕌 := gridInterval_convex
  isCompact_𝕎 := isCompact_singleton
  isCompact_𝕌 := (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc
  convex_𝕎 := convex_singleton 0
  nonempty_𝕎 := Set.singleton_nonempty 0

private def gridCounterexampleCost : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0

private noncomputable def gridCounterexampleU : Fin 9 → (Fin 1 → ℝ) :=
  fun i ↦ ![((gridPt i) ^ 2 - 1) / 16]

private def gridCounterexampleY : Fin 9 → ℝ := fun _ ↦ 1

private noncomputable def gridCounterexampleLam : Fin 9 → ℝ := fun _ ↦ 3 / 4

private def gridCounterexampleKap : Fin 9 → ℝ := fun _ ↦ 0

private theorem gridCounterexample_hf :
    HasSimplexJensenErrorBound gridCounterexampleSys.f gridCounterexampleSys.𝕏
      gridCounterexampleSys.𝕌 3 2 := by
  rw [hasSimplexJensenErrorBound_def]; refine ⟨by norm_num, by norm_num, fun v _ u' _ w hw ↦ ?_⟩
  obtain ⟨hw_nn, hw_sum⟩ := mem_unitSimplex_iff.mp hw; rw [Fin.sum_univ_two] at hw_sum
  have hnorm_eq : ‖(∑ i : Fin 2, w i • gridCounterexampleSys.f (v i) (u' i)) -
      gridCounterexampleSys.f (∑ i : Fin 2, w i • v i) (∑ i : Fin 2, w i • u' i)‖ =
      (3 / 2) * w 0 * w 1 * (v 0 0 - v 1 0) ^ 2 := by
    have hfx : ∀ a b : Fin 1 → ℝ, gridCounterexampleSys.f a b 0 =
        24 * (b 0 + 1 / 16) - (3 / 2) * (a 0) ^ 2 := fun _ _ ↦ rfl
    rw [show ∀ z : Fin 1 → ℝ, ‖z‖ = |z 0| from fun z ↦ by simp [Pi.norm_def],
      show ((∑ i : Fin 2, w i • gridCounterexampleSys.f (v i) (u' i)) -
        gridCounterexampleSys.f (∑ i : Fin 2, w i • v i) (∑ i : Fin 2, w i • u' i)) 0 =
        -(3 / 2) * w 0 * w 1 * (v 0 0 - v 1 0) ^ 2 from by
          simp only [Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfx]
          rw [show w 1 = 1 - w 0 by linarith]; ring,
      abs_mul, abs_mul, abs_mul, show |-(3 / 2 : ℝ)| = 3 / 2 by norm_num,
      abs_of_nonneg (hw_nn 0), abs_of_nonneg (hw_nn 1), abs_of_nonneg (sq_nonneg _)]
  have hdiam_v : (v 0 0 - v 1 0) ^ 2 ≤ (simplexPairDiameter v u') ^ 2 := by
    rw [← sq_abs (v 0 0 - v 1 0), simplexPairDiameter_def]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((by simp [Pi.norm_def] : |v 0 0 - v 1 0| ≤ ‖v 0 - v 1‖).trans ((le_max_left _ _).trans
        (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖(v p.1 - v p.2, u' p.1 - u' p.2)‖)
          (Finset.mem_univ (0, 1))))) 2
  rw [hnorm_eq,
    show (simplexPairDiameter v u') ^ (2 : ℝ) = (simplexPairDiameter v u') ^ 2 by norm_num]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [hw_nn 0, hw_nn 1]) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hdiam_v (by norm_num))

private theorem gridCounterexample_hL :
    HasStageCostConcavityDefectBound gridCounterexampleCost gridCounterexampleSys.𝕏
      gridCounterexampleSys.𝕌 0 2 := by
  rw [hasStageCostConcavityDefectBound_def]
  exact ⟨le_rfl, by norm_num, fun _ _ _ _ _ _ ↦ by simp [gridCounterexampleCost]⟩

private theorem gridCounterexample_feasible :
    IsDesignProblemFeasible gridCounterexampleSys.f gridCounterexampleCost gridCounterexampleSys.𝕏
      gridCounterexampleSys.𝕌 gridCounterexampleSys.𝕎 (2 ^ (2 : ℝ) * 3) 2 (2 ^ (2 : ℝ) * 0) 2
      gridTemplate1D 1 gridCounterexampleU gridCounterexampleY gridZ0
      gridCounterexampleLam gridCounterexampleKap := by
  have hv_eval : ∀ i : Fin 9, gridTemplate1D.vertex gridZ0 i = ![gridPt i] := fun i ↦ by
    rw [PolyhedralEpigraphTemplate.vertex_def]; dsimp [gridTemplate1D]
    rw [gridV_mulVec, gridZ0_zero, mul_one]
  refine ⟨fun i ↦ ?_, fun i r ↦ ?_, fun _ ↦ by dsimp [gridCounterexampleLam]; norm_num,
    fun i j hj ↦ ?_, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp [gridCounterexampleKap],
    gridCone_gridZ0,
    fun i ↦ by rw [hv_eval i]; simpa [gridCounterexampleSys, gridInterval] using gridPt_mem_Icc i,
    fun i ↦ ?_⟩
  · dsimp [gridTemplate1D]; rw [grids_dotProduct, gridZ0_zero, mul_one]
    simp only [gridCounterexampleCost, gridCounterexampleKap, gridCounterexampleY, add_zero]
    nlinarith [sq_nonneg (gridPt i)]
  · rw [show gridCounterexampleSys.f (gridTemplate1D.vertex gridZ0 i)
        (gridCounterexampleU i) = 0 from by
      rw [hv_eval i]; ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
      simp [gridCounterexampleSys, gridCounterexampleU]; ring,
      show disturbanceSupport (augmentedNormalMatrix gridTemplate1D.G₁ gridTemplate1D.G₂)
        gridCounterexampleSys.𝕎 r = 0 from by
      rw [disturbanceSupport_def]; simp [gridCounterexampleSys]]
    simp only [mulVec_zero, Pi.zero_apply, zero_add]; cases r using Fin.addCases with
    | left r₁ =>
      rw [augmentedHeightVec_castAdd, show linfRowNorm
        (augmentedNormalMatrix gridTemplate1D.G₁ gridTemplate1D.G₂) (Fin.castAdd 8 r₁) = 1 from by
          rw [linfRowNorm_def, Fin.sum_univ_one, augmentedNormalMatrix_castAdd]
          fin_cases r₁ <;> simp [gridTemplate1D, gridG₁],
        gridZ0_castAdd]; norm_num [gridCounterexampleLam]
    | right k =>
      rw [augmentedHeightVec_natAdd, show linfRowNorm
        (augmentedNormalMatrix gridTemplate1D.G₁ gridTemplate1D.G₂) (Fin.natAdd 2 k) =
          |gridPt k.castSucc + gridPt k.succ| from by
          rw [linfRowNorm_def]
          simp only [augmentedNormalMatrix_natAdd, gridTemplate1D, gridG₂, Fin.sum_univ_one]
          rfl,
        gridZ0_natAdd]
      dsimp [gridTemplate1D, gridh₂, gridCounterexampleY, gridCounterexampleLam]
      fin_cases k <;> norm_num [gridPt]
  · dsimp [gridTemplate1D] at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hv_eval i, hv_eval j, show (‖((![gridPt i] : Fin 1 → ℝ) - ![gridPt j],
      gridCounterexampleU i - gridCounterexampleU j)‖ : ℝ) ^ (2 : ℝ) =
      ‖((![gridPt i] : Fin 1 → ℝ) - ![gridPt j],
      gridCounterexampleU i - gridCounterexampleU j)‖ ^ 2 by norm_num,
      show (2 : ℝ) ^ (2 : ℝ) * 3 = 12 by norm_num]
    have hpair_le : ‖((![gridPt i] : Fin 1 → ℝ) - ![gridPt j],
        gridCounterexampleU i - gridCounterexampleU j)‖ ≤ 1 / 4 := grid_adj_pair_norm i j hj
    have hlam : gridCounterexampleLam i = 3 / 4 := rfl
    nlinarith [norm_nonneg ((![gridPt i] : Fin 1 → ℝ) - ![gridPt j],
      gridCounterexampleU i - gridCounterexampleU j), hlam]
  · have hi_b := gridPt_mem_Icc i
    have hsq1 : (gridPt i) ^ 2 ≤ 1 := by nlinarith [hi_b.1, hi_b.2]
    simp [gridCounterexampleSys, gridInterval, gridCounterexampleU]
    constructor <;> linarith [sq_nonneg (gridPt i)]

private theorem grid_sum_endpoints (a b : ℝ) (g : Fin 9 → ℝ) :
    (∑ i : Fin 9, ![a, 0, 0, 0, 0, 0, 0, 0, b] i * g i) = a * g 0 + b * g 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change a * g 0 + (0 * g 1 + (0 * g 2 + (0 * g 3 +
    (0 * g 4 + (0 * g 5 + (0 * g 6 + (0 * g 7 + b * g 8))))))) = a * g 0 + b * g 8
  ring

/-! ### Main Theorems -/

/-- Full $1$-dimensional uniform-grid ($N = 8$, $\nv = 9$) counterexample showing that in
Corollary 1 item 3, even when every hypothesis
of Corollary 1 holds—including `DisturbedControlSystem`, Assumptions 1–2
(`HasSimplexJensenErrorBound` with $\gamma = 3, \alpha = 2$ and `HasStageCostConcavityDefectBound`
with $\sigma = 0, \beta = 2$), `IsDesignProblemFeasible` with rescaled constants
$2^\alpha \gamma, 2^\beta \sigma$, and `IsGeneralizedCLF`—a global barycentric weight field
$\theta(x) \in \Delta_9$ supported on non-adjacent vertices ($t_0 = -1$ and $t_8 = 1$) can produce a
feasible input $\mu(0) \in \mathbb{U}$ that drives the next state outside
$\mathrm{dom}(M_{z^\star}) = [-1, 1]$ and $\mathbb{X} = [-1, 1]$. -/
theorem exists_global_nonfacet_interpolation_counterexample :
    ∃ (sys : DisturbedControlSystem 1 1) (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 1 2 8 9 19) (d : ℝ) (u : Fin 9 → (Fin 1 → ℝ))
      (y : Fin 9 → ℝ) (z : Fin (2 + 8) → ℝ) (lam kap : Fin 9 → ℝ)
      (θ : (Fin 1 → ℝ) → (Fin 9 → ℝ)),
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 3 2 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 2 ∧
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
        (2 ^ (2 : ℝ) * 3) 2 (2 ^ (2 : ℝ) * 0) 2 T d u y z lam kap ∧
      IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
      pwaDomain T.G₁ z = sys.𝕏 ∧
      (∀ x ∈ pwaDomain T.G₁ z,
        θ x ∈ UnitSimplex 9 ∧ (∑ i, θ x i • T.vertex z i) = x ∧ pwaFeedback u θ x ∈ sys.𝕌) ∧
      θ 0 ∈ UnitSimplex 9 ∧ (∑ i, θ 0 i • T.vertex z i) = (0 : Fin 1 → ℝ) ∧
      pwaFeedback u θ 0 ∈ sys.𝕌 ∧
      sys.f (∑ i, θ 0 i • T.vertex z i) (pwaFeedback u θ (∑ i, θ 0 i • T.vertex z i)) ∉
        pwaDomain T.G₁ z ∧
      sys.f (∑ i, θ 0 i • T.vertex z i) (pwaFeedback u θ (∑ i, θ 0 i • T.vertex z i)) ∉
        sys.𝕏 := by
  let θ : (Fin 1 → ℝ) → (Fin 9 → ℝ) :=
    fun x ↦ ![(1 - x 0) / 2, 0, 0, 0, 0, 0, 0, 0, (1 + x 0) / 2]
  have hz1 : gridZ0 1 = 1 := by simpa using gridZ0_castAdd 1
  have hdom_eq : pwaDomain gridTemplate1D.G₁ gridZ0 = gridCounterexampleSys.𝕏 := by
    ext x; rw [mem_pwaDomain_iff]
    simp only [gridCounterexampleSys, gridInterval, Set.mem_ofPred_eq, Set.mem_Icc,
      gridTemplate1D, gridG₁]
    exact ⟨fun h ↦ by
      have h0 := h 0; have h1 := h 1
      simp only [mulVec, dotProduct, Fin.sum_univ_one, gridZ0_castAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
      exact ⟨by linarith, by linarith⟩,
      fun ⟨hx_lb, hx_ub⟩ r₁ ↦ by
        fin_cases r₁ <;> simp [mulVec, dotProduct, gridZ0_zero, hz1] <;> linarith⟩
  have hclf : IsGeneralizedCLF gridCounterexampleSys.f gridCounterexampleCost
      gridCounterexampleSys.𝕏 gridCounterexampleSys.𝕌 gridCounterexampleSys.𝕎
      (pwaCLF gridTemplate1D.G₁ gridTemplate1D.G₂ gridTemplate1D.h₂ gridZ0) 1 := by
    refine ⟨fun x ↦ ?_, pwaCLF_convex gridTemplate1D.h₂_neg gridZ0,
      pwaCLF_radiallyUnbounded gridTemplate1D.recession_trivial _ _ _,
      design_problem_satisfies_clf gridCounterexampleSys.convex_𝕏 gridCounterexampleSys.convex_𝕌
        gridCounterexampleSys.isCompact_𝕎 gridCounterexampleSys.nonempty_𝕎
        gridCounterexample_hf gridCounterexample_hL gridTemplate1D
        gridCounterexample_feasible⟩
    by_cases hx : x ∈ pwaDomain gridTemplate1D.G₁ gridZ0
    · rw [pwaCLF_of_mem hx, EReal.coe_nonneg, pwaVal_def]
      have hle_sup : ∀ k : Fin 8,
          (gridZ0 (Fin.natAdd 2 k) - (gridTemplate1D.G₂ *ᵥ x) k) / gridTemplate1D.h₂ k ≤
            Finset.sup' Finset.univ Finset.univ_nonempty (fun j : Fin 8 ↦
              (gridZ0 (Fin.natAdd 2 j) - (gridTemplate1D.G₂ *ᵥ x) j) / gridTemplate1D.h₂ j) :=
        fun k ↦ Finset.le_sup' (fun j : Fin 8 ↦
          (gridZ0 (Fin.natAdd 2 j) - (gridTemplate1D.G₂ *ᵥ x) j) / gridTemplate1D.h₂ j)
          (Finset.mem_univ k)
      have h3 := hle_sup ⟨3, by norm_num⟩; have h4 := hle_sup ⟨4, by norm_num⟩
      have hlhs3 : (gridZ0 (Fin.natAdd 2 ⟨3, by norm_num⟩) -
          (gridTemplate1D.G₂ *ᵥ x) ⟨3, by norm_num⟩) / gridTemplate1D.h₂ ⟨3, by norm_num⟩ =
          -(1 / 4) * x 0 := by
        simp only [gridTemplate1D, gridG₂, gridh₂, mulVec, dotProduct, Fin.sum_univ_one,
          gridZ0_natAdd, gridPt]
        norm_num; ring
      have hlhs4 : (gridZ0 (Fin.natAdd 2 ⟨4, by norm_num⟩) -
          (gridTemplate1D.G₂ *ᵥ x) ⟨4, by norm_num⟩) / gridTemplate1D.h₂ ⟨4, by norm_num⟩ =
          (1 / 4) * x 0 := by
        simp only [gridTemplate1D, gridG₂, gridh₂, mulVec, dotProduct, Fin.sum_univ_one,
          gridZ0_natAdd, gridPt]
        norm_num
      rw [hlhs3] at h3; rw [hlhs4] at h4
      linarith
    · rw [pwaCLF_of_notMem hx]; exact le_top
  have hp0 : gridPt 0 = -1 := by simp [gridPt]
  have hp8 : gridPt 8 = 1 := by simp [gridPt]; norm_num
  have hθ_all : ∀ x ∈ pwaDomain gridTemplate1D.G₁ gridZ0,
      θ x ∈ UnitSimplex 9 ∧ (∑ i, θ x i • gridTemplate1D.vertex gridZ0 i) = x ∧
      pwaFeedback gridCounterexampleU θ x ∈ gridCounterexampleSys.𝕌 := by
    intro x hx; rw [hdom_eq] at hx
    simp only [gridCounterexampleSys, gridInterval, Set.mem_ofPred_eq, Set.mem_Icc] at hx
    have hθ_simp : θ x ∈ UnitSimplex 9 := by
      rw [mem_unitSimplex_iff]; refine ⟨fun i ↦ ?_, by simp [θ, Fin.sum_univ_succ]; ring⟩
      fin_cases i <;> simp [θ] <;> linarith [hx.1, hx.2]
    refine ⟨hθ_simp, ?_, pwaFeedback_mem_input gridCounterexampleSys.convex_𝕌
      gridCounterexample_feasible.input_in_inputSet x hθ_simp⟩
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PolyhedralEpigraphTemplate.vertex_def,
      gridTemplate1D, gridV_mulVec, gridZ0_zero, mul_one, Matrix.cons_val_zero]
    rw [show (∑ i : Fin 9, θ x i * gridPt i) = (1 - x 0) / 2 * gridPt 0 + (1 + x 0) / 2 * gridPt 8
      from grid_sum_endpoints _ _ gridPt, hp0, hp8]
    ring
  obtain ⟨hθ0_simp, hθ0_x, hθ0_u⟩ :=
    hθ_all 0 (by rw [hdom_eq]; simp [gridCounterexampleSys, gridInterval])
  have h_exit : gridCounterexampleSys.f (∑ i, θ 0 i • gridTemplate1D.vertex gridZ0 i)
      (pwaFeedback gridCounterexampleU θ (∑ i, θ 0 i • gridTemplate1D.vertex gridZ0 i)) ∉
      gridCounterexampleSys.𝕏 := by
    rw [hθ0_x]
    have hmu0 : pwaFeedback gridCounterexampleU θ 0 0 = 0 := by
      rw [pwaFeedback_def]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridCounterexampleU,
        Matrix.cons_val_zero]
      rw [show (∑ i : Fin 9, θ 0 i * ((gridPt i ^ 2 - 1) / 16)) =
        (1 - (0 : Fin 1 → ℝ) 0) / 2 * ((gridPt 0 ^ 2 - 1) / 16) +
        (1 + (0 : Fin 1 → ℝ) 0) / 2 * ((gridPt 8 ^ 2 - 1) / 16) from
          grid_sum_endpoints _ _ (fun i ↦ (gridPt i ^ 2 - 1) / 16), hp0, hp8]
      norm_num
    simp only [gridCounterexampleSys, gridInterval, Set.mem_ofPred_eq, Set.mem_Icc,
      Matrix.cons_val_zero, Pi.zero_apply, hmu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, zero_add, not_and]
    intro _; norm_num
  refine ⟨gridCounterexampleSys, gridCounterexampleCost, gridTemplate1D, 1, gridCounterexampleU,
    gridCounterexampleY, gridZ0, gridCounterexampleLam, gridCounterexampleKap, θ,
    gridCounterexample_hf, gridCounterexample_hL, fun _ _ _ _ ↦ le_rfl,
    gridCounterexample_feasible, hclf, hdom_eq, hθ_all, hθ0_simp, hθ0_x, hθ0_u, ?_, h_exit⟩
  rwa [hdom_eq]

/-- Unscaled $1$-dimensional $9$-vertex counterexample showing that even under the literal
unscaled feasibility predicate `IsDesignProblemFeasible ... 3 2 0 2` of Eq. (18)
in `arXiv:2512.11256v2` (and all hypotheses of Corollary 1),
arbitrary global barycentric weights $\theta(x) \in \Delta_9$ supported on non-adjacent vertices
($t_0 = -1$ and $t_8 = 1$) can yield a feasible input $\mu(0) \in \mathbb{U}$ exiting
$\mathrm{dom}(M_{z^\star}) = [-1, 1]$ and $\mathbb{X} = [-1, 1]$. -/
theorem exists_global_nonfacet_interpolation_unscaled_counterexample :
    ∃ (sys : DisturbedControlSystem 1 1) (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 1 2 8 9 19) (d : ℝ) (u : Fin 9 → (Fin 1 → ℝ))
      (y : Fin 9 → ℝ) (z : Fin (2 + 8) → ℝ) (lam kap : Fin 9 → ℝ)
      (θ : (Fin 1 → ℝ) → (Fin 9 → ℝ)),
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 3 2 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 2 ∧
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 3 2 0 2 T d u y z lam kap ∧
      IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
      pwaDomain T.G₁ z = sys.𝕏 ∧
      (∀ x ∈ pwaDomain T.G₁ z,
        θ x ∈ UnitSimplex 9 ∧ (∑ i, θ x i • T.vertex z i) = x ∧ pwaFeedback u θ x ∈ sys.𝕌) ∧
      θ 0 ∈ UnitSimplex 9 ∧ (∑ i, θ 0 i • T.vertex z i) = (0 : Fin 1 → ℝ) ∧
      pwaFeedback u θ 0 ∈ sys.𝕌 ∧
      sys.f (∑ i, θ 0 i • T.vertex z i) (pwaFeedback u θ (∑ i, θ 0 i • T.vertex z i)) ∉
        pwaDomain T.G₁ z ∧
      sys.f (∑ i, θ 0 i • T.vertex z i) (pwaFeedback u θ (∑ i, θ 0 i • T.vertex z i)) ∉
        sys.𝕏 := by
  obtain ⟨sys, L, T, d, u, y, z, lam, kap, θ, hf, hL, hL0, hfeas, hclf, hdom, hθ, hθ0, hx0, hu0,
    he1, he2⟩ := exists_global_nonfacet_interpolation_counterexample
  have hfeas_unscaled :
      IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 3 2 0 2 T d u y z lam kap :=
    { dissipation_ineq := hfeas.dissipation_ineq
      epigraph_step_ineq := hfeas.epigraph_step_ineq
      nonlinearity_margin_nonneg := hfeas.nonlinearity_margin_nonneg
      nonlinearity_margin_bound := fun i j hj ↦
        (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℝ) * 3)
          (Real.rpow_nonneg (norm_nonneg _) _)).trans (hfeas.nonlinearity_margin_bound i j hj)
      nonconvexity_margin_nonneg := hfeas.nonconvexity_margin_nonneg
      nonconvexity_margin_bound := fun i j hj ↦ by
        simpa only [mul_zero] using hfeas.nonconvexity_margin_bound i j hj
      config_cone := hfeas.config_cone
      vertex_in_stateSet := hfeas.vertex_in_stateSet
      input_in_inputSet := hfeas.input_in_inputSet }
  exact ⟨sys, L, T, d, u, y, z, lam, kap, θ, hf, hL, hL0, hfeas_unscaled, hclf, hdom, hθ, hθ0,
    hx0, hu0, he1, he2⟩

/-- Repaired active-facet witness on the exact same 1D 9-vertex feasible design instance as
`exists_global_nonfacet_interpolation_counterexample`: `simplicialActiveFacetFeedback` restores
all five items of Corollary 1 (`SatisfiesDesignCorollary1`) via `design_problem_corollary1`. -/
theorem exists_global_nonfacet_interpolation_repaired_witness :
    ∃ (sys : DisturbedControlSystem 1 1) (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 1 2 8 9 19) (d : ℝ) (u : Fin 9 → (Fin 1 → ℝ))
      (y : Fin 9 → ℝ) (z : Fin (2 + 8) → ℝ) (lam kap : Fin 9 → ℝ)
      (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
        (2 ^ (2 : ℝ) * 3) 2 0 2 T d u y z lam kap),
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 3 2 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 2 ∧
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u := by
  have hfeas0 : IsDesignProblemFeasible gridCounterexampleSys.f gridCounterexampleCost
      gridCounterexampleSys.𝕏 gridCounterexampleSys.𝕌 gridCounterexampleSys.𝕎
      (2 ^ (2 : ℝ) * 3) 2 0 2 gridTemplate1D 1 gridCounterexampleU gridCounterexampleY gridZ0
      gridCounterexampleLam gridCounterexampleKap := by
    simpa only [mul_zero] using gridCounterexample_feasible
  refine ⟨gridCounterexampleSys, gridCounterexampleCost, gridTemplate1D, 1, gridCounterexampleU,
    gridCounterexampleY, gridZ0, gridCounterexampleLam, gridCounterexampleKap, hfeas0,
    gridCounterexample_hf, gridCounterexample_hL, fun _ _ _ _ ↦ le_rfl, ?_⟩
  exact design_problem_corollary1 gridCounterexampleSys (fun _ _ _ _ ↦ le_rfl)
    gridCounterexample_hf gridCounterexample_hL gridTemplate1D gridCounterexample_feasible

/-- Unscaled repaired active-facet witness on the literal unscaled 1D 9-vertex feasible design
instance of `exists_global_nonfacet_interpolation_unscaled_counterexample`: via
`design_problem_corollary1_1d`, `simplicialActiveFacetFeedback` satisfies all five items of
Corollary 1 (`SatisfiesDesignCorollary1`) without $2^\alpha, 2^\beta$ rescaling. -/
theorem exists_global_nonfacet_interpolation_unscaled_repaired_witness :
    ∃ (sys : DisturbedControlSystem 1 1) (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 1 2 8 9 19) (d : ℝ) (u : Fin 9 → (Fin 1 → ℝ))
      (y : Fin 9 → ℝ) (z : Fin (2 + 8) → ℝ) (lam kap : Fin 9 → ℝ)
      (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 3 2 0 2 T d u y z lam kap),
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 3 2 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 2 ∧
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u := by
  have hfeas_unscaled : IsDesignProblemFeasible gridCounterexampleSys.f gridCounterexampleCost
      gridCounterexampleSys.𝕏 gridCounterexampleSys.𝕌 gridCounterexampleSys.𝕎 3 2 0 2
      gridTemplate1D 1 gridCounterexampleU gridCounterexampleY gridZ0
      gridCounterexampleLam gridCounterexampleKap :=
    { dissipation_ineq := gridCounterexample_feasible.dissipation_ineq
      epigraph_step_ineq := gridCounterexample_feasible.epigraph_step_ineq
      nonlinearity_margin_nonneg := gridCounterexample_feasible.nonlinearity_margin_nonneg
      nonlinearity_margin_bound := fun i j hj ↦
        (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℝ) * 3)
          (Real.rpow_nonneg (norm_nonneg _) _)).trans
          (gridCounterexample_feasible.nonlinearity_margin_bound i j hj)
      nonconvexity_margin_nonneg := gridCounterexample_feasible.nonconvexity_margin_nonneg
      nonconvexity_margin_bound := fun i j hj ↦ by
        simpa only [mul_zero] using gridCounterexample_feasible.nonconvexity_margin_bound i j hj
      config_cone := gridCounterexample_feasible.config_cone
      vertex_in_stateSet := gridCounterexample_feasible.vertex_in_stateSet
      input_in_inputSet := gridCounterexample_feasible.input_in_inputSet }
  refine ⟨gridCounterexampleSys, gridCounterexampleCost, gridTemplate1D, 1, gridCounterexampleU,
    gridCounterexampleY, gridZ0, gridCounterexampleLam, gridCounterexampleKap, hfeas_unscaled,
    gridCounterexample_hf, gridCounterexample_hL, fun _ _ _ _ ↦ le_rfl, ?_⟩
  exact design_problem_corollary1_1d gridCounterexampleSys (fun _ _ _ _ ↦ le_rfl)
    gridCounterexample_hf gridCounterexample_hL gridTemplate1D hfeas_unscaled

end Papers.arxiv_2512_11256
