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
public import Papers.arxiv_2512_11256.VanDerPolModel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# 2D Pyramid Witnesses and Theorem-1 Sharpness Counterexamples

Formalization of concrete 2D polyhedral CLF templates, joint NLP feasibility and Corollary 1
witnesses in both the ergodic ($d^\star > 0$) and classical ($d^\star \le 0$) regimes, and
2D necessity and sharpness counterexamples for Section 3.2 Theorem 1 (`CLF.tex:366–408`) of
Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear
Systems Via Convex Control Lyapunov Functions* (`arXiv:2512.11256v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). In `arXiv:2512.11256v2`, Theorem 1 formulates the
vertex error set $\mathcal{E}_i$ as the full $\ell_\infty$ ball (`linfErrorBall`) scaled by the
pairwise `facetDiameter` ($\max_{j,k \in \mathcal{N}_i}$); the 2D counterexamples below establish
that both features are sharp and necessary. See `Papers/arxiv_2512_11256/VanDerPolModel.lean` for
the Section 4 Van der Pol oscillator RK4 model and regularity proofs.

## Main declarations

- `Papers.arxiv_2512_11256.pyramidTemplate2D`: explicit non-degenerate 5-vertex pyramid
  `PolyhedralEpigraphTemplate 2 4 4 5 13` with lower-facet incidence `pyrFacetVerts`.
- `Papers.arxiv_2512_11256.box2D`, `Papers.arxiv_2512_11256.pyrLinearDyn`,
  `Papers.arxiv_2512_11256.pyrSystem`: 2D $\ell_\infty$-box constraint sets and damped linear
  discrete-time test system.
- `Papers.arxiv_2512_11256.exists_joint_2d_ergodic_witness`,
  `Papers.arxiv_2512_11256.exists_joint_2d_classical_witness`, and
  `Papers.arxiv_2512_11256.exists_joint_2d_ergodic_l2_witness`: joint non-degenerate
  $n_{\mathrm{x}} = 2, n_{\mathrm{u}} = 1$ witnesses with non-negative stage cost $L \ge 0$
  for $d^\star = 8 > 0$, $d^\star = 0$, and nonlinear Euclidean $C^2$ feasibility.
- `Papers.arxiv_2512_11256.rayErrorSet`, `Papers.arxiv_2512_11256.diamondSet2D`,
  `Papers.arxiv_2512_11256.diamondTemplate2D`, `Papers.arxiv_2512_11256.diamondSystem`, and
  `Papers.arxiv_2512_11256.exists_ray_error_set_clf_counterexample_2d`: 2D necessity
  counterexample showing that restricting the full $\ell_\infty$ error ball $\mathcal{E}_i$
  (`linfErrorBall`) of `arXiv:2512.11256v2` Theorem 1 to a symmetric diagonal
  ray fails `SatisfiesCLFDissipation`.
- `Papers.arxiv_2512_11256.exists_ray_error_set_counterexample_2d`,
  `Papers.arxiv_2512_11256.exists_unscaled_starRadius_counterexample_2d`, and
  `Papers.arxiv_2512_11256.exists_unscaled_starRadius_fails_theorem1_vertex_2d`: 2D sharpness
  counterexamples showing that simplex Jensen error vectors escape the diagonal ray inside
  `linfErrorBall`, that the factor-of-$2$ gap between pairwise `facetDiameter` and `starRadius`
  is tight in $n_{\mathrm{x}} = 2$, and that unscaled `IsDesignProblemFeasible` can fail
  Theorem 1's `facetDiameter` vertex-dissipation inequality in $n_{\mathrm{x}} = 2$.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### Non-Degenerate 2D 5-Vertex Pyramid Polyhedral Epigraph Template -/

private def pyrG₁ : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
private def pyrG₂ : Matrix (Fin 4) (Fin 2) ℝ := ![![2, 0], ![-2, 0], ![0, 2], ![0, -2]]
private def pyrh₂ : Fin 4 → ℝ := fun _ ↦ -1

private def pyrE : Matrix (Fin 13) (Fin 8) ℝ :=
  ![![1, -1, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0], ![-1, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0], ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, -1, 0], ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, -1], ![0, 0, 0, 0, -1, 0, 0, 1]]

private def pyrV : Fin 5 → Matrix (Fin 2) (Fin 8) ℝ :=
  ![0,
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0]],
    ![![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]],
    ![![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0]]]

private def pyrs : Fin 5 → (Fin 8 → ℝ) :=
  ![![0, 0, 0, 0, -1, 0, 0, 0],
    ![1, 0, 1, 0, -1, 0, 0, 0], ![1, 0, 0, 1, -1, 0, 0, 0],
    ![0, 1, 1, 0, -1, 0, 0, 0], ![0, 1, 0, 1, -1, 0, 0, 0]]

private def pyrFacetNbr : Fin 5 → Finset (Fin 5) :=
  ![{1, 2, 3, 4}, {0, 2, 3}, {0, 1, 4}, {0, 1, 4}, {0, 2, 3}]

private def pyrFacetVerts : Fin 4 → Finset (Fin 5) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 1, 3}, {0, 2, 4}]

private theorem pyrCone_props {z : Fin (4 + 4) → ℝ} (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0) :
    z 1 = z 0 ∧ z 2 = z 0 ∧ z 3 = z 0 ∧ 0 ≤ z 0 ∧
      z 5 = z 4 ∧ z 6 = z 4 ∧ z 7 = z 4 := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  have h4 := hz 4; have h5 := hz 5; have h6 := hz 6; have h7 := hz 7
  have h8 := hz 8; have h9 := hz 9; have h10 := hz 10; have h11 := hz 11; have h12 := hz 12
  simp [pyrE, mulVec, dotProduct, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem pyrV_eval {z : Fin (4 + 4) → ℝ} (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0) :
    (pyrV 0 *ᵥ z = ![0, 0]) ∧ (pyrV 1 *ᵥ z = ![z 0, z 0]) ∧
    (pyrV 2 *ᵥ z = ![z 0, -z 0]) ∧ (pyrV 3 *ᵥ z = ![-z 0, z 0]) ∧
    (pyrV 4 *ᵥ z = ![-z 0, -z 0]) := by
  obtain ⟨hz1, hz2, hz3, _, _, _, _⟩ := pyrCone_props hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> simp [pyrV, mulVec, dotProduct, Fin.sum_univ_eight, hz1, hz2, hz3])

private theorem pyrs_eval {z : Fin (4 + 4) → ℝ} (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0) :
    dotProduct (pyrs 0) z = -z 4 ∧ dotProduct (pyrs 1) z = 2 * z 0 - z 4 ∧
    dotProduct (pyrs 2) z = 2 * z 0 - z 4 ∧ dotProduct (pyrs 3) z = 2 * z 0 - z 4 ∧
    dotProduct (pyrs 4) z = 2 * z 0 - z 4 := by
  obtain ⟨hz1, hz2, hz3, _, _, _, _⟩ := pyrCone_props hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pyrs, dotProduct, Fin.sum_univ_eight, hz1, hz2, hz3] <;> ring

private theorem pyrG₂_mulVec (x : Fin 2 → ℝ) :
    pyrG₂ *ᵥ x = ![2 * x 0, -2 * x 0, 2 * x 1, -2 * x 1] := by
  ext k; fin_cases k <;> simp [pyrG₂, mulVec, dotProduct, Fin.sum_univ_two]

private theorem pyr_mem_domain_iff {z : Fin (4 + 4) → ℝ} (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0)
    (x : Fin 2 → ℝ) :
    x ∈ pwaDomain pyrG₁ z ↔ -z 0 ≤ x 0 ∧ x 0 ≤ z 0 ∧ -z 0 ≤ x 1 ∧ x 1 ≤ z 0 := by
  obtain ⟨hz1, hz2, hz3, _, _, _, _⟩ := pyrCone_props hz
  rw [mem_pwaDomain_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [pyrG₁, mulVec, dotProduct, Fin.sum_univ_two, hz1, hz2, hz3] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [pyrG₁, mulVec, dotProduct, Fin.sum_univ_two, hz1, hz2, hz3] <;> linarith

private theorem pyr_vertex_in_facet (i : Fin 5) : ∃ k : Fin 4, i ∈ pyrFacetVerts k := by
  fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private theorem pyr_facetVerts_nbr (k : Fin 4) (i j : Fin 5)
    (hi : i ∈ pyrFacetVerts k) (hj : j ∈ pyrFacetVerts k) (hij : i ≠ j) :
    j ∈ pyrFacetNbr i := by
  revert k i j hi hj hij; decide

private theorem pyr_facetVerts_active (z : Fin (4 + 4) → ℝ) (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0)
    (k : Fin 4) (i : Fin 5) (hi : i ∈ pyrFacetVerts k) :
    (pyrG₂ *ᵥ (pyrV i *ᵥ z)) k + pyrh₂ k * dotProduct (pyrs i) z = z (Fin.natAdd 4 k) := by
  obtain ⟨hz1, hz2, hz3, _, hz5, hz6, hz7⟩ := pyrCone_props hz
  fin_cases k <;> fin_cases i <;> first
    | exact absurd hi (by decide)
    | (simp [pyrG₂, pyrh₂, pyrV, pyrs, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_eight,
         hz1, hz2, hz3, hz5, hz6, hz7]; done)
    | (simp [pyrG₂, pyrh₂, pyrV, pyrs, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_eight,
         hz1, hz2, hz3, hz5, hz6, hz7]; ring)

private theorem pyr_bary_mem (z : Fin (4 + 4) → ℝ) (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0)
    (k : Fin 4) (i₁ i₂ : Fin 5) (hi₁ : i₁ ∈ pyrFacetVerts k) (hi₂ : i₂ ∈ pyrFacetVerts k)
    (u v : ℝ) (hu : u ≤ z 0) (hv1 : -u ≤ v) (hv2 : v ≤ u) (hz0 : z 0 ≠ 0)
    (p : (Fin 2 → ℝ) × ℝ)
    (hp0 : ((u - v) / (2 * z 0)) * (pyrV i₁ *ᵥ z) 0 +
      ((u + v) / (2 * z 0)) * (pyrV i₂ *ᵥ z) 0 = p.1 0)
    (hp1 : ((u - v) / (2 * z 0)) * (pyrV i₁ *ᵥ z) 1 +
      ((u + v) / (2 * z 0)) * (pyrV i₂ *ᵥ z) 1 = p.1 1)
    (hpy : (1 - u / z 0) * dotProduct (pyrs 0) z +
      ((u - v) / (2 * z 0)) * dotProduct (pyrs i₁) z +
      ((u + v) / (2 * z 0)) * dotProduct (pyrs i₂) z = p.2) :
    p ∈ convexHull ℝ
      ((fun i : Fin 5 ↦ (pyrV i *ᵥ z, dotProduct (pyrs i) z)) ''
        (pyrFacetVerts k : Set (Fin 5))) := by
  have hz0_pos : 0 < z 0 := lt_of_le_of_ne (pyrCone_props hz).2.2.2.1 (Ne.symm hz0)
  have h2z0_ne : 2 * z 0 ≠ 0 := mul_ne_zero two_ne_zero hz0
  have h2z0_pos : 0 < 2 * z 0 := by linarith
  have hv0 := (pyrV_eval hz).1
  have hk0 : (0 : Fin 5) ∈ pyrFacetVerts k := by fin_cases k <;> decide
  let w : Fin 3 → ℝ := ![1 - u / z 0, (u - v) / (2 * z 0), (u + v) / (2 * z 0)]
  let idx : Fin 3 → Fin 5 := ![0, i₁, i₂]
  have hp_eq : p = ∑ m : Fin 3, w m • (pyrV (idx m) *ᵥ z, dotProduct (pyrs (idx m)) z) := by
    refine Prod.ext (funext fun r ↦ ?_) ?_
    · have hsum_fst : ∀ r' : Fin 2,
          (∑ m : Fin 3, w m • (pyrV (idx m) *ᵥ z, dotProduct (pyrs (idx m)) z)).1 r' =
            w 0 * (pyrV (idx 0) *ᵥ z) r' + w 1 * (pyrV (idx 1) *ᵥ z) r' +
              w 2 * (pyrV (idx 2) *ᵥ z) r' := fun r' ↦ by
        simp [Fin.sum_univ_three]
      rw [hsum_fst r]
      fin_cases r
      · change p.1 0 = w 0 * (pyrV (idx 0) *ᵥ z) 0 + w 1 * (pyrV (idx 1) *ᵥ z) 0 +
            w 2 * (pyrV (idx 2) *ᵥ z) 0
        have h0 : (pyrV (idx 0) *ᵥ z) 0 = 0 := by simp [idx, hv0]
        simp only [h0, mul_zero, zero_add]
        exact hp0.symm
      · change p.1 1 = w 0 * (pyrV (idx 0) *ᵥ z) 1 + w 1 * (pyrV (idx 1) *ᵥ z) 1 +
            w 2 * (pyrV (idx 2) *ᵥ z) 1
        have h0 : (pyrV (idx 0) *ᵥ z) 1 = 0 := by simp [idx, hv0]
        simp only [h0, mul_zero, zero_add]
        exact hp1.symm
    · simp [Fin.sum_univ_three, w, idx, hpy]
  rw [hp_eq]
  refine (convex_convexHull ℝ _).sum_mem (fun m _ ↦ ?_) ?_
    (fun m _ ↦ subset_convexHull ℝ _ ⟨idx m, by fin_cases m <;> simp [idx, hk0, hi₁, hi₂], rfl⟩)
  · fin_cases m <;> dsimp [w]
    · exact sub_nonneg.mpr ((div_le_one hz0_pos).mpr hu)
    · exact div_nonneg (by linarith) (le_of_lt h2z0_pos)
    · exact div_nonneg (by linarith) (le_of_lt h2z0_pos)
  · simp [Fin.sum_univ_three, w]; field_simp [hz0, h2z0_ne]; ring

private theorem pyr_lowerFacet_hull (z : Fin (4 + 4) → ℝ) (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0)
    (k : Fin 4) (p : (Fin 2 → ℝ) × ℝ)
    (hp : p ∈ polyhedralEpigraph pyrG₁ pyrG₂ pyrh₂ z)
    (hact : (pyrG₂ *ᵥ p.1) k + pyrh₂ k * p.2 = z (Fin.natAdd 4 k)) :
    p ∈ convexHull ℝ
      ((fun i : Fin 5 ↦ (pyrV i *ᵥ z, dotProduct (pyrs i) z)) ''
        (pyrFacetVerts k : Set (Fin 5))) := by
  rcases p with ⟨x, y⟩
  obtain ⟨hx_dom, hp_epi⟩ := mem_polyhedralEpigraph_iff.mp hp
  obtain ⟨_, _, _, _, hz5, hz6, hz7⟩ := pyrCone_props hz
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := pyrV_eval hz
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := pyrs_eval hz
  have hx_bnd := (pyr_mem_domain_iff hz x).mp hx_dom
  have hz_nat : ∀ r : Fin 4, z (Fin.natAdd 4 r) = z 4 := fun r ↦ by
    fin_cases r <;> simp [hz5, hz6, hz7]
  rw [pyrG₂_mulVec, hz_nat] at hact
  simp only [pyrG₂_mulVec, hz_nat, pyrh₂] at hp_epi
  have he0 := hp_epi 0; have he1 := hp_epi 1; have he2 := hp_epi 2; have he3 := hp_epi 3
  dsimp at he0 he1 he2 he3
  by_cases hz0 : z 0 = 0
  · have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hy : y = -z 4 := by fin_cases k <;> dsimp [pyrh₂] at hact <;> linarith
    have hk0 : (0 : Fin 5) ∈ pyrFacetVerts k := by fin_cases k <;> decide
    have hp0 : (x, y) = (pyrV 0 *ᵥ z, dotProduct (pyrs 0) z) := by
      refine Prod.ext (funext fun r ↦ ?_) (by simp [hs0, hy])
      fin_cases r <;> simp [hv0, hx0, hx1]
    exact hp0 ▸ subset_convexHull ℝ _ ⟨0, hk0, rfl⟩
  · have h2z0_ne : 2 * z 0 ≠ 0 := mul_ne_zero two_ne_zero hz0
    fin_cases k <;> dsimp [pyrh₂] at hact
    · have hy : y = 2 * x 0 - z 4 := by linarith
      exact pyr_bary_mem z hz 0 2 1 (by decide) (by decide) (x 0) (x 1) hx_bnd.2.1
        (by linarith) (by linarith) hz0 (x, y)
        (by rw [hv2, hv1]; simp only [Matrix.cons_val_zero]; field_simp [h2z0_ne]; ring)
        (by rw [hv2, hv1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [h2z0_ne]; ring)
        (by rw [hs0, hs2, hs1, hy]; field_simp [hz0, h2z0_ne]; ring)
    · have hy : y = -2 * x 0 - z 4 := by linarith
      exact pyr_bary_mem z hz 1 4 3 (by decide) (by decide) (-x 0) (x 1) (by linarith [hx_bnd.1])
        (by linarith) (by linarith) hz0 (x, y)
        (by rw [hv4, hv3]; simp only [Matrix.cons_val_zero]; field_simp [h2z0_ne]; ring)
        (by rw [hv4, hv3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [h2z0_ne]; ring)
        (by rw [hs0, hs4, hs3, hy]; field_simp [hz0, h2z0_ne]; ring)
    · have hy : y = 2 * x 1 - z 4 := by linarith
      exact pyr_bary_mem z hz 2 3 1 (by decide) (by decide) (x 1) (x 0) hx_bnd.2.2.2
        (by linarith) (by linarith) hz0 (x, y)
        (by rw [hv3, hv1]; simp only [Matrix.cons_val_zero]; field_simp [h2z0_ne]; ring)
        (by rw [hv3, hv1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [h2z0_ne]; ring)
        (by rw [hs0, hs3, hs1, hy]; field_simp [hz0, h2z0_ne]; ring)
    · have hy : y = -2 * x 1 - z 4 := by linarith
      exact pyr_bary_mem z hz 3 4 2 (by decide) (by decide) (-x 1) (x 0)
        (by linarith [hx_bnd.2.2.1]) (by linarith) (by linarith) hz0 (x, y)
        (by rw [hv4, hv2]; simp only [Matrix.cons_val_zero]; field_simp [h2z0_ne]; ring)
        (by rw [hv4, hv2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [h2z0_ne]; ring)
        (by rw [hs0, hs4, hs2, hy]; field_simp [hz0, h2z0_ne]; ring)

private theorem pyr_minkowski_weyl (z : Fin (4 + 4) → ℝ) (hz : ∀ r, (pyrE *ᵥ z) r ≤ 0) :
    polyhedralEpigraph pyrG₁ pyrG₂ pyrh₂ z =
      {p | ∃ q t, 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
        q ∈ convexHull ℝ
          (Set.range fun i : Fin 5 ↦ (pyrV i *ᵥ z, dotProduct (pyrs i) z))} := by
  have hh₂ : ∀ i : Fin 4, pyrh₂ i < 0 := fun _ ↦ by dsimp [pyrh₂]; norm_num
  ext ⟨x, y⟩
  constructor
  · intro hmem
    have hy_le := (mem_polyhedralEpigraph_iff_pwaCLF_le hh₂ z (x, y)).mp hmem
    have hx := (mem_polyhedralEpigraph_iff.mp hmem).1
    rw [pwaCLF_of_mem hx, EReal.coe_le_coe_iff] at hy_le
    let y₀ : ℝ := pwaVal pyrG₂ pyrh₂ z x
    have hy₀_epi : (x, y₀) ∈ polyhedralEpigraph pyrG₁ pyrG₂ pyrh₂ z := by
      rw [mem_polyhedralEpigraph_iff_pwaCLF_le hh₂ z (x, y₀), pwaCLF_of_mem hx]
    obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 4 ↦ (z (Fin.natAdd 4 j) - (pyrG₂ *ᵥ x) j) / pyrh₂ j)
    have hact : (pyrG₂ *ᵥ x) k + pyrh₂ k * y₀ = z (Fin.natAdd 4 k) := by
      have hy₀_eq : y₀ = (z (Fin.natAdd 4 k) - (pyrG₂ *ᵥ x) k) / pyrh₂ k := by
        dsimp only [y₀]; rw [pwaVal_def, hk_eq]
      rw [hy₀_eq, mul_div_cancel₀ _ (ne_of_lt (hh₂ k))]; ring
    exact ⟨(x, y₀), y - y₀, by linarith, Prod.ext rfl (by ring),
      convexHull_mono (Set.image_subset_range _ _)
        (pyr_lowerFacet_hull z hz k (x, y₀) hy₀_epi hact)⟩
  · rintro ⟨q, t, ht, hq_eq, hq⟩
    obtain ⟨_, _, _, hz0_nn, hz5, hz6, hz7⟩ := pyrCone_props hz
    obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := pyrV_eval hz
    obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := pyrs_eval hz
    have hv_epi :
        Set.range (fun i : Fin 5 ↦ (pyrV i *ᵥ z, dotProduct (pyrs i) z)) ⊆
          polyhedralEpigraph pyrG₁ pyrG₂ pyrh₂ z := by
      rintro _ ⟨i, rfl⟩
      rw [mem_polyhedralEpigraph_iff, pyr_mem_domain_iff hz]
      refine ⟨by fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4] <;> linarith, fun j ↦ ?_⟩
      have hz_nat : z (Fin.natAdd 4 j) = z 4 := by fin_cases j <;> simp [hz5, hz6, hz7]
      rw [pyrG₂_mulVec, hz_nat]
      fin_cases i <;> fin_cases j <;>
        simp [hv0, hv1, hv2, hv3, hv4, hs0, hs1, hs2, hs3, hs4, pyrh₂] <;> linarith
    have hconv_epi : Convex ℝ (polyhedralEpigraph pyrG₁ pyrG₂ pyrh₂ z) := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rw [mem_polyhedralEpigraph_iff] at hp₁ hp₂ ⊢
      refine ⟨convex_pwaDomain pyrG₁ z hp₁.1 hp₂.1 ha hb hab, fun i ↦ ?_⟩
      have h1 := hp₁.2 i; have h2 := hp₂.2 i
      have hmv : (pyrG₂ *ᵥ (a • p₁.1 + b • p₂.1)) i =
          a * (pyrG₂ *ᵥ p₁.1) i + b * (pyrG₂ *ᵥ p₂.1) i := by
        rw [mulVec_add, mulVec_smul, mulVec_smul]; simp [smul_eq_mul]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hmv]
      calc a * (pyrG₂ *ᵥ p₁.1) i + b * (pyrG₂ *ᵥ p₂.1) i + pyrh₂ i * (a * p₁.2 + b * p₂.2)
          = a * ((pyrG₂ *ᵥ p₁.1) i + pyrh₂ i * p₁.2) +
              b * ((pyrG₂ *ᵥ p₂.1) i + pyrh₂ i * p₂.2) := by ring
        _ ≤ a * z (Fin.natAdd 4 i) + b * z (Fin.natAdd 4 i) := by gcongr
        _ = z (Fin.natAdd 4 i) := by rw [← add_mul, hab, one_mul]
    have hq_cond := mem_polyhedralEpigraph_iff.mp (convexHull_min hv_epi hconv_epi hq)
    rw [hq_eq, mem_polyhedralEpigraph_iff]
    refine ⟨hq_cond.1, fun i ↦ ?_⟩
    have hi := hq_cond.2 i; dsimp [pyrh₂] at hi ⊢; linarith

/-- Non-degenerate 5-vertex pyramid `PolyhedralEpigraphTemplate` in $n_{\mathrm{x}} = 2$. -/
def pyramidTemplate2D : PolyhedralEpigraphTemplate 2 4 4 5 13 where
  G₁ := pyrG₁
  G₂ := pyrG₂
  h₂ := pyrh₂
  h₂_neg := fun _ ↦ by dsimp [pyrh₂]; norm_num
  recession_trivial := by
    intro r hr; ext k
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    simp [pyrG₁, mulVec, dotProduct] at h0 h1 h2 h3
    fin_cases k <;> simp <;> linarith
  V := pyrV
  s := pyrs
  E := pyrE
  facetNbr := pyrFacetNbr
  minkowski_weyl := pyr_minkowski_weyl
  facetVerts := pyrFacetVerts
  vertex_in_facet := pyr_vertex_in_facet
  facetVerts_nbr := pyr_facetVerts_nbr
  facetVerts_active := pyr_facetVerts_active
  lowerFacet_hull := pyr_lowerFacet_hull

/-! ### Joint 2D Witnesses for $d^\star > 0$ and $d^\star \le 0$ -/

/-- Closed 2D $\ell_\infty$-box $[-r, r]^2$. -/
def box2D (r : ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r}

theorem box2D_def (r : ℝ) :
    box2D r = {x | x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r} := by unfold box2D; rfl

@[simp] theorem mem_box2D_iff (r : ℝ) (x : Fin 2 → ℝ) :
    x ∈ box2D r ↔ x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r := by unfold box2D; rfl

private theorem isClosed_box2D (r : ℝ) : IsClosed (box2D r) :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage (continuous_apply 1))

private theorem convex_box2D (r : ℝ) : Convex ℝ (box2D r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_box2D_iff, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private theorem isCompact_box2D (r : ℝ) : IsCompact (box2D r) := by
  have heq : box2D r = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-r) r) := by
    ext x; simp only [mem_box2D_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem nonempty_box2D {r : ℝ} (hr : 0 ≤ r) : (box2D r).Nonempty := ⟨0, by simp [hr]⟩

/-- Damped linear 2D test system
$f(x, u) = (\frac{1}{2} x_0 + \frac{1}{2} u_0, \frac{1}{2} x_1)$. -/
noncomputable def pyrLinearDyn (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 2) * x 0 + (1 / 2) * u 0, (1 / 2) * x 1]

theorem pyrLinearDyn_def :
    pyrLinearDyn = fun x u ↦ ![(1 / 2) * x 0 + (1 / 2) * u 0, (1 / 2) * x 1] := by
  unfold pyrLinearDyn; rfl

@[simp] theorem pyrLinearDyn_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    pyrLinearDyn x u = ![(1 / 2) * x 0 + (1 / 2) * u 0, (1 / 2) * x 1] := by
  unfold pyrLinearDyn; rfl

private theorem convex_unitInterval1D : Convex ℝ {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
  constructor <;> nlinarith

private theorem isCompact_unitInterval1D :
    IsCompact {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} := by
  have heq : {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} =
      (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-1) 1 := by ext u; simp
  rw [heq]; exact (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc

/-- Complete 2D damped linear `DisturbedControlSystem` over $\mathbb{X} = [-1, 1]^2$,
$\mathbb{U} = [-1, 1]$, and $\mathbb{W} = [-w_{\max}, w_{\max}]^2$. -/
noncomputable def pyrSystem (w_max : ℝ) (hw : 0 ≤ w_max) : DisturbedControlSystem 2 1 where
  f := pyrLinearDyn
  𝕏 := box2D 1
  𝕌 := {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1}
  𝕎 := box2D w_max
  isClosed_𝕏 := isClosed_box2D 1
  convex_𝕏 := convex_box2D 1
  isCompact_𝕌 := isCompact_unitInterval1D
  convex_𝕌 := convex_unitInterval1D
  isCompact_𝕎 := isCompact_box2D w_max
  convex_𝕎 := convex_box2D w_max
  nonempty_𝕎 := nonempty_box2D hw

@[simp] theorem pyrSystem_f (w_max : ℝ) (hw : 0 ≤ w_max) :
    (pyrSystem w_max hw).f = pyrLinearDyn := by unfold pyrSystem; rfl
@[simp] theorem pyrSystem_𝕏 (w_max : ℝ) (hw : 0 ≤ w_max) :
    (pyrSystem w_max hw).𝕏 = box2D 1 := by unfold pyrSystem; rfl
@[simp] theorem pyrSystem_𝕌 (w_max : ℝ) (hw : 0 ≤ w_max) :
    (pyrSystem w_max hw).𝕌 = {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} := by unfold pyrSystem; rfl
@[simp] theorem pyrSystem_𝕎 (w_max : ℝ) (hw : 0 ≤ w_max) :
    (pyrSystem w_max hw).𝕎 = box2D w_max := by unfold pyrSystem; rfl

private theorem pyrLinearDyn_jensen :
    HasSimplexJensenErrorBound pyrLinearDyn (box2D 1)
      {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} 0 1 := by
  refine hasSimplexJensenErrorBound_of_linear (fun θ v u _ ↦ ?_) _ _ zero_le_one
  ext k; fin_cases k
  · simp only [pyrLinearDyn_apply, Finset.sum_apply, Fin.zero_eta, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [pyrLinearDyn_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem pyr_disturbanceSupport_le {w_max : ℝ} (hw : 0 ≤ w_max) (r : Fin (4 + 4)) :
    disturbanceSupport (augmentedNormalMatrix pyramidTemplate2D.G₁ pyramidTemplate2D.G₂)
      (box2D w_max) r ≤ 2 * w_max := by
  refine disturbanceSupport_le _ (nonempty_box2D hw) r fun w hw_mem ↦ ?_
  simp only [mem_box2D_iff, Set.mem_Icc] at hw_mem
  cases r using Fin.addCases with
  | left r₁ =>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_castAdd]
    fin_cases r₁ <;> simp [pyramidTemplate2D, pyrG₁] <;>
      linarith [hw_mem.1.1, hw_mem.1.2, hw_mem.2.1, hw_mem.2.2]
  | right r₂ =>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_natAdd]
    fin_cases r₂ <;> simp [pyramidTemplate2D, pyrG₂] <;>
      linarith [hw_mem.1.1, hw_mem.1.2, hw_mem.2.1, hw_mem.2.2]

private theorem pyr_z0_cone :
    ∀ r, (pyramidTemplate2D.E *ᵥ ![1, 1, 1, 1, 0, 0, 0, 0]) r ≤ 0 := fun r ↦ by
  fin_cases r <;> dsimp <;>
    simp [pyramidTemplate2D, pyrE, mulVec, dotProduct, Fin.sum_univ_eight]

private theorem pyr_z0_vertex (i : Fin 5) :
    pyramidTemplate2D.vertex ![1, 1, 1, 1, 0, 0, 0, 0] i =
      (![![0, 0], ![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] : Fin 5 → Fin 2 → ℝ) i := by
  rw [PolyhedralEpigraphTemplate.vertex_def]
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [pyramidTemplate2D, pyrV, mulVec, dotProduct, Fin.sum_univ_eight]

private theorem pyr_z0_s (i : Fin 5) :
    dotProduct (pyramidTemplate2D.s i) ![1, 1, 1, 1, 0, 0, 0, 0] =
      (![0, 2, 2, 2, 2] : Fin 5 → ℝ) i := by
  fin_cases i <;> simp [pyramidTemplate2D, pyrs, dotProduct, Fin.sum_univ_eight] <;> norm_num

private theorem pyr_feasible_common
    {L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ} {w_max d : ℝ} {y : Fin 5 → ℝ}
    (hw : 0 ≤ w_max) (hw_le : w_max ≤ 1 / 4)
    (hy0 : 2 * w_max ≤ y 0) (hy1 : 1 + 2 * w_max ≤ y 1)
    (hy2 : 1 + 2 * w_max ≤ y 2) (hy3 : 1 + 2 * w_max ≤ y 3)
    (hy4 : 1 + 2 * w_max ≤ y 4)
    (hL0 : L ![0, 0] ![0] + y 0 ≤ d) (hL1 : L ![1, 1] ![-1] + y 1 ≤ 2 + d)
    (hL2 : L ![1, -1] ![-1] + y 2 ≤ 2 + d) (hL3 : L ![-1, 1] ![1] + y 3 ≤ 2 + d)
    (hL4 : L ![-1, -1] ![1] + y 4 ≤ 2 + d) :
    IsDesignProblemFeasible pyrLinearDyn L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D w_max)
      0 1 0 2 pyramidTemplate2D
      d ![![0], ![-1], ![-1], ![1], ![1]] y
      ![1, 1, 1, 1, 0, 0, 0, 0] ![0, 0, 0, 0, 0] ![0, 0, 0, 0, 0] := by
  have hz := pyr_z0_cone; have hv_eval := pyr_z0_vertex; have hs_eval := pyr_z0_s
  have hf_vert : ∀ i : Fin 5,
      pyrLinearDyn (pyramidTemplate2D.vertex ![1, 1, 1, 1, 0, 0, 0, 0] i)
          ((![![0], ![-1], ![-1], ![1], ![1]] : Fin 5 → Fin 1 → ℝ) i) =
        (![![0, 0], ![0, 1 / 2], ![0, -(1 / 2)], ![0, 1 / 2], ![0, -(1 / 2)]] :
          Fin 5 → Fin 2 → ℝ) i := fun i ↦ by
    rw [hv_eval]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [pyrLinearDyn_apply]
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> simp, ?_,
    fun i ↦ by fin_cases i <;> simp, ?_, hz, ?_, ?_⟩
  · intro i; rw [hv_eval, hs_eval]; fin_cases i <;> simp <;> linarith
  · intro i r; have hsr := pyr_disturbanceSupport_le hw r; rw [hf_vert]
    cases r using Fin.addCases with
    | left r₁ =>
      simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_castAdd,
        augmentedHeightVec_castAdd, pyramidTemplate2D] at hsr ⊢
      fin_cases i <;> fin_cases r₁ <;> simp [pyrG₁] at hsr ⊢ <;> linarith
    | right r₂ =>
      simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_natAdd,
        augmentedHeightVec_natAdd, pyramidTemplate2D] at hsr ⊢
      fin_cases i <;> fin_cases r₂ <;> simp [pyrG₂, pyrh₂] at hsr ⊢ <;> linarith
  · intro i j _; fin_cases i <;> simp
  · intro i j _; fin_cases i <;> simp
  · intro i; rw [mem_box2D_iff, Set.mem_Icc, hv_eval]
    fin_cases i <;> norm_num
  · intro i; fin_cases i <;> simp

private theorem pyr_quad_convexOn (c : ℝ) :
    ConvexOn ℝ
      ((box2D 1) ×ˢ {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1})
      (Function.uncurry fun x u ↦ (x 0 - c) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2) := by
  refine ⟨(convex_box2D 1).prod convex_unitInterval1D, ?_⟩
  rintro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ a b ha hb hab
  change (a * x₁ 0 + b * x₂ 0 - c) ^ 2 + (a * x₁ 1 + b * x₂ 1) ^ 2 + (a * u₁ 0 + b * u₂ 0) ^ 2 ≤
    a * ((x₁ 0 - c) ^ 2 + (x₁ 1) ^ 2 + (u₁ 0) ^ 2) +
      b * ((x₂ 0 - c) ^ 2 + (x₂ 1) ^ 2 + (u₂ 0) ^ 2)
  have ha' : a = 1 - b := by linarith
  have hid :
      ((a * x₁ 0 + b * x₂ 0 - c) ^ 2 + (a * x₁ 1 + b * x₂ 1) ^ 2 +
          (a * u₁ 0 + b * u₂ 0) ^ 2) +
        a * b * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) =
      a * ((x₁ 0 - c) ^ 2 + (x₁ 1) ^ 2 + (u₁ 0) ^ 2) +
        b * ((x₂ 0 - c) ^ 2 + (x₂ 1) ^ 2 + (u₂ 0) ^ 2) := by rw [ha']; ring
  linarith [show 0 ≤ a * b * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) by
    positivity]

private theorem pyr_quad_concavityDefect (c : ℝ) :
    HasStageCostConcavityDefectBound
      (fun x u ↦ (x 0 - c) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2)
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} 0 2 :=
  hasStageCostConcavityDefectBound_of_convex (pyr_quad_convexOn c) (by norm_num)

private theorem pyr_z0_pwaCLF_nonneg (x : Fin 2 → ℝ) :
    0 ≤ pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂
      ![1, 1, 1, 1, 0, 0, 0, 0] x := by
  let z₀ : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  by_cases hx : x ∈ pwaDomain pyramidTemplate2D.G₁ z₀
  · rw [pwaCLF_of_mem hx, EReal.coe_nonneg, pwaVal_def]
    let g : Fin 4 → ℝ := fun j ↦ (z₀ (Fin.natAdd 4 j) - (pyramidTemplate2D.G₂ *ᵥ x) j) /
      pyramidTemplate2D.h₂ j
    have h0 : 2 * x 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty g := by
      have hg : g 0 = 2 * x 0 := by simp [g, z₀, pyramidTemplate2D, pyrG₂_mulVec, pyrh₂]
      exact hg ▸ Finset.le_sup' g (Finset.mem_univ (0 : Fin 4))
    have h1 : -2 * x 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty g := by
      have hg : g 1 = -2 * x 0 := by simp [g, z₀, pyramidTemplate2D, pyrG₂_mulVec, pyrh₂]; ring
      exact hg ▸ Finset.le_sup' g (Finset.mem_univ (1 : Fin 4))
    change 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty g; linarith
  · rw [pwaCLF_of_notMem hx]; exact le_top

private theorem pyr_witness_cor_and_clf {w_max d : ℝ} (hw : 0 ≤ w_max)
    {L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ} (hL_nn : ∀ x u', 0 ≤ L x u')
    (hL_conv : HasStageCostConcavityDefectBound L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} 0 2)
    {u : Fin 5 → (Fin 1 → ℝ)} {y : Fin 5 → ℝ} {lam kap : Fin 5 → ℝ}
    (hfeas : IsDesignProblemFeasible pyrLinearDyn L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D w_max)
      0 1 0 2 pyramidTemplate2D
      d u y ![1, 1, 1, 1, 0, 0, 0, 0] lam kap) :
    SatisfiesDesignCorollary1 (pyrSystem w_max hw) L
      pyramidTemplate2D hfeas.config_cone d u ∧
    IsGeneralizedCLF pyrLinearDyn L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D w_max)
      (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂
        ![1, 1, 1, 1, 0, 0, 0, 0]) d := by
  let z₀ : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  have hfeas' : IsDesignProblemFeasible (pyrSystem w_max hw).f L
      (pyrSystem w_max hw).𝕏 (pyrSystem w_max hw).𝕌 (pyrSystem w_max hw).𝕎
      (2 ^ (1 : ℝ) * 0) 1 (2 ^ (2 : ℝ) * 0) 2 pyramidTemplate2D d u y z₀ lam kap := by
    simpa [z₀] using hfeas
  have hcor : SatisfiesDesignCorollary1 (pyrSystem w_max hw) L
      pyramidTemplate2D hfeas'.config_cone d u :=
    design_problem_corollary1 (pyrSystem w_max hw) (fun x _ u' _ ↦ hL_nn x u')
      (by simpa using pyrLinearDyn_jensen) (by simpa using hL_conv) pyramidTemplate2D hfeas'
  refine ⟨hcor, ?_⟩
  have hshift := design_problem_isGeneralizedCLF_shifted pyramidTemplate2D hfeas.config_cone
    hcor.1 (c₀ := 0) (fun x hx ↦ by
      have h := pyr_z0_pwaCLF_nonneg x
      rwa [pwaCLF_of_mem hx, EReal.coe_nonneg] at h)
  simpa using hshift

/-- Joint non-degenerate $n_{\mathrm{x}} = 2, n_{\mathrm{u}} = 1$ witness for the positive drift
regime $d^\star = 8 > 0$: on the
5-vertex pyramid template over $\mathbb{X} = [-1, 1]^2$, $\mathbb{U} = [-1, 1]$,
$\mathbb{W} = [-1/10, 1/10]^2$ with non-negative stage cost $L \ge 0$, the design NLP is feasible,
$M_z$ is a convex radially unbounded generalized CLF, $\mathrm{dom}(M_z) = \mathbb{X}$ is robust
control invariant, the active-facet feedback renders $\mathrm{dom}(M_z)$ invariant,
$\limsup_{k \to \infty} J_k(x)/k \le 8$, and `SatisfiesDesignCorollary1` holds. -/
theorem exists_joint_2d_ergodic_witness :
    ∃ (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (u : Fin 5 → (Fin 1 → ℝ)) (y : Fin 5 → ℝ)
      (z : Fin (4 + 4) → ℝ) (lam kap : Fin 5 → ℝ)
      (hz : ∀ r, (pyramidTemplate2D.E *ᵥ z) r ≤ 0),
      (∀ x u', 0 ≤ L x u') ∧
      IsDesignProblemFeasible pyrLinearDyn L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        0 1 0 2 pyramidTemplate2D 8 u y z lam kap ∧
      IsGeneralizedCLF pyrLinearDyn L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z) 8 ∧
      Dynamics.IsRobustControlInvariantSet
        (fun x u' w ↦ pyrLinearDyn x u' + w)
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        (pwaDomain pyramidTemplate2D.G₁ z) ∧
      IsActiveFacetFeedbackInvariant (pyrSystem (1 / 10) (by norm_num)) L
        pyramidTemplate2D z 8 (simplicialActiveFacetFeedback pyramidTemplate2D hz u) ∧
      (∀ x ∈ pwaDomain pyramidTemplate2D.G₁ z,
        Filter.limsup
          (fun k : ℕ ↦
            (bellmanValue pyrLinearDyn L
              (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10)) k x).toReal /
              (k : ℝ)) atTop ≤ 8) ∧
      SatisfiesDesignCorollary1 (pyrSystem (1 / 10) (by norm_num)) L
        pyramidTemplate2D hz 8 u := by
  let L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2
  let u : Fin 5 → (Fin 1 → ℝ) := ![![0], ![-1], ![-1], ![1], ![1]]
  let y : Fin 5 → ℝ := ![2, 2, 2, 2, 2]
  let z : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  let lam : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
  let kap : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
  have hL_nn : ∀ x u', 0 ≤ L x u' := fun x u' ↦ by dsimp [L]; positivity
  have hfeas : IsDesignProblemFeasible pyrLinearDyn L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
      0 1 0 2 pyramidTemplate2D 8 u y z lam kap :=
    pyr_feasible_common (by norm_num) (by norm_num)
      (by simp [y]; norm_num) (by simp [y]; norm_num) (by simp [y]; norm_num)
      (by simp [y]; norm_num) (by simp [y]; norm_num)
      (by simp [L, y]; norm_num) (by simp [L, y]; norm_num) (by simp [L, y]; norm_num)
      (by simp [L, y]; norm_num) (by simp [L, y]; norm_num)
  obtain ⟨hcor, hclf⟩ :=
    pyr_witness_cor_and_clf (by norm_num) hL_nn (pyr_quad_concavityDefect 1) hfeas
  exact ⟨L, u, y, z, lam, kap, hfeas.config_cone, hL_nn, hfeas, hclf,
    by simpa using hcor.2.2.1.2, hcor.2.2.2.1, fun x hx ↦ by simpa using (hcor.2.2.2.2.1 x hx).1,
    hcor⟩

/-- Joint non-degenerate $n_{\mathrm{x}} = 2, n_{\mathrm{u}} = 1$ witness for the classical
stabilization regime $d^\star = 0$ (Corollary 1 item 5): with non-negative
quadratic stage cost $L(x, u) = \frac{1}{4}(x_0^2 + x_1^2 + u_0^2) \ge 0$, the design NLP is
feasible, $M_z$ is a convex radially unbounded classical CLF (`d = 0`), $\mathrm{dom}(M_z)$ is
robust control invariant, and $\lim_{k \to \infty} J_k(x)/k = 0$ on $\mathrm{dom}(M_z)$. -/
theorem exists_joint_2d_classical_witness :
    ∃ (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (u : Fin 5 → (Fin 1 → ℝ)) (y : Fin 5 → ℝ)
      (z : Fin (4 + 4) → ℝ) (lam kap : Fin 5 → ℝ)
      (hz : ∀ r, (pyramidTemplate2D.E *ᵥ z) r ≤ 0),
      (∀ x u', 0 ≤ L x u') ∧
      IsDesignProblemFeasible pyrLinearDyn L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0)
        0 1 0 2 pyramidTemplate2D 0 u y z lam kap ∧
      IsGeneralizedCLF pyrLinearDyn L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0)
        (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z) 0 ∧
      SatisfiesCLFDissipation pyrLinearDyn L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0)
        (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z) 0 ∧
      Dynamics.IsRobustControlInvariantSet
        (fun x u' w ↦ pyrLinearDyn x u' + w)
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0)
        (pwaDomain pyramidTemplate2D.G₁ z) ∧
      IsActiveFacetFeedbackInvariant (pyrSystem 0 le_rfl) L
        pyramidTemplate2D z 0 (simplicialActiveFacetFeedback pyramidTemplate2D hz u) ∧
      (∀ x ∈ pwaDomain pyramidTemplate2D.G₁ z,
        Tendsto
          (fun k : ℕ ↦
            (bellmanValue pyrLinearDyn L
              (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0) k x).toReal /
              (k : ℝ)) atTop (nhds 0)) ∧
      SatisfiesDesignCorollary1 (pyrSystem 0 le_rfl) L
        pyramidTemplate2D hz 0 u := by
  let L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
    fun x u ↦ (1 / 4) * ((x 0) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2)
  let u : Fin 5 → (Fin 1 → ℝ) := ![![0], ![-1], ![-1], ![1], ![1]]
  let y : Fin 5 → ℝ := ![0, 1, 1, 1, 1]
  let z : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  let lam : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
  let kap : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
  have hL_nn : ∀ x u', 0 ≤ L x u' := fun x u' ↦ by dsimp [L]; positivity
  have hfeas : IsDesignProblemFeasible pyrLinearDyn L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0)
      0 1 0 2 pyramidTemplate2D 0 u y z lam kap :=
    pyr_feasible_common le_rfl (by norm_num)
      (by simp [y]) (by simp [y]) (by simp [y]) (by simp [y]) (by simp [y])
      (by simp [L, y]) (by simp [L, y]; norm_num) (by simp [L, y]; norm_num)
      (by simp [L, y]; norm_num) (by simp [L, y]; norm_num)
  have hL_conv : HasStageCostConcavityDefectBound L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} 0 2 := by
    have h0 := pyr_quad_concavityDefect 0
    rw [hasStageCostConcavityDefectBound_def] at h0 ⊢
    refine ⟨le_rfl, by norm_num, fun v hv u' hu' θ hθ ↦ ?_⟩
    have hle := h0.2.2 v hv u' hu' θ hθ
    simp only [sub_zero, zero_mul] at hle
    have hscale :
        L (∑ i, θ i • v i) (∑ i, θ i • u' i) - ∑ i, θ i * L (v i) (u' i) =
          (1 / 4) * (((∑ i, θ i • v i) 0 ^ 2 + (∑ i, θ i • v i) 1 ^ 2 +
            (∑ i, θ i • u' i) 0 ^ 2) -
            ∑ i, θ i * (v i 0 ^ 2 + v i 1 ^ 2 + u' i 0 ^ 2)) := by
      dsimp only [L]
      have hsum : (∑ i, θ i * ((1 / 4 : ℝ) * (v i 0 ^ 2 + v i 1 ^ 2 + u' i 0 ^ 2))) =
          (1 / 4) * ∑ i, θ i * (v i 0 ^ 2 + v i 1 ^ 2 + u' i 0 ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
    rw [hscale, zero_mul]; nlinarith
  obtain ⟨hcor, hclf⟩ := pyr_witness_cor_and_clf le_rfl hL_nn hL_conv hfeas
  exact ⟨L, u, y, z, lam, kap, hfeas.config_cone, hL_nn, hfeas, hclf, by simpa using hcor.1,
    by simpa using hcor.2.2.1.2, hcor.2.2.2.1,
    fun x hx ↦ by simpa using (hcor.2.2.2.2.1 x hx).2 le_rfl, hcor⟩

private noncomputable def pyrNonlinearDyn (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![1 / 4 * x 0 + 1 / 4 * u 0 + 1 / 200 * (x 0) ^ 2, 1 / 4 * x 1 - 1 / 4 * u 0]

private noncomputable def pyrNonlinearSys : DisturbedControlSystem 2 1 where
  f := pyrNonlinearDyn
  𝕏 := box2D 1
  𝕌 := {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1}
  𝕎 := box2D (1 / 10)
  isClosed_𝕏 := isClosed_box2D 1
  convex_𝕏 := convex_box2D 1
  isCompact_𝕌 := isCompact_unitInterval1D
  convex_𝕌 := convex_unitInterval1D
  isCompact_𝕎 := isCompact_box2D (1 / 10)
  convex_𝕎 := convex_box2D (1 / 10)
  nonempty_𝕎 := nonempty_box2D (by norm_num)

private noncomputable def pyrNonlinearDF (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  ContinuousLinearMap.pi
    ![(1 / 4 + 1 / 100 * p 0) • π 0 + (1 / 4 : ℝ) • π 2,
      (1 / 4 : ℝ) • π 1 - (1 / 4 : ℝ) • π 2]

private theorem pyrNonlinearDyn_hasFDerivAt (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (Function.uncurry pyrNonlinearSys.f ∘ euclidPairEquiv.symm)
      (pyrNonlinearDF p) p := by
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (π 0) p := (π 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (π 1) p := (π 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (π 2) p := (π 2).hasFDerivAt
  have hf0 :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          1 / 4 * x 0 + 1 / 4 * x 2 + 1 / 200 * (x 0) ^ 2)
        ((1 / 4 + 1 / 100 * p 0) • π 0 + (1 / 4 : ℝ) • π 2) p := by
    have hraw := ((h0.const_mul (1 / 4)).add (h2.const_mul (1 / 4))).add
      ((h0.pow 2).const_mul (1 / 200))
    convert hraw using 1
    ext dx
    simp [π]
    ring
  have hf1 :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 / 4 * x 1 - 1 / 4 * x 2)
        ((1 / 4 : ℝ) • π 1 - (1 / 4 : ℝ) • π 2) p :=
    (h1.const_mul (1 / 4)).sub (h2.const_mul (1 / 4))
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    ![fun x ↦ 1 / 4 * x 0 + 1 / 4 * x 2 + 1 / 200 * (x 0) ^ 2,
      fun x ↦ 1 / 4 * x 1 - 1 / 4 * x 2]
  have heq : (Function.uncurry pyrNonlinearSys.f ∘ euclidPairEquiv.symm) =
      fun x i ↦ φ i x := by
    ext x i
    rw [Function.comp_apply, euclidPairEquiv_symm_apply, Function.uncurry_apply_pair]
    dsimp only [pyrNonlinearSys, pyrNonlinearDyn, φ]
    fin_cases i <;> simp
  rw [heq]
  exact hasFDerivAt_pi.mpr fun i : Fin 2 ↦ by
    fin_cases i
    · exact hf0
    · exact hf1

private theorem pyrNonlinearDyn_fderiv_lip (p q : EuclideanSpace ℝ (Fin 3)) :
    ‖pyrNonlinearDF p - pyrNonlinearDF q‖ ≤ (1 / 100) * ‖p - q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  fin_cases k
  · have h0 : (pyrNonlinearDF p - pyrNonlinearDF q) d 0 =
        (1 / 100) * (p 0 - q 0) * d 0 := by
      simp [pyrNonlinearDF]
      ring
    change |(pyrNonlinearDF p - pyrNonlinearDF q) d 0| ≤ _
    rw [h0, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    have hp : |p 0 - q 0| ≤ ‖p - q‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 0
    have hd : |d 0| ≤ ‖d‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 0
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hd (abs_nonneg _)
      (by positivity)
  · have h1 : (pyrNonlinearDF p - pyrNonlinearDF q) d 1 = 0 := by
      simp [pyrNonlinearDF]
    change |(pyrNonlinearDF p - pyrNonlinearDF q) d 1| ≤ _
    rw [h1, abs_zero]
    positivity

private theorem euclidPairEquiv_norm_rpow_two (dx : Fin 2 → ℝ) (du : Fin 1 → ℝ) :
    ‖euclidPairEquiv (dx, du)‖ ^ (2 : ℝ) = (dx 0) ^ 2 + (dx 1) ^ 2 + (du 0) ^ 2 := by
  rw [Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : euclidPairEquiv (dx, du) 0 = dx 0 := euclidPairEquiv_apply_castAdd dx du 0
  have h1 : euclidPairEquiv (dx, du) 1 = dx 1 := euclidPairEquiv_apply_castAdd dx du 1
  have h2 : euclidPairEquiv (dx, du) 2 = du 0 := euclidPairEquiv_apply_natAdd dx du 0
  simp only [h0, h1, h2, Real.norm_eq_abs, sq_abs]

/-- Joint non-degenerate $n_{\mathrm{x}} = 2, n_{\mathrm{u}} = 1$ nonlinear $C^2$ witness for
the positive drift regime $d^\star = 8 > 0$: for the quadratic-drift system
$f(x, u) = (\frac{1}{4} x_0 + \frac{1}{4} u_0 + \frac{1}{200} x_0^2,
\frac{1}{4} x_1 - \frac{1}{4} u_0)$ over $\mathbb{X} = [-1, 1]^2$, $\mathbb{U} = [-1, 1]$,
$\mathbb{W} = [-1/10, 1/10]^2$ with convex stage cost $L(x, u) = (x_0 - 1)^2 + x_1^2 + u_0^2$,
the Euclidean-norm design NLP `IsDesignProblemFeasibleL2` is feasible with $\gamma = 1/100,
\alpha = 2, \sigma = 0, \beta = 2$ and `design_problem_l2_corollary1_c2_convex` yields
`SatisfiesDesignCorollary1`. -/
theorem exists_joint_2d_ergodic_l2_witness :
    ∃ (sys : DisturbedControlSystem 2 1)
      (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (u : Fin 5 → (Fin 1 → ℝ)) (y : Fin 5 → ℝ)
      (z : Fin (4 + 4) → ℝ) (lam kap : Fin 5 → ℝ)
      (hz : ∀ r, (pyramidTemplate2D.E *ᵥ z) r ≤ 0),
      sys.f = (fun x u' ↦
        ![1 / 4 * x 0 + 1 / 4 * u' 0 + 1 / 200 * (x 0) ^ 2,
          1 / 4 * x 1 - 1 / 4 * u' 0]) ∧
      sys.𝕏 = box2D 1 ∧
      sys.𝕌 = {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} ∧
      sys.𝕎 = box2D (1 / 10) ∧
      (∀ x u', 0 ≤ L x u') ∧
      IsDesignProblemFeasibleL2 sys.f L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        (1 / 100) 2 0 2 pyramidTemplate2D 8 u y z lam kap ∧
      IsGeneralizedCLF sys.f L
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z) 8 ∧
      Dynamics.IsRobustControlInvariantSet
        (fun x u' w ↦ sys.f x u' + w)
        (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
        (pwaDomain pyramidTemplate2D.G₁ z) ∧
      IsActiveFacetFeedbackInvariant sys L
        pyramidTemplate2D z 8 (simplicialActiveFacetFeedback pyramidTemplate2D hz u) ∧
      (∀ x ∈ pwaDomain pyramidTemplate2D.G₁ z,
        Filter.limsup
          (fun k : ℕ ↦
            (bellmanValue sys.f L
              (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10)) k x).toReal /
              (k : ℝ)) atTop ≤ 8) ∧
      SatisfiesDesignCorollary1 sys L
        pyramidTemplate2D hz 8 u := by
  let L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2
  let u : Fin 5 → (Fin 1 → ℝ) := ![![0], ![-1], ![-1], ![1], ![1]]
  let y : Fin 5 → ℝ := ![2, 2, 2, 2, 2]
  let z : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  let lam : Fin 5 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
  let kap : Fin 5 → ℝ := 0
  have hL_nn : ∀ x u', 0 ≤ L x u' := fun x u' ↦ by dsimp [L]; positivity
  have hz := pyr_z0_cone; have hv_eval := pyr_z0_vertex; have hs_eval := pyr_z0_s
  have hf_vert : ∀ i : Fin 5,
      pyrNonlinearSys.f (pyramidTemplate2D.vertex z i) (u i) =
        (![![0, 0], ![1 / 200, 1 / 2], ![1 / 200, 0],
           ![1 / 200, 0], ![1 / 200, -(1 / 2)]] : Fin 5 → Fin 2 → ℝ) i := fun i ↦ by
    rw [hv_eval]
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [pyrNonlinearSys, pyrNonlinearDyn, u] <;> norm_num
  have hfeas : IsDesignProblemFeasibleL2 pyrNonlinearSys.f L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
      (1 / 100) 2 0 2 pyramidTemplate2D 8 u y z lam kap := by
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num, ?_,
      fun _ ↦ le_rfl, fun _ _ _ ↦ by simp [kap], hz, ?_, ?_⟩
    · intro i
      rw [hv_eval, hs_eval]
      fin_cases i <;> simp [L, u, y, kap] <;> norm_num
    · intro i r
      have hsr := pyr_disturbanceSupport_le (by norm_num : (0 : ℝ) ≤ 1 / 10) r
      rw [hf_vert, linfRowNorm_def, Fin.sum_univ_two]
      cases r using Fin.addCases with
      | left r₁ =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_castAdd,
          augmentedHeightVec_castAdd, pyramidTemplate2D] at hsr ⊢
        fin_cases i <;> fin_cases r₁ <;> simp [pyrG₁, lam, z] at hsr ⊢ <;> linarith
      | right r₂ =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_natAdd,
          augmentedHeightVec_natAdd, pyramidTemplate2D] at hsr ⊢
        fin_cases i <;> fin_cases r₂ <;> simp [pyrG₂, pyrh₂, lam, y, z] at hsr ⊢ <;> linarith
    · intro i j hj
      rw [hv_eval i, hv_eval j, euclidPairEquiv_norm_rpow_two]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hj (by decide) | (simp [u, lam]; norm_num)
    · intro i
      rw [mem_box2D_iff, Set.mem_Icc, hv_eval]
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> simp [u]
  have hcor : SatisfiesDesignCorollary1 pyrNonlinearSys L
      pyramidTemplate2D hfeas.config_cone 8 u :=
    design_problem_l2_corollary1_c2_convex pyrNonlinearSys (fun x _ u' _ ↦ hL_nn x u')
      (by norm_num) (fun p _ ↦ pyrNonlinearDyn_hasFDerivAt p)
      (fun p _ q _ ↦ pyrNonlinearDyn_fderiv_lip p q) (pyr_quad_convexOn 1)
      pyramidTemplate2D hfeas
  have hclf : IsGeneralizedCLF pyrNonlinearSys.f L
      (box2D 1) {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D (1 / 10))
      (pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z) 8 := by
    have hshift := design_problem_isGeneralizedCLF_shifted pyramidTemplate2D hfeas.config_cone
      hcor.1 (c₀ := 0) (fun x hx ↦ by
        have h := pyr_z0_pwaCLF_nonneg x
        rwa [pwaCLF_of_mem hx, EReal.coe_nonneg] at h)
    simpa [z, pyrNonlinearSys] using hshift
  exact ⟨pyrNonlinearSys, L, u, y, z, lam, kap, hfeas.config_cone, rfl, rfl, rfl, rfl, hL_nn,
    hfeas, hclf, by simpa [pyrNonlinearSys] using hcor.2.2.1.2, hcor.2.2.2.1,
    fun x hx ↦ by simpa [pyrNonlinearSys] using (hcor.2.2.2.2.1 x hx).1, hcor⟩

/-! ### 2D Necessity Counterexample for Full $\ell_\infty$ Error Balls -/

/-- Symmetric diagonal ray error set $\{e \cdot \mathbf{1} \mid |e| \le r\} \subseteq
\mathbb{R}^{n_{\mathrm{x}}}$ along the all-ones direction, strictly smaller than the full
$\ell_\infty$ ball `linfErrorBall` used for $\mathcal{E}_i$ in `arXiv:2512.11256v2` Theorem 1
(`CLF.tex:366–408`) when $n_{\mathrm{x}} \ge 2$. -/
def rayErrorSet {n_x : ℕ} (r : ℝ) : Set (Fin n_x → ℝ) :=
  {ε | ∃ e : ℝ, |e| ≤ r ∧ ε = fun _ ↦ e}

theorem rayErrorSet_def {n_x : ℕ} (r : ℝ) :
    rayErrorSet (n_x := n_x) r = {ε | ∃ e : ℝ, |e| ≤ r ∧ ε = fun _ ↦ e} := by
  unfold rayErrorSet; rfl

@[simp] theorem mem_rayErrorSet_iff {n_x : ℕ} {r : ℝ} {ε : Fin n_x → ℝ} :
    ε ∈ rayErrorSet r ↔ ∃ e : ℝ, |e| ≤ r ∧ ε = fun _ ↦ e := by unfold rayErrorSet; rfl

/-- 2D rotated $\ell_1$-diamond
$\{x \in \mathbb{R}^2 \mid |x_0 + x_1| \le 1 \wedge |x_0 - x_1| \le 1\}$. -/
def diamondSet2D : Set (Fin 2 → ℝ) := {x | |x 0 + x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1}

theorem diamondSet2D_def :
    diamondSet2D = {x : Fin 2 → ℝ | |x 0 + x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1} := by
  unfold diamondSet2D; rfl

@[simp] theorem mem_diamondSet2D_iff (x : Fin 2 → ℝ) :
    x ∈ diamondSet2D ↔ |x 0 + x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1 := by unfold diamondSet2D; rfl

private theorem isClosed_diamondSet2D : IsClosed diamondSet2D := by
  have heq : diamondSet2D =
      {x : Fin 2 → ℝ | |x 0 + x 1| ≤ 1} ∩ {x : Fin 2 → ℝ | |x 0 - x 1| ≤ 1} := by ext x; simp
  rw [heq]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem convex_diamondSet2D : Convex ℝ diamondSet2D := by
  intro x hx y hy a b ha hb hab
  simp only [mem_diamondSet2D_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hlin : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |a * u + b * v| ≤ 1 := fun u v hu hv ↦ by
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ 1 := by nlinarith
  have hp : (a * x 0 + b * y 0) + (a * x 1 + b * y 1) = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
  have hm : (a * x 0 + b * y 0) - (a * x 1 + b * y 1) = a * (x 0 - x 1) + b * (y 0 - y 1) := by ring
  exact ⟨hp ▸ hlin _ _ hx.1 hy.1, hm ▸ hlin _ _ hx.2 hy.2⟩

private def diaG₁ : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 1], ![-1, -1], ![1, -1], ![-1, 1]]
private def diaG₂ : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 0]]
private def diah₂ : Fin 1 → ℝ := fun _ ↦ -1

private def diaE : Matrix (Fin 9) (Fin 5) ℝ :=
  ![![1, -1, 0, 0, 0], ![-1, 1, 0, 0, 0], ![1, 0, -1, 0, 0], ![-1, 0, 1, 0, 0],
    ![1, 0, 0, -1, 0], ![-1, 0, 0, 1, 0], ![-1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1]]

private def diaV : Fin 4 → Matrix (Fin 2) (Fin 5) ℝ :=
  ![![![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0]],
    ![![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0]]]

private def dias : Fin 4 → (Fin 5 → ℝ) := fun _ ↦ 0
private def diaFacetNbr : Fin 4 → Finset (Fin 4) := ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
private def diaFacetVerts : Fin 1 → Finset (Fin 4) := ![{0, 1, 2, 3}]

private theorem diaCone_props {z : Fin (4 + 1) → ℝ} (hz : ∀ r, (diaE *ᵥ z) r ≤ 0) :
    z 1 = z 0 ∧ z 2 = z 0 ∧ z 3 = z 0 ∧ 0 ≤ z 0 ∧ z 4 = 0 := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4
  have h5 := hz 5; have h6 := hz 6; have h7 := hz 7; have h8 := hz 8
  simp [diaE, mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem diaV_eval (z : Fin (4 + 1) → ℝ) :
    (diaV 0 *ᵥ z = ![z 0, 0]) ∧ (diaV 1 *ᵥ z = ![0, z 0]) ∧
    (diaV 2 *ᵥ z = ![-z 0, 0]) ∧ (diaV 3 *ᵥ z = ![0, -z 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> simp [diaV, mulVec, dotProduct, Fin.sum_univ_five])

private theorem diaG₂_mulVec (x : Fin 2 → ℝ) : diaG₂ *ᵥ x = 0 := by
  ext k; fin_cases k; simp [diaG₂, mulVec, dotProduct]

private theorem dia_mem_domain_iff {z : Fin (4 + 1) → ℝ} (hz : ∀ r, (diaE *ᵥ z) r ≤ 0)
    (x : Fin 2 → ℝ) :
    x ∈ pwaDomain diaG₁ z ↔
      x 0 + x 1 ≤ z 0 ∧ -x 0 - x 1 ≤ z 0 ∧ x 0 - x 1 ≤ z 0 ∧ -x 0 + x 1 ≤ z 0 := by
  obtain ⟨hz1, hz2, hz3, _, _⟩ := diaCone_props hz
  rw [mem_pwaDomain_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [diaG₁, mulVec, dotProduct, Fin.sum_univ_two, hz1, hz2, hz3] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;>
      simp [diaG₁, mulVec, dotProduct, Fin.sum_univ_two, hz1, hz2, hz3] <;> linarith

private theorem dia_lowerFacet_hull (z : Fin (4 + 1) → ℝ) (hz : ∀ r, (diaE *ᵥ z) r ≤ 0)
    (k : Fin 1) (p : (Fin 2 → ℝ) × ℝ)
    (hp : p ∈ polyhedralEpigraph diaG₁ diaG₂ diah₂ z)
    (hact : (diaG₂ *ᵥ p.1) k + diah₂ k * p.2 = z (Fin.natAdd 4 k)) :
    p ∈ convexHull ℝ
      ((fun i : Fin 4 ↦ (diaV i *ᵥ z, dotProduct (dias i) z)) ''
        (diaFacetVerts k : Set (Fin 4))) := by
  rcases p with ⟨x, y⟩
  obtain ⟨hx_dom, _⟩ := mem_polyhedralEpigraph_iff.mp hp
  obtain ⟨_, _, _, hz0_nn, hz4⟩ := diaCone_props hz
  obtain ⟨hv0, hv1, hv2, hv3⟩ := diaV_eval z
  have hx_bnd := (dia_mem_domain_iff hz x).mp hx_dom
  fin_cases k; dsimp
  have hy0 : y = 0 := by
    rw [diaG₂_mulVec] at hact
    have hnat : Fin.natAdd 4 (0 : Fin 1) = (4 : Fin 5) := rfl
    have hd0 : diah₂ 0 = -1 := rfl
    change (0 : Fin 1 → ℝ) 0 + diah₂ 0 * y = z (Fin.natAdd 4 0) at hact
    rw [Pi.zero_apply, hd0, hnat, hz4] at hact; linarith
  by_cases hz0 : z 0 = 0
  · have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hp0 : (x, y) = (diaV 0 *ᵥ z, dotProduct (dias 0) z) := by
      refine Prod.ext (funext fun r ↦ ?_) (by simp [dias, hy0])
      fin_cases r <;> simp [hv0, hx0, hx1, hz0]
    exact hp0 ▸ subset_convexHull ℝ _ ⟨0, by decide, rfl⟩
  · have h4z0_ne : 4 * z 0 ^ 2 ≠ 0 := by positivity
    let w : Fin 4 → ℝ :=
      ![((z 0 + x 0 + x 1) * (z 0 + x 0 - x 1)) / (4 * z 0 ^ 2),
        ((z 0 + x 0 + x 1) * (z 0 - x 0 + x 1)) / (4 * z 0 ^ 2),
        ((z 0 - x 0 - x 1) * (z 0 - x 0 + x 1)) / (4 * z 0 ^ 2),
        ((z 0 - x 0 - x 1) * (z 0 + x 0 - x 1)) / (4 * z 0 ^ 2)]
    have hp_eq : (x, y) = ∑ i : Fin 4, w i • (diaV i *ᵥ z, dotProduct (dias i) z) := by
      refine Prod.ext (funext fun r ↦ ?_) (by simp [Fin.sum_univ_four, w, dias, hy0])
      fin_cases r <;> simp [Fin.sum_univ_four, w, hv0, hv1, hv2, hv3] <;>
        field_simp [h4z0_ne] <;> ring
    rw [hp_eq]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) ?_
      (fun i _ ↦ subset_convexHull ℝ _ ⟨i, by fin_cases i <;> decide, rfl⟩)
    · fin_cases i <;> dsimp [w] <;>
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · simp [Fin.sum_univ_four, w]; field_simp [h4z0_ne]; ring

private theorem dia_minkowski_weyl (z : Fin (4 + 1) → ℝ) (hz : ∀ r, (diaE *ᵥ z) r ≤ 0) :
    polyhedralEpigraph diaG₁ diaG₂ diah₂ z =
      {p | ∃ q t, 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
        q ∈ convexHull ℝ
          (Set.range fun i : Fin 4 ↦ (diaV i *ᵥ z, dotProduct (dias i) z))} := by
  obtain ⟨_, _, _, hz0_nn, hz4⟩ := diaCone_props hz
  obtain ⟨hv0, hv1, hv2, hv3⟩ := diaV_eval z
  ext ⟨x, y⟩
  constructor
  · intro hmem
    have hx_dom := (mem_polyhedralEpigraph_iff.mp hmem).1
    have hy_ineq := (mem_polyhedralEpigraph_iff.mp hmem).2 0
    have hy_nn : 0 ≤ y := by
      rw [diaG₂_mulVec] at hy_ineq
      have hnat : Fin.natAdd 4 (0 : Fin 1) = (4 : Fin 5) := rfl
      have hd0 : diah₂ 0 = -1 := rfl
      change (0 : Fin 1 → ℝ) 0 + diah₂ 0 * y ≤ z (Fin.natAdd 4 0) at hy_ineq
      rw [Pi.zero_apply, hd0, hnat, hz4] at hy_ineq; linarith
    have hx0_epi : (x, 0) ∈ polyhedralEpigraph diaG₁ diaG₂ diah₂ z :=
      mem_polyhedralEpigraph_iff.mpr ⟨hx_dom, fun j ↦ by
        fin_cases j; rw [diaG₂_mulVec]; simp [diah₂, hz4]⟩
    have hact : (diaG₂ *ᵥ x) 0 + diah₂ 0 * (0 : ℝ) = z (Fin.natAdd 4 0) := by
      rw [diaG₂_mulVec]; simp [diah₂, hz4]
    exact ⟨(x, 0), y, hy_nn, Prod.ext rfl (by ring),
      convexHull_mono (Set.image_subset_range _ _)
        (dia_lowerFacet_hull z hz 0 (x, 0) hx0_epi hact)⟩
  · rintro ⟨q, t, ht, hq_eq, hq⟩
    have hv_epi :
        Set.range (fun i : Fin 4 ↦ (diaV i *ᵥ z, dotProduct (dias i) z)) ⊆
          polyhedralEpigraph diaG₁ diaG₂ diah₂ z := by
      rintro _ ⟨i, rfl⟩
      rw [mem_polyhedralEpigraph_iff, dia_mem_domain_iff hz]
      refine ⟨by fin_cases i <;> simp [hv0, hv1, hv2, hv3] <;> linarith, fun j ↦ ?_⟩
      fin_cases j; rw [diaG₂_mulVec]; simp [diah₂, dias, hz4]
    have hconv_epi : Convex ℝ (polyhedralEpigraph diaG₁ diaG₂ diah₂ z) := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rw [mem_polyhedralEpigraph_iff] at hp₁ hp₂ ⊢
      refine ⟨convex_pwaDomain diaG₁ z hp₁.1 hp₂.1 ha hb hab, fun j ↦ ?_⟩
      fin_cases j; have h1 := hp₁.2 0; have h2 := hp₂.2 0
      rw [diaG₂_mulVec] at h1 h2 ⊢; simp [diah₂, hz4] at h1 h2 ⊢; nlinarith
    have hq_epi := mem_polyhedralEpigraph_iff.mp (convexHull_min hv_epi hconv_epi hq)
    rw [hq_eq, mem_polyhedralEpigraph_iff]
    refine ⟨hq_epi.1, fun j ↦ ?_⟩
    fin_cases j; have hi := hq_epi.2 0
    rw [diaG₂_mulVec] at hi ⊢; simp [diah₂, hz4] at hi ⊢; linarith

/-- Non-degenerate 4-vertex diamond `PolyhedralEpigraphTemplate` over $D \subset \mathbb{R}^2$. -/
def diamondTemplate2D : PolyhedralEpigraphTemplate 2 4 1 4 9 where
  G₁ := diaG₁
  G₂ := diaG₂
  h₂ := diah₂
  h₂_neg := fun _ ↦ by dsimp [diah₂]; norm_num
  recession_trivial := by
    intro r hr; ext k
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    simp [diaG₁, mulVec, dotProduct] at h0 h1 h2 h3
    fin_cases k <;> simp <;> linarith
  V := diaV
  s := dias
  E := diaE
  facetNbr := diaFacetNbr
  minkowski_weyl := dia_minkowski_weyl
  facetVerts := diaFacetVerts
  vertex_in_facet := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  facetVerts_nbr := by decide
  facetVerts_active := by
    intro z hz k i _; obtain ⟨_, _, _, _, hz4⟩ := diaCone_props hz
    fin_cases k; rw [diaG₂_mulVec]; simp [diah₂, dias, hz4]
  lowerFacet_hull := dia_lowerFacet_hull

/-- Quadratic 2D counterexample system over `diamondSet2D` with
$f(x, u) = (\frac{1}{2} + \frac{1}{4} x_0 x_1, -\frac{1}{2} - \frac{1}{4} x_0 x_1)$,
$\mathbb{U} = \{0\}$, and $\mathbb{W} = \{0\}$. -/
noncomputable def diamondSystem : DisturbedControlSystem 2 1 where
  f := fun x _ ↦ ![(1 / 2 : ℝ) + (1 / 4) * x 0 * x 1, -(1 / 2) - (1 / 4) * x 0 * x 1]
  𝕏 := diamondSet2D
  𝕌 := {0}
  𝕎 := {0}
  isClosed_𝕏 := isClosed_diamondSet2D
  convex_𝕏 := convex_diamondSet2D
  isCompact_𝕌 := isCompact_singleton
  convex_𝕌 := convex_singleton (0 : Fin 1 → ℝ)
  isCompact_𝕎 := isCompact_singleton
  convex_𝕎 := convex_singleton (0 : Fin 2 → ℝ)
  nonempty_𝕎 := Set.singleton_nonempty (0 : Fin 2 → ℝ)

@[simp] theorem diamondSystem_f (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    diamondSystem.f x u =
      ![(1 / 2 : ℝ) + (1 / 4) * x 0 * x 1, -(1 / 2) - (1 / 4) * x 0 * x 1] := by
  unfold diamondSystem; rfl
@[simp] theorem diamondSystem_𝕏 : diamondSystem.𝕏 = diamondSet2D := by unfold diamondSystem; rfl
@[simp] theorem diamondSystem_𝕌 : diamondSystem.𝕌 = ({0} : Set (Fin 1 → ℝ)) := by
  unfold diamondSystem; rfl
@[simp] theorem diamondSystem_𝕎 : diamondSystem.𝕎 = ({0} : Set (Fin 2 → ℝ)) := by
  unfold diamondSystem; rfl

private theorem diamondSystem_jensen :
    HasSimplexJensenErrorBound diamondSystem.f diamondSystem.𝕏 diamondSystem.𝕌 (1 / 8) 2 := by
  rw [hasSimplexJensenErrorBound_def]
  refine ⟨by norm_num, by norm_num, fun v _ u' _ θ hθ ↦ ?_⟩
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  rw [Fin.sum_univ_three] at hθ_sum
  set D : ℝ := simplexPairDiameter v u'
  have hD_nn : 0 ≤ D := simplexPairDiameter_nonneg v u'
  have hcoord : ∀ (a b : Fin 3) (k : Fin 2), |v a k - v b k| ≤ D := fun a b k ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (v a - v b) k).trans
      ((le_max_left _ _).trans ((Finset.le_sup'
        (fun m : Fin 3 × Fin 3 ↦ ‖(v m.1 - v m.2, u' m.1 - u' m.2)‖)
        (Finset.mem_univ (a, b))).trans_eq (simplexPairDiameter_def v u').symm))
  have hpair_le : ∀ a b : Fin 3,
      |θ a * θ b * (v a 0 - v b 0) * (v a 1 - v b 1)| ≤ θ a * θ b * D ^ 2 := fun a b ↦ by
    have hab_nn : 0 ≤ θ a * θ b := mul_nonneg (hθ_nn a) (hθ_nn b)
    calc |θ a * θ b * (v a 0 - v b 0) * (v a 1 - v b 1)|
        = |θ a * θ b| * |v a 0 - v b 0| * |v a 1 - v b 1| := by simp only [abs_mul, mul_assoc]
      _ = (θ a * θ b) * (|v a 0 - v b 0| * |v a 1 - v b 1|) := by
            rw [abs_of_nonneg hab_nn, mul_assoc]
      _ ≤ (θ a * θ b) * (D * D) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hcoord a b 0) (hcoord a b 1) (abs_nonneg _) hD_nn) hab_nn
      _ = θ a * θ b * D ^ 2 := by ring
  have hθ_prod : θ 0 * θ 1 + θ 0 * θ 2 + θ 1 * θ 2 ≤ 1 / 3 := by
    nlinarith [sq_nonneg (θ 0 - θ 1), sq_nonneg (θ 0 - θ 2), sq_nonneg (θ 1 - θ 2), hθ_sum]
  have hθ2 : θ 2 = 1 - θ 0 - θ 1 := by linarith
  have herr0 :
      |(∑ i : Fin 3, θ i • diamondSystem.f (v i) (u' i)) 0 -
        diamondSystem.f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i) 0| ≤
        (1 / 8) * D ^ (2 : ℝ) := by
    simp only [diamondSystem_f, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero]
    have hid :
        (θ 0 * (1 / 2 + 1 / 4 * v 0 0 * v 0 1) + θ 1 * (1 / 2 + 1 / 4 * v 1 0 * v 1 1) +
          θ 2 * (1 / 2 + 1 / 4 * v 2 0 * v 2 1)) -
        (1 / 2 + 1 / 4 * (θ 0 * v 0 0 + θ 1 * v 1 0 + θ 2 * v 2 0) *
          (θ 0 * v 0 1 + θ 1 * v 1 1 + θ 2 * v 2 1)) =
        (1 / 4) * (θ 0 * θ 1 * (v 0 0 - v 1 0) * (v 0 1 - v 1 1) +
          θ 0 * θ 2 * (v 0 0 - v 2 0) * (v 0 1 - v 2 1) +
          θ 1 * θ 2 * (v 1 0 - v 2 0) * (v 1 1 - v 2 1)) := by rw [hθ2]; ring
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have htri :
        |θ 0 * θ 1 * (v 0 0 - v 1 0) * (v 0 1 - v 1 1) +
          θ 0 * θ 2 * (v 0 0 - v 2 0) * (v 0 1 - v 2 1) +
          θ 1 * θ 2 * (v 1 0 - v 2 0) * (v 1 1 - v 2 1)| ≤
          (θ 0 * θ 1 + θ 0 * θ 2 + θ 1 * θ 2) * D ^ 2 := by
      have h1 := abs_add_le
        (θ 0 * θ 1 * (v 0 0 - v 1 0) * (v 0 1 - v 1 1) +
          θ 0 * θ 2 * (v 0 0 - v 2 0) * (v 0 1 - v 2 1))
        (θ 1 * θ 2 * (v 1 0 - v 2 0) * (v 1 1 - v 2 1))
      have h2 := abs_add_le
        (θ 0 * θ 1 * (v 0 0 - v 1 0) * (v 0 1 - v 1 1))
        (θ 0 * θ 2 * (v 0 0 - v 2 0) * (v 0 1 - v 2 1))
      linarith [hpair_le 0 1, hpair_le 0 2, hpair_le 1 2]
    have hD2 : D ^ (2 : ℝ) = D ^ 2 := by norm_num
    rw [hD2]; have hsq_nn : 0 ≤ D ^ 2 := sq_nonneg D; nlinarith
  rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
  refine ⟨by rw [Real.norm_eq_abs, Pi.sub_apply]; exact herr0, ?_⟩
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have herr1 :
      (∑ i : Fin 3, θ i • diamondSystem.f (v i) (u' i)) 1 -
        diamondSystem.f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i) 1 =
      -((∑ i : Fin 3, θ i • diamondSystem.f (v i) (u' i)) 0 -
        diamondSystem.f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i) 0) := by
    simp only [diamondSystem_f, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  rw [herr1, abs_neg]; exact herr0

/-- 2D necessity counterexample for the full $\ell_\infty$ error ball $\mathcal{E}_i$
(`linfErrorBall`) and pairwise `facetDiameter` ($\max_{j,k \in \mathcal{N}_i}$) in
`arXiv:2512.11256v2` Theorem 1 (`CLF.tex:366–408`): on the 4-vertex diamond
template `diamondTemplate2D` over $D = \{x \mid |x_0 + x_1| \le 1 \wedge |x_0 - x_1| \le 1\}$ with
$f(x, u) = (\frac{1}{2} + \frac{1}{4} x_0 x_1, -\frac{1}{2} - \frac{1}{4} x_0 x_1)$, $L = 0$,
$d = 0$, $\mathbb{U} = \{0\}$, $\mathbb{W} = \{0\}$, Assumptions 1 and 2 hold with
$(\gamma, \alpha, \sigma, \beta) = (1/8, 2, 0, 2)$ and the vertex dissipation inequality holds at
all $4$ vertices when $\mathcal{E}_i$ is restricted to the symmetric diagonal ray
`rayErrorSet ((1 / 8) * (starRadius T z u i) ^ 2)`, yet `SatisfiesCLFDissipation` fails at
$x = (1/2, 1/2) \in D$ because $f(x, 0) = (9/16, -9/16) \notin D$. -/
theorem exists_ray_error_set_clf_counterexample_2d :
    ∃ (sys : DisturbedControlSystem 2 1)
      (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 2 4 1 4 9)
      (u : Fin 4 → (Fin 1 → ℝ))
      (z : Fin (4 + 1) → ℝ),
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 (1 / 8) 2 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 2 ∧
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      (∀ r, (T.E *ᵥ z) r ≤ 0) ∧
      (∀ i, u i ∈ sys.𝕌) ∧
      (∀ i, T.vertex z i ∈ sys.𝕏) ∧
      (∀ i : Fin 4,
        ⨆ δ ∈ {δ : Fin 2 → ℝ | ∃ ε ∈ rayErrorSet ((1 / 8) * (starRadius T z u i) ^ 2),
          ∃ w ∈ sys.𝕎, δ = ε + w},
          ((L (T.vertex z i) (u i) : ℝ) : EReal) +
            indicatorEReal sys.𝕏 (T.vertex z i) +
            pwaCLF T.G₁ T.G₂ T.h₂ z (sys.f (T.vertex z i) (u i) + δ) ≤
          pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (0 : EReal)) ∧
      ¬ SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) 0 := by
  let L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  let u : Fin 4 → (Fin 1 → ℝ) := fun _ ↦ 0
  let z : Fin (4 + 1) → ℝ := ![1, 1, 1, 1, 0]
  have hz : ∀ r, (diamondTemplate2D.E *ᵥ z) r ≤ 0 := fun r ↦ by
    fin_cases r <;> dsimp <;>
      simp [diamondTemplate2D, diaE, z, mulVec, dotProduct, Fin.sum_univ_five]
  have hv_X : ∀ i : Fin 4, diamondTemplate2D.vertex z i ∈ diamondSystem.𝕏 := fun i ↦ by
    rw [PolyhedralEpigraphTemplate.vertex_def]; dsimp only [diamondTemplate2D]
    fin_cases i <;> simp [diaV_eval z, z, diamondSystem_𝕏, mem_diamondSet2D_iff]
  have hpwaVal_zero : ∀ x : Fin 2 → ℝ,
      pwaVal diamondTemplate2D.G₂ diamondTemplate2D.h₂ z x = 0 := fun x ↦ by
    rw [pwaVal_def]; dsimp only [diamondTemplate2D]; rw [diaG₂_mulVec]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro j _; fin_cases j; simp [diah₂, z]
    · exact le_trans (by simp [diah₂, z])
        (Finset.le_sup' (fun j : Fin 1 ↦ (z (Fin.natAdd 4 j) - (0 : Fin 1 → ℝ) j) / diah₂ j)
          (Finset.mem_univ (0 : Fin 1)))
  have hv_bnd : ∀ (m : Fin 4) (k : Fin 2), |(diaV m *ᵥ z) k| ≤ 1 := fun m k ↦ by
    fin_cases m <;> fin_cases k <;> simp [diaV_eval z, z]
  have hr_le : ∀ i : Fin 4, (1 / 8) * (starRadius diamondTemplate2D z u i) ^ 2 ≤ 1 / 2 := by
    intro i
    have hnn : 0 ≤ starRadius diamondTemplate2D z u i := by
      rw [starRadius_def]
      exact (norm_nonneg _).trans (Finset.le_sup' (fun j ↦
        ‖(diamondTemplate2D.vertex z i - diamondTemplate2D.vertex z j, u i - u j)‖)
        (Finset.mem_insert_self i _))
    have hstar_le : starRadius diamondTemplate2D z u i ≤ 2 := by
      rw [starRadius_def, Finset.sup'_le_iff]; intro j _
      rw [PolyhedralEpigraphTemplate.vertex_def, PolyhedralEpigraphTemplate.vertex_def]
      dsimp only [diamondTemplate2D]
      have hnorm_v : ‖diaV i *ᵥ z - diaV j *ᵥ z‖ ≤ 2 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k
        rw [Real.norm_eq_abs, Pi.sub_apply]
        exact (abs_sub _ _).trans (by linarith [hv_bnd i k, hv_bnd j k])
      simpa [u, Prod.norm_mk] using hnorm_v
    nlinarith
  have hf_vert : ∀ i : Fin 4,
      diamondSystem.f (diamondTemplate2D.vertex z i) (u i) = ![1 / 2, -(1 / 2)] := fun i ↦ by
    rw [PolyhedralEpigraphTemplate.vertex_def]; dsimp only [diamondTemplate2D]
    fin_cases i <;> simp [diaV_eval z, z]
  refine ⟨diamondSystem, L, diamondTemplate2D, u, z, diamondSystem_jensen, ?_,
    fun _ _ _ _ ↦ le_rfl, hz, fun _ ↦ rfl, hv_X, ?_, ?_⟩
  · exact hasStageCostConcavityDefectBound_of_convex
      (convexOn_const 0 (convex_diamondSet2D.prod (convex_singleton 0))) (by norm_num)
  · intro i
    refine iSup₂_le fun δ hδ ↦ ?_
    rcases hδ with ⟨ε, hε, w, hw, rfl⟩
    rw [mem_rayErrorSet_iff] at hε; obtain ⟨e, he_abs, rfl⟩ := hε
    rw [diamondSystem_𝕎, Set.mem_singleton_iff] at hw; subst hw
    have he_bnd := abs_le.mp (le_trans he_abs (hr_le i))
    have hnext_dom :
        diamondSystem.f (diamondTemplate2D.vertex z i) (u i) + ((fun _ : Fin 2 ↦ e) + 0) ∈
          pwaDomain diamondTemplate2D.G₁ z := by
      rw [hf_vert i]; dsimp only [diamondTemplate2D]; rw [dia_mem_domain_iff hz]
      simp only [add_zero, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, z]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hv_dom := (diamondTemplate2D.vertex_mem_domain hz i).1
    rw [indicatorEReal_of_mem (hv_X i), pwaCLF_of_mem hnext_dom, pwaCLF_of_mem hv_dom,
      hpwaVal_zero, hpwaVal_zero]
    simp [L]
  · intro hdiss
    let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hx₀_X : x₀ ∈ diamondSystem.𝕏 := by
      rw [diamondSystem_𝕏, mem_diamondSet2D_iff]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hx₀_dom : x₀ ∈ pwaDomain diamondTemplate2D.G₁ z := by
      dsimp only [diamondTemplate2D]; rw [dia_mem_domain_iff hz]
      simp only [x₀, z, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [satisfiesCLFDissipation_def] at hdiss
    have hstep := hdiss x₀
    rw [bellmanStep_def, pwaCLF_of_mem hx₀_dom, hpwaVal_zero, EReal.coe_zero, add_zero] at hstep
    simp only [diamondSystem_𝕌, diamondSystem_𝕎, Set.mem_singleton_iff,
      iInf_iInf_eq_left, iSup_iSup_eq_left] at hstep
    have hnext_not_dom :
        diamondSystem.f x₀ 0 + (0 : Fin 2 → ℝ) ∉ pwaDomain diamondTemplate2D.G₁ z := by
      dsimp only [diamondTemplate2D]; rw [dia_mem_domain_iff hz]
      simp only [diamondSystem_f, x₀, z, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    rw [indicatorEReal_of_mem hx₀_X, pwaCLF_of_notMem hnext_not_dom] at hstep
    simp [L] at hstep

/-! ### 2D Sharpness Counterexamples (Section 3.2) -/

/-- Sharpness counterexample in $n_{\mathrm{x}} = 2$ showing that the simplex Jensen error vector
$\varepsilon = \sum_{a} \theta_a f(v_a, u_a) - f(\sum_{a} \theta_a v_a, \sum_{a} \theta_a u_a)$
lies in the full $\ell_\infty$ ball `linfErrorBall 1` ($\{\epsilon \mid \|\epsilon\|_\infty \le
1\}$), matching $\mathcal{E}_i$ in `arXiv:2512.11256v2` Theorem 1 (
`CLF.tex:366–408`), yet need not lie on the symmetric diagonal ray
$\{e \cdot \mathbf{1} \mid e \in [-1, 1]\}$. -/
theorem exists_ray_error_set_counterexample_2d :
    ∃ (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (v : Fin 3 → (Fin 2 → ℝ)) (u : Fin 3 → (Fin 1 → ℝ)) (θ : Fin 3 → ℝ),
      θ ∈ UnitSimplex 3 ∧
      let ε := (∑ a, θ a • f (v a) (u a)) - f (∑ a, θ a • v a) (∑ a, θ a • u a)
      ε ∈ linfErrorBall (n_x := 2) 1 ∧
      ∀ e : ℝ, ε ≠ fun _ ↦ e := by
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x _ ↦ ![(x 0) ^ 2, 0]
  let v : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![-1, 0], ![0, 1]]
  let u : Fin 3 → (Fin 1 → ℝ) := ![0, 0, 0]
  let θ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hε : (∑ a : Fin 3, θ a • f (v a) (u a)) -
        f (∑ a : Fin 3, θ a • v a) (∑ a : Fin 3, θ a • u a) = ![1, 0] := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three, f, v, θ]; norm_num
  refine ⟨f, v, u, θ, mem_unitSimplex_iff.mpr ⟨fun a ↦ by fin_cases a <;> simp [θ],
    by simp [Fin.sum_univ_three, θ]; norm_num⟩, ?_, ?_⟩
  · rw [hε, mem_linfErrorBall_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; fin_cases k <;> simp
  · intro e he; have h0 := congrFun he 0; have h1 := congrFun he 1
    simp [Fin.sum_univ_three, f, v, θ] at h0 h1; linarith

/-- Sharpness counterexample in $n_{\mathrm{x}} = 2$ for the pairwise `facetDiameter`
($\max_{j,k \in \mathcal{N}_i}$) used in `arXiv:2512.11256v2` Theorem 1 (
`CLF.tex:366–408`): on a triangular facet with vertices $v_0 = (0, 0)$, $v_1 = (1, 0)$,
$v_2 = (-1, 1)$ and $u = 0$, the `starRadius` around $v_0$ is $\max_j \|v_0 - v_j\|_\infty = 1$,
while the pairwise `facetDiameter` attains $\|v_1 - v_2\|_\infty = 2 = 2 \cdot 1$, showing that
the factor-of-$2$ gap in `facetDiameter_le_two_mul_starRadius` is tight in $n_{\mathrm{x}} = 2$. -/
theorem exists_unscaled_starRadius_counterexample_2d :
    ∃ (v : Fin 3 → (Fin 2 → ℝ)),
      (Finset.sup' Finset.univ Finset.univ_nonempty fun j : Fin 3 ↦ ‖v 0 - v j‖) = 1 ∧
      ‖v 1 - v 2‖ = 2 := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![-1, 1]]
  refine ⟨v, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [Finset.sup'_le_iff]; intro j _
    fin_cases j <;>
      (rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> simp [v])
  · have hk := norm_le_pi_norm (v 0 - v 1) 0; rw [Real.norm_eq_abs] at hk
    have hv01 : |(v 0 - v 1) 0| = 1 := by simp [v]
    exact le_trans (by linarith)
      (Finset.le_sup' (fun j : Fin 3 ↦ ‖v 0 - v j‖) (Finset.mem_univ (1 : Fin 3)))
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k; fin_cases k <;> simp [v]; norm_num
  · have hk := norm_le_pi_norm (v 1 - v 2) 0; rw [Real.norm_eq_abs] at hk
    have hv12 : |(v 1 - v 2) 0| = 2 := by simp [v]; norm_num
    linarith

/-- Sharpness counterexample in $n_{\mathrm{x}} = 2$ showing why `design_problem_corollary1`
cannot pass literal unscaled $(\gamma, \sigma)$ through Theorem 1
(`vertex_dissipation_implies_clf`) in $n_{\mathrm{x}} \ge 2$: on `pyramidTemplate2D` with
$f(x, u) = (\frac{1}{2} - \frac{1}{2} x_0^2, 0)$ ($\gamma = 1/4, \alpha = 2$),
`IsDesignProblemFeasible` is feasible unscaled at $z_0 = (1,1,1,1,0,0,0,0)$, yet Theorem 1's
`facetDiameter` inequality fails at vertex $0$. -/
theorem exists_unscaled_starRadius_fails_theorem1_vertex_2d :
    ∃ (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ) (𝕏 𝕎 : Set (Fin 2 → ℝ)) (𝕌 : Set (Fin 1 → ℝ))
      (d : ℝ) (u : Fin 5 → (Fin 1 → ℝ)) (y : Fin 5 → ℝ)
      (z : Fin (4 + 4) → ℝ) (lam kap : Fin 5 → ℝ),
      HasSimplexJensenErrorBound f 𝕏 𝕌 (1 / 4) 2 ∧
      HasStageCostConcavityDefectBound L 𝕏 𝕌 0 2 ∧
      IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (1 / 4) 2 0 2 pyramidTemplate2D d u y z lam kap ∧
      ¬ (⨆ δ ∈ disturbanceInflation
            ((1 / 4) * (facetDiameter pyramidTemplate2D z u 0) ^ (2 : ℝ)) 𝕎,
          ((L (pyramidTemplate2D.vertex z 0) (u 0) +
              0 * (facetDiameter pyramidTemplate2D z u 0) ^ (2 : ℝ) : ℝ) : EReal) +
            indicatorEReal 𝕏 (pyramidTemplate2D.vertex z 0) +
            pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z
              (f (pyramidTemplate2D.vertex z 0) (u 0) + δ) ≤
          pwaCLF pyramidTemplate2D.G₁ pyramidTemplate2D.G₂ pyramidTemplate2D.h₂ z
            (pyramidTemplate2D.vertex z 0) + (d : EReal)) := by
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x _ ↦ ![1 / 2 - (1 / 2) * (x 0) ^ 2, 0]
  let z₀ : Fin (4 + 4) → ℝ := ![1, 1, 1, 1, 0, 0, 0, 0]
  let lam : Fin 5 → ℝ := ![1 / 4, 1, 1, 1, 1]
  have hf_b : HasSimplexJensenErrorBound f (box2D 1)
      {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (1 / 4) 2 := by
    rw [hasSimplexJensenErrorBound_def]; refine ⟨by norm_num, by norm_num, fun v _ u' _ θ hθ ↦ ?_⟩
    obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ; rw [Fin.sum_univ_three] at hθ_sum
    have hD_nn := simplexPairDiameter_nonneg v u'
    have hd_ij : ∀ a b : Fin 3, (v a 0 - v b 0) ^ 2 ≤ (simplexPairDiameter v u') ^ 2 := fun a b ↦ by
      have h1 : |v a 0 - v b 0| ≤ simplexPairDiameter v u' := by
        rw [simplexPairDiameter_def, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm (v a - v b) 0).trans ((le_max_left _ _).trans (Finset.le_sup'
          (fun p : Fin 3 × Fin 3 ↦ ‖(v p.1 - v p.2, u' p.1 - u' p.2)‖) (Finset.mem_univ (a, b))))
      rw [← sq_abs (v a 0 - v b 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD_nn _))]
    intro k; fin_cases k
    · change |((∑ i : Fin 3, θ i • f (v i) (u' i)) -
          f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i)) 0| ≤ _
      have h0 : ((∑ i : Fin 3, θ i • f (v i) (u' i)) -
          f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i)) 0 =
          -(1 / 2) * (θ 0 * θ 1 * (v 0 0 - v 1 0) ^ 2 + θ 0 * θ 2 * (v 0 0 - v 2 0) ^ 2 +
            θ 1 * θ 2 * (v 1 0 - v 2 0) ^ 2) := by
        simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          f, Matrix.cons_val_zero]; rw [show θ 2 = 1 - θ 0 - θ 1 by linarith]; ring
      have hpos : 0 ≤ θ 0 * θ 1 * (v 0 0 - v 1 0) ^ 2 + θ 0 * θ 2 * (v 0 0 - v 2 0) ^ 2 +
          θ 1 * θ 2 * (v 1 0 - v 2 0) ^ 2 := by
        have := hθ_nn 0; have := hθ_nn 1; have := hθ_nn 2; positivity
      rw [h0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hpos,
        Real.rpow_two]
      nlinarith [mul_nonneg (hθ_nn 0) (hθ_nn 1), mul_nonneg (hθ_nn 0) (hθ_nn 2),
        mul_nonneg (hθ_nn 1) (hθ_nn 2),
        show θ 0 * θ 1 + θ 0 * θ 2 + θ 1 * θ 2 ≤ 1 / 2 by
          nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2)],
        hd_ij 0 1, hd_ij 0 2, hd_ij 1 2]
    · change ‖((∑ i : Fin 3, θ i • f (v i) (u' i)) -
          f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i)) 1‖ ≤ _
      rw [Real.norm_eq_abs, show ((∑ i : Fin 3, θ i • f (v i) (u' i)) -
          f (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u' i)) 1 = 0 from by simp [f], abs_zero]
      positivity
  have hfeas : IsDesignProblemFeasible f (fun _ _ ↦ 0) (box2D 1)
      {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1) 1} (box2D 0) (1 / 4) 2 0 2
      pyramidTemplate2D 2 (fun _ ↦ 0) ![3 / 2, 2, 2, 2, 2] z₀ lam 0 := by
    refine ⟨fun i ↦ by rw [pyr_z0_s]; fin_cases i <;> norm_num, fun i r ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [lam], fun i j hj ↦ ?_, fun _ ↦ le_rfl,
      fun _ _ _ ↦ by simp, pyr_z0_cone,
      fun i ↦ by rw [pyr_z0_vertex]; fin_cases i <;> simp [box2D], fun _ ↦ by simp⟩
    · have hsr := pyr_disturbanceSupport_le le_rfl r
      rw [show f (pyramidTemplate2D.vertex z₀ i) 0 =
          (![![1 / 2, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]] : Fin 5 → Fin 2 → ℝ) i from by
        rw [pyr_z0_vertex]; fin_cases i <;> ext k <;> fin_cases k <;> norm_num [f],
        linfRowNorm_def, Fin.sum_univ_two]
      cases r using Fin.addCases with
      | left r₁ =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_castAdd,
          augmentedHeightVec_castAdd, pyramidTemplate2D] at hsr ⊢
        fin_cases i <;> fin_cases r₁ <;> simp [pyrG₁, lam, z₀] at hsr ⊢ <;> linarith
      | right r₂ =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, augmentedNormalMatrix_natAdd,
          augmentedHeightVec_natAdd, pyramidTemplate2D] at hsr ⊢
        fin_cases i <;> fin_cases r₂ <;> simp [pyrG₂, pyrh₂, lam, z₀] at hsr ⊢ <;> linarith
    · have hdiam : ‖pyramidTemplate2D.vertex z₀ i - pyramidTemplate2D.vertex z₀ j‖ ≤
          (![1, 2, 2, 2, 2] : Fin 5 → ℝ) i := by
        rw [pyr_z0_vertex i, pyr_z0_vertex j,
          pi_norm_le_iff_of_nonneg (by fin_cases i <;> norm_num)]
        intro k; fin_cases i <;> fin_cases j <;> first
          | exact absurd hj (by decide) | (fin_cases k <;> norm_num)
      rw [Prod.norm_def, sub_self, norm_zero, max_eq_left (norm_nonneg _), Real.rpow_two]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiam 2
      fin_cases i <;> dsimp [lam] at hsq ⊢ <;> linarith
  refine ⟨f, fun _ _ ↦ 0, box2D 1, box2D 0, _, 2, fun _ ↦ 0, ![3 / 2, 2, 2, 2, 2], z₀, lam, 0,
    hf_b, hasStageCostConcavityDefectBound_of_convex
      (convexOn_const 0 ((convex_box2D 1).prod convex_unitInterval1D)) (by norm_num),
    hfeas, fun hbad ↦ by
    have h14 : (2 : ℝ) ≤ facetDiameter pyramidTemplate2D z₀ (fun _ ↦ (0 : Fin 1 → ℝ)) 0 := by
      have hk := norm_le_pi_norm (pyramidTemplate2D.vertex z₀ 1 - pyramidTemplate2D.vertex z₀ 4) 0
      rw [Real.norm_eq_abs, show |(pyramidTemplate2D.vertex z₀ 1 -
          pyramidTemplate2D.vertex z₀ 4) 0| = 2 from by
        rw [pyr_z0_vertex 1, pyr_z0_vertex 4]; norm_num] at hk
      rw [facetDiameter_def]
      refine (hk.trans (le_max_left _ _)).trans (le_trans (Finset.le_sup' (fun b : Fin 5 ↦
        ‖(pyramidTemplate2D.vertex z₀ 1 - pyramidTemplate2D.vertex z₀ b, (0 : Fin 1 → ℝ) - 0)‖)
        (Finset.mem_insert_of_mem (by decide : (4 : Fin 5) ∈ pyramidTemplate2D.facetNbr 0)))
        (Finset.le_sup' (fun a : Fin 5 ↦ Finset.sup'
          (insert 0 (pyramidTemplate2D.facetNbr 0)) (Finset.insert_nonempty 0 _) fun b : Fin 5 ↦
          ‖(pyramidTemplate2D.vertex z₀ a - pyramidTemplate2D.vertex z₀ b, (0 : Fin 1 → ℝ) - 0)‖)
          (Finset.mem_insert_of_mem (by decide : (1 : Fin 5) ∈ pyramidTemplate2D.facetNbr 0))))
    have hrad : (1 : ℝ) ≤ (1 / 4) *
        (facetDiameter pyramidTemplate2D z₀ (fun _ ↦ (0 : Fin 1 → ℝ)) 0) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hδ_mem : (![1, 0] : Fin 2 → ℝ) ∈ disturbanceInflation ((1 / 4) *
        (facetDiameter pyramidTemplate2D z₀ (fun _ ↦ (0 : Fin 1 → ℝ)) 0) ^ (2 : ℝ)) (box2D 0) :=
      mem_disturbanceInflation_iff.mpr ⟨![1, 0],
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
          rw [Real.norm_eq_abs]; fin_cases k <;> norm_num).trans hrad, 0, by simp, by simp⟩
    have hle := le_trans (le_iSup₂_of_le (![1, 0]) hδ_mem le_rfl) hbad
    have hnot_dom : f (pyramidTemplate2D.vertex z₀ 0) 0 + ![1, 0] ∉
        pwaDomain pyramidTemplate2D.G₁ z₀ := by
      rw [pyr_z0_vertex 0]; dsimp only [pyramidTemplate2D]
      rw [pyr_mem_domain_iff pyr_z0_cone]; simp [f]
    rw [indicatorEReal_of_mem (hfeas.vertex_in_stateSet 0), pwaCLF_of_notMem hnot_dom,
      pwaCLF_of_mem (pyramidTemplate2D.vertex_mem_domain pyr_z0_cone 0).1,
      add_zero, EReal.coe_add_top, ← EReal.coe_add] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)⟩
end Papers.arxiv_2512_11256
