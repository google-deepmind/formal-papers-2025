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
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Counterexample to Unscaled Abstract-Exponent Corollary 1 in 2D

Constructs a non-degenerate $n_{\mathrm{x}} = 2, n_{\mathrm{u}} = 1$ 3-vertex triangular
polyhedral CLF instance (`triTemplate2D`) satisfying every standing hypothesis of Section 2–3 in
`arXiv:2512.11256v2`—a valid `DisturbedControlSystem 2 1`, non-negative affine stage cost $L \ge 0$
(`HasStageCostConcavityDefectBound L 𝕏 𝕌 0 1`), Assumption 1 with abstract exponent $\alpha = 1/4$
and $\gamma = 9/80$ (`HasSimplexJensenErrorBound f 𝕏 𝕌 (9/80) (1/4)`), and **unscaled** NLP
feasibility (`IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (9/80) (1/4) 0 1`)—yet failing
`SatisfiesCLFDissipation` (and hence `SatisfiesDesignCorollary1`) at the interior state
$\bar{x} = (3/4, 0)$.

This demonstrates that the $(2^\alpha \gamma, 2^\beta \sigma)$ rescaling in
`design_problem_corollary1` cannot be omitted in general dimension $n_{\mathrm{x}} \ge 2$ for
arbitrary abstract exponents $\alpha \ge 0$ satisfying `HasSimplexJensenErrorBound`.

## Main declarations

- `Papers.arxiv_2512_11256.triTemplate2D`: non-degenerate $n_{\mathrm{x}} = 2$,
  $\nf_1 = 3, \nf_2 = 1, \nv = 3, \nne = 5$ triangular polyhedral epigraph template.
- `Papers.arxiv_2512_11256.exists_unscaled_corollary1_counterexample_2d`: refutation of the
  unscaled abstract-exponent Corollary 1 implication in $n_{\mathrm{x}} = 2$.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### 2D Triangular Polyhedral Epigraph Template -/

private def triG₁ : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1, 0], ![-1, 1], ![-1, -1]]

private def triG₂ : Matrix (Fin 1) (Fin 2) ℝ :=
  ![![1, 0]]

private def trih₂ : Fin 1 → ℝ := ![-1]

private def triV : Fin 3 → Matrix (Fin 2) (Fin 4) ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![1, 0, 0, 0], ![-1, 0, 0, 0]]]

private def tris : Fin 3 → (Fin 4 → ℝ) :=
  ![![0, 0, 0, -1], ![1, 0, 0, -1], ![1, 0, 0, -1]]

private def triE : Matrix (Fin 5) (Fin 4) ℝ :=
  ![![-1, 0, 0, 0],
    ![0, 1, 0, 0], ![0, -1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, -1, 0]]

private def triFacetNbr : Fin 3 → Finset (Fin 3) :=
  ![{1, 2}, {0, 2}, {0, 1}]

private def triFacetVerts : Fin 1 → Finset (Fin 3) :=
  ![{0, 1, 2}]

private theorem triG₁_recession (x : Fin 2 → ℝ) (hx : ∀ i, (triG₁ *ᵥ x) i ≤ 0) : x = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp [triG₁, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

private theorem triCone_eq {z : Fin 4 → ℝ} (hz : ∀ r, (triE *ᵥ z) r ≤ 0) :
    0 ≤ z 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  simp [triE, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem mem_triEpigraph_iff {z : Fin 4 → ℝ} (hz : ∀ r, (triE *ᵥ z) r ≤ 0)
    (p : (Fin 2 → ℝ) × ℝ) :
    p ∈ polyhedralEpigraph triG₁ triG₂ trih₂ z ↔
      p.1 0 ≤ z 0 ∧ p.1 1 ≤ p.1 0 ∧ -p.1 0 ≤ p.1 1 ∧ p.1 0 - z 3 ≤ p.2 := by
  obtain ⟨-, hz1, hz2⟩ := triCone_eq hz
  rw [mem_polyhedralEpigraph_iff, mem_pwaDomain_iff]
  have hdom : (∀ i : Fin 3, (triG₁ *ᵥ p.1) i ≤ z (Fin.castAdd 1 i)) ↔
      p.1 0 ≤ z 0 ∧ p.1 1 ≤ p.1 0 ∧ -p.1 0 ≤ p.1 1 := by
    constructor
    · intro h
      have h0 : p.1 0 ≤ z 0 := by
        simpa [triG₁, mulVec, dotProduct, Fin.sum_univ_two] using h 0
      have h1 : -p.1 0 + p.1 1 ≤ z 1 := by
        simpa [triG₁, mulVec, dotProduct, Fin.sum_univ_two] using h 1
      have h2 : -p.1 0 + -p.1 1 ≤ z 2 := by
        simpa [triG₁, mulVec, dotProduct, Fin.sum_univ_two] using h 2
      rw [hz1] at h1
      rw [hz2] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceCastAdd]
        have : (triG₁ *ᵥ p.1) 0 = p.1 0 := by
          simp [triG₁, mulVec, dotProduct, Fin.sum_univ_two]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceCastAdd]
        have : (triG₁ *ᵥ p.1) 1 = -p.1 0 + p.1 1 := by
          simp [triG₁, mulVec, dotProduct, Fin.sum_univ_two]
        rw [hz1]; linarith
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceCastAdd]
        have : (triG₁ *ᵥ p.1) 2 = -p.1 0 - p.1 1 := by
          simp [triG₁, mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hz2]; linarith
  have hepi : (∀ i : Fin 1, (triG₂ *ᵥ p.1) i + trih₂ i * p.2 ≤ z (Fin.natAdd 3 i)) ↔
      p.1 0 - z 3 ≤ p.2 := by
    constructor
    · intro h
      have h0 : p.1 0 - p.2 ≤ z 3 := by
        simpa [triG₂, trih₂, mulVec, dotProduct, Fin.sum_univ_two] using h 0
      linarith
    · intro h i; fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceNatAdd]
      have : (triG₂ *ᵥ p.1) 0 + trih₂ 0 * p.2 = p.1 0 - p.2 := by
        simp [triG₂, trih₂, mulVec, dotProduct, Fin.sum_univ_two]; ring
      linarith
  rw [hdom, hepi]
  tauto

private theorem tri_minkowski_weyl (z : Fin 4 → ℝ) (hz : ∀ r, (triE *ᵥ z) r ≤ 0) :
    polyhedralEpigraph triG₁ triG₂ trih₂ z =
      {p | ∃ (q : (Fin 2 → ℝ) × ℝ) (t : ℝ), 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
        q ∈ convexHull ℝ (Set.range fun i : Fin 3 ↦ (triV i *ᵥ z, dotProduct (tris i) z))} := by
  obtain ⟨hz0, -, -⟩ := triCone_eq hz
  have hmem : ∀ i : Fin 3,
      (triV i *ᵥ z, dotProduct (tris i) z) ∈ polyhedralEpigraph triG₁ triG₂ trih₂ z := by
    intro i
    rw [mem_triEpigraph_iff hz]
    fin_cases i <;>
      simp [triV, tris, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith
  ext p
  constructor
  · intro hp
    rcases p with ⟨x, y⟩
    obtain ⟨hx0, hx1_le, hneg_le, hy⟩ := (mem_triEpigraph_iff hz (x, y)).mp hp
    let vpt : Fin 3 → (Fin 2 → ℝ) × ℝ := fun i ↦ (triV i *ᵥ z, dotProduct (tris i) z)
    have hv_val0 : vpt 0 = (![0, 0], -z 3) := by
      ext i
      · fin_cases i <;> simp [vpt, triV, mulVec, dotProduct, Fin.sum_univ_four]
      · simp [vpt, tris, dotProduct, Fin.sum_univ_four]
    have hv_val1 : vpt 1 = (![z 0, z 0], z 0 - z 3) := by
      ext i
      · fin_cases i <;> simp [vpt, triV, mulVec, dotProduct, Fin.sum_univ_four]
      · simp [vpt, tris, dotProduct, Fin.sum_univ_four]; ring
    have hv_val2 : vpt 2 = (![z 0, -z 0], z 0 - z 3) := by
      ext i
      · fin_cases i <;> simp [vpt, triV, mulVec, dotProduct, Fin.sum_univ_four]
      · simp [vpt, tris, dotProduct, Fin.sum_univ_four]; ring
    rcases eq_or_lt_of_le hz0 with hz0_eq | hz0_pos
    · have hx_eq : x = ![0, 0] := by
        ext i; fin_cases i <;> simp <;> linarith
      refine ⟨vpt 0, y + z 3, by linarith, ?_, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      ext i
      · fin_cases i <;> simp [hx_eq, hv_val0]
      · simp [hv_val0]
    · let w : Fin 3 → ℝ :=
        ![1 - x 0 / z 0, (x 0 + x 1) / (2 * z 0), (x 0 - x 1) / (2 * z 0)]
      have hw_nn : ∀ i, 0 ≤ w i := by
        intro i; fin_cases i
        · dsimp [w]; linarith [(div_le_one hz0_pos).mpr hx0]
        · dsimp [w]; exact div_nonneg (by linarith) (by linarith)
        · dsimp [w]; exact div_nonneg (by linarith) (by linarith)
      have hw_sum : ∑ i, w i = 1 := by
        simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        field_simp [hz0_pos.ne']
        ring
      have hq_hull : (∑ i : Fin 3, w i • vpt i) ∈ convexHull ℝ (Set.range vpt) := by
        simpa [Finset.centerMass, hw_sum] using
          Finset.univ.centerMass_mem_convexHull (fun i _ ↦ hw_nn i) (by linarith)
            (fun i _ ↦ Set.mem_range_self i)
      have hsum_x : (∑ i : Fin 3, w i • vpt i).1 = x := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hv_val0, hv_val1, hv_val2, w, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          field_simp [hz0_pos.ne']
          ring
        · simp only [Fin.mk_one, Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hv_val0, hv_val1, hv_val2, w, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          field_simp [hz0_pos.ne']
          ring
      have hsum_y : (∑ i : Fin 3, w i • vpt i).2 = x 0 - z 3 := by
        simp only [Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          hv_val0, hv_val1, hv_val2, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        field_simp [hz0_pos.ne']
        ring
      refine ⟨∑ i, w i • vpt i, y - (x 0 - z 3), by linarith, ?_, hq_hull⟩
      ext <;> simp [hsum_x, hsum_y]
  · rintro ⟨q, t, ht, rfl, hq⟩
    let S : Set ((Fin 2 → ℝ) × ℝ) :=
      {p | p.1 0 ≤ z 0 ∧ p.1 1 ≤ p.1 0 ∧ -p.1 0 ≤ p.1 1 ∧ p.1 0 - z 3 ≤ p.2}
    have hS_conv : Convex ℝ S := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      obtain ⟨hp1a, hp1b, hp1c, hp1d⟩ := hp₁
      obtain ⟨hp2a, hp2b, hp2c, hp2d⟩ := hp₂
      simp only [S, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          a * p₁.1 0 + b * p₂.1 0 ≤ a * z 0 + b * z 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hp1a ha) (mul_le_mul_of_nonneg_left hp2a hb)
          _ = z 0 := by rw [← add_mul, hab, one_mul]
      · nlinarith
      · nlinarith
      · calc
          a * p₁.1 0 + b * p₂.1 0 - z 3 = a * (p₁.1 0 - z 3) + b * (p₂.1 0 - z 3) := by
            calc
              a * p₁.1 0 + b * p₂.1 0 - z 3 = a * p₁.1 0 + b * p₂.1 0 - (a + b) * z 3 := by
                rw [hab, one_mul]
              _ = a * (p₁.1 0 - z 3) + b * (p₂.1 0 - z 3) := by ring
          _ ≤ a * p₁.2 + b * p₂.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp1d ha) (mul_le_mul_of_nonneg_left hp2d hb)
    have hq_mem : q ∈ polyhedralEpigraph triG₁ triG₂ trih₂ z := by
      rw [mem_triEpigraph_iff hz]
      refine convexHull_min ?_ hS_conv hq
      rintro _ ⟨i, rfl⟩
      exact (mem_triEpigraph_iff hz _).mp (hmem i)
    rw [mem_triEpigraph_iff hz] at hq_mem ⊢
    exact ⟨hq_mem.1, hq_mem.2.1, hq_mem.2.2.1, by linarith⟩

/-- Non-degenerate $n_{\mathrm{x}} = 2$, $3$-vertex triangular polyhedral epigraph template
(`triG₁`, `triG₂`, `trih₂`, `triV`, `tris`, `triE`). -/
noncomputable def triTemplate2D : PolyhedralEpigraphTemplate 2 3 1 3 5 where
  G₁ := triG₁
  G₂ := triG₂
  h₂ := trih₂
  h₂_neg i := by fin_cases i; simp [trih₂]
  recession_trivial := triG₁_recession
  V := triV
  s := tris
  E := triE
  facetNbr := triFacetNbr
  minkowski_weyl := tri_minkowski_weyl
  facetVerts := triFacetVerts
  vertex_in_facet i := ⟨0, by fin_cases i <;> simp [triFacetVerts]⟩
  facetVerts_nbr k i j hi hj hij := by
    fin_cases k; fin_cases i <;> fin_cases j <;> simp_all [triFacetVerts, triFacetNbr]
  facetVerts_active z _ k i _ := by
    fin_cases k; fin_cases i <;>
      simp [triG₂, triV, trih₂, tris, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  lowerFacet_hull z hz k p hp hact := by
    have hsub := lowerFacet_hull_of_minkowski_weyl
      (fun i ↦ by fin_cases i; simp [trih₂])
      (tri_minkowski_weyl z hz) k p hp hact
    have hset :
        {i : Fin 3 |
          (triG₂ *ᵥ (triV i *ᵥ z)) k + trih₂ k * dotProduct (tris i) z =
            z (Fin.natAdd 3 k)} ⊆ (triFacetVerts k : Set (Fin 3)) := by
      intro i _; fin_cases k; fin_cases i <;> simp [triFacetVerts]
    exact convexHull_mono (Set.image_mono hset) hsub

/-! ### System Model and Degree-3 Jensen Counterexample Polynomial -/

private noncomputable def triZ0 : Fin (3 + 1) → ℝ := ![1, 0, 0, 0]

private noncomputable def triStateSet : Set (Fin 2 → ℝ) :=
  pwaDomain triTemplate2D.G₁ triZ0

private noncomputable def triInputSet : Set (Fin 1 → ℝ) :=
  {u | u 0 ∈ Set.Icc (-1) 1}

private def triDistSet : Set (Fin 2 → ℝ) := {(0 : Fin 2 → ℝ)}

private theorem mem_triStateSet_iff (x : Fin 2 → ℝ) :
    x ∈ triStateSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ x 0 := by
  rw [triStateSet, mem_pwaDomain_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [triTemplate2D, triG₁, triZ0, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h0, h1, habs⟩ i
    rcases abs_le.mp habs with ⟨hl, hr⟩
    fin_cases i <;>
      simp [triTemplate2D, triG₁, triZ0, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

private theorem isClosed_triStateSet : IsClosed triStateSet :=
  isClosed_pwaDomain triTemplate2D.G₁ triZ0

private theorem convex_triStateSet : Convex ℝ triStateSet :=
  convex_pwaDomain triTemplate2D.G₁ triZ0

private theorem isCompact_triInputSet : IsCompact triInputSet := by
  have heq : triInputSet = (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-1) 1 := by
    ext u; simp [triInputSet]
  rw [heq]
  exact (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc

private theorem convex_triInputSet : Convex ℝ triInputSet := by
  intro u hu v hv a b ha hb hab
  simp only [triInputSet, Set.mem_ofPred_eq, Set.mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hu hv ⊢
  exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩

private noncomputable def triG (x : Fin 2 → ℝ) : ℝ :=
  x 0 * (1 - (x 1) ^ 2) + (3 / 2) * x 0 * (1 - x 0)

private noncomputable def triDyn (x : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![1 / 2 + (1 / 8) * triG x, 0]

private noncomputable def triSystem : DisturbedControlSystem 2 1 where
  f := triDyn
  𝕏 := triStateSet
  𝕌 := triInputSet
  𝕎 := triDistSet
  isClosed_𝕏 := isClosed_triStateSet
  convex_𝕏 := convex_triStateSet
  isCompact_𝕌 := isCompact_triInputSet
  convex_𝕌 := convex_triInputSet
  isCompact_𝕎 := isCompact_singleton
  convex_𝕎 := convex_singleton (0 : Fin 2 → ℝ)
  nonempty_𝕎 := Set.singleton_nonempty 0

private theorem triG_bounds {x : Fin 2 → ℝ} (hx : x ∈ triStateSet) :
    0 ≤ triG x ∧ triG x ≤ 25 / 24 := by
  rw [mem_triStateSet_iff] at hx
  obtain ⟨hx0_nn, hx0_le, habs⟩ := hx
  have hy_sq : (x 1) ^ 2 ≤ 1 := by
    have : |x 1| ≤ 1 := habs.trans hx0_le
    nlinarith [abs_le.mp this]
  refine ⟨?_, ?_⟩
  · unfold triG
    nlinarith [sq_nonneg (x 1), hy_sq]
  · unfold triG
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 5 / 6)]

private theorem triG_jensen_identity (v : Fin 3 → (Fin 2 → ℝ)) {θ : Fin 3 → ℝ}
    (hθ_sum : ∑ i : Fin 3, θ i = 1) :
    let vx := ∑ i : Fin 3, θ i * v i 0
    let vy := ∑ i : Fin 3, θ i * v i 1
    (∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i) =
      -((3 / 2) * (∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2) +
        (∑ i : Fin 3, θ i * v i 0 * (v i 1 - vy) ^ 2) +
        2 * vy * (∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy))) := by
  dsimp only
  have hmean0 : (∑ i : Fin 3, θ i • v i) 0 = ∑ i : Fin 3, θ i * v i 0 := by
    simp [Fin.sum_univ_three]
  have hmean1 : (∑ i : Fin 3, θ i • v i) 1 = ∑ i : Fin 3, θ i * v i 1 := by
    simp [Fin.sum_univ_three]
  unfold triG
  rw [hmean0, hmean1]
  have hθ2 : θ 2 = 1 - θ 0 - θ 1 := by
    rw [Fin.sum_univ_three] at hθ_sum
    linarith
  simp only [Fin.sum_univ_three, hθ2]
  ring

private theorem triG_upper_jensen (v : Fin 3 → (Fin 2 → ℝ)) (hv : ∀ i, v i ∈ triStateSet)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ UnitSimplex 3) :
    (∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i) ≤ 1 / 6 := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set vx := ∑ i : Fin 3, θ i * v i 0
  set vy := ∑ i : Fin 3, θ i * v i 1
  have htri : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ |v i 1| ≤ v i 0 := fun i ↦
    (mem_triStateSet_iff (v i)).mp (hv i)
  have hvy_sq : vy ^ 2 ≤ 1 := by
    have hvy_abs : |vy| ≤ 1 := by
      have : ∀ i, |v i 1| ≤ 1 := fun i ↦ (htri i).2.2.trans (htri i).2.1
      calc
        |vy| = |∑ i : Fin 3, θ i * v i 1| := rfl
        _ ≤ ∑ i : Fin 3, |θ i * v i 1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, θ i * |v i 1| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hθ_nn i)]
        _ ≤ ∑ i : Fin 3, θ i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (this i) (hθ_nn i)
        _ = 1 := by simp [hθ_sum]
    nlinarith [abs_le.mp hvy_abs]
  let Sx : ℝ := ∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2
  let Sy : ℝ := ∑ i : Fin 3, θ i * (v i 1 - vy) ^ 2
  let Sxy : ℝ := ∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy)
  let Sxdy : ℝ := ∑ i : Fin 3, θ i * v i 0 * (v i 1 - vy) ^ 2
  have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nn i) (sq_nonneg _)
  have hSxdy_nn : 0 ≤ Sxdy := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hθ_nn i) (htri i).1) (sq_nonneg _)
  have hSy_bd : Sy ≤ 1 - vy ^ 2 := by
    have h1_le : ∀ i : Fin 3, (v i 1) ^ 2 ≤ 1 := fun i ↦ by
      have := (htri i).2.2.trans (htri i).2.1
      nlinarith [abs_le.mp this]
    have hvar : Sy = (∑ i : Fin 3, θ i * (v i 1) ^ 2) - vy ^ 2 := by
      have hθ2 : θ 2 = 1 - θ 0 - θ 1 := by
        rw [Fin.sum_univ_three] at hθ_sum
        linarith
      dsimp only [Sy, vy]
      simp only [Fin.sum_univ_three, hθ2]
      ring
    rw [hvar]
    have hsum1 : ∑ i : Fin 3, θ i * (v i 1) ^ 2 ≤ 1 := by
      calc
        ∑ i : Fin 3, θ i * (v i 1) ^ 2 ≤ ∑ i : Fin 3, θ i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h1_le i) (hθ_nn i)
        _ = 1 := by simp [hθ_sum]
    linarith
  have hcs : Sxy ^ 2 ≤ Sx * Sy := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 ↦ Real.sqrt (θ i) * (v i 0 - vx))
      (fun i : Fin 3 ↦ Real.sqrt (θ i) * (v i 1 - vy))
    have h1 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 0 - vx)) *
        (Real.sqrt (θ i) * (v i 1 - vy)) = Sxy :=
      Finset.sum_congr rfl fun i _ ↦ by
        calc
          (Real.sqrt (θ i) * (v i 0 - vx)) * (Real.sqrt (θ i) * (v i 1 - vy))
            = (Real.sqrt (θ i) * Real.sqrt (θ i)) * (v i 0 - vx) * (v i 1 - vy) := by ring
          _ = θ i * (v i 0 - vx) * (v i 1 - vy) := by rw [Real.mul_self_sqrt (hθ_nn i)]
    have h2 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 0 - vx)) ^ 2 = Sx :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nn i)]
    have h3 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 1 - vy)) ^ 2 = Sy :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nn i)]
    rwa [h1, h2, h3] at h
  have hid := triG_jensen_identity v hθ_sum
  change (∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i) =
    -((3 / 2) * Sx + Sxdy + 2 * vy * Sxy) at hid
  have hquad : -((3 / 2) * Sx + 2 * vy * Sxy) ≤ (2 / 3) * vy ^ 2 * Sy := by
    have hsum_sq : 0 ≤ ((3 / 2) * Sx + (2 / 3) * vy ^ 2 * Sy) ^ 2 - (2 * vy * Sxy) ^ 2 := by
      nlinarith [sq_nonneg ((3 / 2) * Sx - (2 / 3) * vy ^ 2 * Sy), hcs, sq_nonneg vy]
    have hnn_lhs : 0 ≤ (3 / 2) * Sx + (2 / 3) * vy ^ 2 * Sy := by
      have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nn i) (sq_nonneg _)
      nlinarith
    nlinarith
  have hvy_max : (2 / 3) * vy ^ 2 * (1 - vy ^ 2) ≤ 1 / 6 := by
    nlinarith [sq_nonneg (vy ^ 2 - 1 / 2)]
  have hSy_mul : (2 / 3) * vy ^ 2 * Sy ≤ (2 / 3) * vy ^ 2 * (1 - vy ^ 2) :=
    mul_le_mul_of_nonneg_left hSy_bd (by positivity)
  linarith

private theorem triG_small_diam_jensen (v : Fin 3 → (Fin 2 → ℝ)) (hv : ∀ i, v i ∈ triStateSet)
    (u : Fin 3 → (Fin 1 → ℝ)) {θ : Fin 3 → ℝ} (hθ : θ ∈ UnitSimplex 3) :
    |(∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)| ≤
      (9 / 8) * (simplexPairDiameter v u) ^ 2 := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set vx := ∑ i : Fin 3, θ i * v i 0
  set vy := ∑ i : Fin 3, θ i * v i 1
  set D := simplexPairDiameter v u
  have htri : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ |v i 1| ≤ v i 0 := fun i ↦
    (mem_triStateSet_iff (v i)).mp (hv i)
  have hvy_abs : |vy| ≤ 1 := by
    have : ∀ i, |v i 1| ≤ 1 := fun i ↦ (htri i).2.2.trans (htri i).2.1
    calc
      |vy| ≤ ∑ i : Fin 3, |θ i * v i 1| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, θ i * |v i 1| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hθ_nn i)]
      _ ≤ ∑ i : Fin 3, θ i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (this i) (hθ_nn i)
      _ = 1 := by simp [hθ_sum]
  have hid := triG_jensen_identity v hθ_sum
  have hvar_bd : ∀ (f : Fin 3 → ℝ), (∀ i j, |f i - f j| ≤ D) →
      ∑ i : Fin 3, θ i * (f i - ∑ j : Fin 3, θ j * f j) ^ 2 ≤ (1 / 4) * D ^ 2 := by
    intro f hf
    let m : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty f
    let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty f
    have hmM : ∀ i, m ≤ f i ∧ f i ≤ M := fun i ↦
      ⟨Finset.inf'_le f (Finset.mem_univ i), Finset.le_sup' f (Finset.mem_univ i)⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    have hgap : M - m ≤ D := by
      have := hf j₀ i₀
      dsimp only [M, m]
      rw [hj₀, hi₀]
      exact (le_abs_self _).trans this
    set fbar := ∑ j : Fin 3, θ j * f j
    have hvar_id : ∑ i : Fin 3, θ i * (f i - fbar) ^ 2 =
        (∑ i : Fin 3, θ i * f i ^ 2) - fbar ^ 2 := by
      have hθ2 : θ 2 = 1 - θ 0 - θ 1 := by
        rw [Fin.sum_univ_three] at hθ_sum
        linarith
      dsimp only [fbar]
      simp only [Fin.sum_univ_three, hθ2]
      ring
    have hprod_le : ∀ i : Fin 3, (M - f i) * (f i - m) ≥ 0 := fun i ↦
      mul_nonneg (sub_nonneg.mpr (hmM i).2) (sub_nonneg.mpr (hmM i).1)
    have hf_sq_le : ∀ i : Fin 3, θ i * f i ^ 2 ≤ θ i * ((m + M) * f i - m * M) := fun i ↦
      mul_le_mul_of_nonneg_left (by linarith [hprod_le i]) (hθ_nn i)
    have hsum_sq_le : ∑ i : Fin 3, θ i * f i ^ 2 ≤ (m + M) * fbar - m * M := by
      calc
        ∑ i : Fin 3, θ i * f i ^ 2 ≤ ∑ i : Fin 3, θ i * ((m + M) * f i - m * M) :=
          Finset.sum_le_sum fun i _ ↦ hf_sq_le i
        _ = (m + M) * fbar - m * M := by
          have hθ2 : θ 2 = 1 - θ 0 - θ 1 := by
            rw [Fin.sum_univ_three] at hθ_sum
            linarith
          dsimp only [fbar]
          simp only [Fin.sum_univ_three, hθ2]
          ring
    have hpop : (m + M) * fbar - m * M - fbar ^ 2 = (M - fbar) * (fbar - m) := by ring
    have hamgm : (M - fbar) * (fbar - m) ≤ (1 / 4) * (M - m) ^ 2 := by
      nlinarith [sq_nonneg ((M - fbar) - (fbar - m))]
    have hD_nn : 0 ≤ D := simplexPairDiameter_nonneg v u
    have hgap_nn : 0 ≤ M - m := by linarith [(hmM i₀).1, (hmM i₀).2]
    calc
      ∑ i : Fin 3, θ i * (f i - fbar) ^ 2 = (∑ i : Fin 3, θ i * f i ^ 2) - fbar ^ 2 := hvar_id
      _ ≤ (M - fbar) * (fbar - m) := by linarith
      _ ≤ (1 / 4) * (M - m) ^ 2 := hamgm
      _ ≤ (1 / 4) * D ^ 2 := by nlinarith
  have hdiff_x : ∀ i j : Fin 3, |v i 0 - v j 0| ≤ D := by
    intro i j
    have hpi : |v i 0 - v j 0| ≤ ‖(v i - v j, u i - u j)‖ := by
      have h1 : ‖v i - v j‖ ≤ ‖(v i - v j, u i - u j)‖ := le_max_left _ _
      have h0 : |v i 0 - v j 0| ≤ ‖v i - v j‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i - v j) 0
      exact h0.trans h1
    refine hpi.trans ?_
    change ‖(v i - v j, u i - u j)‖ ≤ simplexPairDiameter v u
    rw [simplexPairDiameter_def]
    exact Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
      (Finset.mem_univ (i, j))
  have hdiff_y : ∀ i j : Fin 3, |v i 1 - v j 1| ≤ D := by
    intro i j
    have hpi : |v i 1 - v j 1| ≤ ‖(v i - v j, u i - u j)‖ := by
      have h1 : ‖v i - v j‖ ≤ ‖(v i - v j, u i - u j)‖ := le_max_left _ _
      have h0 : |v i 1 - v j 1| ≤ ‖v i - v j‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i - v j) 1
      exact h0.trans h1
    refine hpi.trans ?_
    change ‖(v i - v j, u i - u j)‖ ≤ simplexPairDiameter v u
    rw [simplexPairDiameter_def]
    exact Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
      (Finset.mem_univ (i, j))
  have hSx_bd : ∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2 ≤ (1 / 4) * D ^ 2 :=
    hvar_bd (fun i ↦ v i 0) hdiff_x
  have hSy_bd : ∑ i : Fin 3, θ i * (v i 1 - vy) ^ 2 ≤ (1 / 4) * D ^ 2 :=
    hvar_bd (fun i ↦ v i 1) hdiff_y
  have hSxdy_bd : 0 ≤ ∑ i : Fin 3, θ i * v i 0 * (v i 1 - vy) ^ 2 ∧
      ∑ i : Fin 3, θ i * v i 0 * (v i 1 - vy) ^ 2 ≤ (1 / 4) * D ^ 2 := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hθ_nn i) (htri i).1)
      (sq_nonneg _), ?_⟩
    calc
      ∑ i : Fin 3, θ i * v i 0 * (v i 1 - vy) ^ 2 ≤ ∑ i : Fin 3, θ i * 1 * (v i 1 - vy) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (htri i).2.1 (hθ_nn i)) (sq_nonneg _)
      _ = ∑ i : Fin 3, θ i * (v i 1 - vy) ^ 2 := by simp
      _ ≤ (1 / 4) * D ^ 2 := hSy_bd
  have hSxy_bd : |∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy)| ≤ (1 / 4) * D ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 ↦ Real.sqrt (θ i) * (v i 0 - vx))
      (fun i : Fin 3 ↦ Real.sqrt (θ i) * (v i 1 - vy))
    have h1 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 0 - vx)) *
        (Real.sqrt (θ i) * (v i 1 - vy)) = ∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy) :=
      Finset.sum_congr rfl fun i _ ↦ by
        calc
          (Real.sqrt (θ i) * (v i 0 - vx)) * (Real.sqrt (θ i) * (v i 1 - vy))
            = (Real.sqrt (θ i) * Real.sqrt (θ i)) * (v i 0 - vx) * (v i 1 - vy) := by ring
          _ = θ i * (v i 0 - vx) * (v i 1 - vy) := by rw [Real.mul_self_sqrt (hθ_nn i)]
    have h2 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 0 - vx)) ^ 2 =
        ∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nn i)]
    have h3 : ∑ i : Fin 3, (Real.sqrt (θ i) * (v i 1 - vy)) ^ 2 =
        ∑ i : Fin 3, θ i * (v i 1 - vy) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nn i)]
    rw [h1, h2, h3] at hcs
    have hprod : (∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy)) ^ 2 ≤ ((1 / 4) * D ^ 2) ^ 2 := by
      calc
        (∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy)) ^ 2
          ≤ (∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2) * (∑ i : Fin 3, θ i * (v i 1 - vy) ^ 2) := hcs
        _ ≤ ((1 / 4) * D ^ 2) * ((1 / 4) * D ^ 2) :=
          mul_le_mul hSx_bd hSy_bd
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nn i) (sq_nonneg _)) (by positivity)
        _ = ((1 / 4) * D ^ 2) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hprod (by positivity))
  have hvy_sxy : |2 * vy * (∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy))| ≤
      (1 / 2) * D ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    calc
      2 * |vy| * |∑ i : Fin 3, θ i * (v i 0 - vx) * (v i 1 - vy)|
        ≤ 2 * 1 * ((1 / 4) * D ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvy_abs (by norm_num)) hSxy_bd
            (abs_nonneg _) (by positivity)
      _ = (1 / 2) * D ^ 2 := by ring
  have hSx_nn : 0 ≤ ∑ i : Fin 3, θ i * (v i 0 - vx) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nn i) (sq_nonneg _)
  rw [hid, abs_neg]
  rcases abs_le.mp hvy_sxy with ⟨hl, hr⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem triG_affine_minorant {a : ℝ} (ha0 : 0 ≤ a)
    {x : Fin 2 → ℝ} (hx : x ∈ triStateSet) (hy : x 1 ≤ 1 - a) :
    a * (x 0 + x 1) ≤ triG x := by
  rw [mem_triStateSet_iff] at hx
  obtain ⟨hx0, hx1_le, habs⟩ := hx
  rcases abs_le.mp habs with ⟨hneg, hpos⟩
  have h1_y_nn : 0 ≤ 1 + x 1 := by linarith
  have hsq : a * (1 + x 1) ≤ 1 - (x 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x 1 - a) h1_y_nn]
  have hx_mul : a * x 0 * (1 + x 1) ≤ x 0 * (1 - (x 1) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0]
  have hrem : 0 ≤ (1 - x 0) * ((3 / 2) * x 0 - a * x 1) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right hx1_le ha0, hpos]
  unfold triG
  linarith

private theorem triG_sub_affine_le {a M : ℝ} (ha0 : 0 ≤ a) (hM1 : 19 / 25 ≤ M)
    (hM2 : (5 / 2 - a) ^ 2 / 6 + (5 / 8) * a ^ 2 ≤ M)
    {x : Fin 2 → ℝ} (hx : x ∈ triStateSet) :
    triG x - a * (x 0 + x 1) ≤ M := by
  rw [mem_triStateSet_iff] at hx
  obtain ⟨hx0, hx1_le, habs⟩ := hx
  have hx_neg : -x 0 ≤ x 1 := (abs_le.mp habs).1
  have hy_bd : -a * x 1 ≤ a * x 0 := by
    have := mul_le_mul_of_nonneg_left hx_neg ha0
    linarith
  unfold triG
  by_cases hsplit : x 0 ≤ 2 / 5
  · have hquad : (5 / 2) * x 0 - (3 / 2) * (x 0) ^ 2 ≤ 19 / 25 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 / 5 - x 0) (by linarith : 0 ≤ 19 / 15 - x 0)]
    have hprod_nn : 0 ≤ x 0 * (x 1) ^ 2 := mul_nonneg hx0 (sq_nonneg _)
    nlinarith
  · push Not at hsplit
    have h2 : 0 ≤ 2 * (2 * x 0 * x 1 + a) ^ 2 + (5 * x 0 - 2) * a ^ 2 := by
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))
    have hxy_min : -(x 0 * (x 1) ^ 2 + a * x 1) ≤ (5 / 8) * a ^ 2 := by
      have hmul : 0 ≤ 8 * x 0 * ((x 0 * (x 1) ^ 2 + a * x 1) + (5 / 8) * a ^ 2) := by
        calc
          8 * x 0 * ((x 0 * (x 1) ^ 2 + a * x 1) + (5 / 8) * a ^ 2)
            = 2 * (2 * x 0 * x 1 + a) ^ 2 + (5 * x 0 - 2) * a ^ 2 := by ring
          _ ≥ 0 := h2
      have hdiv : 0 ≤ (x 0 * (x 1) ^ 2 + a * x 1) + (5 / 8) * a ^ 2 := by
        nlinarith [hsplit]
      linarith
    have hx_quad : (5 / 2 - a) * x 0 - (3 / 2) * (x 0) ^ 2 ≤ (5 / 2 - a) ^ 2 / 6 := by
      nlinarith [sq_nonneg (x 0 - (5 / 2 - a) / 3)]
    linarith

private theorem triG_band_jensen {a M dlo dhi : ℝ} (ha0 : 0 ≤ a)
    (hsum_dhi : 2 * a ≤ 2 - dhi) (_hdlo_nn : 0 ≤ dlo)
    (hM1 : 19 / 25 ≤ M) (hM2 : (5 / 2 - a) ^ 2 / 6 + (5 / 8) * a ^ 2 ≤ M)
    (hM_rpow : M ^ 4 ≤ (9 / 10 : ℝ) ^ 4 * dlo)
    (v : Fin 3 → (Fin 2 → ℝ)) (hv : ∀ i, v i ∈ triStateSet)
    (u : Fin 3 → (Fin 1 → ℝ)) {θ : Fin 3 → ℝ} (hθ : θ ∈ UnitSimplex 3)
    (hdlo : dlo ≤ simplexPairDiameter v u) (hdhi : simplexPairDiameter v u ≤ dhi) :
    |(∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)| ≤
      (9 / 10) * (simplexPairDiameter v u) ^ (1 / 4 : ℝ) := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hM_nn : 0 ≤ M := by linarith
  have hD_nn : 0 ≤ simplexPairDiameter v u := simplexPairDiameter_nonneg v u
  have hM_le_rpow : M ≤ (9 / 10 : ℝ) * (simplexPairDiameter v u) ^ (1 / 4 : ℝ) := by
    have hp : (M : ℝ) ^ 4 ≤ ((9 / 10 : ℝ) * (simplexPairDiameter v u) ^ (1 / 4 : ℝ)) ^ 4 := by
      calc
        M ^ 4 ≤ (9 / 10 : ℝ) ^ 4 * dlo := hM_rpow
        _ ≤ (9 / 10 : ℝ) ^ 4 * simplexPairDiameter v u := by nlinarith
        _ = (9 / 10 : ℝ) ^ 4 * ((simplexPairDiameter v u) ^ (1 / 4 : ℝ)) ^ 4 := by
          congr 1
          rw [← Real.rpow_natCast ((simplexPairDiameter v u) ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul hD_nn]
          norm_num
        _ = ((9 / 10 : ℝ) * (simplexPairDiameter v u) ^ (1 / 4 : ℝ)) ^ 4 := by ring
    exact (pow_le_pow_iff_left₀ hM_nn (by positivity) (by norm_num : 4 ≠ 0)).mp hp
  have hup_le : (1 / 6 : ℝ) ≤ M := by linarith
  have hupper : (∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i) ≤ M :=
    (triG_upper_jensen v hv hθ).trans hup_le
  have hlower : triG (∑ i : Fin 3, θ i • v i) - (∑ i : Fin 3, θ i * triG (v i)) ≤ M := by
    let ym := Finset.inf' Finset.univ Finset.univ_nonempty (fun i : Fin 3 ↦ v i 1)
    let yM := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin 3 ↦ v i 1)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin 3 ↦ v i 1)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 3 ↦ v i 1)
    have hdiff : yM - ym ≤ dhi := by
      have h1 : |v j₀ 1 - v i₀ 1| ≤ ‖(v j₀ - v i₀, u j₀ - u i₀)‖ :=
        le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v j₀ - v i₀) 1)
          (le_max_left _ _)
      have h2 : ‖(v j₀ - v i₀, u j₀ - u i₀)‖ ≤ simplexPairDiameter v u := by
        rw [simplexPairDiameter_def]
        exact Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
          (Finset.mem_univ (j₀, i₀))
      have h3 : yM - ym = v j₀ 1 - v i₀ 1 := by
        dsimp only [yM, ym]
        rw [hj₀, hi₀]
      linarith [(le_abs_self (v j₀ 1 - v i₀ 1)).trans (h1.trans h2)]
    set vbar := ∑ i : Fin 3, θ i • v i
    have hvbar_mem : vbar ∈ triStateSet := convex_triStateSet.sum_mem
      (fun i _ ↦ hθ_nn i) hθ_sum (fun i _ ↦ hv i)
    by_cases hy_hi : yM ≤ 1 - a
    · have hmin : ∀ i : Fin 3, a * (v i 0 + v i 1) ≤ triG (v i) := fun i ↦
        triG_affine_minorant ha0 (hv i)
          ((Finset.le_sup' (fun j : Fin 3 ↦ v j 1) (Finset.mem_univ i)).trans hy_hi)
      have hsum_min : a * (vbar 0 + vbar 1) ≤ ∑ i : Fin 3, θ i * triG (v i) := by
        have hv0 : vbar 0 = ∑ i : Fin 3, θ i * v i 0 := by simp [vbar, Fin.sum_univ_three]
        have hv1 : vbar 1 = ∑ i : Fin 3, θ i * v i 1 := by simp [vbar, Fin.sum_univ_three]
        calc
          a * (vbar 0 + vbar 1) = ∑ i : Fin 3, θ i * (a * (v i 0 + v i 1)) := by
            rw [hv0, hv1, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
          _ ≤ ∑ i : Fin 3, θ i * triG (v i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmin i) (hθ_nn i)
      linarith [triG_sub_affine_le ha0 hM1 hM2 hvbar_mem]
    · have hneg_hi : ∀ i : Fin 3, -v i 1 ≤ 1 - a := fun i ↦ by
        have hi_ge : ym ≤ v i 1 := Finset.inf'_le (fun j : Fin 3 ↦ v j 1) (Finset.mem_univ i)
        linarith
      let flip : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, -x 1]
      have hflip_mem : ∀ {x : Fin 2 → ℝ}, x ∈ triStateSet → flip x ∈ triStateSet := by
        intro x hx
        rw [mem_triStateSet_iff] at hx ⊢
        simpa [flip, abs_neg] using hx
      have hflip_G : ∀ x : Fin 2 → ℝ, triG (flip x) = triG x := by
        intro x; simp [triG, flip]
      have hmin : ∀ i : Fin 3, a * (v i 0 - v i 1) ≤ triG (v i) := by
        intro i
        have := triG_affine_minorant ha0 (hflip_mem (hv i)) (by simpa [flip] using hneg_hi i)
        simpa [flip, hflip_G, sub_eq_add_neg] using this
      have hsum_min : a * (vbar 0 - vbar 1) ≤ ∑ i : Fin 3, θ i * triG (v i) := by
        have hv0 : vbar 0 = ∑ i : Fin 3, θ i * v i 0 := by simp [vbar, Fin.sum_univ_three]
        have hv1 : vbar 1 = ∑ i : Fin 3, θ i * v i 1 := by simp [vbar, Fin.sum_univ_three]
        calc
          a * (vbar 0 - vbar 1) = ∑ i : Fin 3, θ i * (a * (v i 0 - v i 1)) := by
            rw [hv0, hv1, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
          _ ≤ ∑ i : Fin 3, θ i * triG (v i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmin i) (hθ_nn i)
      have hsub := triG_sub_affine_le ha0 hM1 hM2 (hflip_mem hvbar_mem)
      simp only [flip, Matrix.cons_val_zero, Matrix.cons_val_one, hflip_G,
        ← sub_eq_add_neg] at hsub
      linarith
  exact (abs_le.mpr ⟨by linarith, hupper⟩).trans hM_le_rpow

private theorem triDyn_simplexJensenErrorBound :
    HasSimplexJensenErrorBound triSystem.f triSystem.𝕏 triSystem.𝕌 (9 / 80) (1 / 4) := by
  rw [hasSimplexJensenErrorBound_def]
  refine ⟨by norm_num, by norm_num, fun v hv u hu θ hθ ↦ ?_⟩
  rw [triSystem] at hv ⊢
  dsimp only at hv ⊢
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set D := simplexPairDiameter v u
  have hD_nn : 0 ≤ D := simplexPairDiameter_nonneg v u
  have hnorm_clean :
      ‖(∑ i : Fin 3, θ i • triDyn (v i) (u i)) -
          triDyn (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u i)‖ =
        (1 / 8) * |(∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)| := by
    have hvec :
        (∑ i : Fin 3, θ i • triDyn (v i) (u i)) -
            triDyn (∑ i : Fin 3, θ i • v i) (∑ i : Fin 3, θ i • u i) =
          ![(1 / 8) * ((∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)), 0] := by
      rw [Fin.sum_univ_three] at hθ_sum
      ext k; fin_cases k <;> simp [triDyn, Fin.sum_univ_three]; linarith
    rw [hvec]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k; fin_cases k
      · simp [Real.norm_eq_abs]
      · simp
    · have h0 := norm_le_pi_norm
        (![(1 / 8) * ((∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)), 0] :
          Fin 2 → ℝ) 0
      simpa [Real.norm_eq_abs, abs_mul] using h0
  have hG_bd : |(∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)| ≤
      (9 / 10) * D ^ (1 / 4 : ℝ) := by
    by_cases h0 : D ≤ 7 / 8
    · have hsmall := triG_small_diam_jensen v hv u hθ
      have hp : ((9 / 8 : ℝ) * D ^ 2) ^ 4 ≤ ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4 := by
        have hpow_d : ((9 / 8 : ℝ) * D ^ 2) ^ 4 = ((9 / 8 : ℝ) ^ 4 * D ^ 7) * D := by ring
        have hpow_r : ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4 = (9 / 10 : ℝ) ^ 4 * D := by
          calc
            ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4
              = (9 / 10 : ℝ) ^ 4 * (D ^ (1 / 4 : ℝ)) ^ 4 := by ring
            _ = (9 / 10 : ℝ) ^ 4 * D := by
              congr 1
              rw [← Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hD_nn]
              norm_num
        rw [hpow_d, hpow_r]
        have hD7 : D ^ 7 ≤ (7 / 8 : ℝ) ^ 7 := pow_le_pow_left₀ hD_nn h0 7
        have hcoeff : (9 / 8 : ℝ) ^ 4 * D ^ 7 ≤ (9 / 10 : ℝ) ^ 4 := by
          have : (9 / 8 : ℝ) ^ 4 * (7 / 8 : ℝ) ^ 7 ≤ (9 / 10 : ℝ) ^ 4 := by norm_num
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoeff hD_nn
      exact hsmall.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
        (by norm_num : 4 ≠ 0)).mp hp)
    · push Not at h0
      by_cases h1 : D ≤ 7 / 5
      · exact triG_band_jensen (a := 3 / 10) (M := 87 / 100) (dlo := 7 / 8) (dhi := 7 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          v hv u hθ h0.le h1
      · push Not at h1
        by_cases h2 : D ≤ 17 / 10
        · exact triG_band_jensen (a := 3 / 20) (M := 97 / 100) (dlo := 7 / 5) (dhi := 17 / 10)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            v hv u hθ h1.le h2
        · push Not at h2
          by_cases h3 : D ≤ 37 / 20
          · exact triG_band_jensen (a := 3 / 40) (M := 102 / 100) (dlo := 17 / 10)
              (dhi := 37 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) v hv u hθ h2.le h3
          · push Not at h3
            have hM_nn : (0 : ℝ) ≤ 25 / 24 := by norm_num
            have hup := triG_upper_jensen v hv hθ
            have hsum_nn : 0 ≤ ∑ i : Fin 3, θ i * triG (v i) :=
              Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nn i) (triG_bounds (hv i)).1
            have hvbar_mem : (∑ i : Fin 3, θ i • v i) ∈ triStateSet := convex_triStateSet.sum_mem
              (fun i _ ↦ hθ_nn i) hθ_sum (fun i _ ↦ hv i)
            have hGbar := triG_bounds hvbar_mem
            have habs_le : |(∑ i : Fin 3, θ i * triG (v i)) - triG (∑ i : Fin 3, θ i • v i)| ≤
                25 / 24 := abs_le.mpr ⟨by linarith [hGbar.2], by linarith [hGbar.1]⟩
            have hp : (25 / 24 : ℝ) ^ 4 ≤ ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4 := by
              have h1 : (25 / 24 : ℝ) ^ 4 ≤ (9 / 10 : ℝ) ^ 4 * (37 / 20 : ℝ) := by norm_num
              have h2 : (9 / 10 : ℝ) ^ 4 * (37 / 20 : ℝ) ≤ (9 / 10 : ℝ) ^ 4 * D := by nlinarith
              have hpow : ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4 = (9 / 10 : ℝ) ^ 4 * D := by
                calc
                  ((9 / 10 : ℝ) * D ^ (1 / 4 : ℝ)) ^ 4
                    = (9 / 10 : ℝ) ^ 4 * (D ^ (1 / 4 : ℝ)) ^ 4 := by ring
                  _ = (9 / 10 : ℝ) ^ 4 * D := by
                    congr 1
                    rw [← Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hD_nn]
                    norm_num
              linarith
            exact habs_le.trans ((pow_le_pow_iff_left₀ hM_nn (by positivity)
              (by norm_num : 4 ≠ 0)).mp hp)
  rw [hnorm_clean]
  linarith

/-- Concrete 2D counterexample establishing that unscaled abstract-exponent Eq. (18) feasibility
(`IsDesignProblemFeasible ... γ α σ β` without `2^α, 2^β` rescaling) does not imply
`SatisfiesCLFDissipation` or `SatisfiesDesignCorollary1` in general dimension
$n_{\mathrm{x}} \ge 2$: on `triTemplate2D` with $\alpha = 1/4, \gamma = 9/80$,
$\sigma = 0, \beta = 1$, all hypotheses of Corollary 1 hold
(including $L \ge 0$ on $\mathbb{X} \times \mathbb{U}$), the unscaled design problem is feasible,
yet dissipation fails at $\bar{x} = (3/4, 0)$. -/
theorem exists_unscaled_corollary1_counterexample_2d :
    ∃ (sys : DisturbedControlSystem 2 1) (L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (T : PolyhedralEpigraphTemplate 2 3 1 3 5) (γ α σ β d : ℝ)
      (u : Fin 3 → (Fin 1 → ℝ)) (y : Fin 3 → ℝ) (z : Fin (3 + 1) → ℝ)
      (lam kap : Fin 3 → ℝ)
      (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ α σ β T d u y z lam kap),
      (∀ x ∈ sys.𝕏, ∀ u' ∈ sys.𝕌, 0 ≤ L x u') ∧
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β ∧
      ¬ SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
      ¬ SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u := by
  let lam0 : ℝ := 9 / 80
  let r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  let lam1 : ℝ := lam0 * r
  let lam : Fin 3 → ℝ := ![lam0, lam1, lam1]
  let y : Fin 3 → ℝ := fun i ↦ 1 / 2 + lam i
  let d : ℝ := 1 / 2 + lam0
  let u : Fin 3 → (Fin 1 → ℝ) := fun _ ↦ ![0]
  let z : Fin (3 + 1) → ℝ := triZ0
  let kap : Fin 3 → ℝ := 0
  let c_cost : ℝ := 1 - (lam1 - lam0)
  let L : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ c_cost * x 0
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_gt1 : 1 < r := by
    have hp : (1 : ℝ) ^ 4 < r ^ 4 := by
      have : r ^ 4 = 2 := by
        rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      norm_num [this]
    exact (pow_lt_pow_iff_left₀ (by norm_num) hr_pos.le (by norm_num : 4 ≠ 0)).mp hp
  have hr_lt_119 : r < 119 / 100 := by
    have hp : r ^ 4 < (119 / 100 : ℝ) ^ 4 := by
      have : r ^ 4 = 2 := by
        rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      norm_num [this]
    exact (pow_lt_pow_iff_left₀ hr_pos.le (by norm_num) (by norm_num : 4 ≠ 0)).mp hp
  have hc_pos : 0 < c_cost := by
    have hlam_diff : lam1 - lam0 < 1 := by
      dsimp only [lam1, lam0]
      nlinarith
    linarith
  have hL_nonneg : ∀ x ∈ triSystem.𝕏, ∀ u' ∈ triSystem.𝕌, 0 ≤ L x u' := by
    intro x hx _ _
    rw [triSystem] at hx
    dsimp only at hx
    rw [mem_triStateSet_iff] at hx
    exact mul_nonneg hc_pos.le hx.1
  have hL_conv : ConvexOn ℝ (triSystem.𝕏 ×ˢ triSystem.𝕌) (Function.uncurry L) := by
    refine ⟨triSystem.convex_𝕏.prod triSystem.convex_𝕌, fun p _ q _ a b _ _ hab ↦ ?_⟩
    simp only [Function.uncurry, L, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring_nf; rfl
  have hL_conv_def : HasStageCostConcavityDefectBound L triSystem.𝕏 triSystem.𝕌 0 1 :=
    hasStageCostConcavityDefectBound_of_convex hL_conv (by norm_num)
  have hcone : ∀ q, (triTemplate2D.E *ᵥ z) q ≤ 0 := by
    intro q; fin_cases q <;>
      simp [triTemplate2D, triE, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
  have hv_mem : ∀ i : Fin 3, triTemplate2D.vertex z i ∈ triSystem.𝕏 := by
    intro i
    rw [triSystem]; dsimp only
    rw [mem_triStateSet_iff, PolyhedralEpigraphTemplate.vertex_def]
    fin_cases i <;>
      simp [triTemplate2D, triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
  have hu_mem : ∀ i : Fin 3, u i ∈ triSystem.𝕌 := by
    intro i; simp [triSystem, triInputSet, u]
  have hL_norm : ∀ q : Fin (3 + 1),
      linfRowNorm (augmentedNormalMatrix triTemplate2D.G₁ triTemplate2D.G₂) q =
        Fin.addCases (fun i ↦ ![1, 2, 2] i) (fun _ ↦ 1) q := by
    intro q
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) q
    · simp only [linfRowNorm_def, Fin.sum_univ_two, Fin.isValue, augmentedNormalMatrix_castAdd,
        Fin.addCases_left]
      fin_cases i <;> simp [triTemplate2D, triG₁] <;> norm_num
    · simp only [linfRowNorm_def, Fin.sum_univ_two, Fin.isValue, augmentedNormalMatrix_natAdd,
        Fin.addCases_right]
      fin_cases i
      simp [triTemplate2D, triG₂]
  have hdist : ∀ q : Fin (3 + 1),
      disturbanceSupport (augmentedNormalMatrix triTemplate2D.G₁ triTemplate2D.G₂)
        triSystem.𝕎 q = 0 := by
    intro q
    simp [disturbanceSupport_def, triSystem, triDistSet]
  have hG_vert : ∀ i : Fin 3, triG (triTemplate2D.vertex z i) = 0 := by
    intro i
    rw [PolyhedralEpigraphTemplate.vertex_def]
    fin_cases i <;>
      simp [triG, triTemplate2D, triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
  have hfeas : IsDesignProblemFeasible triSystem.f L triSystem.𝕏 triSystem.𝕌 triSystem.𝕎
      (9 / 80) (1 / 4) 0 1 triTemplate2D d u y z lam kap := by
    refine
      { dissipation_ineq := ?_
        epigraph_step_ineq := ?_
        nonlinearity_margin_nonneg := ?_
        nonlinearity_margin_bound := ?_
        nonconvexity_margin_nonneg := fun _ ↦ le_refl 0
        nonconvexity_margin_bound := ?_
        config_cone := hcone
        vertex_in_stateSet := hv_mem
        input_in_inputSet := hu_mem }
    · intro i
      rw [PolyhedralEpigraphTemplate.vertex_def]
      fin_cases i
      · simp [L, kap, d, y, lam, lam1, lam0, c_cost, triTemplate2D,
          triV, tris, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
      · change L (triTemplate2D.V 1 *ᵥ z) (u 1) + kap 1 - d + y 1 ≤
            dotProduct (triTemplate2D.s 1) z
        have h_lhs : L (triTemplate2D.V 1 *ᵥ z) (u 1) + kap 1 - d + y 1 =
            c_cost - (1 / 2 + lam0) + (1 / 2 + lam1) := by
          simp [L, kap, d, y, triTemplate2D, triV, z, triZ0, mulVec, dotProduct,
            Fin.sum_univ_four, lam, lam1, lam0]
        have h_rhs : dotProduct (triTemplate2D.s 1) z = 1 := by
          simp [triTemplate2D, tris, z, triZ0, dotProduct, Fin.sum_univ_four]
        rw [h_lhs, h_rhs]; dsimp only [c_cost]; linarith
      · change L (triTemplate2D.V 2 *ᵥ z) (u 2) + kap 2 - d + y 2 ≤
            dotProduct (triTemplate2D.s 2) z
        have h_lhs : L (triTemplate2D.V 2 *ᵥ z) (u 2) + kap 2 - d + y 2 =
            c_cost - (1 / 2 + lam0) + (1 / 2 + lam1) := by
          simp [L, kap, d, y, triTemplate2D, triV, z, triZ0, mulVec, dotProduct,
            Fin.sum_univ_four, lam, lam1, lam0]
        have h_rhs : dotProduct (triTemplate2D.s 2) z = 1 := by
          simp [triTemplate2D, tris, z, triZ0, dotProduct, Fin.sum_univ_four]
        rw [h_lhs, h_rhs]; dsimp only [c_cost]; linarith
    · intro i q
      rw [hL_norm q, hdist q, PolyhedralEpigraphTemplate.vertex_def]
      have hf_v : triSystem.f (triTemplate2D.V i *ᵥ z) (u i) = ![1 / 2, 0] := by
        rw [← PolyhedralEpigraphTemplate.vertex_def]
        simp [triSystem, triDyn, hG_vert i]
      rw [hf_v]
      have hlam_2 : ∀ j, lam j < 1 / 4 := fun j ↦ by
        fin_cases j
        · simp [lam, lam0]; norm_num
        · simp [lam, lam1, lam0]; linarith
        · simp [lam, lam1, lam0]; linarith
      have hlam_nn : 0 ≤ lam i := by fin_cases i <;> dsimp [lam, lam0, lam1] <;> positivity
      refine Fin.addCases (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) q
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          augmentedNormalMatrix_castAdd, augmentedHeightVec_castAdd, Fin.addCases_left]
        fin_cases q₁
        · simp [triTemplate2D, triG₁, z, triZ0]; linarith [hlam_2 i]
        · simp [triTemplate2D, triG₁, z, triZ0]; linarith [hlam_2 i]
        · simp [triTemplate2D, triG₁, z, triZ0]; linarith [hlam_2 i]
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          augmentedNormalMatrix_natAdd, augmentedHeightVec_natAdd, Fin.addCases_right]
        fin_cases q₂
        simp [triTemplate2D, triG₂, trih₂, z, triZ0, y]
    · intro i; fin_cases i <;> dsimp [lam, lam0, lam1] <;> positivity
    · intro i j hij
      rw [PolyhedralEpigraphTemplate.vertex_def, PolyhedralEpigraphTemplate.vertex_def]
      dsimp only [triTemplate2D] at hij ⊢
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; simp [triFacetNbr] at hij; done)
        | (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue])
      · have hnorm1 : ‖(triV 0 *ᵥ z - triV 1 *ᵥ z, u 0 - u 1)‖ = 1 := by
          have hv01 : triV 0 *ᵥ z - triV 1 *ᵥ z = ![-1, -1] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
          rw [Prod.norm_def, hv01]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm1, Real.one_rpow]; simp [lam, lam0]
      · have hnorm2 : ‖(triV 0 *ᵥ z - triV 2 *ᵥ z, u 0 - u 2)‖ = 1 := by
          have hv02 : triV 0 *ᵥ z - triV 2 *ᵥ z = ![-1, 1] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
          rw [Prod.norm_def, hv02]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm2, Real.one_rpow]; simp [lam, lam0]
      · have hnorm10 : ‖(triV 1 *ᵥ z - triV 0 *ᵥ z, u 1 - u 0)‖ = 1 := by
          have hv10 : triV 1 *ᵥ z - triV 0 *ᵥ z = ![1, 1] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
          rw [Prod.norm_def, hv10]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm10, Real.one_rpow]; simp [lam, lam1, lam0]; nlinarith [hr_gt1]
      · have hnorm12 : ‖(triV 1 *ᵥ z - triV 2 *ᵥ z, u 1 - u 2)‖ = 2 := by
          have hv12 : triV 1 *ᵥ z - triV 2 *ᵥ z = ![0, 2] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four];
              norm_num
          rw [Prod.norm_def, hv12]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm12]; simp [lam, lam1, lam0, r]
      · have hnorm20 : ‖(triV 2 *ᵥ z - triV 0 *ᵥ z, u 2 - u 0)‖ = 1 := by
          have hv20 : triV 2 *ᵥ z - triV 0 *ᵥ z = ![1, -1] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four]
          rw [Prod.norm_def, hv20]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm20, Real.one_rpow]; simp [lam, lam1, lam0]; nlinarith [hr_gt1]
      · have hnorm21 : ‖(triV 2 *ᵥ z - triV 1 *ᵥ z, u 2 - u 1)‖ = 2 := by
          have hv21 : triV 2 *ᵥ z - triV 1 *ᵥ z = ![0, -2] := by
            ext k; fin_cases k <;> simp [triV, z, triZ0, mulVec, dotProduct, Fin.sum_univ_four];
              norm_num
          rw [Prod.norm_def, hv21]
          simp [u, Pi.norm_def, Fin.univ_succ]
        rw [hnorm21]; simp [lam, lam1, lam0, r]
    · intro i j _; simp [kap]
  have hnot_diss :
      ¬ SatisfiesCLFDissipation triSystem.f L triSystem.𝕏 triSystem.𝕌 triSystem.𝕎
          (pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z) d := by
    intro hdiss
    rw [satisfiesCLFDissipation_def] at hdiss
    let xbar : Fin 2 → ℝ := ![3 / 4, 0]
    have hxbar_dom : xbar ∈ pwaDomain triTemplate2D.G₁ z := by
      change xbar ∈ triStateSet
      rw [mem_triStateSet_iff]
      norm_num [xbar]
    have hxbar_X : xbar ∈ triSystem.𝕏 := hxbar_dom
    have hM_xbar : pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z xbar =
        ((3 / 4 : ℝ) : EReal) := by
      rw [pwaCLF_of_mem hxbar_dom, pwaVal_def]
      congr 1
      simp [triTemplate2D, triG₂, trih₂, mulVec, dotProduct, Fin.sum_univ_two,
        z, triZ0, xbar]
    have hstep := hdiss xbar
    rw [bellmanStep_def, hM_xbar] at hstep
    have hu0 : (![0] : Fin 1 → ℝ) ∈ triSystem.𝕌 := hu_mem 0
    have hnext_val : triSystem.f xbar ![0] + 0 = ![1 / 2 + (1 / 8) * (33 / 32), 0] := by
      ext k; fin_cases k <;> simp [triSystem, triDyn, triG, xbar]; norm_num
    have hnext_dom : triSystem.f xbar ![0] + 0 ∈ pwaDomain triTemplate2D.G₁ z := by
      rw [hnext_val]
      change (![1 / 2 + (1 / 8) * (33 / 32), 0] : Fin 2 → ℝ) ∈ triStateSet
      rw [mem_triStateSet_iff]
      norm_num
    have hM_next : pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
        (triSystem.f xbar ![0] + 0) = ((1 / 2 + (1 / 8) * (33 / 32) : ℝ) : EReal) := by
      rw [pwaCLF_of_mem hnext_dom, pwaVal_def, hnext_val]
      congr 1
      simp [triTemplate2D, triG₂, trih₂, mulVec, dotProduct, Fin.sum_univ_two,
        z, triZ0]
      norm_num
    have hinf_eq :
        (⨅ u' ∈ triSystem.𝕌, ⨆ w ∈ triSystem.𝕎,
          ((L xbar u' : ℝ) : EReal) + indicatorEReal triSystem.𝕏 xbar +
            pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
              (triSystem.f xbar u' + w)) =
          ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal) := by
      have hterm : ∀ u' ∈ triSystem.𝕌,
          (⨆ w ∈ triSystem.𝕎,
            ((L xbar u' : ℝ) : EReal) + indicatorEReal triSystem.𝕏 xbar +
              pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
                (triSystem.f xbar u' + w)) =
            ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal) := by
        intro u' _
        have hfx : triSystem.f xbar u' + 0 = ![1 / 2 + (1 / 8) * (33 / 32), 0] := hnext_val
        have hsup : (⨆ w ∈ triDistSet,
            ((L xbar u' : ℝ) : EReal) + indicatorEReal triSystem.𝕏 xbar +
              pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
                (triSystem.f xbar u' + w)) =
            ((L xbar u' : ℝ) : EReal) + indicatorEReal triSystem.𝕏 xbar +
              pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
                (triSystem.f xbar u' + 0) := by
          simp [triDistSet]
        rw [show triSystem.𝕎 = triDistSet from rfl, hsup, indicatorEReal_of_mem hxbar_X, add_zero,
          hfx, ← hnext_val, hM_next]
        norm_cast
      have hconst : (⨅ u' ∈ triSystem.𝕌,
          ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal)) =
          ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal) := by
        apply le_antisymm
        · exact iInf₂_le ![0] hu0
        · refine le_iInf₂ fun _ _ ↦ le_rfl
      calc
        (⨅ u' ∈ triSystem.𝕌, ⨆ w ∈ triSystem.𝕎,
            ((L xbar u' : ℝ) : EReal) + indicatorEReal triSystem.𝕏 xbar +
              pwaCLF triTemplate2D.G₁ triTemplate2D.G₂ triTemplate2D.h₂ z
                (triSystem.f xbar u' + w))
          = ⨅ u' ∈ triSystem.𝕌,
              ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal) :=
            iInf_congr fun u' ↦ iInf_congr fun hu' ↦ hterm u' hu'
        _ = ((c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) : ℝ) : EReal) := hconst
    rw [hinf_eq] at hstep
    have hreal : c_cost * (3 / 4) + (1 / 2 + (1 / 8) * (33 / 32)) ≤ (3 / 4 : ℝ) + d := by
      exact_mod_cast hstep
    dsimp only [c_cost, d, lam1, lam0] at hreal
    linarith [hr_lt_119]
  refine ⟨triSystem, L, triTemplate2D, 9 / 80, 1 / 4, 0, 1, d, u, y, z, lam, kap, hfeas,
    hL_nonneg, triDyn_simplexJensenErrorBound, hL_conv_def, hnot_diss,
    fun hcor ↦ hnot_diss hcor.1⟩

end Papers.arxiv_2512_11256
