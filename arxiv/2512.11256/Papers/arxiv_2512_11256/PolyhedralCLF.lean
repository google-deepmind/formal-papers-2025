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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2512_11256.ERealConvexity
public import Papers.arxiv_2512_11256.SimplexCalculus
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.MulAction
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Configuration-Constrained Polyhedral Epigraphs, PWA CLFs, and Star-Radius Geometry

Formalization of Section 3.1 and neighborhood radius geometry from
Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control
Lyapunov Functions* (`arXiv:2512.11256v2`).
See `Papers/arxiv_2512_11256/PolyhedralCLFStarRadius.lean` for Theorem 1
vertex-dissipation sufficiency proofs.

## Main declarations

- `Papers.arxiv_2512_11256.pwaDomain`, `Papers.arxiv_2512_11256.pwaCLF`: domain
  $\{x \in \mathbb{R}^{n_{\mathrm{x}}} \mid G_1 x \le z_1\}$ (`Matrix.halfspacePolyhedron`) and
  piecewise affine CLF candidate $M_z$.
- `Papers.arxiv_2512_11256.PolyhedralEpigraphTemplate`: configuration-constrained polyhedral
  epigraph data $(G_1, G_2, h_2, V_i, s_i, E, \mathcal{N}_i, \mathcal{V}_k)$.
- `Papers.arxiv_2512_11256.mem_polyhedralEpigraph_iff_pwaCLF_le`,
  `Papers.arxiv_2512_11256.pwaCLF_convex`,
  `Papers.arxiv_2512_11256.pwaDomain_isBounded_of_recession_trivial`,
  `Papers.arxiv_2512_11256.pwaCLF_radiallyUnbounded`,
  `Papers.arxiv_2512_11256.pwaCLF_lowerSemicontinuous`,
  `Papers.arxiv_2512_11256.PolyhedralEpigraphTemplate.pwaCLF_exists_min`: epigraph equivalence,
  convexity, domain boundedness, radial unboundedness, lower semicontinuity, and minimizer
  existence for $M_z$.
- `Papers.arxiv_2512_11256.lowerFacet_hull_of_minkowski_weyl`,
  `Papers.arxiv_2512_11256.PolyhedralEpigraphTemplate.pwaCLF_vertex_eq`,
  `Papers.arxiv_2512_11256.PolyhedralEpigraphTemplate.facet_caratheodory`: lower-facet convex-hull
  derivation from Minkowski–Weyl, vertex heights, and active-facet Carathéodory representation.
- `Papers.arxiv_2512_11256.linfErrorBall`, `Papers.arxiv_2512_11256.disturbanceInflation`,
  `Papers.arxiv_2512_11256.facetDiameter`, `Papers.arxiv_2512_11256.starRadius`,
  `Papers.arxiv_2512_11256.starRadiusL2`: $\ell_\infty$ error balls, disturbance inflation,
  facet diameters, and product / Euclidean star-radii around vertices.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 3.1):
- Eq. (11): `polyhedralEpigraph`, `PolyhedralEpigraphTemplate`,
  `lowerFacet_hull_of_minkowski_weyl`, `PolyhedralEpigraphTemplate.pwaCLF_vertex_eq`,
  `PolyhedralEpigraphTemplate.facet_caratheodory`.
- Eq. (14): `pwaDomain`, `pwaCLF`, `mem_polyhedralEpigraph_iff_pwaCLF_le`,
  `pwaCLF_convex`, `pwaCLF_radiallyUnbounded`, `pwaCLF_lowerSemicontinuous`,
  `PolyhedralEpigraphTemplate.pwaCLF_exists_min`.
- Neighborhood error sets and star-radii: `linfErrorBall`, `disturbanceInflation`,
  `facetDiameter`, `starRadius`, `facetDiameter_le_two_mul_starRadius`,
  `facetDiameter_eq_starRadius_of_one`, `starRadiusL2`, `starRadius_le_starRadiusL2`.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix

/-! ### Polyhedral Epigraphs and Piecewise Affine Candidate `M_z` -/

/-- Effective domain $\{x \in \mathbb{R}^{n_{\mathrm{x}}} \mid G_1 x \le z_1\}$ of the
piecewise affine candidate $M_z$, represented via `Matrix.halfspacePolyhedron`. -/
def pwaDomain {n_x f_1 f_2 : ℕ} (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ)
    (z : Fin (f_1 + f_2) → ℝ) : Set (Fin n_x → ℝ) :=
  G₁.halfspacePolyhedron (fun i ↦ z (Fin.castAdd f_2 i))

theorem pwaDomain_def {n_x f_1 f_2 : ℕ} (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ)
    (z : Fin (f_1 + f_2) → ℝ) :
    pwaDomain G₁ z = G₁.halfspacePolyhedron (fun i ↦ z (Fin.castAdd f_2 i)) := by
  unfold pwaDomain; rfl

theorem mem_pwaDomain_iff {n_x f_1 f_2 : ℕ} {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ}
    {z : Fin (f_1 + f_2) → ℝ} {x : Fin n_x → ℝ} :
    x ∈ pwaDomain G₁ z ↔ ∀ i : Fin f_1, (G₁ *ᵥ x) i ≤ z (Fin.castAdd f_2 i) := by
  rw [pwaDomain_def, Matrix.halfspacePolyhedron_def]; rfl

theorem convex_pwaDomain {n_x f_1 f_2 : ℕ} (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ)
    (z : Fin (f_1 + f_2) → ℝ) : Convex ℝ (pwaDomain G₁ z) := by
  rw [pwaDomain_def]; exact G₁.convex_halfspacePolyhedron _

theorem isClosed_pwaDomain {n_x f_1 f_2 : ℕ} (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ)
    (z : Fin (f_1 + f_2) → ℝ) : IsClosed (pwaDomain G₁ z) := by
  rw [pwaDomain_def]; exact G₁.isClosed_halfspacePolyhedron _

/-- Polyhedral epigraph $\mathcal{P}(z) \subseteq \mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}$
defined by $G_1 x \le z_1$ and $G_2 x + h_2 y \le z_2$. -/
def polyhedralEpigraph {n_x f_1 f_2 : ℕ}
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (h₂ : Fin f_2 → ℝ) (z : Fin (f_1 + f_2) → ℝ) : Set ((Fin n_x → ℝ) × ℝ) :=
  {p | p.1 ∈ pwaDomain G₁ z ∧
    ∀ i : Fin f_2, (G₂ *ᵥ p.1) i + h₂ i * p.2 ≤ z (Fin.natAdd f_1 i)}

theorem mem_polyhedralEpigraph_iff {n_x f_1 f_2 : ℕ}
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} {z : Fin (f_1 + f_2) → ℝ} {p : (Fin n_x → ℝ) × ℝ} :
    p ∈ polyhedralEpigraph G₁ G₂ h₂ z ↔
      p.1 ∈ pwaDomain G₁ z ∧
        ∀ i : Fin f_2, (G₂ *ᵥ p.1) i + h₂ i * p.2 ≤ z (Fin.natAdd f_1 i) := by
  unfold polyhedralEpigraph; rfl

/-- Finite-valued piecewise affine formula $\max_{i=1,\ldots,\nf_2} \frac{(z_2 - G_2 x)_i}{(h_2)_i}$
on the domain of $M_z$. -/
noncomputable def pwaVal {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ) (h₂ : Fin f_2 → ℝ)
    (z : Fin (f_1 + f_2) → ℝ) (x : Fin n_x → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin f_2 ↦ (z (Fin.natAdd f_1 i) - (G₂ *ᵥ x) i) / h₂ i)

theorem pwaVal_def {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ) (h₂ : Fin f_2 → ℝ)
    (z : Fin (f_1 + f_2) → ℝ) (x : Fin n_x → ℝ) :
    pwaVal G₂ h₂ z x =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin f_2 ↦ (z (Fin.natAdd f_1 i) - (G₂ *ᵥ x) i) / h₂ i) := by
  unfold pwaVal; rfl

/-- Piecewise affine candidate function $M_z : \mathbb{R}^{n_{\mathrm{x}}} \to \mathbb{R} \cup
\{\infty\}$. -/
noncomputable def pwaCLF {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (h₂ : Fin f_2 → ℝ) (z : Fin (f_1 + f_2) → ℝ) (x : Fin n_x → ℝ) : EReal := by
  classical
  exact if x ∈ pwaDomain G₁ z then ((pwaVal G₂ h₂ z x : ℝ) : EReal) else ⊤

theorem pwaCLF_of_mem {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} {z : Fin (f_1 + f_2) → ℝ} {x : Fin n_x → ℝ}
    (hx : x ∈ pwaDomain G₁ z) :
    pwaCLF G₁ G₂ h₂ z x = ((pwaVal G₂ h₂ z x : ℝ) : EReal) := by
  classical
  unfold pwaCLF; simp [hx]

theorem pwaCLF_of_notMem {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} {z : Fin (f_1 + f_2) → ℝ} {x : Fin n_x → ℝ}
    (hx : x ∉ pwaDomain G₁ z) : pwaCLF G₁ G₂ h₂ z x = ⊤ := by
  classical
  unfold pwaCLF; simp [hx]

theorem pwaCLF_ne_bot {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (h₂ : Fin f_2 → ℝ) (z : Fin (f_1 + f_2) → ℝ) (x : Fin n_x → ℝ) :
    pwaCLF G₁ G₂ h₂ z x ≠ ⊥ := by
  by_cases hx : x ∈ pwaDomain G₁ z
  · rw [pwaCLF_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [pwaCLF_of_notMem hx]; exact top_ne_bot

theorem pwaCLF_ne_top_iff {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (h₂ : Fin f_2 → ℝ) (z : Fin (f_1 + f_2) → ℝ) (x : Fin n_x → ℝ) :
    pwaCLF G₁ G₂ h₂ z x ≠ ⊤ ↔ x ∈ pwaDomain G₁ z := by
  by_cases hx : x ∈ pwaDomain G₁ z
  · simp [pwaCLF_of_mem hx, hx]
  · simp [pwaCLF_of_notMem hx, hx]

/-- Epigraph equivalence: when $h_2 < 0$,
$(x, y) \in \mathcal{P}(z) \iff M_z(x) \le y$. -/
theorem mem_polyhedralEpigraph_iff_pwaCLF_le {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} (hh₂ : ∀ i, h₂ i < 0)
    (z : Fin (f_1 + f_2) → ℝ) (p : (Fin n_x → ℝ) × ℝ) :
    p ∈ polyhedralEpigraph G₁ G₂ h₂ z ↔ pwaCLF G₁ G₂ h₂ z p.1 ≤ (p.2 : EReal) := by
  rw [mem_polyhedralEpigraph_iff]
  by_cases hx : p.1 ∈ pwaDomain G₁ z
  · rw [pwaCLF_of_mem hx, EReal.coe_le_coe_iff]
    simp only [hx, true_and, pwaVal, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    rw [← neg_div_neg_eq, div_le_iff₀ (neg_pos.mpr (hh₂ i))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp [hx, pwaCLF_of_notMem hx]

/-- Convexity of the piecewise affine candidate $M_z$ when $h_2 < 0$. -/
theorem pwaCLF_convex {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} (hh₂ : ∀ i, h₂ i < 0) (z : Fin (f_1 + f_2) → ℝ) :
    IsConvexEReal (pwaCLF G₁ G₂ h₂ z) := by
  rw [isConvexEReal_def]
  intro x y a b ha hb hab
  by_cases hx : x ∈ pwaDomain G₁ z
  · by_cases hy : y ∈ pwaDomain G₁ z
    · have hxy : a • x + b • y ∈ pwaDomain G₁ z := convex_pwaDomain G₁ z hx hy ha hb hab
      rw [pwaCLF_of_mem hx, pwaCLF_of_mem hy, pwaCLF_of_mem hxy,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [pwaVal, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
      intro i
      have hlin :
          (z (Fin.natAdd f_1 i) - (G₂ *ᵥ (a • x + b • y)) i) / h₂ i =
            a * ((z (Fin.natAdd f_1 i) - (G₂ *ᵥ x) i) / h₂ i) +
              b * ((z (Fin.natAdd f_1 i) - (G₂ *ᵥ y) i) / h₂ i) := by
        have hmv : (G₂ *ᵥ (a • x + b • y)) i = a * (G₂ *ᵥ x) i + b * (G₂ *ᵥ y) i := by
          simp [mulVec_add, mulVec_smul, smul_eq_mul]
        have hne : h₂ i ≠ 0 := ne_of_lt (hh₂ i)
        rw [hmv]; field_simp [hne]
        calc
          z (Fin.natAdd f_1 i) - (a * (G₂ *ᵥ x) i + b * (G₂ *ᵥ y) i)
            = (a + b) * z (Fin.natAdd f_1 i) - (a * (G₂ *ᵥ x) i + b * (G₂ *ᵥ y) i) := by
                rw [hab, one_mul]
          _ = _ := by ring
      rw [hlin]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin f_2 ↦
          (z (Fin.natAdd f_1 j) - (G₂ *ᵥ x) j) / h₂ j) (Finset.mem_univ i)) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin f_2 ↦
          (z (Fin.natAdd f_1 j) - (G₂ *ᵥ y) j) / h₂ j) (Finset.mem_univ i)) hb)
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1; simp
      · rw [pwaCLF_of_notMem hy, EReal.coe_mul_top_of_pos (lt_of_le_of_ne hb (Ne.symm hb0)),
          EReal.add_top_of_ne_bot ((EReal.mul_ne_bot (a : EReal) _).mpr
            ⟨Or.inl (EReal.coe_ne_bot a), Or.inr (pwaCLF_ne_bot G₁ G₂ h₂ z x),
              Or.inl (EReal.coe_ne_top a), Or.inl (EReal.coe_nonneg.mpr ha)⟩)]
        exact le_top
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simp [pwaCLF_of_notMem hx]
    · rw [pwaCLF_of_notMem hx, EReal.coe_mul_top_of_pos (lt_of_le_of_ne ha (Ne.symm ha0)),
        EReal.top_add_of_ne_bot ((EReal.mul_ne_bot (b : EReal) _).mpr
          ⟨Or.inl (EReal.coe_ne_bot b), Or.inr (pwaCLF_ne_bot G₁ G₂ h₂ z y),
            Or.inl (EReal.coe_ne_top b), Or.inl (EReal.coe_nonneg.mpr hb)⟩)]
      exact le_top

/-- If `pwaDomain G₁ z` is bounded (`∃ B > 0, ∀ x ∈ pwaDomain G₁ z, ‖x‖ ≤ B`), then `pwaCLF`
is radially unbounded. -/
theorem pwaCLF_radiallyUnbounded_of_bdd {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} {z : Fin (f_1 + f_2) → ℝ}
    (hbdd : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ pwaDomain G₁ z, ‖x‖ ≤ B) :
    IsRadiallyUnboundedEReal (pwaCLF G₁ G₂ h₂ z) := by
  rw [isRadiallyUnboundedEReal_def]
  obtain ⟨B, hB_pos, hB⟩ := hbdd
  intro R
  refine ⟨B, hB_pos, fun x hx ↦ ?_⟩
  rw [pwaCLF_of_notMem (fun hmem ↦ not_lt_of_ge (hB x hmem) hx)]
  exact EReal.coe_lt_top R

/-- Boundedness of the domain recession cone (`G₁ x ≤ 0 → x = 0`) implies boundedness of
`pwaDomain G₁ z`. -/
theorem pwaDomain_isBounded_of_recession_trivial {n_x f_1 f_2 : ℕ}
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ}
    (hrec : ∀ x : Fin n_x → ℝ, (∀ i, (G₁ *ᵥ x) i ≤ 0) → x = 0)
    (z : Fin (f_1 + f_2) → ℝ) :
    Bornology.IsBounded (pwaDomain G₁ z) := by
  by_contra hnb
  rw [isBounded_iff_forall_norm_le] at hnb; push Not at hnb
  choose x hx_mem hx_norm using fun k : ℕ ↦ hnb ((k : ℝ) + 1)
  have hx_pos : ∀ k : ℕ, 0 < ‖x k‖ := fun k ↦ lt_trans (by positivity) (hx_norm k)
  let u : ℕ → (Fin n_x → ℝ) := fun k ↦ (‖x k‖⁻¹) • x k
  have hu_sphere : ∀ k : ℕ, u k ∈ Metric.sphere (0 : Fin n_x → ℝ) 1 := fun k ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (ne_of_gt (hx_pos k))]
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_tendsto⟩ :=
    (isCompact_sphere (0 : Fin n_x → ℝ) 1).tendsto_subseq hu_sphere
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
  have hu₀_rec : ∀ i : Fin f_1, (G₁ *ᵥ u₀) i ≤ 0 := fun i ↦ by
    have hcont : Continuous (fun v : Fin n_x → ℝ ↦ (G₁ *ᵥ v) i) :=
      ((LinearMap.proj i).comp G₁.mulVecLin).continuous_of_finiteDimensional
    have ht_lhs : Filter.Tendsto (fun k ↦ (G₁ *ᵥ u (φ k)) i) Filter.atTop (nhds ((G₁ *ᵥ u₀) i)) :=
      (hcont.continuousAt.tendsto).comp hu_tendsto
    have hnorm_atTop : Filter.Tendsto (fun k ↦ ‖x (φ k)‖) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_)
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hx_norm (φ k)]
    have ht_rhs : Filter.Tendsto (fun k ↦ ‖x (φ k)‖⁻¹ * z (Fin.castAdd f_2 i))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hnorm_atTop).mul_const (z (Fin.castAdd f_2 i))
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.Eventually.of_forall fun k ↦ ?_)
    have hle_z : (G₁ *ᵥ x (φ k)) i ≤ z (Fin.castAdd f_2 i) :=
      (mem_pwaDomain_iff.mp (hx_mem (φ k))) i
    have hscale : (G₁ *ᵥ u (φ k)) i = ‖x (φ k)‖⁻¹ * (G₁ *ᵥ x (φ k)) i := by
      simp only [u, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only; rw [hscale]
    exact mul_le_mul_of_nonneg_left hle_z (inv_nonneg.mpr (norm_nonneg _))
  rw [hrec u₀ hu₀_rec, norm_zero] at hu₀_norm; norm_num at hu₀_norm

/-- Radial unboundedness of `pwaCLF` whenever `G₁` has trivial recession cone. -/
theorem pwaCLF_radiallyUnbounded {n_x f_1 f_2 : ℕ} [NeZero f_2]
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ}
    (hrec : ∀ x : Fin n_x → ℝ, (∀ i, (G₁ *ᵥ x) i ≤ 0) → x = 0)
    (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ) (h₂ : Fin f_2 → ℝ)
    (z : Fin (f_1 + f_2) → ℝ) :
    IsRadiallyUnboundedEReal (pwaCLF G₁ G₂ h₂ z) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    (pwaDomain_isBounded_of_recession_trivial hrec z).subset_closedBall_lt 0 0
  exact pwaCLF_radiallyUnbounded_of_bdd
    ⟨B, hB_pos, fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hB hx⟩

/-- Lower semicontinuity of `pwaCLF`. -/
theorem pwaCLF_lowerSemicontinuous {n_x f_1 f_2 : ℕ} [NeZero f_2]
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (h₂ : Fin f_2 → ℝ) (z : Fin (f_1 + f_2) → ℝ) :
    LowerSemicontinuous (pwaCLF G₁ G₂ h₂ z) := by
  have heq : pwaCLF G₁ G₂ h₂ z =
      fun x ↦ ((pwaVal G₂ h₂ z x : ℝ) : EReal) + indicatorEReal (pwaDomain G₁ z) x := by
    ext x
    by_cases hx : x ∈ pwaDomain G₁ z
    · rw [pwaCLF_of_mem hx, indicatorEReal_of_mem hx, add_zero]
    · rw [pwaCLF_of_notMem hx, indicatorEReal_of_notMem hx, EReal.coe_add_top]
  rw [heq]
  have hterm : ∀ i : Fin f_2,
      Continuous (fun x : Fin n_x → ℝ ↦ (z (Fin.natAdd f_1 i) - (G₂ *ᵥ x) i) / h₂ i) := fun i ↦
    (continuous_const.sub
      (((LinearMap.proj i).comp G₂.mulVecLin).continuous_of_finiteDimensional)).div_const _
  have hval_lsc : LowerSemicontinuous (fun x ↦ ((pwaVal G₂ h₂ z x : ℝ) : EReal)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    induction y using EReal.rec with
    | bot => convert isOpen_univ; ext x; simp
    | top => convert isOpen_empty; ext x; simp
    | coe r =>
      have hpre : (fun x ↦ ((pwaVal G₂ h₂ z x : ℝ) : EReal)) ⁻¹' Set.Ioi (r : EReal) =
          ⋃ i : Fin f_2,
            (fun x : Fin n_x → ℝ ↦ (z (Fin.natAdd f_1 i) - (G₂ *ᵥ x) i) / h₂ i) ⁻¹' Set.Ioi r := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, EReal.coe_lt_coe_iff, Set.mem_iUnion,
          pwaVal_def, Finset.lt_sup'_iff, Finset.mem_univ, true_and]
      rw [hpre]
      exact isOpen_iUnion fun i ↦ isOpen_Ioi.preimage (hterm i)
  exact hval_lsc.add' (indicatorEReal_lowerSemicontinuous (isClosed_pwaDomain G₁ z)) fun _ ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

/-! ### Configuration-Constrained Polyhedral Epigraph Template -/

/-- Configuration-constrained polyhedral epigraph template with facet
counts $\nf_1, \nf_2$, vertex count $\nv$, edge count $\nne$, facet adjacency sets
$\mathcal{N}_i$, and lower-facet vertex incidence sets $\mathcal{V}_k$. -/
structure PolyhedralEpigraphTemplate (n_x f_1 f_2 v e : ℕ) [NeZero f_2] where
  /-- Domain facet normal matrix $G_1 \in \mathbb{R}^{\nf_1 \times n_{\mathrm{x}}}$. -/
  G₁ : Matrix (Fin f_1) (Fin n_x) ℝ
  /-- Epigraph slope matrix $G_2 \in \mathbb{R}^{\nf_2 \times n_{\mathrm{x}}}$. -/
  G₂ : Matrix (Fin f_2) (Fin n_x) ℝ
  /-- Strict negative epigraph vertical coefficients $h_2 \in \mathbb{R}^{\nf_2}$, $h_2 < 0$. -/
  h₂ : Fin f_2 → ℝ
  h₂_neg : ∀ i, h₂ i < 0
  /-- Boundedness of the domain recession cone: $G_1 x \le 0 \implies x = 0$. -/
  recession_trivial : ∀ x : Fin n_x → ℝ, (∀ i, (G₁ *ᵥ x) i ≤ 0) → x = 0
  /-- Vertex state projection matrices
  $V_1, \ldots, V_{\nv} \in \mathbb{R}^{n_{\mathrm{x}} \times \nf}$. -/
  V : Fin v → Matrix (Fin n_x) (Fin (f_1 + f_2)) ℝ
  /-- Vertex epigraph height vectors $s_1, \ldots, s_{\nv} \in \mathbb{R}^{\nf}$. -/
  s : Fin v → (Fin (f_1 + f_2) → ℝ)
  /-- Combinatorial edge matrix $E \in \mathbb{R}^{\nne \times \nf}$. -/
  E : Matrix (Fin e) (Fin (f_1 + f_2)) ℝ
  /-- Facet neighborhood $\mathcal{N}_i$ of vertices sharing a facet with $v_i$. -/
  facetNbr : Fin v → Finset (Fin v)
  /-- Minkowski–Weyl vertex representation whenever $E z \le 0$. -/
  minkowski_weyl :
    ∀ z : Fin (f_1 + f_2) → ℝ, (∀ r, (E *ᵥ z) r ≤ 0) →
      polyhedralEpigraph G₁ G₂ h₂ z =
        {p | ∃ (q : (Fin n_x → ℝ) × ℝ) (t : ℝ), 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
          q ∈ convexHull ℝ (Set.range fun i : Fin v ↦ (V i *ᵥ z, dotProduct (s i) z))}
  /-- Vertex index sets $\mathcal{V}_k$ lying on the $k$-th lower epigraph facet. -/
  facetVerts : Fin f_2 → Finset (Fin v)
  /-- Every vertex lies on at least one lower epigraph facet. -/
  vertex_in_facet : ∀ i : Fin v, ∃ k : Fin f_2, i ∈ facetVerts k
  /-- Distinct vertices of a common lower facet $\mathcal{V}_k$ are facet neighbors. -/
  facetVerts_nbr : ∀ (k : Fin f_2) (i j : Fin v),
    i ∈ facetVerts k → j ∈ facetVerts k → i ≠ j → j ∈ facetNbr i
  /-- Every vertex $i \in \mathcal{V}_k$ is active on the $k$-th epigraph hyperplane when
  $E z \le 0$. -/
  facetVerts_active : ∀ z : Fin (f_1 + f_2) → ℝ, (∀ r, (E *ᵥ z) r ≤ 0) →
    ∀ (k : Fin f_2) (i : Fin v), i ∈ facetVerts k →
      (G₂ *ᵥ (V i *ᵥ z)) k + h₂ k * dotProduct (s i) z = z (Fin.natAdd f_1 k)
  /-- Every point on the $k$-th lower facet of $\mathcal{P}(z)$ lies in the convex hull of the
  lifted vertices $\{(V_i z, s_i^\top z) \mid i \in \mathcal{V}_k\}$. -/
  lowerFacet_hull : ∀ z : Fin (f_1 + f_2) → ℝ, (∀ r, (E *ᵥ z) r ≤ 0) →
    ∀ (k : Fin f_2) (p : (Fin n_x → ℝ) × ℝ),
      p ∈ polyhedralEpigraph G₁ G₂ h₂ z →
      (G₂ *ᵥ p.1) k + h₂ k * p.2 = z (Fin.natAdd f_1 k) →
      p ∈ convexHull ℝ
        ((fun i : Fin v ↦ (V i *ᵥ z, dotProduct (s i) z)) '' (facetVerts k : Set (Fin v)))

/-- Projected state vertex $v_i(z) = V_i z$. -/
def PolyhedralEpigraphTemplate.vertex {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (i : Fin v) : Fin n_x → ℝ :=
  T.V i *ᵥ z

theorem PolyhedralEpigraphTemplate.vertex_def {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (i : Fin v) : T.vertex z i = T.V i *ᵥ z := by
  unfold PolyhedralEpigraphTemplate.vertex; rfl

/-- Under $E z \le 0$, every vertex $(V_i z, s_i^\top z)$ lies in $\mathcal{P}(z)$, so
$v_i(z) \in \mathrm{dom}(M_z)$ and $M_z(v_i(z)) \le s_i^\top z$. -/
theorem PolyhedralEpigraphTemplate.vertex_mem_domain {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (i : Fin v) :
    T.vertex z i ∈ pwaDomain T.G₁ z ∧
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) ≤ ((dotProduct (T.s i) z : ℝ) : EReal) := by
  have hmem : (T.vertex z i, dotProduct (T.s i) z) ∈ polyhedralEpigraph T.G₁ T.G₂ T.h₂ z := by
    rw [T.minkowski_weyl z hz]
    exact ⟨(T.vertex z i, dotProduct (T.s i) z), 0, le_rfl, by simp,
      subset_convexHull ℝ _ ⟨i, rfl⟩⟩
  refine ⟨(mem_polyhedralEpigraph_iff.mp hmem).1, ?_⟩
  rwa [← mem_polyhedralEpigraph_iff_pwaCLF_le T.h₂_neg z (T.vertex z i, dotProduct (T.s i) z)]

/-- Derivation of the lower-facet convex-hull representation solely from the Minkowski–Weyl
vertex representation (`minkowski_weyl`) and `h₂ < 0`: any point on the $k$-th lower facet of
$\mathcal{P}(z)$ lies in the convex hull of the lifted vertices active on the $k$-th hyperplane
at $z$. -/
theorem lowerFacet_hull_of_minkowski_weyl {n_x f_1 f_2 v : ℕ}
    {G₁ : Matrix (Fin f_1) (Fin n_x) ℝ} {G₂ : Matrix (Fin f_2) (Fin n_x) ℝ}
    {h₂ : Fin f_2 → ℝ} (hh₂ : ∀ i, h₂ i < 0)
    {V : Fin v → Matrix (Fin n_x) (Fin (f_1 + f_2)) ℝ}
    {s : Fin v → (Fin (f_1 + f_2) → ℝ)} {z : Fin (f_1 + f_2) → ℝ}
    (hmw : polyhedralEpigraph G₁ G₂ h₂ z =
      {p | ∃ (q : (Fin n_x → ℝ) × ℝ) (t : ℝ), 0 ≤ t ∧ p = (q.1, q.2 + t) ∧
        q ∈ convexHull ℝ (Set.range fun i : Fin v ↦ (V i *ᵥ z, dotProduct (s i) z))})
    (k : Fin f_2) (p : (Fin n_x → ℝ) × ℝ)
    (hp : p ∈ polyhedralEpigraph G₁ G₂ h₂ z)
    (hact : (G₂ *ᵥ p.1) k + h₂ k * p.2 = z (Fin.natAdd f_1 k)) :
    p ∈ convexHull ℝ
      ((fun i : Fin v ↦ (V i *ᵥ z, dotProduct (s i) z)) ''
        {i : Fin v |
          (G₂ *ᵥ (V i *ᵥ z)) k + h₂ k * dotProduct (s i) z = z (Fin.natAdd f_1 k)}) := by
  have hp_mw := hp
  rw [hmw] at hp_mw
  rcases hp_mw with ⟨q, t, ht_nn, hp_eq, hq⟩
  obtain ⟨ι, _, z', w, hz'_sub, _, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (𝕜 := ℝ) hq
  choose idx hidx_eq using (fun m : ι ↦ hz'_sub ⟨m, rfl⟩ :
    ∀ m : ι, ∃ i : Fin v, (V i *ᵥ z, dotProduct (s i) z) = z' m)
  let φ : ((Fin n_x → ℝ) × ℝ) → ℝ := fun u ↦ (G₂ *ᵥ u.1) k + h₂ k * u.2
  have hφ_vert :
      ∀ i : Fin v, φ (V i *ᵥ z, dotProduct (s i) z) ≤ z (Fin.natAdd f_1 k) := fun i ↦ by
    have hi_epi : (V i *ᵥ z, dotProduct (s i) z) ∈ polyhedralEpigraph G₁ G₂ h₂ z := by
      rw [hmw]
      exact ⟨(V i *ᵥ z, dotProduct (s i) z), 0, le_rfl, by simp,
        subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    exact (mem_polyhedralEpigraph_iff.mp hi_epi).2 k
  have hφ_q : φ q = ∑ m : ι, w m * φ (z' m) := by
    have hq_fst : q.1 = ∑ m : ι, w m • (z' m).1 := by
      simp only [← hw_comb, Prod.fst_sum, Prod.smul_fst]
    have hq_snd : q.2 = ∑ m : ι, w m * (z' m).2 := by
      simp only [← hw_comb, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    have hG₂_q : (G₂ *ᵥ q.1) k = ∑ m : ι, w m * (G₂ *ᵥ (z' m).1) k := by
      rw [hq_fst, Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    simp only [φ, hG₂_q, hq_snd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hφ_p : φ p = φ q + h₂ k * t := by
    rw [hp_eq]; simp only [φ]; ring
  have hsum_le : ∑ m : ι, w m * φ (z' m) ≤ z (Fin.natAdd f_1 k) := by
    calc ∑ m : ι, w m * φ (z' m)
        ≤ ∑ m : ι, w m * z (Fin.natAdd f_1 k) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw_pos m))
          rw [← hidx_eq m]; exact hφ_vert (idx m)
      _ = z (Fin.natAdd f_1 k) := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hht_nonpos : h₂ k * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hh₂ k)) ht_nn
  have hact_φ : φ p = z (Fin.natAdd f_1 k) := hact
  have ht_zero : t = 0 := by
    have hht0 : h₂ k * t = 0 := by linarith [hφ_p, hφ_q, hsum_le, hact_φ]
    exact (mul_eq_zero.mp hht0).resolve_left (ne_of_lt (hh₂ k))
  have hpq : p = q := by rw [hp_eq, ht_zero, add_zero]
  have hgap_zero : ∑ m : ι, w m * (z (Fin.natAdd f_1 k) - φ (z' m)) = 0 := by
    have h1 : ∑ m : ι, w m * (z (Fin.natAdd f_1 k) - φ (z' m)) =
        z (Fin.natAdd f_1 k) - ∑ m : ι, w m * φ (z' m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    linarith [h1, hφ_p, hφ_q, ht_zero, hact_φ]
  have hterm_zero : ∀ m : ι, w m * (z (Fin.natAdd f_1 k) - φ (z' m)) = 0 := by
    intro m
    refine (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ ?_).mp hgap_zero m (Finset.mem_univ m)
    refine mul_nonneg (le_of_lt (hw_pos a)) (sub_nonneg.mpr ?_)
    rw [← hidx_eq a]; exact hφ_vert (idx a)
  have hm_act : ∀ m : ι, z' m ∈
      (fun i : Fin v ↦ (V i *ᵥ z, dotProduct (s i) z)) ''
        {i : Fin v |
          (G₂ *ᵥ (V i *ᵥ z)) k + h₂ k * dotProduct (s i) z = z (Fin.natAdd f_1 k)} := by
    intro m
    have hz'm : φ (z' m) = z (Fin.natAdd f_1 k) := by
      have h0 := (mul_eq_zero.mp (hterm_zero m)).resolve_left (ne_of_gt (hw_pos m))
      linarith
    refine ⟨idx m, ?_, hidx_eq m⟩
    change φ (V (idx m) *ᵥ z, dotProduct (s (idx m)) z) = z (Fin.natAdd f_1 k)
    rw [show (V (idx m) *ᵥ z, dotProduct (s (idx m)) z) = z' m from hidx_eq m]; exact hz'm
  rw [hpq, ← hw_comb]
  exact (convex_convexHull ℝ _).sum_mem (fun m _ ↦ le_of_lt (hw_pos m)) hw_sum
    (fun m _ ↦ subset_convexHull ℝ _ (hm_act m))

/-- Under $E z \le 0$, $M_z(v_i(z)) = s_i^\top z$. -/
theorem PolyhedralEpigraphTemplate.pwaCLF_vertex_eq {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (i : Fin v) :
    pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) = ((dotProduct (T.s i) z : ℝ) : EReal) := by
  have hdom := T.vertex_mem_domain hz i
  refine le_antisymm hdom.2 ?_
  obtain ⟨k, hk⟩ := T.vertex_in_facet i
  have hact := T.facetVerts_active z hz k i hk
  have hne : T.h₂ k ≠ 0 := ne_of_lt (T.h₂_neg k)
  have hdiv : dotProduct (T.s i) z =
      (z (Fin.natAdd f_1 k) - (T.G₂ *ᵥ T.vertex z i) k) / T.h₂ k := by
    rw [T.vertex_def]; field_simp [hne]; linarith
  rw [pwaCLF_of_mem hdom.1, EReal.coe_le_coe_iff, hdiv, pwaVal_def]
  exact Finset.le_sup'
    (fun j : Fin f_2 ↦ (z (Fin.natAdd f_1 j) - (T.G₂ *ᵥ T.vertex z i) j) / T.h₂ j)
    (Finset.mem_univ k)

/-- Active-facet Carathéodory representation (`CLF.tex` lines 412–420): every
$x \in \mathrm{dom}(M_z)$ is a convex combination of $n_{\mathrm{x}} + 1$ vertices lying on a
common facet of $M_z$, on which $M_z$ is affine and distinct vertices are facet neighbors. -/
theorem PolyhedralEpigraphTemplate.facet_caratheodory {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    ∃ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) ∧
      (∑ a, θ a • T.vertex z (idx a)) = x ∧
      pwaCLF T.G₁ T.G₂ T.h₂ z x =
        ∑ a, (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) ∧
      ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a) := by
  let y : ℝ := pwaVal T.G₂ T.h₂ z x
  have h_epi : (x, y) ∈ polyhedralEpigraph T.G₁ T.G₂ T.h₂ z := by
    rw [mem_polyhedralEpigraph_iff_pwaCLF_le T.h₂_neg z (x, y), pwaCLF_of_mem hx]
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin f_2 ↦ (z (Fin.natAdd f_1 j) - (T.G₂ *ᵥ x) j) / T.h₂ j)
  have hne : T.h₂ k ≠ 0 := ne_of_lt (T.h₂_neg k)
  have h_act_x : (T.G₂ *ᵥ x) k + T.h₂ k * y = z (Fin.natAdd f_1 k) := by
    change y = _ at hk_eq; rw [hk_eq, mul_div_cancel₀ _ hne]; ring
  have hx_hull : x ∈ convexHull ℝ
      ((fun i : Fin v ↦ T.vertex z i) '' (T.facetVerts k : Set (Fin v))) := by
    have him := Set.mem_image_of_mem (LinearMap.fst ℝ (Fin n_x → ℝ) ℝ)
      (T.lowerFacet_hull z hz k (x, y) h_epi h_act_x)
    rw [LinearMap.image_convexHull] at him
    simpa [Set.image_image, PolyhedralEpigraphTemplate.vertex_def] using him
  obtain ⟨ι, hfin, z', w, hz'_sub, haff, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (𝕜 := ℝ) hx_hull
  have hcard_le : Fintype.card ι ≤ n_x + 1 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z')) ≤ Module.finrank ℝ (Fin n_x → ℝ) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Fin n_x → ℝ) = n_x := by simp
    omega
  have hι_ne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hw_sum
  choose g hg_mem hg_eq using (fun m : ι ↦ hz'_sub ⟨m, rfl⟩ :
    ∀ m : ι, ∃ i ∈ T.facetVerts k, T.vertex z i = z' m)
  let e_fin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m₀ : ι := Classical.arbitrary ι
  let idx : Fin (n_x + 1) → Fin v := fun a ↦
    if ha : (a : ℕ) < Fintype.card ι then g (e_fin.symm ⟨a.1, ha⟩) else g m₀
  let θ : Fin (n_x + 1) → ℝ := fun a ↦
    if ha : (a : ℕ) < Fintype.card ι then w (e_fin.symm ⟨a.1, ha⟩) else 0
  have hθ_nonneg : ∀ a : Fin (n_x + 1), 0 ≤ θ a := fun a ↦ by
    dsimp [θ]; split_ifs; exacts [le_of_lt (hw_pos _), le_rfl]
  let active : Finset (Fin (n_x + 1)) :=
    Finset.univ.filter (fun a : Fin (n_x + 1) ↦ (a : ℕ) < Fintype.card ι)
  have h_bij_sum : ∀ {M : Type} [AddCommMonoid M] (φ : ι → M) (ψ : Fin (n_x + 1) → M),
      (∀ a : Fin (n_x + 1), (ha : (a : ℕ) < Fintype.card ι) → ψ a = φ (e_fin.symm ⟨a.1, ha⟩)) →
      (∀ a : Fin (n_x + 1), ¬ ((a : ℕ) < Fintype.card ι) → ψ a = 0) →
      ∑ a : Fin (n_x + 1), ψ a = ∑ m : ι, φ m := by
    intro M _ φ ψ h_in h_out
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun a _ ha ↦ by
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact h_out a ha)]
    refine Finset.sum_bij'
      (fun a _ ↦ e_fin.symm ⟨a.1, by have ha' : a ∈ active := ‹_›; simpa [active] using ha'⟩)
      (fun m _ ↦ ⟨(e_fin m).1, lt_of_lt_of_le (e_fin m).isLt hcard_le⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun m _ ↦ by simp [active, (e_fin m).isLt])
      (fun _ _ ↦ by ext; simp) (fun _ _ ↦ by simp)
      (fun a ha ↦ h_in a (by simpa [active] using ha))
  have hθ_sum : ∑ a : Fin (n_x + 1), θ a = 1 := by
    rw [← hw_sum]
    exact h_bij_sum w θ (fun a ha ↦ by dsimp [θ]; split_ifs; rfl)
      (fun a ha ↦ by dsimp [θ]; split_ifs; rfl)
  have hsum_x : ∑ a : Fin (n_x + 1), θ a • T.vertex z (idx a) = x := by
    rw [← hw_comb]
    exact h_bij_sum (fun m ↦ w m • z' m) (fun a ↦ θ a • T.vertex z (idx a))
      (fun a ha ↦ by
        dsimp [θ, idx]; split_ifs
        exact congrArg (w (e_fin.symm ⟨a.1, ha⟩) • ·) (hg_eq _))
      (fun a ha ↦ by dsimp [θ]; split_ifs; simp)
  have h_in_facet : ∀ a : Fin (n_x + 1), idx a ∈ T.facetVerts k := fun a ↦ by
    dsimp [idx]; split_ifs <;> exact hg_mem _
  have haff_M :
      pwaCLF T.G₁ T.G₂ T.h₂ z x =
        ∑ a : Fin (n_x + 1), (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) := by
    refine le_antisymm ?_ ?_
    · rw [← hsum_x]
      exact (pwaCLF_convex T.h₂_neg z).map_sum_le Finset.univ θ
        (fun a ↦ T.vertex z (idx a)) (fun a _ ↦ hθ_nonneg a) hθ_sum
    · have h_rhs_real :
          ∑ a : Fin (n_x + 1), (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) =
            ((∑ a : Fin (n_x + 1), θ a * dotProduct (T.s (idx a)) z : ℝ) : EReal) := by
        have hterm : ∀ a : Fin (n_x + 1),
            (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) =
              ((θ a * dotProduct (T.s (idx a)) z : ℝ) : EReal) := fun a ↦ by
          rw [T.pwaCLF_vertex_eq hz (idx a), ← EReal.coe_mul]
        simp_rw [hterm]
        exact ereal_sum_coe Finset.univ fun a ↦ θ a * dotProduct (T.s (idx a)) z
      have h_lin_eq :
          (T.G₂ *ᵥ x) k + T.h₂ k * (∑ a : Fin (n_x + 1), θ a * dotProduct (T.s (idx a)) z) =
            z (Fin.natAdd f_1 k) := by
        have h_mv : (T.G₂ *ᵥ x) k = ∑ a : Fin (n_x + 1), θ a * (T.G₂ *ᵥ T.vertex z (idx a)) k := by
          rw [← hsum_x, Matrix.mulVec_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [h_mv, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc
          ∑ a : Fin (n_x + 1),
              (θ a * (T.G₂ *ᵥ T.vertex z (idx a)) k + T.h₂ k * (θ a * dotProduct (T.s (idx a)) z))
            = ∑ a : Fin (n_x + 1), θ a *
                ((T.G₂ *ᵥ (T.V (idx a) *ᵥ z)) k + T.h₂ k * dotProduct (T.s (idx a)) z) :=
              Finset.sum_congr rfl fun a _ ↦ by rw [T.vertex_def]; ring
          _ = ∑ a : Fin (n_x + 1), θ a * z (Fin.natAdd f_1 k) :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [T.facetVerts_active z hz k (idx a) (h_in_facet a)]
          _ = z (Fin.natAdd f_1 k) := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      have hy_val : ∑ a : Fin (n_x + 1), θ a * dotProduct (T.s (idx a)) z = y :=
        mul_left_cancel₀ hne (by linarith [h_lin_eq, h_act_x])
      rw [h_rhs_real, hy_val, pwaCLF_of_mem hx]
  exact ⟨idx, θ, mem_unitSimplex_iff.mpr ⟨hθ_nonneg, hθ_sum⟩, hsum_x, haff_M,
    fun a b hab ↦ T.facetVerts_nbr k (idx a) (idx b) (h_in_facet a) (h_in_facet b) hab⟩

/-- Under $E z \le 0$, $\mathrm{dom}(M_z) = \mathrm{cvx}(V_1 z, \ldots, V_{\nv} z)$
(Corollary 1 item 2). -/
theorem PolyhedralEpigraphTemplate.domain_eq_convexHull {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) :
    pwaDomain T.G₁ z = convexHull ℝ (Set.range (T.vertex z)) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨idx, θ, hθ, hsum, _, _⟩ := T.facet_caratheodory hz hx
    obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hθ_nonneg a) hθ_sum
      (fun a _ ↦ subset_convexHull ℝ _ ⟨idx a, rfl⟩)
  · exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact (T.vertex_mem_domain hz i).1)
      (convex_pwaDomain T.G₁ z) hx

/-- Compactness of $\mathrm{dom}(M_z)$ under $E z \le 0$. -/
theorem PolyhedralEpigraphTemplate.isCompact_domain {n_x f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) : IsCompact (pwaDomain T.G₁ z) := by
  rw [T.domain_eq_convexHull hz]; exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

/-- Global minimizer existence for `pwaCLF` on `pwaDomain T.G₁ z` under $E z \le 0$. -/
theorem PolyhedralEpigraphTemplate.pwaCLF_exists_min {n_x f_1 f_2 v e : ℕ}
    [NeZero f_2] [NeZero v]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) :
    ∃ x_min ∈ pwaDomain T.G₁ z,
      ∀ x, pwaCLF T.G₁ T.G₂ T.h₂ z x_min ≤ pwaCLF T.G₁ T.G₂ T.h₂ z x := by
  have hx₀_nt : pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z 0) ≠ ⊤ :=
    (pwaCLF_ne_top_iff T.G₁ T.G₂ T.h₂ z (T.vertex z 0)).mpr (T.vertex_mem_domain hz 0).1
  obtain ⟨x_min, hx_min⟩ := exists_isMinOn_of_lsc_radiallyUnbounded
    (pwaCLF_lowerSemicontinuous T.G₁ T.G₂ T.h₂ z)
    (pwaCLF_radiallyUnbounded T.recession_trivial T.G₂ T.h₂ z) ⟨T.vertex z 0, hx₀_nt⟩
  have hmin_nt : pwaCLF T.G₁ T.G₂ T.h₂ z x_min ≠ ⊤ := fun htop ↦ by
    have hle := hx_min (T.vertex z 0); rw [htop] at hle; exact hx₀_nt (top_le_iff.mp hle)
  exact ⟨x_min, (pwaCLF_ne_top_iff T.G₁ T.G₂ T.h₂ z x_min).mp hmin_nt, hx_min⟩

/-! ### Neighborhood Error Sets and Facet / Star Radii -/

/-- $\ell_\infty$-ball error set $\mathcal{E}_i^\infty(r) = \{\epsilon \mid \|\epsilon\| \le r\}$
matching Assumption 1 and Eq. (18). -/
def linfErrorBall {n_x : ℕ} (r : ℝ) : Set (Fin n_x → ℝ) := {ε | ‖ε‖ ≤ r}

theorem mem_linfErrorBall_iff {n_x : ℕ} {r : ℝ} {ε : Fin n_x → ℝ} :
    ε ∈ linfErrorBall r ↔ ‖ε‖ ≤ r := by
  unfold linfErrorBall; rfl

/-- Minkowski sum $\mathbb{D}_i = \mathcal{E}_i^\infty(r_i) + \mathbb{W}$. -/
def disturbanceInflation {n_x : ℕ} (r : ℝ) (𝕎 : Set (Fin n_x → ℝ)) : Set (Fin n_x → ℝ) :=
  {δ | ∃ ε ∈ linfErrorBall r, ∃ w ∈ 𝕎, δ = ε + w}

theorem mem_disturbanceInflation_iff {n_x : ℕ} {r : ℝ} {𝕎 : Set (Fin n_x → ℝ)}
    {δ : Fin n_x → ℝ} :
    δ ∈ disturbanceInflation r 𝕎 ↔ ∃ ε : Fin n_x → ℝ, ‖ε‖ ≤ r ∧ ∃ w ∈ 𝕎, δ = ε + w := by
  unfold disturbanceInflation linfErrorBall; rfl

/-- Facet-diameter bound for neighborhood $\mathcal{N}_i$ at vertex $i$:
$\max_{a, b \in \{i\} \cup \mathcal{N}_i} \|((V_a - V_b)z, u_a - u_b)\|$. -/
@[expose] noncomputable def facetDiameter {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) : ℝ :=
  Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun a ↦
    Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun b ↦
      ‖(T.vertex z a - T.vertex z b, u a - u b)‖

theorem facetDiameter_def {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    facetDiameter T z u i =
      Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun a ↦
        Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun b ↦
          ‖(T.vertex z a - T.vertex z b, u a - u b)‖ :=
  rfl

/-- Star-radius $\max_{j \in \mathcal{N}_i} \|((V_i - V_j)z, u_i - u_j)\|$ around vertex $i$. -/
noncomputable def starRadius {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) : ℝ :=
  Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun j ↦
    ‖(T.vertex z i - T.vertex z j, u i - u j)‖

theorem starRadius_def {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    starRadius T z u i =
      Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun j ↦
        ‖(T.vertex z i - T.vertex z j, u i - u j)‖ := by
  unfold starRadius; rfl

theorem facetDiameter_le_two_mul_starRadius {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    facetDiameter T z u i ≤ 2 * starRadius T z u i := by
  unfold facetDiameter; rw [Finset.sup'_le_iff]; intro a ha; rw [Finset.sup'_le_iff]; intro b hb
  have htri :
      ‖(T.vertex z a - T.vertex z b, u a - u b)‖ ≤
        ‖(T.vertex z i - T.vertex z a, u i - u a)‖ +
          ‖(T.vertex z i - T.vertex z b, u i - u b)‖ := by
    have heq : (T.vertex z a - T.vertex z b, u a - u b) =
        (T.vertex z i - T.vertex z b, u i - u b) -
          (T.vertex z i - T.vertex z a, u i - u a) := by ext k <;> simp
    rw [heq]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have ha_le : ‖(T.vertex z i - T.vertex z a, u i - u a)‖ ≤ starRadius T z u i :=
    Finset.le_sup' (fun j ↦ ‖(T.vertex z i - T.vertex z j, u i - u j)‖) ha
  have hb_le : ‖(T.vertex z i - T.vertex z b, u i - u b)‖ ≤ starRadius T z u i :=
    Finset.le_sup' (fun j ↦ ‖(T.vertex z i - T.vertex z j, u i - u j)‖) hb
  linarith

theorem facetDiameter_eq_starRadius_of_one {f_1 f_2 v e : ℕ} [NeZero f_2]
    {n_u : ℕ} (T : PolyhedralEpigraphTemplate 1 f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v)
    (hcard : (insert i (T.facetNbr i)).card ≤ 2) :
    facetDiameter T z u i = starRadius T z u i := by
  apply le_antisymm
  · unfold facetDiameter; rw [Finset.sup'_le_iff]; intro a ha; rw [Finset.sup'_le_iff]; intro b hb
    by_cases hai : a = i
    · subst hai; exact Finset.le_sup' (fun j ↦ ‖(T.vertex z a - T.vertex z j, u a - u j)‖) hb
    · by_cases hbi : b = i
      · subst hbi
        have hsymm : ‖(T.vertex z a - T.vertex z b, u a - u b)‖ =
            ‖(T.vertex z b - T.vertex z a, u b - u a)‖ := by
          rw [← norm_neg]; congr 1; ext k <;> simp
        rw [hsymm]; exact Finset.le_sup' (fun j ↦ ‖(T.vertex z b - T.vertex z j, u b - u j)‖) ha
      · have hab : a = b := by
          by_contra hne
          have hsub : ({i, a, b} : Finset (Fin v)) ⊆ insert i (T.facetNbr i) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> first | exact Finset.mem_insert_self _ _ | assumption
          have h3 : ({i, a, b} : Finset (Fin v)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne]; simp [Ne.symm hai, Ne.symm hbi]
          have := Finset.card_le_card hsub; omega
        subst hab; simp only [sub_self, Prod.norm_mk, norm_zero, max_self]
        rw [show (0 : ℝ) = ‖(T.vertex z i - T.vertex z i, u i - u i)‖ by simp]
        exact Finset.le_sup' (fun j ↦ ‖(T.vertex z i - T.vertex z j, u i - u j)‖)
          (Finset.mem_insert_self i _)
  · unfold facetDiameter starRadius; rw [Finset.sup'_le_iff]; intro j hj
    exact le_trans (Finset.le_sup' (fun b ↦ ‖(T.vertex z i - T.vertex z b, u i - u b)‖) hj)
      (Finset.le_sup' (fun a ↦ Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _)
        fun b ↦ ‖(T.vertex z a - T.vertex z b, u a - u b)‖) (Finset.mem_insert_self i _))

/-- Euclidean ($\ell_2$) star-radius
$\max_{j \in \{i\} \cup \mathcal{N}_i} \|((V_i - V_j) z, u_i - u_j)\|_2$ around vertex $i$. -/
noncomputable def starRadiusL2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) : ℝ :=
  Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun j ↦
    ‖euclidPairEquiv (T.vertex z i - T.vertex z j, u i - u j)‖

theorem starRadiusL2_def {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    starRadiusL2 T z u i =
      Finset.sup' (insert i (T.facetNbr i)) (Finset.insert_nonempty i _) fun j ↦
        ‖euclidPairEquiv (T.vertex z i - T.vertex z j, u i - u j)‖ := by
  unfold starRadiusL2; rfl

theorem starRadiusL2_nonneg {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    0 ≤ starRadiusL2 T z u i :=
  (norm_nonneg _).trans (Finset.le_sup' (fun j ↦
    ‖euclidPairEquiv (T.vertex z i - T.vertex z j, u i - u j)‖) (Finset.mem_insert_self i _))

theorem starRadius_le_starRadiusL2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    starRadius T z u i ≤ starRadiusL2 T z u i := by
  rw [starRadius_def, starRadiusL2_def, Finset.sup'_le_iff]
  intro j hj
  exact (norm_pair_le_norm_euclidPairEquiv _ _).trans
    (Finset.le_sup' (fun k ↦ ‖euclidPairEquiv (T.vertex z i - T.vertex z k, u i - u k)‖) hj)

end Papers.arxiv_2512_11256
