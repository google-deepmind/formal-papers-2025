module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Xi Wang, "$p$-adic alternated Julia
   sets", arXiv:2507.02133, https://arxiv.org/abs/2507.02133v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BungeeSet
public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.Complex.PolynomialFatouJulia
public import Papers.arxiv_2507_02133.PadicAlternated

import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents

/-!
# Complex Julia Sets, Mandelbrot Bulbs, and Complex Alternated Julia Sets

This module formalizes classical complex filled Julia sets, Julia sets, Mandelbrot hyperbolic
components, complex quadratic alternated orbits, alternated filled Julia sets and Julia sets, and
critical-orbit connectivity criteria, proved under standard Lean axioms:

- General complex filled Julia sets $K(F)$ (`complexFilledJuliaSet`) and boundary Julia sets
  $J(F) = \partial K(F)$ (`complexJuliaBoundary`), polynomial bridges for degree $d \ge 2$, escape
  to infinity on $\mathbb{C} \setminus K(P)$, forward stability of $\mathrm{int}(K(P))$ in
  $\mathcal{F}(P)$, connectedness and total-disconnectedness equivalences between $K(P)$ and $J(P)$,
  the quadratic dichotomy, and characterizations of $\mathcal{M}$, $\mathcal{C}_1$, and
  $\mathcal{B}_2$.
- Quadratic alternated sequences and orbits $P_{c_1 c_2}(z_0)$ (`complexAlternatedSeq`,
  `complexAlternatedOrbit`), alternated sets $K_{c_1 c_2}$ (`complexAlternatedFilledJuliaSet`) and
  $J_{c_1 c_2} = \partial K_{c_1 c_2}$ (`complexAlternatedJuliaSet`), even/odd subsequence
  boundedness equivalence, the auxiliary quartic $F(z) = (z^2 + c_1)^2 + c_2$ (`quarticAuxPoly`) and
  orbit $Q_{c_1 c_2}(z_0)$ (`quarticAuxOrbit`), the identities $K_{c_1 c_2} = K(F)$ and
  $J_{c_1 c_2} = \mathcal{J}(F)$, and swapped semiconjugacy $q_{c_1}(K_{c_1 c_2}) = K_{c_2 c_1}$.
- Critical-orbit connectivity criteria for polynomials of degree $d \ge 2$, Cantor Fatou dust
  sufficiency, unicritical equivalence, the cubic counterexample $X^3 - 300 X + 1980$ refuting
  general necessity of escaping critical orbits for total disconnectedness, critical points of
  `quarticAuxPoly c₁ c₂`, and all three connectivity clauses for $J_{c_1 c_2}$.

For the Subsection 3.3 escape-time visualization algorithm, parity counterexample and repaired loop,
and explicit parameter witnesses across all three connectivity regimes, see
`Papers.arxiv_2507_02133.ComplexVisualization`.

## Main declarations

- `complexFilledJuliaSet`, `complexJuliaBoundary`, `complexFilledJuliaSet_eval`,
  `complexJuliaBoundary_eval`, `isConnected_complexFilledJuliaSet_eval_iff_juliaBoundary`,
  `isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary`,
  `isConnected_or_isTotallyDisconnected_quadraticMap`, `mem_mandelbrotSet_iff_isConnected_juliaSet`,
  `mem_mainCardioid_iff_exists_attractingFixedPt`,
  `mem_periodTwoBulb_iff_exists_attractingTwoCycle`.
- `complexAlternatedSeq`, `complexAlternatedOrbit`, `complexAlternatedFilledJuliaSet`,
  `complexAlternatedJuliaSet`, `isBounded_even_complexAlternatedSeq_iff_odd`, `quarticAuxPoly`,
  `quarticAuxOrbit`, `complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly`,
  `complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly`,
  `image_complexAlternatedFilledJuliaSet_swap`.
- `isConnected_complexJuliaBoundary_eval_iff`,
  `isCantorSet_juliaSet_of_forall_criticalPoints_unbounded`,
  `isTotallyDisconnected_juliaSet_unicriticalPoly_iff`,
  `exists_cubic_isTotallyDisconnected_juliaSet_with_bounded_criticalPt`,
  `criticalPoints_quarticAuxPoly`, `isConnected_complexAlternatedJuliaSet_iff`,
  `isTotallyDisconnected_complexAlternatedJuliaSet_of_unbounded`,
  `not_isConnected_complexAlternatedJuliaSet_iff`.

## Source correspondence

Corresponds to Section 2 (lines 320–340) and Subsections 3.1–3.2 (lines 341–426) of Rui-Xi Wang,
*$p$-adic alternated Julia sets*, `arXiv:2507.02133v2` (`Review.tex`):

- Definitions 2.1–2.2 & Section 2 properties (lines 322–339): `complexFilledJuliaSet`,
  `complexJuliaBoundary`, `complexFilledJuliaSet_eval`, `complexJuliaBoundary_eval`,
  `notMem_complexFilledJuliaSet_eval_iff_tendsto_norm_atTop`,
  `mapsTo_eval_interior_complexFilledJuliaSet`,
  `interior_complexFilledJuliaSet_eval_subset_fatouSet`,
  `isConnected_complexFilledJuliaSet_eval_iff_juliaBoundary`,
  `isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary`,
  `isConnected_or_isTotallyDisconnected_quadraticMap`, `mem_mandelbrotSet_iff_isConnected_juliaSet`,
  `mem_mandelbrotSet_iff_isConnected_filledJuliaSet`,
  `notMem_mandelbrotSet_iff_isTotallyDisconnected_juliaSet`,
  `mem_mainCardioid_iff_exists_attractingFixedPt`, `mainCardioid_subset_mandelbrotSet_paper`,
  `isConnected_juliaSet_of_mem_mainCardioid`, `mem_periodTwoBulb_iff_exists_attractingTwoCycle`,
  `mem_mainCardioid_union_periodTwoBulb_iff`, `periodTwoBulb_subset_mandelbrotSet_paper`,
  `isConnected_juliaSet_of_mem_periodTwoBulb`.
- Definitions 3.1–3.2, Proposition 3.3, Definition 3.4 & Theorem 3.5
  (`\label{thm:qua}`, lines 344–400): `complexAlternatedSeq`, `complexAlternatedOrbit`,
  `complexAlternatedFilledJuliaSet`, `complexAlternatedJuliaSet`, `norm_odd_complexAlternatedSeq`,
  `norm_even_complexAlternatedSeq`, `isBounded_odd_of_isBounded_even_complexAlternatedSeq`,
  `isBounded_two_mul_succ_sub_one_of_isBounded_even`,
  `not_isBounded_odd_of_not_isBounded_even_complexAlternatedSeq`,
  `isBounded_even_complexAlternatedSeq_iff_odd`, `quarticAuxPoly`, `quarticAuxOrbit`,
  `quarticAuxOrbit_eq_even_complexAlternatedSeq`,
  `isBounded_complexAlternatedOrbit_of_quarticAuxOrbit`,
  `isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit`,
  `complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly`,
  `complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly`,
  `preimage_complexAlternatedFilledJuliaSet_swap`, `image_complexAlternatedFilledJuliaSet_swap`.
- Theorem 3.6 & Theorem 3.7 (lines 404–425):
  `isConnected_complexJuliaBoundary_eval_iff`,
  `isCantorSet_juliaSet_of_forall_criticalPoints_unbounded`,
  `isTotallyDisconnected_juliaSet_of_forall_criticalPoints_unbounded`,
  `isTotallyDisconnected_juliaSet_unicriticalPoly_iff`, `counterexampleCubicFatouDust`,
  `exists_cubic_isTotallyDisconnected_juliaSet_with_bounded_criticalPt`,
  `derivative_quarticAuxPoly`, `eval_derivative_quarticAuxPoly`, `criticalPoints_quarticAuxPoly`,
  `criticalPoints_quarticAuxPoly_of_sq_eq`, `isConnected_complexAlternatedJuliaSet_iff`,
  `isConnected_complexAlternatedJuliaSet_of_bounded`,
  `isCantorSet_complexAlternatedJuliaSet_of_unbounded`,
  `isTotallyDisconnected_complexAlternatedJuliaSet_of_unbounded`,
  `not_isConnected_complexAlternatedJuliaSet_iff`,
  `not_isConnected_complexAlternatedJuliaSet_of_unbounded`.

## Formalization Notes

1. **Theorem 3.6(2) (`\label{thm:connectivity}`, `arXiv:2507.02133v2`, `Review.tex`, lines
   408–411)**:
   - Statement (2) asserts that for a polynomial $F : \mathbb{C} \to \mathbb{C}$ (degree $d \ge 2$),
     $J(F)$ is totally disconnected *if and only if* all critical orbits of $F$ are unbounded. The
     reverse implication holds for all degree-$d \ge 2$ polynomials
     (`isTotallyDisconnected_juliaSet_of_forall_criticalPoints_unbounded`), and the equivalence
     holds for all unicritical polynomials $a z^d + b$ ($d \ge 2$, $a \ne 0$;
     `isTotallyDisconnected_juliaSet_unicriticalPoly_iff`).
   - For degree $d \ge 3$, the forward implication fails when a critical point is strictly
     preperiodic into a repelling cycle while another escapes: for
     $P(X) = X^3 - 300 X + 1980$ (`counterexampleCubicFatouDust`), $\mathrm{Crit}(P) = \{10, -10\}$
     with $10 \mapsto -20 \mapsto -20$ bounded and $-10$ escaping, yet $J(P) = K(P)$ is a Cantor set
     and totally disconnected
     (`exists_cubic_isTotallyDisconnected_juliaSet_with_bounded_criticalPt`). Theorem 3.7(2) states
     only the valid sufficient direction and is unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_02133

open Bornology Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Planar topological and escape helpers -/

section PrivateHelpers

/-- If a complex polynomial $P$ of degree $d \ge 2$ has nonempty filled-Julia interior, then its
Julia set $\mathcal{J}(P) = \partial K(P)$ contains a nontrivial continuum and is not totally
disconnected. -/
lemma not_isTotallyDisconnected_juliaSet_of_interior_nonempty {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hint : (interior P.filledJuliaSet).Nonempty) :
    ¬ IsTotallyDisconnected (Dynamics.juliaSet P.eval) := by
  intro htd
  obtain ⟨z₀, hz₀⟩ := hint
  set K : Set ℂ := P.filledJuliaSet
  set W : Set ℂ := connectedComponentIn (interior K) z₀
  set L : Set ℂ := closure W
  set H : Set ℂ := TauCeti.filledHull L
  have hW_open : IsOpen W := isOpen_interior.connectedComponentIn
  have hz₀W : z₀ ∈ W := mem_connectedComponentIn hz₀
  have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hz₀
  have hW_sub_int : W ⊆ interior K := connectedComponentIn_subset (interior K) z₀
  have hW_bdd : IsBounded W :=
    (P.isBounded_filledJuliaSet hd).subset (hW_sub_int.trans interior_subset)
  have hL_closed : IsClosed L := isClosed_closure
  have hL_bdd : IsBounded L := hW_bdd.closure
  have hL_conn : IsConnected L := hW_conn.closure
  have hH_closed : IsClosed H := hL_closed.isClosed_filledHull
  have hH_bdd : IsBounded H := TauCeti.isBounded_filledHull.mpr hL_bdd
  have hH_cpt : IsCompact H := Metric.isCompact_of_isClosed_isBounded hH_closed hH_bdd
  have hz₀L : z₀ ∈ L := subset_closure hz₀W
  have hz₀H : z₀ ∈ H := TauCeti.subset_filledHull hz₀L
  have hHc_conn : IsConnected Hᶜ :=
    TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; norm_num) hL_bdd
  have hH_sub_comp : H ⊆ connectedComponentIn H z₀ := fun x hx ↦ by
    by_cases hxL : x ∈ L
    · exact hL_conn.isPreconnected.subset_connectedComponentIn hz₀L TauCeti.subset_filledHull hxL
    · have hxLc : x ∈ Lᶜ := hxL
      set C : Set ℂ := connectedComponentIn Lᶜ x
      have hxC : x ∈ C := mem_connectedComponentIn hxLc
      have hC_bdd : IsBounded C := TauCeti.mem_filledHull_iff.mp hx
      have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hxLc
      have hclC_sub_H : closure C ⊆ H := closure_minimal
        (fun y hy ↦ (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hy).mpr hx) hH_closed
      obtain ⟨y, hy_fr⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxC⟩, fun huniv ↦
        NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hC_bdd)⟩
      have hyL : y ∈ L := by
        simpa using
          TauCeti.frontier_connectedComponentIn_subset_compl hL_closed.isOpen_compl x hy_fr
      have hy_comp : y ∈ connectedComponentIn H z₀ :=
        hL_conn.isPreconnected.subset_connectedComponentIn hz₀L TauCeti.subset_filledHull hyL
      have hx_comp_y : x ∈ connectedComponentIn H y :=
        hC_conn.closure.isPreconnected.subset_connectedComponentIn hy_fr.1 hclC_sub_H
          (subset_closure hxC)
      exact (connectedComponentIn_eq hy_comp) ▸ hx_comp_y
  have hH_conn : IsConnected H :=
    (Subset.antisymm hH_sub_comp (connectedComponentIn_subset H z₀)).symm ▸
      isConnected_connectedComponentIn_iff.mpr hz₀H
  have hfrH_conn : IsConnected (frontier H) :=
    (Complex.isConnected_iff_isConnected_frontier hH_cpt ⟨z₀, hz₀H⟩ hHc_conn).mp hH_conn
  have hW_sub_intH : W ⊆ interior H :=
    interior_maximal (subset_closure.trans TauCeti.subset_filledHull) hW_open
  have hfrH_sub_J : frontier H ⊆ Dynamics.juliaSet P.eval := fun w hw ↦ by
    have hwH : w ∈ H := hH_closed.closure_eq ▸ hw.1
    have hwL : w ∈ L := by_contra fun hw_notL ↦
      hw.2 (interior_maximal sdiff_subset hL_closed.isOpen_filledHull_sdiff ⟨hwH, hw_notL⟩)
    have hw_frW : w ∈ frontier W :=
      ⟨hwL, hW_open.interior_eq.symm ▸ fun hwW ↦ hw.2 (hW_sub_intH hwW)⟩
    have hw_nintK : w ∉ interior K :=
      TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior z₀ hw_frW
    have hwK : w ∈ K :=
      closure_minimal (hW_sub_int.trans interior_subset) (P.isClosed_filledJuliaSet hd) hwL
    rw [P.juliaSet_eval_eq_frontier_filledJuliaSet hd]
    exact ⟨subset_closure hwK, hw_nintK⟩
  have hfr_sub : (frontier H).Subsingleton := fun a ha b hb ↦
    htd (frontier H) hfrH_sub_J hfrH_conn.isPreconnected ha hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀W
  let z₁ : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
  have hz₁H : z₁ ∈ H := TauCeti.subset_filledHull (subset_closure (hball (by
    rw [mem_ball, dist_eq_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)))
  have hdist : r / 2 ≤ diam H := by
    calc r / 2 = dist z₁ z₀ := by
          rw [dist_eq_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ diam H := dist_le_diam_of_mem hH_bdd hz₁H hz₀H
  have hdiam_le : diam H ≤ 0 :=
    (TauCeti.diam_le_diam_frontier hH_bdd).trans (Metric.diam_subsingleton hfr_sub).le
  linarith

end PrivateHelpers

/-! ### Classical complex filled Julia sets, Julia sets, and Mandelbrot bulbs -/

section ClassicalComplexJuliaAndMandelbrot

/-- The filled Julia set $K(F)$ of a self-map $F : \mathbb{C} \to \mathbb{C}$, consisting of all
points $z \in \mathbb{C}$ whose forward orbit $\{F^n(z) \mid n \in \mathbb{N}\}$ is bounded. -/
abbrev complexFilledJuliaSet (F : ℂ → ℂ) : Set ℂ := Dynamics.filledJuliaSet F
/-- Definitional unfolding of `complexFilledJuliaSet`. -/
lemma complexFilledJuliaSet_def (F : ℂ → ℂ) :
    complexFilledJuliaSet F = {z : ℂ | IsBounded (Set.range fun n : ℕ ↦ F^[n] z)} := by rfl
/-- Membership in `complexFilledJuliaSet F` holds iff the forward orbit of $z$ under $F$ is bounded.
-/
lemma mem_complexFilledJuliaSet_iff {F : ℂ → ℂ} {z : ℂ} :
    z ∈ complexFilledJuliaSet F ↔ IsBounded (Set.range fun n : ℕ ↦ F^[n] z) := Iff.rfl

/-- Complete invariance $F^{-1}(K(F)) = K(F)$ of `complexFilledJuliaSet F`. -/
lemma preimage_complexFilledJuliaSet (F : ℂ → ℂ) :
    F ⁻¹' complexFilledJuliaSet F = complexFilledJuliaSet F :=
  Dynamics.preimage_filledJuliaSet_eq F
/-- Forward invariance of `complexFilledJuliaSet F` under $F$. -/
lemma mapsTo_complexFilledJuliaSet (F : ℂ → ℂ) :
    MapsTo F (complexFilledJuliaSet F) (complexFilledJuliaSet F) := fun _ hz ↦ by
  rwa [← mem_preimage, preimage_complexFilledJuliaSet]
/-- For any $P \in \mathbb{C}[X]$, `complexFilledJuliaSet P.eval` equals `P.filledJuliaSet`. -/
lemma complexFilledJuliaSet_eval (P : ℂ[X]) :
    complexFilledJuliaSet P.eval = P.filledJuliaSet :=
  Dynamics.filledJuliaSet_polynomial_eval P
/-- For $q_c(z) = z^2 + c$, `complexFilledJuliaSet` equals
`(Complex.quadraticPoly c).filledJuliaSet`. -/
lemma complexFilledJuliaSet_quadraticMap (c : ℂ) :
    complexFilledJuliaSet (Complex.quadraticMap c) = (Complex.quadraticPoly c).filledJuliaSet := by
  rw [← Complex.eval_quadraticPoly_eq_quadraticMap c, complexFilledJuliaSet_eval]

/-- The boundary Julia set $J(F) := \partial K(F)$ of a self-map $F : \mathbb{C} \to \mathbb{C}$. -/
def complexJuliaBoundary (F : ℂ → ℂ) : Set ℂ := frontier (complexFilledJuliaSet F)
/-- Definitional unfolding of `complexJuliaBoundary`. -/
lemma complexJuliaBoundary_def (F : ℂ → ℂ) :
    complexJuliaBoundary F = frontier (complexFilledJuliaSet F) := by rfl
/-- Membership characterization for `complexJuliaBoundary`. -/
lemma mem_complexJuliaBoundary_iff {F : ℂ → ℂ} {z : ℂ} :
    z ∈ complexJuliaBoundary F ↔ z ∈ frontier (complexFilledJuliaSet F) := Iff.rfl
/-- For any complex polynomial $P$ of degree $d \ge 2$, `complexJuliaBoundary P.eval` coincides with
`Dynamics.juliaSet P.eval`. -/
theorem complexJuliaBoundary_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    complexJuliaBoundary P.eval = Dynamics.juliaSet P.eval := by
  rw [complexJuliaBoundary_def, complexFilledJuliaSet_eval]
  exact (P.juliaSet_eval_eq_frontier_filledJuliaSet hd).symm
/-- For every quadratic map $q_c(z) = z^2 + c$, `complexJuliaBoundary` coincides with
`Dynamics.juliaSet (Complex.quadraticMap c)`. -/
theorem complexJuliaBoundary_quadraticMap (c : ℂ) :
    complexJuliaBoundary (Complex.quadraticMap c) =
      Dynamics.juliaSet (Complex.quadraticMap c) := by
  rw [← Complex.eval_quadraticPoly_eq_quadraticMap c,
    complexJuliaBoundary_eval (by simp [Complex.natDegree_quadraticPoly])]

/-- Escape to infinity outside $K(P)$: for $2 \le P.\mathrm{natDegree}$, $z \notin K(P)$ iff
$\|P^{[n]}(z)\| \to +\infty$. -/
theorem notMem_complexFilledJuliaSet_eval_iff_tendsto_norm_atTop {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) {z : ℂ} :
    z ∉ complexFilledJuliaSet P.eval ↔
      Tendsto (fun n : ℕ ↦ ‖P.eval^[n] z‖) atTop atTop := by
  rw [complexFilledJuliaSet_eval]
  exact P.mem_escapingSet_iff_tendsto_norm_atTop hd
/-- Forward invariance of $\mathrm{int}(K(P))$ under a nonconstant polynomial $P \in \mathbb{C}[X]$.
-/
theorem mapsTo_eval_interior_complexFilledJuliaSet {P : ℂ[X]} (hd : 1 ≤ P.natDegree) :
    MapsTo P.eval (interior (complexFilledJuliaSet P.eval))
      (interior (complexFilledJuliaSet P.eval)) := fun z hz ↦ by
  refine interior_maximal ?_ (P.isOpenMap_eval hd _ isOpen_interior) (mem_image_of_mem P.eval hz)
  rintro _ ⟨w, hw, rfl⟩
  exact mapsTo_complexFilledJuliaSet P.eval (interior_subset hw)
/-- For $2 \le P.\mathrm{natDegree}$, $\mathrm{int}(K(P)) \subseteq \mathcal{F}(P)$ whereas no point
of `complexJuliaBoundary P.eval` lies in $\mathcal{F}(P)$. -/
theorem interior_complexFilledJuliaSet_eval_subset_fatouSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    interior (complexFilledJuliaSet P.eval) ⊆ Dynamics.fatouSet P.eval ∧
      ∀ z ∈ complexJuliaBoundary P.eval, z ∉ Dynamics.fatouSet P.eval := by
  rw [complexFilledJuliaSet_eval, complexJuliaBoundary_eval hd, P.fatouSet_eval_eq hd]
  exact ⟨subset_union_left, fun z hz hfatou ↦
    (Dynamics.mem_juliaSet_iff.mp hz) (P.fatouSet_eval_eq hd ▸ hfatou)⟩

/-- Connectedness equivalence between $K(P)$ and $J(P)$ for complex polynomials of degree $d \ge 2$.
-/
theorem isConnected_complexFilledJuliaSet_eval_iff_juliaBoundary {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) :
    IsConnected (complexFilledJuliaSet P.eval) ↔ IsConnected (complexJuliaBoundary P.eval) := by
  rw [complexFilledJuliaSet_eval, complexJuliaBoundary_eval hd]
  exact P.isConnected_filledJuliaSet_iff_isConnected_juliaSet hd
/-- Total-disconnectedness equivalence between $K(P)$ and $J(P)$ for complex polynomials of degree
$d \ge 2$. -/
theorem isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) :
    IsTotallyDisconnected (complexFilledJuliaSet P.eval) ↔
      IsTotallyDisconnected (complexJuliaBoundary P.eval) := by
  rw [complexFilledJuliaSet_eval, complexJuliaBoundary_eval hd]
  refine ⟨fun htd ↦ P.juliaSet_eval_eq_filledJuliaSet_of_isTotallyDisconnected hd htd ▸ htd,
    fun htd ↦ ?_⟩
  have hint_empty : interior P.filledJuliaSet = ∅ := by_contra fun hne ↦
    not_isTotallyDisconnected_juliaSet_of_interior_nonempty hd (nonempty_iff_ne_empty.mpr hne) htd
  have hK_eq_J : P.filledJuliaSet = Dynamics.juliaSet P.eval := by
    rw [P.juliaSet_eval_eq_frontier_filledJuliaSet hd, frontier,
      (P.isClosed_filledJuliaSet hd).closure_eq, hint_empty, sdiff_empty]
  rwa [hK_eq_J]

private lemma not_zero_mem_filledJuliaSet_unicritical_of_isTotallyDisconnected {d : ℕ}
    (hd : 2 ≤ d) {a b : ℂ} (ha : a ≠ 0)
    (htd : IsTotallyDisconnected (Dynamics.juliaSet (Complex.unicriticalPoly d a b).eval)) :
    (0 : ℂ) ∉ (Complex.unicriticalPoly d a b).filledJuliaSet := fun h0K ↦ by
  have hP2 : 2 ≤ (Complex.unicriticalPoly d a b).natDegree := by
    rw [Complex.natDegree_unicriticalPoly ha]; exact hd
  have hconnK : IsConnected (Complex.unicriticalPoly d a b).filledJuliaSet :=
    (Complex.isConnected_filledJuliaSet_unicriticalPoly_iff hd ha).mpr h0K
  have htdK : IsTotallyDisconnected (Complex.unicriticalPoly d a b).filledJuliaSet :=
    (isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary hP2).mpr
      (by rwa [complexJuliaBoundary_eval hP2])
  have hsub : (Complex.unicriticalPoly d a b).filledJuliaSet.Subsingleton :=
    fun x hx y hy ↦ htdK _ Subset.rfl hconnK.isPreconnected hx hy
  have h0b : (Complex.unicriticalPoly d a b).eval 0 = b := by
    simp [Complex.unicriticalPoly_def, zero_pow (by omega : d ≠ 0)]
  have hbK : b ∈ (Complex.unicriticalPoly d a b).filledJuliaSet := by
    rw [← complexFilledJuliaSet_eval]
    exact Set.mem_of_eq_of_mem h0b.symm
      (mapsTo_complexFilledJuliaSet (Complex.unicriticalPoly d a b).eval
        (by rwa [complexFilledJuliaSet_eval]))
  have hb0 : b = 0 := hsub hbK h0K
  subst hb0
  have hdeg : 0 < (C a * X ^ (d - 1) - 1 : ℂ[X]).degree := by
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_one, natDegree_C_mul ha, natDegree_X_pow]; omega),
      natDegree_C_mul ha, natDegree_X_pow]
    omega
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg
  have hζ1 : a * ζ ^ (d - 1) = 1 := by
    have h0' : a * ζ ^ (d - 1) - 1 = 0 := by simpa [IsRoot.def] using hζ
    linear_combination h0'
  have hζ_ne : ζ ≠ 0 := fun h0' ↦ by
    rw [h0', zero_pow (by omega : d - 1 ≠ 0), mul_zero] at hζ1; exact zero_ne_one hζ1
  have hζ_fix : Function.IsFixedPt (Complex.unicriticalPoly d a 0).eval ζ := by
    change (Complex.unicriticalPoly d a 0).eval ζ = ζ
    rw [Complex.unicriticalPoly_def]
    simp only [map_zero, add_zero, eval_mul, eval_C, eval_pow, eval_X]
    calc a * ζ ^ d = a * ζ ^ (d - 1) * ζ := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = ζ := by rw [hζ1, one_mul]
  have hζK : ζ ∈ (Complex.unicriticalPoly d a 0).filledJuliaSet :=
    Polynomial.mem_filledJuliaSet_iff.mpr ((isBounded_singleton (x := ζ)).subset
      (by rintro _ ⟨n, rfl⟩; exact mem_singleton_iff.mpr (hζ_fix.iterate n)))
  exact hζ_ne (hsub hζK h0K)

/-- **Quadratic connectivity dichotomy**: for every $c \in \mathbb{C}$, the Julia set and filled
Julia set of $q_c(z) = z^2 + c$ are either both connected or both totally disconnected (and Cantor
sets). -/
theorem isConnected_or_isTotallyDisconnected_quadraticMap (c : ℂ) :
    (IsConnected (Dynamics.juliaSet (Complex.quadraticMap c)) ∧
        IsConnected (Complex.quadraticPoly c).filledJuliaSet) ∨
      (IsTotallyDisconnected (Dynamics.juliaSet (Complex.quadraticMap c)) ∧
        IsTotallyDisconnected (Complex.quadraticPoly c).filledJuliaSet ∧
        Descriptive.IsCantorSet (Dynamics.juliaSet (Complex.quadraticMap c))) := by
  have hu : Complex.quadraticPoly c = Complex.unicriticalPoly 2 1 c := by
    ext k; simp [Complex.quadraticPoly_def, Complex.unicriticalPoly_def]
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  by_cases hc : c ∈ Complex.mandelbrotSet
  · left
    have hK : IsConnected (Complex.quadraticPoly c).filledJuliaSet := by
      rw [hu]
      exact (Complex.isConnected_filledJuliaSet_unicriticalPoly_iff le_rfl one_ne_zero).mpr
        (hu ▸ Complex.mem_mandelbrotSet_iff.mp hc)
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]
    exact ⟨(Polynomial.isConnected_filledJuliaSet_iff_isConnected_juliaSet hd).mp hK, hK⟩
  · right
    have h0 : (0 : ℂ) ∉ (Complex.unicriticalPoly 2 1 c).filledJuliaSet :=
      hu ▸ fun hmem ↦ hc (Complex.mem_mandelbrotSet_iff.mpr hmem)
    have hcantor : Descriptive.IsCantorSet (Dynamics.juliaSet (Complex.quadraticMap c)) := by
      rw [← Complex.eval_quadraticPoly_eq_quadraticMap c, hu]
      exact (Complex.isCantorSet_juliaSet_unicriticalPoly_iff le_rfl one_ne_zero).mpr h0
    have htdJ : IsTotallyDisconnected (Dynamics.juliaSet (Complex.quadraticMap c)) :=
      hcantor.isTotallyDisconnected
    have htdK : IsTotallyDisconnected (Complex.quadraticPoly c).filledJuliaSet :=
      (isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary hd).mpr
        (by rwa [complexJuliaBoundary_eval hd, Complex.eval_quadraticPoly_eq_quadraticMap])
    exact ⟨htdJ, htdK, hcantor⟩

/-- Mandelbrot membership via connectedness of $\mathcal{J}(q_c)$. -/
theorem mem_mandelbrotSet_iff_isConnected_juliaSet (c : ℂ) :
    c ∈ Complex.mandelbrotSet ↔ IsConnected (Dynamics.juliaSet (Complex.quadraticMap c)) := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  rw [Complex.mem_mandelbrotSet_iff, ← Complex.eval_quadraticPoly_eq_quadraticMap c,
    Polynomial.isConnected_juliaSet_iff hd, Complex.criticalPoints_quadraticPoly,
    singleton_subset_iff]
/-- Mandelbrot membership via connectedness of $K(Q_c)$. -/
theorem mem_mandelbrotSet_iff_isConnected_filledJuliaSet (c : ℂ) :
    c ∈ Complex.mandelbrotSet ↔ IsConnected (Complex.quadraticPoly c).filledJuliaSet := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  rw [mem_mandelbrotSet_iff_isConnected_juliaSet, ← Complex.eval_quadraticPoly_eq_quadraticMap c,
    Polynomial.isConnected_filledJuliaSet_iff_isConnected_juliaSet hd]
/-- Complement characterization of $\mathcal{M}$: $c \notin \mathcal{M}$ iff $\mathcal{J}(q_c)$ is
totally disconnected. -/
theorem notMem_mandelbrotSet_iff_isTotallyDisconnected_juliaSet (c : ℂ) :
    c ∉ Complex.mandelbrotSet ↔
      IsTotallyDisconnected (Dynamics.juliaSet (Complex.quadraticMap c)) := by
  have hu : Complex.quadraticPoly c = Complex.unicriticalPoly 2 1 c := by
    ext k; simp [Complex.quadraticPoly_def, Complex.unicriticalPoly_def]
  refine ⟨fun hc ↦ ?_, fun htd hc ↦ ?_⟩
  · rcases isConnected_or_isTotallyDisconnected_quadraticMap c with ⟨hconn, _⟩ | ⟨htd, _, _⟩
    · exact absurd ((mem_mandelbrotSet_iff_isConnected_juliaSet c).mpr hconn) hc
    · exact htd
  · rw [← Complex.eval_quadraticPoly_eq_quadraticMap c, hu] at htd
    exact not_zero_mem_filledJuliaSet_unicritical_of_isTotallyDisconnected le_rfl one_ne_zero htd
      (hu ▸ Complex.mem_mandelbrotSet_iff.mp hc)
/-- Multiplier characterization of `Complex.mainCardioid`: $c \in \mathcal{C}_1$ iff $q_c$ admits a
fixed point $x \in \mathbb{C}$ with $\|(q_c)'(x)\| < 1$. -/
theorem mem_mainCardioid_iff_exists_attractingFixedPt (c : ℂ) :
    c ∈ Complex.mainCardioid ↔
      ∃ x : ℂ, Complex.quadraticMap c x = x ∧ ‖deriv (Complex.quadraticMap c) x‖ < 1 := by
  rw [Complex.mem_mainCardioid_iff_exists_isAttractingFixedPt]
  refine exists_congr fun x ↦ ?_
  rw [Dynamics.isAttractingFixedPt_iff]
  exact ⟨fun ⟨hfix, _, hlt⟩ ↦ ⟨hfix.eq, hlt⟩,
    fun ⟨hfix, hlt⟩ ↦ ⟨hfix, Complex.differentiableAt_quadraticMap c x, hlt⟩⟩
/-- Inclusion of the main cardioid $\mathcal{C}_1$ in the Mandelbrot set $\mathcal{M}$. -/
theorem mainCardioid_subset_mandelbrotSet_paper :
    Complex.mainCardioid ⊆ Complex.mandelbrotSet := Complex.mainCardioid_subset_mandelbrotSet
/-- Every $c \in \mathcal{C}_1$ has connected Julia set and connected filled Julia set. -/
theorem isConnected_juliaSet_of_mem_mainCardioid {c : ℂ} (hc : c ∈ Complex.mainCardioid) :
    IsConnected (Dynamics.juliaSet (Complex.quadraticMap c)) ∧
      IsConnected (Complex.quadraticPoly c).filledJuliaSet :=
  let hm := Complex.mainCardioid_subset_mandelbrotSet hc
  ⟨(mem_mandelbrotSet_iff_isConnected_juliaSet c).mp hm,
    (mem_mandelbrotSet_iff_isConnected_filledJuliaSet c).mp hm⟩
/-- Multiplier characterization of `Complex.periodTwoBulb`: $c \in \mathcal{B}_2$ iff $q_c$ admits a
genuine $2$-cycle ($q_c^{[2]}(x) = x \ne q_c(x)$) with $\|(q_c^{[2]})'(x)\| < 1$. -/
theorem mem_periodTwoBulb_iff_exists_attractingTwoCycle (c : ℂ) :
    c ∈ Complex.periodTwoBulb ↔
      ∃ x : ℂ, (Complex.quadraticMap c)^[2] x = x ∧ Complex.quadraticMap c x ≠ x ∧
        ‖deriv ((Complex.quadraticMap c)^[2]) x‖ < 1 := by
  rw [Complex.mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two]
  refine exists_congr fun x ↦ ?_
  rw [Dynamics.isAttractingPeriodicPt_iff, Dynamics.isAttractingFixedPt_iff]
  exact ⟨fun ⟨⟨_, hper, _, hlt⟩, hnfix⟩ ↦ ⟨hper.eq, hnfix, hlt⟩,
    fun ⟨hper, hnfix, hlt⟩ ↦
      ⟨⟨two_pos, hper, ((Complex.differentiable_quadraticMap c).iterate 2).differentiableAt, hlt⟩,
        hnfix⟩⟩
private lemma deriv_iterate_two_quadraticMap_of_isFixedPt {c x : ℂ}
    (hfix : Function.IsFixedPt (Complex.quadraticMap c) x) :
    deriv ((Complex.quadraticMap c)^[2]) x = (deriv (Complex.quadraticMap c) x) ^ 2 := by
  have h1 : HasDerivAt (Complex.quadraticMap c) (deriv (Complex.quadraticMap c) x) x :=
    (Complex.differentiableAt_quadraticMap c x).hasDerivAt
  have h2 : HasDerivAt (Complex.quadraticMap c) (deriv (Complex.quadraticMap c) x)
      (Complex.quadraticMap c x) := by simpa only [hfix.eq] using h1
  have heq : (Complex.quadraticMap c)^[2] = Complex.quadraticMap c ∘ Complex.quadraticMap c :=
    funext fun _ ↦ rfl
  rw [heq, (h2.comp x h1).deriv, sq]

/-- Formal period-$2$ attracting characterization: $q_c$ admits an attracting periodic point of
period $2$ (including fixed points) iff $c \in \mathcal{C}_1 \cup \mathcal{B}_2$. -/
theorem mem_mainCardioid_union_periodTwoBulb_iff (c : ℂ) :
    c ∈ Complex.mainCardioid ∪ Complex.periodTwoBulb ↔
      ∃ x : ℂ, Dynamics.IsAttractingPeriodicPt (Complex.quadraticMap c) 2 x := by
  constructor
  · rintro (hc1 | hc2)
    · obtain ⟨x, hx⟩ := Complex.mem_mainCardioid_iff_exists_isAttractingFixedPt.mp hc1
      rw [Dynamics.isAttractingFixedPt_iff] at hx
      obtain ⟨hfix, _, hlt⟩ := hx
      refine ⟨x, Dynamics.isAttractingPeriodicPt_iff.mpr ⟨two_pos,
        Dynamics.isAttractingFixedPt_iff.mpr ⟨hfix.iterate 2,
          ((Complex.differentiable_quadraticMap c).iterate 2).differentiableAt, ?_⟩⟩⟩
      rw [deriv_iterate_two_quadraticMap_of_isFixedPt hfix, norm_pow]
      nlinarith [norm_nonneg (deriv (Complex.quadraticMap c) x)]
    · obtain ⟨x, hx, _⟩ := Complex.mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mp hc2
      exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    by_cases hfix : Function.IsFixedPt (Complex.quadraticMap c) x
    · left
      rw [Complex.mem_mainCardioid_iff_exists_isAttractingFixedPt]
      refine ⟨x, Dynamics.isAttractingFixedPt_iff.mpr
        ⟨hfix, Complex.differentiableAt_quadraticMap c x, ?_⟩⟩
      have hlt := hx.2.norm_deriv_lt_one
      rw [deriv_iterate_two_quadraticMap_of_isFixedPt hfix, norm_pow] at hlt
      by_contra hge
      have h1 : 1 ≤ ‖deriv (Complex.quadraticMap c) x‖ := not_lt.mp hge
      nlinarith
    · right
      exact Complex.mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mpr ⟨x, hx, hfix⟩
/-- Inclusion of the period-$2$ bulb $\mathcal{B}_2$ in the Mandelbrot set $\mathcal{M}$. -/
theorem periodTwoBulb_subset_mandelbrotSet_paper :
    Complex.periodTwoBulb ⊆ Complex.mandelbrotSet :=
  Complex.periodTwoBulb_subset_mandelbrotSet
/-- Every $c \in \mathcal{B}_2$ has connected Julia set and connected filled Julia set. -/
theorem isConnected_juliaSet_of_mem_periodTwoBulb {c : ℂ} (hc : c ∈ Complex.periodTwoBulb) :
    IsConnected (Dynamics.juliaSet (Complex.quadraticMap c)) ∧
      IsConnected (Complex.quadraticPoly c).filledJuliaSet :=
  let hm := Complex.periodTwoBulb_subset_mandelbrotSet hc
  ⟨(mem_mandelbrotSet_iff_isConnected_juliaSet c).mp hm,
    (mem_mandelbrotSet_iff_isConnected_filledJuliaSet c).mp hm⟩

end ClassicalComplexJuliaAndMandelbrot

/-! ### Complex alternated orbits, filled Julia sets, boundedness, and auxiliary quartics -/

section ComplexAlternatedFormulation

/-- The complex quadratic alternated sequence $(z_k)_{k \ge 0}$ generated by $F_1(z) = z^2 + c_1$
and $F_2(z) = z^2 + c_2$ from $z_0 \in \mathbb{C}$. -/
def complexAlternatedSeq (c₁ c₂ z₀ : ℂ) : ℕ → ℂ :=
  alternatedSeq (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀
/-- Definitional unfolding of `complexAlternatedSeq`. -/
lemma complexAlternatedSeq_def (c₁ c₂ z₀ : ℂ) :
    complexAlternatedSeq c₁ c₂ z₀ =
      alternatedSeq (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀ := by rfl
/-- Initial term $z_0$ of `complexAlternatedSeq`. -/
@[simp, grind =] lemma complexAlternatedSeq_zero (c₁ c₂ z₀ : ℂ) :
    complexAlternatedSeq c₁ c₂ z₀ 0 = z₀ := by rfl
/-- First iterate $z_1 = z_0^2 + c_1$ of `complexAlternatedSeq`. -/
lemma complexAlternatedSeq_one (c₁ c₂ z₀ : ℂ) :
    complexAlternatedSeq c₁ c₂ z₀ 1 = z₀ ^ 2 + c₁ := by rfl
/-- Second iterate $z_2 = (z_0^2 + c_1)^2 + c_2$ of `complexAlternatedSeq`. -/
lemma complexAlternatedSeq_two (c₁ c₂ z₀ : ℂ) :
    complexAlternatedSeq c₁ c₂ z₀ 2 = (z₀ ^ 2 + c₁) ^ 2 + c₂ := by rfl
/-- Odd-step recurrence $z_{2i+1} = z_{2i}^2 + c_1$ for `complexAlternatedSeq`. -/
lemma complexAlternatedSeq_two_mul_add_one_step (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1) =
      (complexAlternatedSeq c₁ c₂ z₀ (2 * i)) ^ 2 + c₁ :=
  alternatedSeq_two_mul_add_one_step (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀ i
/-- Positive even-step recurrence $z_{2(i+1)} = z_{2i+1}^2 + c_2$ for `complexAlternatedSeq`. -/
lemma complexAlternatedSeq_two_mul_succ_step (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    complexAlternatedSeq c₁ c₂ z₀ (2 * (i + 1)) =
      (complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) ^ 2 + c₂ :=
  alternatedSeq_two_mul_succ_step (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀ i
/-- Odd-step recurrence $w_{2i+1} = w_{2i}^2 + c_2$ for the swapped sequence
`complexAlternatedSeq c₂ c₁ z₀`. -/
lemma complexAlternatedSeq_swap_two_mul_add_one_step (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    complexAlternatedSeq c₂ c₁ z₀ (2 * i + 1) =
      (complexAlternatedSeq c₂ c₁ z₀ (2 * i)) ^ 2 + c₂ :=
  complexAlternatedSeq_two_mul_add_one_step c₂ c₁ z₀ i
/-- Positive even-step recurrence $w_{2(i+1)} = w_{2i+1}^2 + c_1$ for the swapped sequence
`complexAlternatedSeq c₂ c₁ z₀`. -/
lemma complexAlternatedSeq_swap_two_mul_succ_step (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    complexAlternatedSeq c₂ c₁ z₀ (2 * (i + 1)) =
      (complexAlternatedSeq c₂ c₁ z₀ (2 * i + 1)) ^ 2 + c₁ :=
  complexAlternatedSeq_two_mul_succ_step c₂ c₁ z₀ i
/-- Shifting `complexAlternatedSeq c₁ c₂ z₀` by one step yields `complexAlternatedSeq c₂ c₁` from
$z_0^2 + c_1$. -/
lemma complexAlternatedSeq_succ_eq_swap (c₁ c₂ z₀ : ℂ) (k : ℕ) :
    complexAlternatedSeq c₁ c₂ z₀ (k + 1) = complexAlternatedSeq c₂ c₁ (z₀ ^ 2 + c₁) k :=
  alternatedSeq_succ_eq_swap (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀ k
/-- Even symmetry of positive-index iterates: $z_{k+1}(-z_0) = z_{k+1}(z_0)$. -/
lemma complexAlternatedSeq_neg_succ (c₁ c₂ z₀ : ℂ) (k : ℕ) :
    complexAlternatedSeq c₁ c₂ (-z₀) (k + 1) = complexAlternatedSeq c₁ c₂ z₀ (k + 1) := by
  rw [complexAlternatedSeq_succ_eq_swap, neg_sq, complexAlternatedSeq_succ_eq_swap]
/-- Alternating $q_c$ with itself recovers ordinary iteration $(q_c)^k(z_0)$. -/
@[simp] lemma complexAlternatedSeq_self (c z₀ : ℂ) (k : ℕ) :
    complexAlternatedSeq c c z₀ k = (Complex.quadraticMap c)^[k] z₀ :=
  alternatedSeq_self (Complex.quadraticMap c) z₀ k

/-- The complex alternated orbit $P_{c_1 c_2}(z_0)$ of $z_0 \in \mathbb{C}$ under $q_{c_1}$ and
$q_{c_2}$ (with $P_{c_2 c_1}(z_0)$ given by `complexAlternatedOrbit c₂ c₁ z₀`). -/
def complexAlternatedOrbit (c₁ c₂ z₀ : ℂ) : Set ℂ := Set.range (complexAlternatedSeq c₁ c₂ z₀)
/-- Definitional unfolding of `complexAlternatedOrbit`. -/
lemma complexAlternatedOrbit_def (c₁ c₂ z₀ : ℂ) :
    complexAlternatedOrbit c₁ c₂ z₀ = Set.range (complexAlternatedSeq c₁ c₂ z₀) := by rfl
/-- Membership characterization for `complexAlternatedOrbit`. -/
@[simp, grind =] lemma mem_complexAlternatedOrbit_iff {c₁ c₂ z₀ w : ℂ} :
    w ∈ complexAlternatedOrbit c₁ c₂ z₀ ↔ ∃ k : ℕ, complexAlternatedSeq c₁ c₂ z₀ k = w := Iff.rfl
/-- Decomposition of $P_{c_1 c_2}(z_0)$ into even-indexed and odd-indexed subsequences. -/
lemma complexAlternatedOrbit_eq_even_union_odd (c₁ c₂ z₀ : ℂ) :
    complexAlternatedOrbit c₁ c₂ z₀ =
      (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i)) ∪
        (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) :=
  range_alternatedSeq (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀
/-- Decomposition of $P_{c_1 c_2}(z_0)$ into $\{z_0\}$ and $P_{c_2 c_1}(z_0^2 + c_1)$. -/
lemma complexAlternatedOrbit_eq_singleton_union_swap (c₁ c₂ z₀ : ℂ) :
    complexAlternatedOrbit c₁ c₂ z₀ = {z₀} ∪ complexAlternatedOrbit c₂ c₁ (z₀ ^ 2 + c₁) :=
  range_alternatedSeq_eq_singleton_union_swap (Complex.quadraticMap c₁) (Complex.quadraticMap c₂) z₀
/-- When $c_1 = c_2 = c$, `complexAlternatedOrbit c c z₀` is the standard quadratic orbit. -/
@[simp] lemma complexAlternatedOrbit_self (c z₀ : ℂ) :
    complexAlternatedOrbit c c z₀ = Set.range (fun k : ℕ ↦ (Complex.quadraticMap c)^[k] z₀) := by
  ext w; simp

/-- The complex alternated filled Julia set $K_{c_1 c_2} := \{z_0 \mid P_{c_1 c_2}(z_0) \text{ is
bounded}\}$. -/
def complexAlternatedFilledJuliaSet (c₁ c₂ : ℂ) : Set ℂ :=
  {z₀ : ℂ | IsBounded (complexAlternatedOrbit c₁ c₂ z₀)}
/-- Definitional unfolding of `complexAlternatedFilledJuliaSet`. -/
lemma complexAlternatedFilledJuliaSet_def (c₁ c₂ : ℂ) :
    complexAlternatedFilledJuliaSet c₁ c₂ =
      {z₀ : ℂ | IsBounded (complexAlternatedOrbit c₁ c₂ z₀)} := by rfl
/-- Membership characterization for `complexAlternatedFilledJuliaSet`. -/
@[simp, grind =] lemma mem_complexAlternatedFilledJuliaSet_iff {c₁ c₂ z₀ : ℂ} :
    z₀ ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔
      IsBounded (complexAlternatedOrbit c₁ c₂ z₀) := Iff.rfl
/-- The complex alternated Julia set $J_{c_1 c_2} := \partial K_{c_1 c_2}$. -/
def complexAlternatedJuliaSet (c₁ c₂ : ℂ) : Set ℂ :=
  frontier (complexAlternatedFilledJuliaSet c₁ c₂)
/-- Definitional unfolding of `complexAlternatedJuliaSet`. -/
lemma complexAlternatedJuliaSet_def (c₁ c₂ : ℂ) :
    complexAlternatedJuliaSet c₁ c₂ = frontier (complexAlternatedFilledJuliaSet c₁ c₂) := by rfl
/-- Membership characterization for `complexAlternatedJuliaSet`. -/
lemma mem_complexAlternatedJuliaSet_iff {c₁ c₂ z₀ : ℂ} :
    z₀ ∈ complexAlternatedJuliaSet c₁ c₂ ↔
      z₀ ∈ frontier (complexAlternatedFilledJuliaSet c₁ c₂) := Iff.rfl

/-- Norm identity $\|z_{2i+1}\| = \sqrt{\|z_{2(i+1)} - c_2\|}$ along `complexAlternatedSeq`. -/
lemma norm_odd_complexAlternatedSeq (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    ‖complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)‖ =
      Real.sqrt ‖complexAlternatedSeq c₁ c₂ z₀ (2 * (i + 1)) - c₂‖ := by
  rw [complexAlternatedSeq_two_mul_succ_step, add_sub_cancel_right, norm_pow,
    Real.sqrt_sq (norm_nonneg _)]
/-- Norm identity $\|z_{2i}\| = \sqrt{\|z_{2i+1} - c_1\|}$ along `complexAlternatedSeq`. -/
lemma norm_even_complexAlternatedSeq (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    ‖complexAlternatedSeq c₁ c₂ z₀ (2 * i)‖ =
      Real.sqrt ‖complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1) - c₁‖ := by
  rw [complexAlternatedSeq_two_mul_add_one_step, add_sub_cancel_right, norm_pow,
    Real.sqrt_sq (norm_nonneg _)]
/-- **Alternated subsequence boundedness**: if $(z_{2i})_{i \ge 0}$ is bounded, then
$(z_{2i+1})_{i \ge 0}$ is bounded. -/
theorem isBounded_odd_of_isBounded_even_complexAlternatedSeq {c₁ c₂ z₀ : ℂ}
    (heven : IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i))) :
    IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp heven
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (|M| + ‖c₂‖), ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [norm_odd_complexAlternatedSeq]
  refine Real.sqrt_le_sqrt ?_
  have hle : ‖complexAlternatedSeq c₁ c₂ z₀ (2 * (i + 1))‖ ≤ |M| :=
    (hM _ ⟨i + 1, rfl⟩).trans (le_abs_self M)
  linarith [norm_sub_le (complexAlternatedSeq c₁ c₂ z₀ (2 * (i + 1))) c₂]
/-- Shifted $2i - 1$ indexing ($i \ge 1$) of even-to-odd boundedness for `complexAlternatedSeq`. -/
theorem isBounded_two_mul_succ_sub_one_of_isBounded_even {c₁ c₂ z₀ : ℂ}
    (heven : IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i))) :
    IsBounded (Set.range fun j : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * (j + 1) - 1)) := by
  have heq : (fun j : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * (j + 1) - 1)) =
      fun j : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * j + 1) :=
    funext fun j ↦ congrArg (complexAlternatedSeq c₁ c₂ z₀) (by omega)
  exact heq ▸ isBounded_odd_of_isBounded_even_complexAlternatedSeq heven
/-- **Alternated subsequence unboundedness**: if $(z_{2i})_{i \ge 0}$ is unbounded, then
$(z_{2i+1})_{i \ge 0}$ is unbounded. -/
theorem not_isBounded_odd_of_not_isBounded_even_complexAlternatedSeq {c₁ c₂ z₀ : ℂ}
    (hunbdd : ¬ IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i))) :
    ¬ IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) := fun hodd ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hodd
  refine hunbdd (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (|M| + ‖c₁‖), ?_⟩)
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [norm_even_complexAlternatedSeq]
  refine Real.sqrt_le_sqrt ?_
  have hle : ‖complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)‖ ≤ |M| :=
    (hM _ ⟨i, rfl⟩).trans (le_abs_self M)
  linarith [norm_sub_le (complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) c₁]
/-- Equivalence between boundedness of the even-indexed subsequence and boundedness of the
odd-indexed subsequence of `complexAlternatedSeq c₁ c₂ z₀`. -/
theorem isBounded_even_complexAlternatedSeq_iff_odd (c₁ c₂ z₀ : ℂ) :
    IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i)) ↔
      IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) :=
  ⟨isBounded_odd_of_isBounded_even_complexAlternatedSeq,
    not_imp_not.mp not_isBounded_odd_of_not_isBounded_even_complexAlternatedSeq⟩
/-- Even-subsequence membership criterion for `complexAlternatedFilledJuliaSet`. -/
theorem mem_complexAlternatedFilledJuliaSet_iff_even {c₁ c₂ z₀ : ℂ} :
    z₀ ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔
      IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i)) := by
  rw [mem_complexAlternatedFilledJuliaSet_iff, complexAlternatedOrbit_eq_even_union_odd,
    isBounded_union]
  exact ⟨And.left, fun he ↦ ⟨he, isBounded_odd_of_isBounded_even_complexAlternatedSeq he⟩⟩
/-- Odd-subsequence membership criterion for `complexAlternatedFilledJuliaSet`. -/
theorem mem_complexAlternatedFilledJuliaSet_iff_odd {c₁ c₂ z₀ : ℂ} :
    z₀ ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔
      IsBounded (Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i + 1)) :=
  mem_complexAlternatedFilledJuliaSet_iff_even.trans
    (isBounded_even_complexAlternatedSeq_iff_odd c₁ c₂ z₀)

/-- Auxiliary quartic polynomial $F_{c_1, c_2}(X) := Q_{c_2}(Q_{c_1}(X)) = (X^2 + c_1)^2 + c_2$. -/
def quarticAuxPoly (c₁ c₂ : ℂ) : ℂ[X] :=
  (Complex.quadraticPoly c₂).comp (Complex.quadraticPoly c₁)
/-- Definitional unfolding of `quarticAuxPoly`. -/
lemma quarticAuxPoly_def (c₁ c₂ : ℂ) :
    quarticAuxPoly c₁ c₂ = (Complex.quadraticPoly c₂).comp (Complex.quadraticPoly c₁) := by rfl
/-- Explicit polynomial formula `(X ^ 2 + C c₁) ^ 2 + C c₂` for `quarticAuxPoly c₁ c₂`. -/
lemma quarticAuxPoly_eq (c₁ c₂ : ℂ) :
    quarticAuxPoly c₁ c₂ = (X ^ 2 + C c₁) ^ 2 + C c₂ := by
  simp [quarticAuxPoly_def, Complex.quadraticPoly_def]
/-- Expanded monomial form $X^4 + 2 c_1 X^2 + (c_1^2 + c_2)$ of `quarticAuxPoly c₁ c₂`. -/
lemma quarticAuxPoly_expanded (c₁ c₂ : ℂ) :
    quarticAuxPoly c₁ c₂ = X ^ 4 + C (2 * c₁) * X ^ 2 + C (c₁ ^ 2 + c₂) := by
  rw [quarticAuxPoly_eq]; apply Polynomial.funext; intro z; simp; ring
/-- Pointwise evaluation `(quarticAuxPoly c₁ c₂).eval z = (z ^ 2 + c₁) ^ 2 + c₂`. -/
@[simp, grind =] lemma eval_quarticAuxPoly (c₁ c₂ z : ℂ) :
    (quarticAuxPoly c₁ c₂).eval z = (z ^ 2 + c₁) ^ 2 + c₂ := by simp [quarticAuxPoly_eq]
/-- Composition identity `(quarticAuxPoly c₁ c₂).eval = q_{c_2} ∘ q_{c_1}`. -/
lemma eval_quarticAuxPoly_eq_comp (c₁ c₂ : ℂ) :
    (quarticAuxPoly c₁ c₂).eval = Complex.quadraticMap c₂ ∘ Complex.quadraticMap c₁ := by
  ext z; simp [Complex.quadraticMap_def]
/-- Even parity $F(-z) = F(z)$ of `quarticAuxPoly c₁ c₂`. -/
lemma eval_quarticAuxPoly_neg (c₁ c₂ z : ℂ) :
    (quarticAuxPoly c₁ c₂).eval (-z) = (quarticAuxPoly c₁ c₂).eval z := by simp
/-- Every `quarticAuxPoly c₁ c₂` is monic. -/
lemma monic_quarticAuxPoly (c₁ c₂ : ℂ) : (quarticAuxPoly c₁ c₂).Monic :=
  (Complex.monic_quadraticPoly c₂).comp (Complex.monic_quadraticPoly c₁)
    (by simp [Complex.natDegree_quadraticPoly])
/-- Every `quarticAuxPoly c₁ c₂` has natural degree $4$. -/
@[simp, grind =] lemma natDegree_quarticAuxPoly (c₁ c₂ : ℂ) :
    (quarticAuxPoly c₁ c₂).natDegree = 4 := by
  rw [quarticAuxPoly_def, natDegree_comp, Complex.natDegree_quadraticPoly,
    Complex.natDegree_quadraticPoly]
/-- Every `quarticAuxPoly c₁ c₂` has leading coefficient $1$. -/
@[simp] lemma leadingCoeff_quarticAuxPoly (c₁ c₂ : ℂ) :
    (quarticAuxPoly c₁ c₂).leadingCoeff = 1 :=
  (monic_quarticAuxPoly c₁ c₂).leadingCoeff

/-- Quartic auxiliary orbit $Q_{c_1 c_2}(z_0) := \{F_{c_1, c_2}^i(z_0) \mid i \in \mathbb{N}\}$. -/
def quarticAuxOrbit (c₁ c₂ z₀ : ℂ) : Set ℂ :=
  Set.range fun i : ℕ ↦ (quarticAuxPoly c₁ c₂).eval^[i] z₀
/-- Definitional unfolding of `quarticAuxOrbit`. -/
lemma quarticAuxOrbit_def (c₁ c₂ z₀ : ℂ) :
    quarticAuxOrbit c₁ c₂ z₀ = Set.range fun i : ℕ ↦ (quarticAuxPoly c₁ c₂).eval^[i] z₀ := by rfl
/-- Membership characterization for `quarticAuxOrbit`. -/
@[simp, grind =] lemma mem_quarticAuxOrbit_iff {c₁ c₂ z₀ w : ℂ} :
    w ∈ quarticAuxOrbit c₁ c₂ z₀ ↔ ∃ i : ℕ, (quarticAuxPoly c₁ c₂).eval^[i] z₀ = w := Iff.rfl
/-- Even-indexed terms of `complexAlternatedSeq c₁ c₂ z₀` equal iterates of `quarticAuxPoly c₁ c₂`.
-/
@[simp, grind =] lemma complexAlternatedSeq_two_mul (c₁ c₂ z₀ : ℂ) (i : ℕ) :
    complexAlternatedSeq c₁ c₂ z₀ (2 * i) = (quarticAuxPoly c₁ c₂).eval^[i] z₀ := by
  rw [complexAlternatedSeq_def, alternatedSeq_two_mul, eval_quarticAuxPoly_eq_comp]
/-- $Q_{c_1 c_2}(z_0)$ equals the even-indexed subsequence of $P_{c_1 c_2}(z_0)$. -/
theorem quarticAuxOrbit_eq_even_complexAlternatedSeq (c₁ c₂ z₀ : ℂ) :
    quarticAuxOrbit c₁ c₂ z₀ =
      Set.range fun i : ℕ ↦ complexAlternatedSeq c₁ c₂ z₀ (2 * i) := by ext w; simp
/-- Boundedness of $Q_{c_1 c_2}(z_0)$ implies boundedness of $P_{c_1 c_2}(z_0)$. -/
theorem isBounded_complexAlternatedOrbit_of_quarticAuxOrbit {c₁ c₂ z₀ : ℂ}
    (hQ : IsBounded (quarticAuxOrbit c₁ c₂ z₀)) :
    IsBounded (complexAlternatedOrbit c₁ c₂ z₀) := by
  rw [quarticAuxOrbit_eq_even_complexAlternatedSeq] at hQ
  exact mem_complexAlternatedFilledJuliaSet_iff_even.mpr hQ
/-- Equivalence between boundedness of $Q_{c_1 c_2}(z_0)$ and boundedness of $P_{c_1 c_2}(z_0)$. -/
theorem isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit (c₁ c₂ z₀ : ℂ) :
    IsBounded (quarticAuxOrbit c₁ c₂ z₀) ↔ IsBounded (complexAlternatedOrbit c₁ c₂ z₀) := by
  rw [quarticAuxOrbit_eq_even_complexAlternatedSeq]
  exact mem_complexAlternatedFilledJuliaSet_iff_even.symm
/-- **Quartic reduction for alternated filled Julia sets**: $K_{c_1 c_2} =
K((z^2 + c_1)^2 + c_2)$. -/
theorem complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly (c₁ c₂ : ℂ) :
    complexAlternatedFilledJuliaSet c₁ c₂ = (quarticAuxPoly c₁ c₂).filledJuliaSet := by
  ext z₀
  rw [mem_complexAlternatedFilledJuliaSet_iff, Polynomial.mem_filledJuliaSet_iff,
    ← quarticAuxOrbit_def, isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit]
/-- Map-level formulation of $K_{c_1 c_2} = K(F)$ via `complexFilledJuliaSet`. -/
theorem complexAlternatedFilledJuliaSet_eq_complexFilledJuliaSet_quarticAuxPoly (c₁ c₂ : ℂ) :
    complexAlternatedFilledJuliaSet c₁ c₂ =
      complexFilledJuliaSet (quarticAuxPoly c₁ c₂).eval := by
  rw [complexFilledJuliaSet_eval]
  exact complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly c₁ c₂
/-- **Quartic reduction for alternated Julia sets**: $J_{c_1 c_2} =
\mathcal{J}((z^2 + c_1)^2 + c_2)$. -/
theorem complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly (c₁ c₂ : ℂ) :
    complexAlternatedJuliaSet c₁ c₂ = Dynamics.juliaSet (quarticAuxPoly c₁ c₂).eval := by
  rw [complexAlternatedJuliaSet_def,
    complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
    ← (quarticAuxPoly c₁ c₂).juliaSet_eval_eq_frontier_filledJuliaSet
      (by simp [natDegree_quarticAuxPoly])]
/-- When $c_1 = c_2 = c$, $K_{c c}$ coincides with $(Q_c).\mathrm{filledJuliaSet}$. -/
@[simp] theorem complexAlternatedFilledJuliaSet_self (c : ℂ) :
    complexAlternatedFilledJuliaSet c c = (Complex.quadraticPoly c).filledJuliaSet := by
  rw [complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
    quarticAuxPoly_def, ← Polynomial.polyIterate_two,
    (Complex.quadraticPoly c).filledJuliaSet_polyIterate (by decide)]

/-- When $c_1 = c_2 = c$, $J_{c c}$ coincides with $\mathcal{J}(q_c)$. -/
@[simp] theorem complexAlternatedJuliaSet_self (c : ℂ) :
    complexAlternatedJuliaSet c c = Dynamics.juliaSet (Complex.quadraticMap c) := by
  rw [complexAlternatedJuliaSet_def, complexAlternatedFilledJuliaSet_self,
    ← Complex.eval_quadraticPoly_eq_quadraticMap c,
    (Complex.quadraticPoly c).juliaSet_eval_eq_frontier_filledJuliaSet (by simp)]

/-- Every complex alternated filled Julia set $K_{c_1 c_2}$ is compact and nonempty. -/
theorem isCompact_and_nonempty_complexAlternatedFilledJuliaSet (c₁ c₂ : ℂ) :
    IsCompact (complexAlternatedFilledJuliaSet c₁ c₂) ∧
      (complexAlternatedFilledJuliaSet c₁ c₂).Nonempty := by
  rw [complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly]
  have hd : 2 ≤ (quarticAuxPoly c₁ c₂).natDegree := by simp
  exact ⟨(quarticAuxPoly c₁ c₂).isCompact_filledJuliaSet hd,
    (quarticAuxPoly c₁ c₂).filledJuliaSet_nonempty hd⟩
/-- Every complex alternated Julia set $J_{c_1 c_2}$ is compact and nonempty. -/
theorem isCompact_and_nonempty_complexAlternatedJuliaSet (c₁ c₂ : ℂ) :
    IsCompact (complexAlternatedJuliaSet c₁ c₂) ∧
      (complexAlternatedJuliaSet c₁ c₂).Nonempty := by
  rw [complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly]
  have hd : 2 ≤ (quarticAuxPoly c₁ c₂).natDegree := by simp
  exact ⟨(quarticAuxPoly c₁ c₂).isCompact_juliaSet_eval hd,
    (quarticAuxPoly c₁ c₂).juliaSet_eval_nonempty hd⟩
/-- Connectedness equivalence between $K_{c_1 c_2}$ and $J_{c_1 c_2}$. -/
theorem isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet (c₁ c₂ : ℂ) :
    IsConnected (complexAlternatedFilledJuliaSet c₁ c₂) ↔
      IsConnected (complexAlternatedJuliaSet c₁ c₂) := by
  rw [complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
    complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly]
  exact (quarticAuxPoly c₁ c₂).isConnected_filledJuliaSet_iff_isConnected_juliaSet (by simp)
/-- Total-disconnectedness equivalence between $K_{c_1 c_2}$ and $J_{c_1 c_2}$. -/
theorem isTotallyDisconnected_complexAlternatedFilledJuliaSet_iff_juliaSet (c₁ c₂ : ℂ) :
    IsTotallyDisconnected (complexAlternatedFilledJuliaSet c₁ c₂) ↔
      IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂) := by
  have hd : 2 ≤ (quarticAuxPoly c₁ c₂).natDegree := by simp
  rw [complexAlternatedFilledJuliaSet_eq_complexFilledJuliaSet_quarticAuxPoly,
    complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly, ← complexJuliaBoundary_eval hd]
  exact isTotallyDisconnected_complexFilledJuliaSet_eval_iff_juliaBoundary hd
/-- Boundedness of $P_{c_1 c_2}(-z_0)$ is equivalent to boundedness of $P_{c_1 c_2}(z_0)$. -/
theorem isBounded_complexAlternatedOrbit_neg_iff (c₁ c₂ z₀ : ℂ) :
    IsBounded (complexAlternatedOrbit c₁ c₂ (-z₀)) ↔
      IsBounded (complexAlternatedOrbit c₁ c₂ z₀) := by
  rw [complexAlternatedOrbit_eq_singleton_union_swap c₁ c₂ (-z₀), neg_sq,
    complexAlternatedOrbit_eq_singleton_union_swap c₁ c₂ z₀, isBounded_union, isBounded_union]
  simp [isBounded_singleton]
/-- Origin-reflection symmetry of $K_{c_1 c_2}$: $-z \in K_{c_1 c_2} \iff z \in K_{c_1 c_2}$. -/
theorem neg_mem_complexAlternatedFilledJuliaSet_iff {c₁ c₂ z : ℂ} :
    -z ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔ z ∈ complexAlternatedFilledJuliaSet c₁ c₂ :=
  isBounded_complexAlternatedOrbit_neg_iff c₁ c₂ z
/-- Swapped-order pullback identity: $q_{c_1}^{-1}(K_{c_2 c_1}) = K_{c_1 c_2}$. -/
theorem preimage_complexAlternatedFilledJuliaSet_swap (c₁ c₂ : ℂ) :
    Complex.quadraticMap c₁ ⁻¹' complexAlternatedFilledJuliaSet c₂ c₁ =
      complexAlternatedFilledJuliaSet c₁ c₂ := by
  ext z₀
  simp only [mem_preimage, mem_complexAlternatedFilledJuliaSet_iff, Complex.quadraticMap_def]
  rw [complexAlternatedOrbit_eq_singleton_union_swap c₁ c₂ z₀, isBounded_union]
  simp [isBounded_singleton]
/-- Every complex quadratic map $q_c(z) = z^2 + c$ is surjective on $\mathbb{C}$. -/
theorem surjective_quadraticMap (c : ℂ) : Function.Surjective (Complex.quadraticMap c) := fun w ↦ by
  have hdeg : 0 < (X ^ 2 - C (w - c) : ℂ[X]).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_C, natDegree_X_pow]; omega
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have h0 : z ^ 2 - (w - c) = 0 := by simpa [IsRoot.def] using hz
  exact ⟨z, by rw [Complex.quadraticMap_def]; linear_combination h0⟩
/-- Swapped-order pushforward identity: $q_{c_1}(K_{c_1 c_2}) = K_{c_2 c_1}$. -/
theorem image_complexAlternatedFilledJuliaSet_swap (c₁ c₂ : ℂ) :
    Complex.quadraticMap c₁ '' complexAlternatedFilledJuliaSet c₁ c₂ =
      complexAlternatedFilledJuliaSet c₂ c₁ := by
  rw [← preimage_complexAlternatedFilledJuliaSet_swap c₁ c₂,
    (surjective_quadraticMap c₁).image_preimage]
/-- Swapping $(c_1, c_2)$ preserves connectedness of $J_{c_1 c_2}$. -/
theorem isConnected_complexAlternatedJuliaSet_swap_iff (c₁ c₂ : ℂ) :
    IsConnected (complexAlternatedJuliaSet c₁ c₂) ↔
      IsConnected (complexAlternatedJuliaSet c₂ c₁) := by
  rw [← isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet,
    ← isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet]
  refine ⟨fun h12 ↦ image_complexAlternatedFilledJuliaSet_swap c₁ c₂ ▸
    h12.image _ (Complex.continuous_quadraticMap c₁).continuousOn,
    fun h21 ↦ image_complexAlternatedFilledJuliaSet_swap c₂ c₁ ▸
      h21.image _ (Complex.continuous_quadraticMap c₂).continuousOn⟩

end ComplexAlternatedFormulation

/-! ### Critical-orbit connectivity criteria and degree-3 Fatou dust counterexample -/

section ConnectivityCriteria

/-- **Polynomial Julia-set connectedness criterion**: for $2 \le P.\mathrm{natDegree}$,
`complexJuliaBoundary P.eval` is connected iff all critical orbits of $P$ are bounded. -/
theorem isConnected_complexJuliaBoundary_eval_iff {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsConnected (complexJuliaBoundary P.eval) ↔
      ∀ c ∈ P.criticalPoints, IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] c) := by
  rw [complexJuliaBoundary_eval hd, P.isConnected_juliaSet_iff hd]; rfl
/-- Normal-family Julia-set form of the critical-orbit connectedness characterization. -/
theorem isConnected_juliaSet_iff_forall_criticalPoints_bounded {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) :
    IsConnected (Dynamics.juliaSet P.eval) ↔ ∀ c ∈ P.criticalPoints, c ∈ P.filledJuliaSet :=
  P.isConnected_juliaSet_iff hd
/-- **Fatou dust sufficiency (Cantor set form)**: for $2 \le P.\mathrm{natDegree}$, if all critical
orbits of $P$ are unbounded, then $\mathcal{J}(P)$ is a Cantor set. -/
theorem isCantorSet_juliaSet_of_forall_criticalPoints_unbounded {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree)
    (hunbdd : ∀ c ∈ P.criticalPoints, ¬ IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] c)) :
    Descriptive.IsCantorSet (Dynamics.juliaSet P.eval) :=
  P.isCantorSet_juliaSet_of_disjoint_criticalPoints hd
    (disjoint_left.mpr fun c hc hcK ↦ hunbdd c hc (Polynomial.mem_filledJuliaSet_iff.mp hcK))
/-- **Fatou dust sufficiency (total-disconnectedness form)**: for $2 \le P.\mathrm{natDegree}$, if
all critical orbits of $P$ are unbounded, then $\mathcal{J}(P)$ is totally disconnected. -/
theorem isTotallyDisconnected_juliaSet_of_forall_criticalPoints_unbounded {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree)
    (hunbdd : ∀ c ∈ P.criticalPoints, ¬ IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] c)) :
    IsTotallyDisconnected (Dynamics.juliaSet P.eval) :=
  (isCantorSet_juliaSet_of_forall_criticalPoints_unbounded hd hunbdd).isTotallyDisconnected
/-- **Unicritical total-disconnectedness equivalence**: for $P(z) = a z^d + b$ ($d \ge 2$,
$a \ne 0$), $\mathcal{J}(P)$ is totally disconnected iff every critical orbit of $P$ is unbounded.
-/
theorem isTotallyDisconnected_juliaSet_unicriticalPoly_iff {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) :
    IsTotallyDisconnected (Dynamics.juliaSet (Complex.unicriticalPoly d a b).eval) ↔
      ∀ c ∈ (Complex.unicriticalPoly d a b).criticalPoints,
        ¬ IsBounded (Set.range fun n : ℕ ↦ (Complex.unicriticalPoly d a b).eval^[n] c) := by
  have hP2 : 2 ≤ (Complex.unicriticalPoly d a b).natDegree := by
    rw [Complex.natDegree_unicriticalPoly ha]; exact hd
  refine ⟨fun htd c hc hbdd ↦ ?_,
    isTotallyDisconnected_juliaSet_of_forall_criticalPoints_unbounded hP2⟩
  have hcrit0 : (Complex.unicriticalPoly d a b).criticalPoints = {0} := by
    ext z
    rw [Polynomial.mem_criticalPoints, Complex.unicriticalPoly_def, derivative_add,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_C, add_zero, derivative_X_pow,
      eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero, mul_eq_zero,
      pow_eq_zero_iff (by omega), mem_singleton_iff]
    simp [ha, Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
  have hc0 : c = 0 := mem_singleton_iff.mp (hcrit0 ▸ hc)
  exact not_zero_mem_filledJuliaSet_unicritical_of_isTotallyDisconnected hd ha htd (hc0 ▸ hbdd)

/-- Monic degree-$3$ polynomial $P(X) = X^3 - 300 X + 1980 \in \mathbb{C}[X]$ whose Julia set is a
Cantor set even though $10 \in \mathrm{Crit}(P)$ has bounded orbit $10 \mapsto -20 \mapsto -20$. -/
def counterexampleCubicFatouDust : ℂ[X] := X ^ 3 - C 300 * X + C 1980
/-- **Refutation of general necessity of unbounded critical orbits for total disconnectedness**:
`counterexampleCubicFatouDust` is monic of degree $3$ and has `complexJuliaBoundary` a Cantor set
and totally disconnected, while $10 \in \mathrm{Crit}(P)$ has bounded orbit under iteration. -/
theorem exists_cubic_isTotallyDisconnected_juliaSet_with_bounded_criticalPt :
    counterexampleCubicFatouDust.natDegree = 3 ∧
      counterexampleCubicFatouDust.Monic ∧
      Descriptive.IsCantorSet (Dynamics.juliaSet counterexampleCubicFatouDust.eval) ∧
      IsTotallyDisconnected (complexJuliaBoundary counterexampleCubicFatouDust.eval) ∧
      counterexampleCubicFatouDust.criticalPoints = {10, -10} ∧
      IsBounded (Set.range fun n : ℕ ↦ counterexampleCubicFatouDust.eval^[n] 10) ∧
      ¬ IsBounded (Set.range fun n : ℕ ↦ counterexampleCubicFatouDust.eval^[n] (-10)) ∧
      ¬ (∀ c ∈ counterexampleCubicFatouDust.criticalPoints,
          ¬ IsBounded (Set.range fun n : ℕ ↦ counterexampleCubicFatouDust.eval^[n] c)) := by
  have hdeg : counterexampleCubicFatouDust.natDegree = 3 := by
    dsimp [counterexampleCubicFatouDust]; compute_degree!
  have hmonic : counterexampleCubicFatouDust.Monic := by
    rw [Monic.def, leadingCoeff, hdeg]; dsimp [counterexampleCubicFatouDust]; simp [coeff_X_pow]
  obtain ⟨hcantor, htd, hcrit, h10, hneg10⟩ :=
    Polynomial.isCantorSet_juliaSet_X_cube_sub_three_hundred_X_add_1980
  change Descriptive.IsCantorSet (Dynamics.juliaSet counterexampleCubicFatouDust.eval) at hcantor
  change IsTotallyDisconnected (Dynamics.juliaSet counterexampleCubicFatouDust.eval) at htd
  change counterexampleCubicFatouDust.criticalPoints = {10, -10} at hcrit
  change (10 : ℂ) ∈ counterexampleCubicFatouDust.filledJuliaSet at h10
  change (-10 : ℂ) ∉ counterexampleCubicFatouDust.filledJuliaSet at hneg10
  have hd2 : 2 ≤ counterexampleCubicFatouDust.natDegree := by omega
  exact ⟨hdeg, hmonic, hcantor, (complexJuliaBoundary_eval hd2).symm ▸ htd, hcrit,
    Polynomial.mem_filledJuliaSet_iff.mp h10, Polynomial.mem_filledJuliaSet_iff.not.mp hneg10,
    fun hall ↦ hall 10 (by rw [hcrit]; simp) (Polynomial.mem_filledJuliaSet_iff.mp h10)⟩

/-- Non-vacuity witness: there exists a complex polynomial of degree at least $2$. -/
theorem exists_complexPoly_two_le_natDegree : ∃ P : ℂ[X], 2 ≤ P.natDegree := ⟨X ^ 2, by simp⟩

/-- **Negation of general necessity of unbounded critical orbits for total disconnectedness**: it
is false that for every $P \in \mathbb{C}[X]$ with $\deg P \ge 2$, `complexJuliaBoundary P.eval`
is totally disconnected iff every critical point of $P$ has an unbounded forward orbit. -/
theorem not_forall_poly_isTotallyDisconnected_juliaSet_iff_criticalPoints_unbounded :
    ¬ (∀ P : ℂ[X], 2 ≤ P.natDegree →
        (IsTotallyDisconnected (complexJuliaBoundary P.eval) ↔
          ∀ c ∈ P.criticalPoints, ¬ IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] c))) := by
  intro hall
  obtain ⟨hdeg, _, _, htd, _, _, _, hnot⟩ :=
    exists_cubic_isTotallyDisconnected_juliaSet_with_bounded_criticalPt
  exact hnot ((hall counterexampleCubicFatouDust (by omega)).mp htd)

/-- Formal derivative of `quarticAuxPoly c₁ c₂`: $F'(X) = 4 X (X^2 + c_1)$. -/
theorem derivative_quarticAuxPoly (c₁ c₂ : ℂ) :
    (quarticAuxPoly c₁ c₂).derivative = C 4 * X * (X ^ 2 + C c₁) := by
  rw [quarticAuxPoly_eq, map_ofNat]
  simp only [pow_two, derivative_add, derivative_mul, derivative_X, derivative_C, one_mul,
    mul_one, add_zero]
  ring
/-- Pointwise derivative factorization $F'(z) = 2 (z^2 + c_1) (2 z)$ of `quarticAuxPoly c₁ c₂`. -/
theorem eval_derivative_quarticAuxPoly (c₁ c₂ z : ℂ) :
    (quarticAuxPoly c₁ c₂).derivative.eval z = 2 * (z ^ 2 + c₁) * (2 * z) := by
  rw [derivative_quarticAuxPoly]; simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]; ring
/-- Critical-point membership for `quarticAuxPoly c₁ c₂`: $z \in \mathrm{Crit}(F)$ iff $z = 0$ or
$z^2 = -c_1$. -/
theorem mem_criticalPoints_quarticAuxPoly_iff {c₁ c₂ z : ℂ} :
    z ∈ (quarticAuxPoly c₁ c₂).criticalPoints ↔ z = 0 ∨ z ^ 2 = -c₁ := by
  rw [Polynomial.mem_criticalPoints, eval_derivative_quarticAuxPoly]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (show z * (z ^ 2 + c₁) = 0 by linear_combination h / 4) with rfl | hsq
    · exact Or.inl rfl
    · exact Or.inr (eq_neg_of_add_eq_zero_left hsq)
  · rintro (rfl | hsq)
    · ring
    · rw [hsq]; ring
/-- Critical-point set $\mathrm{Crit}(F) = \{0\} \cup \{z \mid z^2 = -c_1\}$ of
`quarticAuxPoly c₁ c₂`. -/
theorem criticalPoints_quarticAuxPoly (c₁ c₂ : ℂ) :
    (quarticAuxPoly c₁ c₂).criticalPoints = {0} ∪ {z : ℂ | z ^ 2 = -c₁} := by
  ext z; simp only [mem_criticalPoints_quarticAuxPoly_iff, mem_union, mem_singleton_iff,
    mem_ofPred_eq]
/-- Given $w \in \mathbb{C}$ with $w^2 = -c_1$, $\mathrm{Crit}(F) = \{0, w, -w\}$. -/
theorem criticalPoints_quarticAuxPoly_of_sq_eq {c₁ c₂ w : ℂ} (hw : w ^ 2 = -c₁) :
    (quarticAuxPoly c₁ c₂).criticalPoints = {0, w, -w} := by
  ext z
  rw [mem_criticalPoints_quarticAuxPoly_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hsq)
    · exact Or.inl rfl
    · right
      rcases mul_eq_zero.mp (show (z - w) * (z + w) = 0 by linear_combination hsq - hw) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr hw
    · exact Or.inr (by rw [neg_sq, hw])
/-- Existence of $w \in \mathbb{C}$ satisfying $w^2 = -c_1$. -/
lemma exists_sq_eq_neg (c₁ : ℂ) : ∃ w : ℂ, w ^ 2 = -c₁ := by
  have hdeg : 0 < (X ^ 2 - C (-c₁) : ℂ[X]).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_C, natDegree_X_pow]; omega
  obtain ⟨w, hw⟩ := Complex.exists_root hdeg
  have h0 : w ^ 2 - (-c₁) = 0 := by simpa [IsRoot.def] using hw
  exact ⟨w, by linear_combination h0⟩
/-- For $w^2 = -c_1$, $F(w) = c_2$, so boundedness of $P_{c_1 c_2}(w)$ is equivalent to boundedness
of $P_{c_1 c_2}(c_2)$. -/
theorem isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff {c₁ c₂ w : ℂ} (hw : w ^ 2 = -c₁) :
    IsBounded (complexAlternatedOrbit c₁ c₂ w) ↔
      IsBounded (complexAlternatedOrbit c₁ c₂ c₂) := by
  rw [← mem_complexAlternatedFilledJuliaSet_iff, ← mem_complexAlternatedFilledJuliaSet_iff,
    complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly]
  have hpre := (Set.ext_iff.mp (quarticAuxPoly c₁ c₂).preimage_filledJuliaSet w).symm
  have hev : (quarticAuxPoly c₁ c₂).eval w = c₂ := by simp [hw]
  rwa [mem_preimage, hev] at hpre
/-- Any two roots $w_1, w_2$ of $z^2 = -c_1$ have bounded alternated orbits simultaneously. -/
theorem isBounded_complexAlternatedOrbit_iff_of_sq_eq_neg {c₁ c₂ w₁ w₂ : ℂ}
    (hw₁ : w₁ ^ 2 = -c₁) (hw₂ : w₂ ^ 2 = -c₁) :
    IsBounded (complexAlternatedOrbit c₁ c₂ w₁) ↔
      IsBounded (complexAlternatedOrbit c₁ c₂ w₂) :=
  (isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw₁).trans
    (isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw₂).symm

/-- **Alternated Julia-set connectedness characterization**: $J_{c_1 c_2}$ is connected iff the
alternated orbits of $0$ and every root $w$ of $w^2 = -c_1$ are bounded. -/
theorem isConnected_complexAlternatedJuliaSet_iff (c₁ c₂ : ℂ) :
    IsConnected (complexAlternatedJuliaSet c₁ c₂) ↔
      IsBounded (complexAlternatedOrbit c₁ c₂ 0) ∧
        ∀ w : ℂ, w ^ 2 = -c₁ → IsBounded (complexAlternatedOrbit c₁ c₂ w) := by
  rw [complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly,
    (quarticAuxPoly c₁ c₂).isConnected_juliaSet_iff (by simp), subset_def]
  simp only [mem_criticalPoints_quarticAuxPoly_iff,
    ← complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
    mem_complexAlternatedFilledJuliaSet_iff]
  exact ⟨fun h ↦ ⟨h 0 (Or.inl rfl), fun w hw ↦ h w (Or.inr hw)⟩,
    fun ⟨h0, hw⟩ z hz ↦ hz.elim (fun h ↦ h ▸ h0) (hw z)⟩
/-- Explicit $\pm\sqrt{-c_1}$ connectedness criterion for `complexAlternatedJuliaSet`. -/
theorem isConnected_complexAlternatedJuliaSet_of_bounded {c₁ c₂ w : ℂ} (hw : w ^ 2 = -c₁)
    (h0 : IsBounded (complexAlternatedOrbit c₁ c₂ 0))
    (hw_bdd : IsBounded (complexAlternatedOrbit c₁ c₂ w))
    (hnw_bdd : IsBounded (complexAlternatedOrbit c₁ c₂ (-w))) :
    IsConnected (complexAlternatedJuliaSet c₁ c₂) := by
  rw [isConnected_complexAlternatedJuliaSet_iff]
  refine ⟨h0, fun z hz ↦ ?_⟩
  have hmem : z ∈ ({0, w, -w} : Set ℂ) := by
    rw [← criticalPoints_quarticAuxPoly_of_sq_eq (c₂ := c₂) hw,
      mem_criticalPoints_quarticAuxPoly_iff]
    exact Or.inr hz
  rcases hmem with rfl | rfl | rfl
  · exact h0
  · exact hw_bdd
  · exact hnw_bdd
/-- **Alternated Fatou dust criterion (Cantor set form)**: if the alternated orbits of $0$ and all
roots $w$ of $w^2 = -c_1$ are unbounded, then $J_{c_1 c_2} = K_{c_1 c_2}$ is a Cantor set. -/
theorem isCantorSet_complexAlternatedJuliaSet_of_unbounded {c₁ c₂ : ℂ}
    (h0 : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ 0))
    (hw : ∀ w : ℂ, w ^ 2 = -c₁ → ¬ IsBounded (complexAlternatedOrbit c₁ c₂ w)) :
    Descriptive.IsCantorSet (complexAlternatedJuliaSet c₁ c₂) ∧
      complexAlternatedJuliaSet c₁ c₂ = complexAlternatedFilledJuliaSet c₁ c₂ := by
  have hd : 2 ≤ (quarticAuxPoly c₁ c₂).natDegree := by simp
  have hdisj : Disjoint (quarticAuxPoly c₁ c₂).criticalPoints
      (quarticAuxPoly c₁ c₂).filledJuliaSet := disjoint_left.mpr fun z hz hzK ↦ by
    rw [← complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
      mem_complexAlternatedFilledJuliaSet_iff] at hzK
    rcases mem_criticalPoints_quarticAuxPoly_iff.mp hz with rfl | hsq
    · exact h0 hzK
    · exact hw z hsq hzK
  rw [complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly,
    complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly]
  exact ⟨(quarticAuxPoly c₁ c₂).isCantorSet_juliaSet_of_disjoint_criticalPoints hd hdisj,
    (quarticAuxPoly c₁ c₂).juliaSet_eval_eq_filledJuliaSet_of_disjoint_criticalPoints hd hdisj⟩
/-- **Alternated Fatou dust criterion (total-disconnectedness form with $\pm\sqrt{-c_1}$)**: for
$w^2 = -c_1$, if the orbits of $0$ and $w$ are unbounded, then $J_{c_1 c_2}$ is totally
disconnected. -/
theorem isTotallyDisconnected_complexAlternatedJuliaSet_of_unbounded {c₁ c₂ w : ℂ}
    (hw : w ^ 2 = -c₁) (h0 : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ 0))
    (hw_unbdd : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ w)) :
    IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂) :=
  (isCantorSet_complexAlternatedJuliaSet_of_unbounded h0 fun _ hz hbdd ↦
    hw_unbdd ((isBounded_complexAlternatedOrbit_iff_of_sq_eq_neg hz hw).mp hbdd)).1
    |>.isTotallyDisconnected
/-- **Alternated Julia-set disconnectedness characterization**: $J_{c_1 c_2}$ is disconnected iff
either $0$ or some root $w$ of $w^2 = -c_1$ has unbounded alternated orbit. -/
theorem not_isConnected_complexAlternatedJuliaSet_iff (c₁ c₂ : ℂ) :
    ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) ↔
      ¬ IsBounded (complexAlternatedOrbit c₁ c₂ 0) ∨
        ∃ w : ℂ, w ^ 2 = -c₁ ∧ ¬ IsBounded (complexAlternatedOrbit c₁ c₂ w) := by
  rw [isConnected_complexAlternatedJuliaSet_iff, not_and_or]; push Not; rfl
/-- Explicit $\pm\sqrt{-c_1}$ disconnectedness criterion for `complexAlternatedJuliaSet`. -/
theorem not_isConnected_complexAlternatedJuliaSet_of_unbounded {c₁ c₂ w : ℂ} (hw : w ^ 2 = -c₁)
    (hunbdd : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ 0) ∨
      ¬ IsBounded (complexAlternatedOrbit c₁ c₂ w) ∨
      ¬ IsBounded (complexAlternatedOrbit c₁ c₂ (-w))) :
    ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) := by
  rw [not_isConnected_complexAlternatedJuliaSet_iff]
  rcases hunbdd with h0 | hw' | hnw'
  · exact Or.inl h0
  · exact Or.inr ⟨w, hw, hw'⟩
  · exact Or.inr ⟨-w, by rw [neg_sq, hw], hnw'⟩

end ConnectivityCriteria

end Papers.arxiv_2507_02133

end
