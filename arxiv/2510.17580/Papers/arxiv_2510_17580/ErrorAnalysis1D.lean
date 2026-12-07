module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhang, Tao Xiao, Weizong Wang, Bijiao
   He, "Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
   Particle-in-Cell Simulations", arXiv:2510.17580 (v2), https://arxiv.org/abs/2510.17580, DOI:
   https://doi.org/10.3390/computation14010013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17580.Defs

/-!
# One-Dimensional Error Analysis: Flux Conservation and Green's-Function Solutions

Formalization of Section 3.1 (and the 1D operator properties of Section 2.1) of
`arXiv:2510.17580v2` (*Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
Particle-in-Cell Simulations*, Kai Zhang, Tao Xiao, Weizong Wang, and Bijiao He):

1. **Linearity, flux conservation, and operator symmetry / definiteness**: linearity of the 1D
   embedded Laplacian `embeddedLaplacian1D`, the error-truncation equation `(L ξ)_i = τ_i`, the
   conservative half-grid flux difference `(L ξ)_i = (H_{i+1/2} - H_{i-1/2}) / Δx`
   (`\label{eqn:xiandtau}`, Eq. (9)), and symmetry and negative definiteness of the linear scheme.
2. **Telescoping identity and Green's-function solution formulas**: the telescoping representation
   of `ξ_i` in terms of `ξ_1`, `H_{N-1/2}`, and double sums of `τ_k` (`\label{eqn:xi_to_xi1}`,
   Eq. (11)), and exact if-and-only-if closed-form solutions (yielding both explicit formulas and
   uniqueness) for the linear scheme (`\label{eqn:xi_as_tau}`, Eq. (14)) and quadratic scheme
   (Eqs. (20)–(21)).

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 2.1 (lines 224, 236): symmetry and positive definiteness of
  `-L` for the linear embedded discretization.
- `KaiZhang_MainTEXT.tex`, Section 3.1, `\label{eqn:xiandtau}` (Eq. (9)), `\label{eqn:xi_to_xi1}`
  (Eq. (11)), `\label{eqn:xi_as_tau}` (Eq. (14)), and Eqs. (20)–(21): flux formulation and exact
  Green's-function solution formulas for linear and quadratic boundary treatments.

## Formalization Notes

None (minor sign conventions in Section 3.1 prose for `x_L - x_1` vs `x_1 - x_L` are purely
notational; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_17580

open scoped Asymptotics Topology
open Filter Set

/-! ### 1. Linearity, Flux Conservation, and Symmetry / Negative-Definiteness -/

/-- Linearity of `schemeGhost` under subtraction of boundary and grid values. -/
theorem schemeGhost_sub (s : BoundaryScheme) (θ φD1 φD2 φN1 φN2 φI1 φI2 : ℝ) :
    schemeGhost s θ (φD1 - φD2) (φN1 - φN2) (φI1 - φI2) =
      schemeGhost s θ φD1 φN1 φI1 - schemeGhost s θ φD2 φN2 φI2 := by
  cases s <;> simp only [schemeGhost_linear, schemeGhost_quadratic, linearGhost_apply,
    quadraticGhost_apply] <;> ring

/-- Linearity of `embeddedLaplacian1D` under subtraction of two grid functions and boundary data. -/
theorem embeddedLaplacian1D_sub (s : BoundaryScheme) (N : ℕ) (Δx θL θR φL1 φL2 φR1 φR2 : ℝ)
    (φ1 φ2 : ℕ → ℝ) (i : ℕ) :
    embeddedLaplacian1D s N Δx θL θR (φL1 - φL2) (φR1 - φR2) (fun k ↦ φ1 k - φ2 k) i =
      embeddedLaplacian1D s N Δx θL θR φL1 φR1 φ1 i -
        embeddedLaplacian1D s N Δx θL θR φL2 φR2 φ2 i := by
  simp only [embeddedLaplacian1D_def]
  split_ifs <;> try simp only [schemeGhost_sub]
  all_goals ring

/-- **Error-truncation relation (`\label{eqn:xiandtau}`, first equality of Eq. (9))**:
if `φ` satisfies the discrete embedded Poisson equation `(L φ)_i = bUsed_i` at node `i` with
Dirichlet data `φL, φR`, then the numerical error `ξ = φ - φExact` satisfies the homogeneous
Dirichlet discrete equation `(L ξ)_i = τ_i`. -/
theorem embeddedLaplacian1D_error_eq_truncation (s : BoundaryScheme) (N : ℕ)
    (Δx θL θR φL φR : ℝ) (φ φExact bUsed : ℕ → ℝ) (i : ℕ)
    (hsol : embeddedLaplacian1D s N Δx θL θR φL φR φ i = bUsed i) :
    embeddedLaplacian1D s N Δx θL θR 0 0 (fun k ↦ φ k - φExact k) i =
      truncationError1D s N Δx θL θR φL φR φExact bUsed i := by
  have hsub := embeddedLaplacian1D_sub s N Δx θL θR φL φL φR φR φ φExact i
  rw [sub_self, sub_self] at hsub
  rw [hsub, hsol, truncationError1D_def]

/-- Grid-wide version of `embeddedLaplacian1D_error_eq_truncation` over `1 ≤ i ≤ N - 1`. -/
theorem embeddedLaplacian1D_error_eq_truncation_on (s : BoundaryScheme) (N : ℕ)
    (Δx θL θR φL φR : ℝ) (φ φExact bUsed : ℕ → ℝ)
    (hsol : ∀ i ∈ Finset.Icc 1 (N - 1), embeddedLaplacian1D s N Δx θL θR φL φR φ i = bUsed i) :
    ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D s N Δx θL θR 0 0 (fun k ↦ φ k - φExact k) i =
        truncationError1D s N Δx θL θR φL φR φExact bUsed i :=
  fun i hi ↦ embeddedLaplacian1D_error_eq_truncation s N Δx θL θR φL φR φ φExact bUsed i (hsol i hi)

/-- **Conservative flux-difference identity (`\label{eqn:xiandtau}`, second equality of Eq. (9))**:
for both the linear and quadratic embedded schemes (`3 ≤ N`, `Δx ≠ 0`, `0 < θL`, `0 < θR`), the
homogeneous-Dirichlet discrete Laplacian `(L ξ)_i` at every interior grid node `1 ≤ i ≤ N - 1`
equals `(H_{i+1/2} - H_{i-1/2}) / Δx`. -/
theorem embeddedLaplacian1D_eq_flux_diff (s : BoundaryScheme) {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR)
    (ξ : ℕ → ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    embeddedLaplacian1D s N Δx θL θR 0 0 ξ i =
      (errorFlux1D s N Δx θL θR ξ (i + 1) - errorFlux1D s N Δx θL θR ξ i) / Δx := by
  rw [Finset.mem_Icc] at hi
  have hθL_ne : θL ≠ 0 := hθL.ne'
  have hθL1_ne : 1 + θL ≠ 0 := by linarith
  have hθR_ne : θR ≠ 0 := hθR.ne'
  have hθR1_ne : 1 + θR ≠ 0 := by linarith
  simp only [embeddedLaplacian1D_def, errorFlux1D_def]
  by_cases hi1 : i = 1
  · subst hi1
    have h2_ne_1 : (2 : ℕ) ≠ 1 := by omega
    have h2_ne_N : (2 : ℕ) ≠ N := by omega
    simp only [↓reduceIte, h2_ne_1, h2_ne_N, Nat.add_sub_cancel]
    cases s <;>
      simp only [schemeGhost_linear, schemeGhost_quadratic, linearGhost_apply,
        quadraticGhost_apply] <;>
      field_simp <;> ring
  · by_cases hiN : i = N - 1
    · subst hiN
      have hNm1_ne_1 : N - 1 ≠ 1 := by omega
      have hNm1_ne_N : N - 1 ≠ N := by omega
      have hNm1_add_1 : N - 1 + 1 = N := by omega
      have hNm1_sub_1 : N - 1 - 1 = N - 2 := by omega
      have hN_ne_1 : N ≠ 1 := by omega
      simp only [hNm1_ne_1, ↓reduceIte, hNm1_add_1, hNm1_sub_1, hN_ne_1, hNm1_ne_N]
      cases s <;>
        simp only [schemeGhost_linear, schemeGhost_quadratic, linearGhost_apply,
          quadraticGhost_apply] <;>
        field_simp <;> ring
    · have hi_add_ne_1 : i + 1 ≠ 1 := by omega
      have hi_add_ne_N : i + 1 ≠ N := by omega
      have hi_ne_N : i ≠ N := by omega
      simp only [hi1, ↓reduceIte, hiN, hi_add_ne_1, hi_add_ne_N, hi_ne_N, Nat.add_sub_cancel]
      field_simp; ring

private lemma sum_Icc_mul_sub_next {N : ℕ} (hN : 3 ≤ N) (u H : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (N - 1), u i * (H (i + 1) - H i) =
      u (N - 1) * H N - u 1 * H 1 -
        ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * H j := by
  have hsplit1 : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc 1 (N - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : N - 1 ∉ Finset.Icc 1 (N - 2) := by simp only [Finset.mem_Icc]; omega
  have hsplit2 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem2 : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
  have hshift :
      ∑ i ∈ Finset.Icc 1 (N - 2), u i * H (i + 1) =
        ∑ j ∈ Finset.Icc 2 (N - 1), u (j - 1) * H j := by
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro i _; simp only [Nat.add_sub_cancel]
  have hNm1_add : N - 1 + 1 = N := by omega
  have hs1 :
      ∑ i ∈ Finset.Icc 1 (N - 1), u i * H (i + 1) =
        u (N - 1) * H N + ∑ j ∈ Finset.Icc 2 (N - 1), u (j - 1) * H j := by
    rw [hsplit1, Finset.sum_insert hmem1, hNm1_add, hshift]
  have hs2 :
      ∑ i ∈ Finset.Icc 1 (N - 1), u i * H i =
        u 1 * H 1 + ∑ j ∈ Finset.Icc 2 (N - 1), u j * H j := by
    rw [hsplit2, Finset.sum_insert hmem2]
  have hsub :
      (∑ j ∈ Finset.Icc 2 (N - 1), u (j - 1) * H j) -
        ∑ j ∈ Finset.Icc 2 (N - 1), u j * H j =
        -(∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * H j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdist :
      ∑ i ∈ Finset.Icc 1 (N - 1), u i * (H (i + 1) - H i) =
        (∑ i ∈ Finset.Icc 1 (N - 1), u i * H (i + 1)) -
          ∑ i ∈ Finset.Icc 1 (N - 1), u i * H i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdist, hs1, hs2]; linarith

/-- Discrete Green's / summation-by-parts identity for the linear embedded Laplacian
(Section 2.1, lines 224 and 236):
`∑_{i=1}^{N-1} u_i (L v)_i = -(u_1 v_1 / (θ_L Δx²) +`
`∑_{j=2}^{N-1} (u_j - u_{j-1})(v_j - v_{j-1}) / Δx² + u_{N-1} v_{N-1} / (θ_R Δx²))`. -/
theorem linear_embeddedLaplacian1D_bilin_eq {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (u v : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (N - 1), u i * embeddedLaplacian1D .linear N Δx θL θR 0 0 v i =
      -(u 1 * v 1 / (θL * Δx ^ 2) +
        (∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * (v j - v (j - 1)) / Δx ^ 2) +
        u (N - 1) * v (N - 1) / (θR * Δx ^ 2)) := by
  let H := errorFlux1D .linear N Δx θL θR v
  have hflux :
      ∑ i ∈ Finset.Icc 1 (N - 1), u i * embeddedLaplacian1D .linear N Δx θL θR 0 0 v i =
        (∑ i ∈ Finset.Icc 1 (N - 1), u i * (H (i + 1) - H i)) / Δx := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [embeddedLaplacian1D_eq_flux_diff .linear hN hΔx hθL hθR v hi]; ring
  have hH1 : H 1 = v 1 / (θL * Δx) := by simp only [H, errorFlux1D_def, ↓reduceIte]
  have hHN : H N = -v (N - 1) / (θR * Δx) := by
    have hN1 : N ≠ 1 := by omega
    simp only [H, errorFlux1D_def, hN1, ↓reduceIte]
  have hHj :
      ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * H j =
        ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * ((v j - v (j - 1)) / Δx) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hj1 : j ≠ 1 := by omega
    have hjN : j ≠ N := by omega
    simp only [H, errorFlux1D_def, hj1, hjN, ↓reduceIte]
  rw [hflux, sum_Icc_mul_sub_next hN u H, hH1, hHN, hHj, sub_div, sub_div, Finset.sum_div]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * ((v j - v (j - 1)) / Δx) / Δx =
        ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * (v j - v (j - 1)) / Δx ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; ring

/-- Symmetry of the linear embedded discrete Laplacian on `Finset.Icc 1 (N - 1)`
(Section 2.1, line 236). -/
theorem linear_embeddedLaplacian1D_symmetric {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (u v : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (N - 1), u i * embeddedLaplacian1D .linear N Δx θL θR 0 0 v i =
      ∑ i ∈ Finset.Icc 1 (N - 1), v i * embeddedLaplacian1D .linear N Δx θL θR 0 0 u i := by
  rw [linear_embeddedLaplacian1D_bilin_eq hN hΔx hθL hθR u v,
    linear_embeddedLaplacian1D_bilin_eq hN hΔx hθL hθR v u]
  have hsum :
      ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * (v j - v (j - 1)) / Δx ^ 2 =
        ∑ j ∈ Finset.Icc 2 (N - 1), (v j - v (j - 1)) * (u j - u (j - 1)) / Δx ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Negative semidefiniteness of the linear embedded discrete Laplacian (`-L` is SPD,
Section 2.1, line 224). -/
theorem linear_embeddedLaplacian1D_nonpos_quadForm {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (u : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (N - 1), u i * embeddedLaplacian1D .linear N Δx θL θR 0 0 u i ≤ 0 := by
  rw [linear_embeddedLaplacian1D_bilin_eq hN hΔx hθL hθR u u]
  have h1 : 0 ≤ u 1 ^ 2 / (θL * Δx ^ 2) := by positivity
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) ^ 2 / Δx ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have h3 : 0 ≤ u (N - 1) ^ 2 / (θR * Δx ^ 2) := by positivity
  have hsum :
      ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * (u j - u (j - 1)) / Δx ^ 2 =
        ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) ^ 2 / Δx ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← sq, ← sq, hsum]; linarith

/-- Strict negative definiteness of the linear embedded discrete Laplacian (`-L` is SPD,
Section 2.1, line 224): if `∑_{i=1}^{N-1} u_i (L u)_i = 0`, then `u_i = 0` for all
`1 ≤ i ≤ N - 1`. -/
theorem linear_embeddedLaplacian1D_neg_definite {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (u : ℕ → ℝ)
    (hzero : ∑ i ∈ Finset.Icc 1 (N - 1),
      u i * embeddedLaplacian1D .linear N Δx θL θR 0 0 u i = 0) :
    ∀ i ∈ Finset.Icc 1 (N - 1), u i = 0 := by
  rw [linear_embeddedLaplacian1D_bilin_eq hN hΔx hθL hθR u u] at hzero
  have h1 : 0 ≤ u 1 ^ 2 / (θL * Δx ^ 2) := by positivity
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) ^ 2 / Δx ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have h3 : 0 ≤ u (N - 1) ^ 2 / (θR * Δx ^ 2) := by positivity
  have hsum :
      ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) * (u j - u (j - 1)) / Δx ^ 2 =
        ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) ^ 2 / Δx ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← sq, ← sq, hsum] at hzero
  have hu1_sq : u 1 ^ 2 / (θL * Δx ^ 2) = 0 := by linarith
  have hsum_sq : ∑ j ∈ Finset.Icc 2 (N - 1), (u j - u (j - 1)) ^ 2 / Δx ^ 2 = 0 := by linarith
  have hu1 : u 1 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hu1_sq).resolve_right (by positivity))
  have hstep : ∀ j ∈ Finset.Icc 2 (N - 1), u j = u (j - 1) := by
    intro j hj
    have hterm : (u j - u (j - 1)) ^ 2 / Δx ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hsum_sq j hj
    linarith [sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm).resolve_right (by positivity))]
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨hi1, hiN⟩ := hi
  induction i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hi1 with hm0 | hm1
    · have : m + 1 = 1 := by omega
      rw [this]; exact hu1
    · rw [hstep (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hiN⟩), Nat.add_sub_cancel]
      exact ih (by omega) (by omega)

/-! ### 2. Telescoping Identity Eq. (11) and Green's-Function Solutions Eqs. (14), (20)–(21) -/

private lemma sum_Icc_succ_sub {N : ℕ} (H : ℕ → ℝ) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ N) :
    ∑ k ∈ Finset.Icc m (N - 1), (H (k + 1) - H k) = H N - H m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hemp : Finset.Icc m (m - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp]; simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    clear hlt
    subst hd
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton]
    | succ d ih =>
      have hsplit :
          Finset.Icc m (m + (d + 1) + 1 - 1) =
            insert (m + d + 1) (Finset.Icc m (m + d + 1 - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : m + d + 1 ∉ Finset.Icc m (m + d + 1 - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hmem, ih (by omega)]
      have hidx : m + (d + 1) + 1 = m + d + 1 + 1 := by omega
      rw [hidx]; ring

/-- Telescoping flux relation `H_{j+1/2} = H_{N-1/2} - Δx ∑_{k=j+1}^{N-1} τ_k` for
`0 ≤ j ≤ N - 1`. -/
theorem errorFlux1D_eq_right_sub_sum (s : BoundaryScheme) {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ)
    (heq : ∀ k ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D s N Δx θL θR 0 0 ξ k = τ k)
    {j : ℕ} (hj : j ≤ N - 1) :
    errorFlux1D s N Δx θL θR ξ (j + 1) =
      errorFlux1D s N Δx θL θR ξ N - Δx * ∑ k ∈ Finset.Icc (j + 1) (N - 1), τ k := by
  have hsum :
      ∑ k ∈ Finset.Icc (j + 1) (N - 1),
        (errorFlux1D s N Δx θL θR ξ (k + 1) - errorFlux1D s N Δx θL θR ξ k) =
        Δx * ∑ k ∈ Finset.Icc (j + 1) (N - 1), τ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hk_mem : k ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have hfl := embeddedLaplacian1D_eq_flux_diff s hN hΔx hθL hθR ξ hk_mem
    rw [heq k hk_mem] at hfl
    have hmul := (div_eq_iff hΔx).mp hfl.symm
    linarith
  rw [sum_Icc_succ_sub (errorFlux1D s N Δx θL θR ξ) (j + 1) (by omega) (by omega)] at hsum
  linarith

/-- **Telescoping error identity (`\label{eqn:xi_to_xi1}`, Eq. (11))**:
for any `1 ≤ i ≤ N - 1` (covering both `i = 1` and `2 ≤ i ≤ N - 1`),
`ξ_i = ξ_1 + (i - 1) Δx H_{N-1/2} - Δx² ∑_{j=1}^{i-1} ∑_{k=j+1}^{N-1} τ_k`. -/
theorem error_eq_first_plus_flux_sub_double_sum (s : BoundaryScheme) {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ)
    (heq : ∀ k ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D s N Δx θL θR 0 0 ξ k = τ k)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    ξ i = ξ 1 + ((i : ℝ) - 1) * Δx * errorFlux1D s N Δx θL θR ξ N -
      Δx ^ 2 * ∑ j ∈ Finset.Icc 1 (i - 1), ∑ k ∈ Finset.Icc (j + 1) (N - 1), τ k := by
  rw [Finset.mem_Icc] at hi
  obtain ⟨hi1, hiN⟩ := hi
  have hstep : ∀ j ∈ Finset.Icc 1 (i - 1),
      ξ (j + 1) - ξ j =
        Δx * errorFlux1D s N Δx θL θR ξ N -
          Δx ^ 2 * ∑ k ∈ Finset.Icc (j + 1) (N - 1), τ k := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj1 : j + 1 ≠ 1 := by omega
    have hjN : j + 1 ≠ N := by omega
    have hfl : errorFlux1D s N Δx θL θR ξ (j + 1) = (ξ (j + 1) - ξ j) / Δx := by
      simp only [errorFlux1D_def, hj1, hjN, ↓reduceIte, Nat.add_sub_cancel]
    have hdiff : ξ (j + 1) - ξ j = Δx * errorFlux1D s N Δx θL θR ξ (j + 1) := by
      rw [hfl]; field_simp
    rw [hdiff, errorFlux1D_eq_right_sub_sum s hN hΔx hθL hθR ξ τ heq (by omega)]
    ring
  have htel_i : ∑ j ∈ Finset.Icc 1 (i - 1), (ξ (j + 1) - ξ j) = ξ i - ξ 1 :=
    sum_Icc_succ_sub (N := i) ξ 1 le_rfl hi1
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum] at htel_i
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [hcast] at htel_i
  linarith

/-- Collapsing the double truncation-error sum in Eq. (11) into single weighted sums over
`1 ≤ k ≤ N - 1` and `i + 1 ≤ k ≤ N - 1`. -/
theorem double_sum_Icc_eq_single_sum (N : ℕ) (τ : ℕ → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1) :
    (∑ j ∈ Finset.Icc 1 (i - 1), ∑ k ∈ Finset.Icc (j + 1) (N - 1), τ k) =
      (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) - 1) * τ k) +
        ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (by omega : 0 ≤ m) with rfl | hm_pos
    · have hemp : Finset.Icc 1 0 = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.zero_add, Nat.sub_self, hemp, Finset.sum_empty, hsplit, Finset.sum_insert hmem]
      simp only [Nat.cast_one, sub_self, zero_mul, zero_add]
      rw [← Finset.sum_add_distrib]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ by ring
    · have hsplit_j : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem_j : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      have hsplit_k :
          Finset.Icc (m + 1) (N - 1) = insert (m + 1) (Finset.Icc (m + 2) (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem_k : m + 1 ∉ Finset.Icc (m + 2) (N - 1) := by simp only [Finset.mem_Icc]; omega
      have h2 : m + 1 + 1 = m + 2 := by omega
      simp only [Nat.add_sub_cancel] at hsplit_j ⊢
      rw [hsplit_j, Finset.sum_insert hmem_j, ih hm_pos (by omega), hsplit_k, h2,
        Finset.sum_insert hmem_k, Finset.sum_insert hmem_k]
      have htail :
          (∑ k ∈ Finset.Icc (m + 2) (N - 1), (((m + 1 : ℕ) : ℝ) - (k : ℝ)) * τ k) -
            ∑ k ∈ Finset.Icc (m + 2) (N - 1), ((m : ℝ) - (k : ℝ)) * τ k =
            ∑ k ∈ Finset.Icc (m + 2) (N - 1), τ k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      push_cast at htail ⊢
      linarith

private lemma tail_sum_recurrence (N : ℕ) (τ : ℕ → ℝ) {i : ℕ} (hi : i + 1 ≤ N - 1) :
    (∑ k ∈ Finset.Icc (i + 2) (N - 1), (((i + 1 : ℕ) : ℝ) - (k : ℝ)) * τ k) -
      (∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k) =
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), τ k := by
  have hsplit : Finset.Icc (i + 1) (N - 1) = insert (i + 1) (Finset.Icc (i + 2) (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : i + 1 ∉ Finset.Icc (i + 2) (N - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hmem, Finset.sum_insert hmem]
  have hrest :
      (∑ k ∈ Finset.Icc (i + 2) (N - 1), (((i + 1 : ℕ) : ℝ) - (k : ℝ)) * τ k) -
        ∑ k ∈ Finset.Icc (i + 2) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k =
        ∑ k ∈ Finset.Icc (i + 2) (N - 1), τ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  push_cast at hrest ⊢
  linarith

private lemma linearErrorGreen1D_solves {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (τ : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    embeddedLaplacian1D .linear N Δx θL θR 0 0 (linearErrorGreen1D N Δx θL θR τ) i = τ i := by
  rw [Finset.mem_Icc] at hi
  have hD_pos : 0 < (N : ℝ) + θL + θR - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hD_ne : (N : ℝ) + θL + θR - 2 ≠ 0 := hD_pos.ne'
  have hθL_ne : θL ≠ 0 := hθL.ne'
  have hθR_ne : θR ≠ 0 := hθR.ne'
  let D := (N : ℝ) + θL + θR - 2
  let B := ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k
  let A := B / D
  let R := fun m : ℕ ↦ ∑ k ∈ Finset.Icc (m + 1) (N - 1), ((m : ℝ) - (k : ℝ)) * τ k
  have hg : ∀ m : ℕ, linearErrorGreen1D N Δx θL θR τ m =
      Δx ^ 2 * (((m : ℝ) + θL - 1) * A - B - R m) := by
    intro m; rw [linearErrorGreen1D_def]; dsimp only [A, B, D, R]; ring
  have hstep_g : ∀ m : ℕ, m + 1 ≤ N - 1 →
      linearErrorGreen1D N Δx θL θR τ (m + 1) - linearErrorGreen1D N Δx θL θR τ m =
        Δx ^ 2 * (A - ∑ k ∈ Finset.Icc (m + 1) (N - 1), τ k) := by
    intro m hm
    have hR := tail_sum_recurrence N τ hm
    rw [hg (m + 1), hg m]
    have hcast : (((m + 1 : ℕ) : ℝ) + θL - 1) * A - ((m : ℝ) + θL - 1) * A = A := by
      push_cast; ring
    linear_combination Δx ^ 2 * hcast - Δx ^ 2 * hR
  simp only [embeddedLaplacian1D_def, schemeGhost_linear, linearGhost_apply]
  by_cases hi1 : i = 1
  · subst hi1
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
    have hBR1 : B + R 1 = θL * ∑ k ∈ Finset.Icc 1 (N - 1), τ k := by
      dsimp only [B, R]
      rw [hsplit, Finset.sum_insert hmem, Finset.sum_insert hmem, mul_add, Finset.mul_sum]
      have h1 : (((1 : ℕ) : ℝ) + θL - 1) * τ 1 + (((1 : ℕ) : ℝ) - 1) * τ 1 = θL * τ 1 := by
        push_cast; ring
      have h2 :
          (∑ k ∈ Finset.Icc 2 (N - 1), ((k : ℝ) + θL - 1) * τ k) +
            ∑ k ∈ Finset.Icc 2 (N - 1), (((1 : ℕ) : ℝ) - (k : ℝ)) * τ k =
            ∑ k ∈ Finset.Icc 2 (N - 1), θL * τ k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      linarith
    have hg1 : linearErrorGreen1D N Δx θL θR τ 1 =
        Δx ^ 2 * θL * (A - ∑ k ∈ Finset.Icc 1 (N - 1), τ k) := by
      rw [hg 1]
      have h1 : ((1 : ℕ) : ℝ) + θL - 1 = θL := by push_cast; ring
      rw [h1]
      calc Δx ^ 2 * (θL * A - B - R 1)
          = Δx ^ 2 * (θL * A - (B + R 1)) := by ring
        _ = Δx ^ 2 * (θL * A - θL * ∑ k ∈ Finset.Icc 1 (N - 1), τ k) := by rw [hBR1]
        _ = Δx ^ 2 * θL * (A - ∑ k ∈ Finset.Icc 1 (N - 1), τ k) := by ring
    have hg21 := hstep_g 1 (by omega)
    simp only [↓reduceIte]
    have hlin : (0 + (θL - 1) * linearErrorGreen1D N Δx θL θR τ 1) / θL -
        2 * linearErrorGreen1D N Δx θL θR τ 1 + linearErrorGreen1D N Δx θL θR τ 2 =
        (linearErrorGreen1D N Δx θL θR τ 2 - linearErrorGreen1D N Δx θL θR τ 1) -
          linearErrorGreen1D N Δx θL θR τ 1 / θL := by field_simp; ring
    rw [hlin, hg21, hg1, hsplit, Finset.sum_insert hmem]
    field_simp; ring
  · by_cases hiN : i = N - 1
    · subst hiN
      have hi1' : N - 1 ≠ 1 := by omega
      have hRNm1 : R (N - 1) = 0 := by
        dsimp only [R]
        have hemp : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := by
          ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
      have hgNm1 : linearErrorGreen1D N Δx θL θR τ (N - 1) = -(Δx ^ 2 * θR * A) := by
        rw [hg (N - 1), hRNm1]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hAD : A * D = B := div_mul_cancel₀ B hD_ne
        dsimp only [D] at hAD
        rw [hcast]
        calc Δx ^ 2 * (((N : ℝ) - 1 + θL - 1) * A - B - 0)
            = Δx ^ 2 * (A * ((N : ℝ) + θL + θR - 2) - B - θR * A) := by ring
          _ = Δx ^ 2 * (B - B - θR * A) := by rw [hAD]
          _ = -(Δx ^ 2 * θR * A) := by ring
      have hNm2_add : N - 2 + 1 = N - 1 := by omega
      have hg_step := hstep_g (N - 2) (by omega)
      rw [hNm2_add, Finset.Icc_self, Finset.sum_singleton] at hg_step
      simp only [hi1', ↓reduceIte]
      have hlin : linearErrorGreen1D N Δx θL θR τ (N - 2) -
          2 * linearErrorGreen1D N Δx θL θR τ (N - 1) +
          (0 + (θR - 1) * linearErrorGreen1D N Δx θL θR τ (N - 1)) / θR =
          -(linearErrorGreen1D N Δx θL θR τ (N - 1) / θR) -
            (linearErrorGreen1D N Δx θL θR τ (N - 1) -
              linearErrorGreen1D N Δx θL θR τ (N - 2)) := by field_simp; ring
      rw [hlin, hg_step, hgNm1]
      field_simp; ring
    · simp only [hi1, ↓reduceIte, hiN]
      have him1_add : i - 1 + 1 = i := by omega
      have hstep1 := hstep_g (i - 1) (by omega)
      have hstep2 := hstep_g i (by omega)
      rw [him1_add] at hstep1
      have hsplit : Finset.Icc i (N - 1) = insert i (Finset.Icc (i + 1) (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : i ∉ Finset.Icc (i + 1) (N - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hmem] at hstep1
      have hlin : linearErrorGreen1D N Δx θL θR τ (i - 1) -
          2 * linearErrorGreen1D N Δx θL θR τ i +
          linearErrorGreen1D N Δx θL θR τ (i + 1) =
          (linearErrorGreen1D N Δx θL θR τ (i + 1) - linearErrorGreen1D N Δx θL θR τ i) -
            (linearErrorGreen1D N Δx θL θR τ i - linearErrorGreen1D N Δx θL θR τ (i - 1)) := by
        ring
      rw [hlin, hstep2, hstep1]
      field_simp; ring

private lemma embeddedLaplacian1D_congr_on (s : BoundaryScheme) {N : ℕ} (hN : 3 ≤ N)
    (Δx θL θR φL φR : ℝ) (u v : ℕ → ℝ)
    (huv : ∀ k ∈ Finset.Icc 1 (N - 1), u k = v k) {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    embeddedLaplacian1D s N Δx θL θR φL φR u i = embeddedLaplacian1D s N Δx θL θR φL φR v i := by
  rw [Finset.mem_Icc] at hi
  have h1 : u 1 = v 1 := huv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h2 : u 2 = v 2 := huv 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hNm1 : u (N - 1) = v (N - 1) := huv (N - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hNm2 : u (N - 2) = v (N - 2) := huv (N - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp only [embeddedLaplacian1D_def]
  split_ifs with hi1 hiN
  · rw [h1, h2]
  · rw [hNm2, hNm1]
  · rw [huv (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), huv i (Finset.mem_Icc.mpr hi),
      huv (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- **Exact closed-form Green's-function characterization of the 1D linear embedded scheme
(`\label{eqn:xi_as_tau}`, Eq. (14))**: for `3 ≤ N`, `Δx ≠ 0`, `0 < θL`, and `0 < θR`, a grid
error vector `ξ` satisfies `(L ξ)_i = τ_i` on `1 ≤ i ≤ N - 1` if and only if `ξ_i` equals the
closed-form Green's-function expression `linearErrorGreen1D N Δx θL θR τ i` for all
`1 ≤ i ≤ N - 1`. -/
theorem linear_embeddedLaplacian1D_iff_linearErrorGreen1D {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ) :
    (∀ i ∈ Finset.Icc 1 (N - 1), embeddedLaplacian1D .linear N Δx θL θR 0 0 ξ i = τ i) ↔
      (∀ i ∈ Finset.Icc 1 (N - 1), ξ i = linearErrorGreen1D N Δx θL θR τ i) := by
  constructor
  · intro heq
    have hD_pos : 0 < (N : ℝ) + θL + θR - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith
    have hD_ne : (N : ℝ) + θL + θR - 2 ≠ 0 := hD_pos.ne'
    have hθL_ne : θL ≠ 0 := hθL.ne'
    have hθR_ne : θR ≠ 0 := hθR.ne'
    let H := errorFlux1D .linear N Δx θL θR ξ
    have hH1_def : H 1 = ξ 1 / (θL * Δx) := by simp only [H, errorFlux1D_def, ↓reduceIte]
    have hHN_def : H N = -ξ (N - 1) / (θR * Δx) := by
      have hN1 : N ≠ 1 := by omega
      simp only [H, errorFlux1D_def, hN1, ↓reduceIte]
    have hH1_tel : H 1 = H N - Δx * ∑ k ∈ Finset.Icc 1 (N - 1), τ k := by
      have := errorFlux1D_eq_right_sub_sum .linear hN hΔx hθL hθR ξ τ heq (j := 0) (by omega)
      simpa only [Nat.zero_add] using this
    have hξ1 : ξ 1 = θL * Δx * H N - θL * Δx ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), τ k := by
      have h1 : ξ 1 = θL * Δx * H 1 := by rw [hH1_def]; field_simp
      rw [h1, hH1_tel]; ring
    have hξ_gen : ∀ i ∈ Finset.Icc 1 (N - 1),
        ξ i = ((i : ℝ) + θL - 1) * Δx * H N -
          Δx ^ 2 * ((∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k) +
            ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have htel := error_eq_first_plus_flux_sub_double_sum .linear hN hΔx hθL hθR ξ τ heq
        (Finset.mem_Icc.mpr hi)
      rw [htel, hξ1, double_sum_Icc_eq_single_sum N τ hi.1 hi.2]
      have hsum_combine :
          θL * ∑ k ∈ Finset.Icc 1 (N - 1), τ k +
              ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) - 1) * τ k =
            ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linear_combination -Δx ^ 2 * hsum_combine
    have hξNm1_eq := hξ_gen (N - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hemp_Nm1 : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp_Nm1, Finset.sum_empty, add_zero] at hξNm1_eq
    have hξNm1_R : ξ (N - 1) = -θR * Δx * H N := by rw [hHN_def]; field_simp
    have hcast_Nm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast_Nm1] at hξNm1_eq
    have hHN_sol :
        Δx * H N = Δx ^ 2 *
          ((∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k) /
            ((N : ℝ) + θL + θR - 2)) := by
      have hlin :
          ((N : ℝ) + θL + θR - 2) * (Δx * H N) =
            Δx ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k := by
        linarith [hξNm1_eq, hξNm1_R]
      rw [← mul_div_assoc, eq_div_iff hD_ne]; linarith
    intro i hi
    rw [hξ_gen i hi, linearErrorGreen1D_def]
    have hmul :
        ((i : ℝ) + θL - 1) * Δx * H N = ((i : ℝ) + θL - 1) * (Δx * H N) := by ring
    rw [hmul, hHN_sol]; ring
  · intro hgreen i hi
    rw [embeddedLaplacian1D_congr_on .linear hN Δx θL θR 0 0 ξ
      (linearErrorGreen1D N Δx θL θR τ) hgreen hi]
    exact linearErrorGreen1D_solves hN hΔx hθL hθR τ hi

/-- Uniqueness of solutions to the 1D linear embedded discrete Poisson system. -/
theorem linear_embeddedLaplacian1D_unique {N : ℕ} {Δx θL θR φL φR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR)
    (φ1 φ2 bUsed : ℕ → ℝ)
    (h1 : ∀ i ∈ Finset.Icc 1 (N - 1), embeddedLaplacian1D .linear N Δx θL θR φL φR φ1 i = bUsed i)
    (h2 : ∀ i ∈ Finset.Icc 1 (N - 1), embeddedLaplacian1D .linear N Δx θL θR φL φR φ2 i = bUsed i) :
    ∀ i ∈ Finset.Icc 1 (N - 1), φ1 i = φ2 i := by
  have hdiff : ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .linear N Δx θL θR 0 0 (fun k ↦ φ1 k - φ2 k) i = 0 := by
    intro i hi
    have hsub := embeddedLaplacian1D_sub .linear N Δx θL θR φL φL φR φR φ1 φ2 i
    rw [sub_self, sub_self] at hsub
    rw [hsub, h1 i hi, h2 i hi, sub_self]
  have hgreen := (linear_embeddedLaplacian1D_iff_linearErrorGreen1D hN hΔx hθL hθR
    (fun k ↦ φ1 k - φ2 k) (fun _ ↦ 0)).mp hdiff
  intro i hi
  have hzi := hgreen i hi
  simp only [linearErrorGreen1D_def, mul_zero, Finset.sum_const_zero, sub_self] at hzi
  linarith

private lemma quadratic_left_boundary_rel {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ)
    (heq : ∀ k ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR 0 0 ξ k = τ k) :
    ξ 1 = θL * Δx * errorFlux1D .quadratic N Δx θL θR ξ N -
      (1 / 2 : ℝ) * θL * (1 + θL) * Δx ^ 2 * τ 1 -
      θL * Δx ^ 2 * ∑ k ∈ Finset.Icc 2 (N - 1), τ k := by
  have hθL_ne : θL ≠ 0 := hθL.ne'
  have hθL1_ne : 1 + θL ≠ 0 := by linarith
  let H := errorFlux1D .quadratic N Δx θL θR ξ
  have hH1_def : Δx * H 1 = (2 - θL) / θL * ξ 1 - (1 - θL) / (1 + θL) * ξ 2 := by
    have : H 1 = ((2 - θL) / θL * ξ 1 - (1 - θL) / (1 + θL) * ξ 2) / Δx := by
      simp only [H, errorFlux1D_def, ↓reduceIte]
    rw [this]; field_simp
  have hH1_tel : H 1 = H N - Δx * ∑ k ∈ Finset.Icc 1 (N - 1), τ k := by
    have := errorFlux1D_eq_right_sub_sum .quadratic hN hΔx hθL hθR ξ τ heq (j := 0) (by omega)
    simpa only [Nat.zero_add] using this
  have h2_ne_1 : (2 : ℕ) ≠ 1 := by omega
  have h2_ne_N : (2 : ℕ) ≠ N := by omega
  have hH2_def : ξ 2 - ξ 1 = Δx * H 2 := by
    have : H 2 = (ξ 2 - ξ 1) / Δx := by
      simp only [H, errorFlux1D_def, h2_ne_1, h2_ne_N, ↓reduceIte]
    rw [this]; field_simp
  have hH2_tel : H 2 = H N - Δx * ∑ k ∈ Finset.Icc 2 (N - 1), τ k :=
    errorFlux1D_eq_right_sub_sum .quadratic hN hΔx hθL hθR ξ τ heq (j := 1) (by omega)
  have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
  have hclr :
      θL * (1 + θL) * (Δx * H 1) =
        (2 - θL) * (1 + θL) * ξ 1 - θL * (1 - θL) * ξ 2 := by
    rw [hH1_def]; field_simp
  have hξ2 : ξ 2 = ξ 1 + Δx * (H N - Δx * ∑ k ∈ Finset.Icc 2 (N - 1), τ k) := by
    calc ξ 2 = ξ 1 + Δx * H 2 := by linarith [hH2_def]
      _ = ξ 1 + Δx * (H N - Δx * ∑ k ∈ Finset.Icc 2 (N - 1), τ k) := by rw [hH2_tel]
  have h1 :
      θL * (1 + θL) * (Δx * (H N - Δx * ∑ k ∈ Finset.Icc 1 (N - 1), τ k)) =
        (2 - θL) * (1 + θL) * ξ 1 -
          θL * (1 - θL) * (ξ 1 + Δx * (H N - Δx * ∑ k ∈ Finset.Icc 2 (N - 1), τ k)) := by
    rw [← hH1_tel, hclr, hξ2]
  rw [hsplit, Finset.sum_insert hmem] at h1
  linarith

private lemma quadratic_right_boundary_rel {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ)
    (heq : ∀ k ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR 0 0 ξ k = τ k) :
    ξ (N - 1) = -θR * Δx * errorFlux1D .quadratic N Δx θL θR ξ N +
      (1 / 2 : ℝ) * θR * (1 - θR) * Δx ^ 2 * τ (N - 1) := by
  have hθR_ne : θR ≠ 0 := hθR.ne'
  have hθR1_ne : 1 + θR ≠ 0 := by linarith
  have hN_ne_1 : N ≠ 1 := by omega
  have hNm1_ne_1 : N - 1 ≠ 1 := by omega
  have hNm1_ne_N : N - 1 ≠ N := by omega
  have hNm1_sub_1 : N - 1 - 1 = N - 2 := by omega
  let H := errorFlux1D .quadratic N Δx θL θR ξ
  have hHN_def :
      Δx * H N =
        (2 - θR) / (-θR) * ξ (N - 1) + (1 - θR) / (1 + θR) * ξ (N - 2) := by
    have : H N =
        ((2 - θR) / (-θR) * ξ (N - 1) + (1 - θR) / (1 + θR) * ξ (N - 2)) / Δx := by
      simp only [H, errorFlux1D_def, hN_ne_1, ↓reduceIte]
    rw [this]; field_simp
  have hHNm1_def : ξ (N - 1) - ξ (N - 2) = Δx * H (N - 1) := by
    have : H (N - 1) = (ξ (N - 1) - ξ (N - 2)) / Δx := by
      simp only [H, errorFlux1D_def, hNm1_ne_1, hNm1_ne_N, hNm1_sub_1, ↓reduceIte]
    rw [this]; field_simp
  have hHNm1_tel : H (N - 1) = H N - Δx * τ (N - 1) := by
    have hNm2_add : N - 2 + 1 = N - 1 := by omega
    have := errorFlux1D_eq_right_sub_sum .quadratic hN hΔx hθL hθR ξ τ heq (j := N - 2) (by omega)
    simpa only [hNm2_add, Finset.Icc_self, Finset.sum_singleton] using this
  have hclr :
      (-θR) * (1 + θR) * (Δx * H N) =
        (2 - θR) * (1 + θR) * ξ (N - 1) + (-θR) * (1 - θR) * ξ (N - 2) := by
    rw [hHN_def]; field_simp; ring
  have hξNm2 : ξ (N - 2) = ξ (N - 1) - Δx * (H N - Δx * τ (N - 1)) := by
    calc ξ (N - 2) = ξ (N - 1) - Δx * H (N - 1) := by linarith [hHNm1_def]
      _ = ξ (N - 1) - Δx * (H N - Δx * τ (N - 1)) := by rw [hHNm1_tel]
  rw [hξNm2] at hclr
  linarith

/-- **Exact right-boundary error flux for the 1D quadratic embedded scheme (Eq. (20))**:
if `(L ξ)_i = τ_i` on `1 ≤ i ≤ N - 1`, then `H_{N-1/2} = quadraticFluxRight1D N Δx θL θR τ`. -/
theorem quadratic_errorFlux1D_right_eq {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ)
    (heq : ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR 0 0 ξ i = τ i) :
    errorFlux1D .quadratic N Δx θL θR ξ N = quadraticFluxRight1D N Δx θL θR τ := by
  have hD_pos : 0 < (N : ℝ) + θL + θR - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hD_ne : (N : ℝ) + θL + θR - 2 ≠ 0 := hD_pos.ne'
  let H := errorFlux1D .quadratic N Δx θL θR ξ
  have hξ1 := quadratic_left_boundary_rel hN hΔx hθL hθR ξ τ heq
  have hξNm1_R := quadratic_right_boundary_rel hN hΔx hθL hθR ξ τ heq
  have htel := error_eq_first_plus_flux_sub_double_sum .quadratic hN hΔx hθL hθR ξ τ heq
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hemp : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [double_sum_Icc_eq_single_sum N τ (by omega) le_rfl, hemp, Finset.sum_empty, add_zero] at htel
  have hsplit1 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
  have hsplit2 : Finset.Icc 2 (N - 1) = insert (N - 1) (Finset.Icc 2 (N - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem2 : N - 1 ∉ Finset.Icc 2 (N - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert hmem1, hsplit2, Finset.sum_insert hmem2] at htel
  rw [hsplit2, Finset.sum_insert hmem2] at hξ1
  have hcast_Nm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast_Nm1] at htel
  have hsum_id :
      θL * (τ (N - 1) + ∑ k ∈ Finset.Icc 2 (N - 2), τ k) +
          ((((1 : ℕ) : ℝ) - 1) * τ 1 +
            ((((N : ℝ) - 1 - 1) * τ (N - 1)) +
              ∑ k ∈ Finset.Icc 2 (N - 2), ((k : ℝ) - 1) * τ k)) =
        ((N : ℝ) + θL - 2) * τ (N - 1) -
          ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k := by
    rw [mul_add, Finset.mul_sum]
    have h2 :
        (∑ k ∈ Finset.Icc 2 (N - 2), θL * τ k) +
          ∑ k ∈ Finset.Icc 2 (N - 2), ((k : ℝ) - 1) * τ k =
          -(∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    push_cast; linarith
  have hsub_eq : ξ (N - 1) - ξ (N - 1) = 0 := sub_self _
  conv_lhs at hsub_eq => arg 1; rw [htel, hξ1]
  conv_lhs at hsub_eq => arg 2; rw [hξNm1_R]
  have hlin :
      Δx * (((N : ℝ) + θL + θR - 2) * H N) =
        Δx * (Δx *
          (θL * (1 + θL) / 2 * τ 1 +
            (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
            ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k)) := by
    linear_combination hsub_eq + Δx ^ 2 * hsum_id
  have hHN_mul := mul_left_cancel₀ hΔx hlin
  rw [quadraticFluxRight1D_def, eq_div_iff hD_ne]; linarith

private lemma quadraticErrorGreen1D_solves {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (τ : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    embeddedLaplacian1D .quadratic N Δx θL θR 0 0 (quadraticErrorGreen1D N Δx θL θR τ) i = τ i := by
  rw [Finset.mem_Icc] at hi
  have hD_pos : 0 < (N : ℝ) + θL + θR - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hD_ne : (N : ℝ) + θL + θR - 2 ≠ 0 := hD_pos.ne'
  have hθL_ne : θL ≠ 0 := hθL.ne'
  have hθL1_ne : 1 + θL ≠ 0 := by linarith
  have hθR_ne : θR ≠ 0 := hθR.ne'
  have hθR1_ne : 1 + θR ≠ 0 := by linarith
  let F := quadraticFluxRight1D N Δx θL θR τ / Δx
  let C := -(1 / 2 : ℝ) * θL * (1 + θL) * τ 1 +
    ∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k
  let R := fun m : ℕ ↦ ∑ k ∈ Finset.Icc (m + 1) (N - 1), ((m : ℝ) - (k : ℝ)) * τ k
  have hq : ∀ m : ℕ, quadraticErrorGreen1D N Δx θL θR τ m =
      Δx ^ 2 * (((m : ℝ) + θL - 1) * F + C - R m) := by
    intro m; rw [quadraticErrorGreen1D_def]; dsimp only [F, C, R]; ring
  have hstep_q : ∀ m : ℕ, m + 1 ≤ N - 1 →
      quadraticErrorGreen1D N Δx θL θR τ (m + 1) - quadraticErrorGreen1D N Δx θL θR τ m =
        Δx ^ 2 * (F - ∑ k ∈ Finset.Icc (m + 1) (N - 1), τ k) := by
    intro m hm
    have hR := tail_sum_recurrence N τ hm
    rw [hq (m + 1), hq m]
    have hcast : (((m + 1 : ℕ) : ℝ) + θL - 1) * F - ((m : ℝ) + θL - 1) * F = F := by
      push_cast; ring
    linear_combination Δx ^ 2 * hcast - Δx ^ 2 * hR
  simp only [embeddedLaplacian1D_def, schemeGhost_quadratic, quadraticGhost_apply]
  by_cases hi1 : i = 1
  · subst hi1
    have hCR1 : C - R 1 =
        -(1 / 2 : ℝ) * θL * (1 + θL) * τ 1 - θL * ∑ k ∈ Finset.Icc 2 (N - 1), τ k := by
      dsimp only [C, R]
      rw [sub_eq_add_neg, add_assoc]
      congr 1
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    have hq1 : quadraticErrorGreen1D N Δx θL θR τ 1 =
        Δx ^ 2 * (θL * F - (1 / 2 : ℝ) * θL * (1 + θL) * τ 1 -
          θL * ∑ k ∈ Finset.Icc 2 (N - 1), τ k) := by
      rw [hq 1]
      have h1 : ((1 : ℕ) : ℝ) + θL - 1 = θL := by push_cast; ring
      rw [h1]
      calc Δx ^ 2 * (θL * F + C - R 1)
          = Δx ^ 2 * (θL * F + (C - R 1)) := by ring
        _ = Δx ^ 2 * (θL * F - (1 / 2 : ℝ) * θL * (1 + θL) * τ 1 -
              θL * ∑ k ∈ Finset.Icc 2 (N - 1), τ k) := by rw [hCR1]; ring
    have hq21 := hstep_q 1 (by omega)
    have hq2 : quadraticErrorGreen1D N Δx θL θR τ 2 =
        quadraticErrorGreen1D N Δx θL θR τ 1 +
          Δx ^ 2 * (F - ∑ k ∈ Finset.Icc 2 (N - 1), τ k) := by linarith
    simp only [↓reduceIte]
    rw [hq2, hq1]; field_simp; ring
  · by_cases hiN : i = N - 1
    · subst hiN
      have hi1' : N - 1 ≠ 1 := by omega
      have hRNm1 : R (N - 1) = 0 := by
        dsimp only [R]
        have hemp : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := by
          ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
      have hFD :
          ((N : ℝ) + θL + θR - 2) * F =
            θL * (1 + θL) / 2 * τ 1 +
              (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
              ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k := by
        dsimp only [F]
        rw [quadraticFluxRight1D_def]
        have : Δx * (θL * (1 + θL) / 2 * τ 1 +
            (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
            ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k) /
            ((N : ℝ) + θL + θR - 2) / Δx =
            (θL * (1 + θL) / 2 * τ 1 +
              (((N : ℝ) + θL - 2) + θR * (1 - θR) / 2) * τ (N - 1) -
              ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k) /
              ((N : ℝ) + θL + θR - 2) := by field_simp
        rw [this, mul_div_cancel₀ _ hD_ne]
      have hsplit2 : Finset.Icc 2 (N - 1) = insert (N - 1) (Finset.Icc 2 (N - 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem2 : N - 1 ∉ Finset.Icc 2 (N - 2) := by simp only [Finset.mem_Icc]; omega
      have hqNm1 : quadraticErrorGreen1D N Δx θL θR τ (N - 1) =
          Δx ^ 2 * (-θR * F + (1 / 2 : ℝ) * θR * (1 - θR) * τ (N - 1)) := by
        rw [hq (N - 1), hRNm1]
        dsimp only [C]
        rw [hsplit2, Finset.sum_insert hmem2]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [hcast]
        congr 1
        linarith [hFD]
      have hNm2_add : N - 2 + 1 = N - 1 := by omega
      have hq_step := hstep_q (N - 2) (by omega)
      rw [hNm2_add, Finset.Icc_self, Finset.sum_singleton] at hq_step
      have hqNm2 : quadraticErrorGreen1D N Δx θL θR τ (N - 2) =
          quadraticErrorGreen1D N Δx θL θR τ (N - 1) -
            Δx ^ 2 * (F - τ (N - 1)) := by linarith
      simp only [hi1', ↓reduceIte]
      rw [hqNm2, hqNm1]; field_simp; ring
    · simp only [hi1, ↓reduceIte, hiN]
      have him1_add : i - 1 + 1 = i := by omega
      have hstep1 := hstep_q (i - 1) (by omega)
      have hstep2 := hstep_q i (by omega)
      rw [him1_add] at hstep1
      have hsplit : Finset.Icc i (N - 1) = insert i (Finset.Icc (i + 1) (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : i ∉ Finset.Icc (i + 1) (N - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hmem] at hstep1
      have hlin : quadraticErrorGreen1D N Δx θL θR τ (i - 1) -
          2 * quadraticErrorGreen1D N Δx θL θR τ i +
          quadraticErrorGreen1D N Δx θL θR τ (i + 1) =
          (quadraticErrorGreen1D N Δx θL θR τ (i + 1) -
            quadraticErrorGreen1D N Δx θL θR τ i) -
            (quadraticErrorGreen1D N Δx θL θR τ i -
              quadraticErrorGreen1D N Δx θL θR τ (i - 1)) := by ring
      rw [hlin, hstep2, hstep1]; field_simp; ring

/-- **Exact closed-form Green's-function characterization of the 1D quadratic embedded scheme
(Eq. (21))**: for `3 ≤ N`, `Δx ≠ 0`, `0 < θL`, and `0 < θR`, a grid error vector `ξ` satisfies
`(L ξ)_i = τ_i` on `1 ≤ i ≤ N - 1` if and only if `ξ_i` equals
`quadraticErrorGreen1D N Δx θL θR τ i` for all `1 ≤ i ≤ N - 1`. -/
theorem quadratic_embeddedLaplacian1D_iff_quadraticErrorGreen1D {N : ℕ} {Δx θL θR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR) (ξ τ : ℕ → ℝ) :
    (∀ i ∈ Finset.Icc 1 (N - 1), embeddedLaplacian1D .quadratic N Δx θL θR 0 0 ξ i = τ i) ↔
      (∀ i ∈ Finset.Icc 1 (N - 1), ξ i = quadraticErrorGreen1D N Δx θL θR τ i) := by
  constructor
  · intro heq
    have hξ1 := quadratic_left_boundary_rel hN hΔx hθL hθR ξ τ heq
    have hHN := quadratic_errorFlux1D_right_eq hN hΔx hθL hθR ξ τ heq
    intro i hi
    rw [Finset.mem_Icc] at hi
    have htel := error_eq_first_plus_flux_sub_double_sum .quadratic hN hΔx hθL hθR ξ τ heq
      (Finset.mem_Icc.mpr hi)
    rw [htel, hξ1, hHN, double_sum_Icc_eq_single_sum N τ hi.1 hi.2, quadraticErrorGreen1D_def]
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem]
    have hsum_combine :
        θL * ∑ k ∈ Finset.Icc 2 (N - 1), τ k +
            ∑ k ∈ Finset.Icc 2 (N - 1), ((k : ℝ) - 1) * τ k =
          -(∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hmul :
        ((i : ℝ) - 1) * Δx * quadraticFluxRight1D N Δx θL θR τ +
            θL * Δx * quadraticFluxRight1D N Δx θL θR τ =
          Δx ^ 2 * (((i : ℝ) + θL - 1) * (quadraticFluxRight1D N Δx θL θR τ / Δx)) := by
      field_simp; ring
    have h1 : (((1 : ℕ) : ℝ) - 1) * τ 1 = 0 := by push_cast; ring
    rw [h1, zero_add]
    linear_combination hmul - Δx ^ 2 * hsum_combine
  · intro hgreen i hi
    rw [embeddedLaplacian1D_congr_on .quadratic hN Δx θL θR 0 0 ξ
      (quadraticErrorGreen1D N Δx θL θR τ) hgreen hi]
    exact quadraticErrorGreen1D_solves hN hΔx hθL hθR τ hi

/-- Uniqueness of solutions to the 1D quadratic embedded discrete Poisson system. -/
theorem quadratic_embeddedLaplacian1D_unique {N : ℕ} {Δx θL θR φL φR : ℝ}
    (hN : 3 ≤ N) (hΔx : Δx ≠ 0) (hθL : 0 < θL) (hθR : 0 < θR)
    (φ1 φ2 bUsed : ℕ → ℝ)
    (h1 : ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR φL φR φ1 i = bUsed i)
    (h2 : ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR φL φR φ2 i = bUsed i) :
    ∀ i ∈ Finset.Icc 1 (N - 1), φ1 i = φ2 i := by
  have hdiff : ∀ i ∈ Finset.Icc 1 (N - 1),
      embeddedLaplacian1D .quadratic N Δx θL θR 0 0 (fun k ↦ φ1 k - φ2 k) i = 0 := by
    intro i hi
    have hsub := embeddedLaplacian1D_sub .quadratic N Δx θL θR φL φL φR φR φ1 φ2 i
    rw [sub_self, sub_self] at hsub
    rw [hsub, h1 i hi, h2 i hi, sub_self]
  have hgreen := (quadratic_embeddedLaplacian1D_iff_quadraticErrorGreen1D hN hΔx hθL hθR
    (fun k ↦ φ1 k - φ2 k) (fun _ ↦ 0)).mp hdiff
  intro i hi
  have hzi := hgreen i hi
  simp only [quadraticErrorGreen1D_def, quadraticFluxRight1D_def, mul_zero, zero_div,
    Finset.sum_const_zero, sub_self, add_zero] at hzi
  linarith

end Papers.arxiv_2510_17580
