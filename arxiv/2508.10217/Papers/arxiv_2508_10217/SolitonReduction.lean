module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10217.RicciSoliton

/-!
# Reduced Soliton Potential System and Repaired Theorem 3.1

This module formalizes the integrated potential functions `(A, B, C)` (`eq3.3`), the reduced
system `IsWalkerReducedSolitonSystem`, general sufficiency on arbitrary open subsets `U ⊆ ℝ³`,
full equivalence on open coordinate boxes (repaired Theorem 3.1), and the quadratic-in-`y`
specialization `f(t,x,y) = a(t,x) y² + b(t,x) y + d(t,x)` from Section 3 of Diatta, Ciss, and
Diallo (`arXiv:2508.10217`).

## Main declarations

* `Papers.arxiv_2508_10217.walkerSolitonA`, `Papers.arxiv_2508_10217.walkerSolitonB`,
  `Papers.arxiv_2508_10217.walkerSolitonC`: the integrated soliton vector-field components
  (`eq3.3`, repaired).
* `Papers.arxiv_2508_10217.IsWalkerReducedSolitonSystem`: the reduced system of PDEs for
  `(H, K, N)`.
* `Papers.arxiv_2508_10217.isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem`: sufficiency of
  the reduced system on arbitrary open subsets `U ⊆ ℝ³`.
* `Papers.arxiv_2508_10217.isPseudoRicciSoliton_walkerBox3_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_walkerMetric_local_iff`: full equivalence on open
  rectangular boxes and local equivalence on arbitrary open subsets `U ⊆ ℝ³` (repaired Theorem
  3.1).
* `Papers.arxiv_2508_10217.isWalkerReducedSolitonSystem_quadY_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_quadY_of_reduced`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_quadY_walkerBox3_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_quadY_local_iff`: explicit polynomial-in-`y`
  specialization for `f(t,x,y) = a(t,x) y² + b(t,x) y + d(t,x)`.

## Source correspondence

* Section 3 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Theorem 3.1: `walkerSolitonA`, `walkerSolitonB`, `walkerSolitonC`,
    `IsWalkerReducedSolitonSystem`, `isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem`,
    `isPseudoRicciSoliton_walkerBox3_iff`, `isPseudoRicciSoliton_walkerMetric_local_iff`,
    `isWalkerReducedSolitonSystem_quadY_iff`, `isPseudoRicciSoliton_quadY_local_iff`.

## Formalization Notes

In `arXiv:2508.10217`, Theorem 3.1 (`eq3.3`):
1. Omits the factor `x` on `ε H_y(t,y)` in `A`, writes `-(1/2) a_t(t) y²` instead of
   `-(1/2) f_t(t,x,y)` (missing `-(1/2) b_t y - (1/2) d_t` and `x`-dependence), and suppresses
   the `t`-argument in `H_t(y)` and `H_y(y)` (whereas `(C1)` only forces `H_{tt} = 0`).
2. Retains `+(1/2)(a_{tx} y² + b_{tx} y + d_{tx})` and writes `ε H_y` instead of `2 ε H_y` in
   `(C5)`.
3. Uses `4 A_y` instead of `2 A_y`, writes `+ λ` instead of `- λ`, omits `B f_x`, and drops `x`
   in `ε H_{yy} x` and `-(1/2) b_t` in `-(1/2) f_{ty}` in `(C6)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold hiding IsShrinkingSoliton IsSteadySoliton IsExpandingSoliton
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. Integrated Soliton Components (`eq3.3`) and Reduced System -/

/-- Repaired first component `A(t, x, y)` of the Walker Ricci soliton field (`eq3.3`). -/
def walkerSolitonA (f H K N : E3 → ℝ) (ε lam : ℝ) (q : E3) : ℝ :=
  (lam - partialY K q) * q 0 + ε * partialY H q * q 1 - (1 / 2 : ℝ) * partialT f q + N q

theorem walkerSolitonA_def (f H K N : E3 → ℝ) (ε lam : ℝ) (q : E3) :
    walkerSolitonA f H K N ε lam q =
      (lam - partialY K q) * q 0 + ε * partialY H q * q 1 - (1 / 2 : ℝ) * partialT f q + N q := by
  rfl

/-- Second component `B(t, x, y) = (λ/2) x + H(t, y)` of the Walker Ricci soliton field
(`eq3.3`). -/
def walkerSolitonB (H : E3 → ℝ) (lam : ℝ) (q : E3) : ℝ :=
  (lam / 2) * q 1 + H q

theorem walkerSolitonB_def (H : E3 → ℝ) (lam : ℝ) (q : E3) :
    walkerSolitonB H lam q = (lam / 2) * q 1 + H q := by
  rfl

/-- Third component `C(t, x, y) = -ε H_t(t, y) x + K(y)` of the Walker Ricci soliton field
(`eq3.3`). -/
def walkerSolitonC (H K : E3 → ℝ) (ε : ℝ) (q : E3) : ℝ :=
  -ε * partialT H q * q 1 + K q

theorem walkerSolitonC_def (H K : E3 → ℝ) (ε : ℝ) (q : E3) :
    walkerSolitonC H K ε q = -ε * partialT H q * q 1 + K q := by
  rfl

/-- Smoothness of `walkerSolitonA`, `walkerSolitonB`, and `walkerSolitonC` on `U`. -/
theorem contDiffOn_walkerSoliton_components {U : Opens E3} {f H K N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hH : ContDiffOn ℝ ∞ H (U : Set E3))
    (hK : ContDiffOn ℝ ∞ K (U : Set E3)) (hN : ContDiffOn ℝ ∞ N (U : Set E3))
    (ε lam : ℝ) :
    ContDiffOn ℝ ∞ (walkerSolitonA f H K N ε lam) (U : Set E3) ∧
      ContDiffOn ℝ ∞ (walkerSolitonB H lam) (U : Set E3) ∧
      ContDiffOn ℝ ∞ (walkerSolitonC H K ε) (U : Set E3) := by
  have hA : ContDiffOn ℝ ∞ (walkerSolitonA f H K N ε lam) (U : Set E3) :=
    (((contDiffOn_const.sub (contDiffOn_partialY hK)).mul (contDiffOn_coord 0 _)).add
      ((contDiffOn_const.mul (contDiffOn_partialY hH)).mul (contDiffOn_coord 1 _))).sub
      (contDiffOn_const.mul (contDiffOn_partialT hf)) |>.add hN
  have hB : ContDiffOn ℝ ∞ (walkerSolitonB H lam) (U : Set E3) :=
    (contDiffOn_const.mul (contDiffOn_coord 1 _)).add hH
  have hC : ContDiffOn ℝ ∞ (walkerSolitonC H K ε) (U : Set E3) :=
    ((contDiffOn_const.mul (contDiffOn_partialT hH)).mul (contDiffOn_coord 1 _)).add hK
  exact ⟨hA, hB, hC⟩

/-- The reduced PDE system for `(H, K, N)` in repaired Theorem 3.1: `H = H(t, y)` with `H_{tt} = 0`,
`K = K(y)`, `N = N(x, y)`, together with the repaired conditions `(C5)` and `(C6)`. -/
def IsWalkerReducedSolitonSystem (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) : Prop :=
  ContDiffOn ℝ ∞ H (U : Set E3) ∧
  ContDiffOn ℝ ∞ K (U : Set E3) ∧
  ContDiffOn ℝ ∞ N (U : Set E3) ∧
  (∀ p ∈ (U : Set E3),
    partialX H p = 0 ∧
    partialT K p = 0 ∧
    partialX K p = 0 ∧
    partialT N p = 0 ∧
    partialT (partialT H) p = 0 ∧
    2 * ε * partialY H p - ε * f p * partialT H p + partialX N p = 0 ∧
    (-ε * partialT H p * p 1 + K p) * partialY f p +
      f p * (-2 * ε * partialY (partialT H) p * p 1 + 2 * partialY K p - lam +
        (1 / 2 : ℝ) * partialT (partialT f) p) +
      walkerSolitonA f H K N ε lam p * partialT f p +
      ((lam / 2) * p 1 + H p) * partialX f p +
      2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
        (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p) -
      (1 / (2 * ε)) * partialX (partialX f) p = 0)

theorem isWalkerReducedSolitonSystem_def (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) :
    IsWalkerReducedSolitonSystem U f H K N ε lam ↔
      ContDiffOn ℝ ∞ H (U : Set E3) ∧
      ContDiffOn ℝ ∞ K (U : Set E3) ∧
      ContDiffOn ℝ ∞ N (U : Set E3) ∧
      (∀ p ∈ (U : Set E3),
        partialX H p = 0 ∧
        partialT K p = 0 ∧
        partialX K p = 0 ∧
        partialT N p = 0 ∧
        partialT (partialT H) p = 0 ∧
        2 * ε * partialY H p - ε * f p * partialT H p + partialX N p = 0 ∧
        (-ε * partialT H p * p 1 + K p) * partialY f p +
          f p * (-2 * ε * partialY (partialT H) p * p 1 + 2 * partialY K p - lam +
            (1 / 2 : ℝ) * partialT (partialT f) p) +
          walkerSolitonA f H K N ε lam p * partialT f p +
          ((lam / 2) * p 1 + H p) * partialX f p +
          2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
            (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p) -
          (1 / (2 * ε)) * partialX (partialX f) p = 0) :=
  Iff.rfl

/-! ### 2. Repaired Theorem 3.1: Sufficiency and Box Equivalence -/

private theorem partialCoord_walkerSolitonA {U : Opens E3} {f H K N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (hH : ContDiffOn ℝ ∞ H (U : Set E3))
    (hK : ContDiffOn ℝ ∞ K (U : Set E3)) (hN : ContDiffOn ℝ ∞ N (U : Set E3))
    (ε lam : ℝ) {p : E3} (hp : p ∈ (U : Set E3))
    (hHx : ∀ q ∈ (U : Set E3), partialX H q = 0)
    (hKt : ∀ q ∈ (U : Set E3), partialT K q = 0)
    (hKx : ∀ q ∈ (U : Set E3), partialX K q = 0)
    (hNt : ∀ q ∈ (U : Set E3), partialT N q = 0) :
    partialT (walkerSolitonA f H K N ε lam) p =
        (lam - partialY K p) + ε * partialT (partialY H) p * p 1 -
          (1 / 2 : ℝ) * partialT (partialT f) p ∧
      partialX (walkerSolitonA f H K N ε lam) p =
        ε * partialY H p - (1 / 2 : ℝ) * partialX (partialT f) p + partialX N p ∧
      partialY (walkerSolitonA f H K N ε lam) p =
        -partialY (partialY K) p * p 0 + ε * partialY (partialY H) p * p 1 -
          (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p := by
  have hKy_d := differentiableAt_of_contDiffOn (contDiffOn_partialY hK) hp
  have hHy_d := differentiableAt_of_contDiffOn (contDiffOn_partialY hH) hp
  have hft_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hf) hp
  have hN_d := differentiableAt_of_contDiffOn hN hp
  have h0_d : DifferentiableAt ℝ (fun q : E3 ↦ q 0) p := differentiableAt_coord 0 p
  have h1_d : DifferentiableAt ℝ (fun q : E3 ↦ q 1) p := differentiableAt_coord 1 p
  have hterm1_d : DifferentiableAt ℝ (fun q : E3 ↦ (lam - partialY K q) * q 0) p :=
    ((differentiableAt_const lam).fun_sub hKy_d).fun_mul h0_d
  have hterm2_d : DifferentiableAt ℝ (fun q : E3 ↦ ε * partialY H q * q 1) p :=
    ((differentiableAt_const ε).fun_mul hHy_d).fun_mul h1_d
  have hterm3_d : DifferentiableAt ℝ (fun q : E3 ↦ (1 / 2 : ℝ) * partialT f q) p :=
    (differentiableAt_const _).fun_mul hft_d
  have hKy_t : partialT (partialY K) p = 0 := by
    rw [partialT_eq, partialY_eq, partialCoord_comm hK hp 0 2, ← partialT_eq]
    exact partialCoord_eq_zero_of_eqOn_zero hKt 2 hp
  have hKy_x : partialX (partialY K) p = 0 := by
    rw [partialX_eq, partialY_eq, partialCoord_comm hK hp 1 2, ← partialX_eq]
    exact partialCoord_eq_zero_of_eqOn_zero hKx 2 hp
  have hHy_x : partialX (partialY H) p = 0 := by
    rw [partialX_eq, partialY_eq, partialCoord_comm hH hp 1 2, ← partialX_eq]
    exact partialCoord_eq_zero_of_eqOn_zero hHx 2 hp
  have hdiff (i : Fin 3) :
      partialCoord i (walkerSolitonA f H K N ε lam) p =
        (partialCoord i (fun q ↦ lam - partialY K q) p * p 0 +
          (lam - partialY K p) * partialCoord i (fun q ↦ q 0) p) +
        (ε * partialCoord i (partialY H) p * p 1 +
          ε * partialY H p * partialCoord i (fun q ↦ q 1) p) -
        (1 / 2 : ℝ) * partialCoord i (partialT f) p + partialCoord i N p := by
    have hsub1 : walkerSolitonA f H K N ε lam =
        fun q ↦ (lam - partialY K q) * q 0 + ε * partialY H q * q 1 -
          (1 / 2 : ℝ) * partialT f q + N q := rfl
    rw [hsub1, partialCoord_add ((hterm1_d.fun_add hterm2_d).fun_sub hterm3_d) hN_d i,
      partialCoord_sub (hterm1_d.fun_add hterm2_d) hterm3_d i,
      partialCoord_add hterm1_d hterm2_d i,
      partialCoord_mul ((differentiableAt_const lam).fun_sub hKy_d) h0_d i,
      partialCoord_mul ((differentiableAt_const ε).fun_mul hHy_d) h1_d i,
      partialCoord_const_mul ε hHy_d i, partialCoord_const_mul (1 / 2 : ℝ) hft_d i]
  have hsub_lam (i : Fin 3) :
      partialCoord i (fun q ↦ lam - partialY K q) p = -partialCoord i (partialY K) p := by
    rw [partialCoord_sub (differentiableAt_const lam) hKy_d i, partialCoord_const, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialT_def, hdiff 0, hsub_lam 0, partialCoord_proj, partialCoord_proj]
    have hK0 : partialCoord 0 (partialY K) p = 0 := by rw [← partialT_def]; exact hKy_t
    have hN0 : partialCoord 0 N p = 0 := by rw [← partialT_def]; exact hNt p hp
    simp only [↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, hK0, neg_zero, zero_mul,
      zero_add, hN0]
    rw [← partialT_def, ← partialT_def]
  · rw [partialX_def, hdiff 1, hsub_lam 1, partialCoord_proj, partialCoord_proj]
    have hK1 : partialCoord 1 (partialY K) p = 0 := by rw [← partialX_def]; exact hKy_x
    have hH1 : partialCoord 1 (partialY H) p = 0 := by rw [← partialX_def]; exact hHy_x
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, hK1, neg_zero, zero_mul, add_zero, hH1,
      zero_add]
    rw [← partialX_def, ← partialX_def]
  · rw [partialY_def, hdiff 2, hsub_lam 2, partialCoord_proj, partialCoord_proj]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, ← partialY_def]

private theorem partialCoord_walkerSolitonB {U : Opens E3} {H : E3 → ℝ}
    (hH : ContDiffOn ℝ ∞ H (U : Set E3)) (lam : ℝ) {p : E3} (hp : p ∈ (U : Set E3))
    (hHx : ∀ q ∈ (U : Set E3), partialX H q = 0) :
    partialT (walkerSolitonB H lam) p = partialT H p ∧
      partialX (walkerSolitonB H lam) p = lam / 2 ∧
      partialY (walkerSolitonB H lam) p = partialY H p := by
  have hHd := differentiableAt_of_contDiffOn hH hp
  have h1_d : DifferentiableAt ℝ (fun q : E3 ↦ q 1) p := differentiableAt_coord 1 p
  have hlin_d : DifferentiableAt ℝ (fun q : E3 ↦ (lam / 2) * q 1) p :=
    (differentiableAt_const _).fun_mul h1_d
  have hdiff (i : Fin 3) :
      partialCoord i (walkerSolitonB H lam) p =
        (lam / 2) * partialCoord i (fun q ↦ q 1) p + partialCoord i H p := by
    have hfun : walkerSolitonB H lam = fun q ↦ (lam / 2) * q 1 + H q := rfl
    rw [hfun, partialCoord_add hlin_d hHd i, partialCoord_const_mul (lam / 2) h1_d i]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialT_def, hdiff 0, partialCoord_proj, ← partialT_def]
    simp
  · rw [partialX_def, hdiff 1, partialCoord_proj, ← partialX_def, hHx p hp]
    simp
  · rw [partialY_def, hdiff 2, partialCoord_proj, ← partialY_def]
    simp

private theorem partialCoord_walkerSolitonC {U : Opens E3} {H K : E3 → ℝ}
    (hH : ContDiffOn ℝ ∞ H (U : Set E3)) (hK : ContDiffOn ℝ ∞ K (U : Set E3))
    (ε : ℝ) {p : E3} (hp : p ∈ (U : Set E3))
    (hHx : ∀ q ∈ (U : Set E3), partialX H q = 0)
    (hKt : ∀ q ∈ (U : Set E3), partialT K q = 0)
    (hKx : ∀ q ∈ (U : Set E3), partialX K q = 0)
    (hHtt : ∀ q ∈ (U : Set E3), partialT (partialT H) q = 0) :
    partialT (walkerSolitonC H K ε) p = 0 ∧
      partialX (walkerSolitonC H K ε) p = -ε * partialT H p ∧
      partialY (walkerSolitonC H K ε) p = -ε * partialY (partialT H) p * p 1 + partialY K p := by
  have hHt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hH) hp
  have hK_d := differentiableAt_of_contDiffOn hK hp
  have h1_d : DifferentiableAt ℝ (fun q : E3 ↦ q 1) p := differentiableAt_coord 1 p
  have hHt_x : partialX (partialT H) p = 0 := by
    rw [partialX_eq, partialT_eq, partialCoord_comm hH hp 1 0, ← partialX_eq]
    exact partialCoord_eq_zero_of_eqOn_zero hHx 0 hp
  have hdiff (i : Fin 3) :
      partialCoord i (walkerSolitonC H K ε) p =
        (-ε * partialCoord i (partialT H) p * p 1 +
          -ε * partialT H p * partialCoord i (fun q ↦ q 1) p) +
        partialCoord i K p := by
    have hfun : walkerSolitonC H K ε = fun q ↦ -ε * partialT H q * q 1 + K q := rfl
    rw [hfun, partialCoord_add (((differentiableAt_const _).fun_mul hHt_d).fun_mul h1_d) hK_d i,
      partialCoord_mul ((differentiableAt_const _).fun_mul hHt_d) h1_d i,
      partialCoord_const_mul (-ε) hHt_d i]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialT_def, hdiff 0, partialCoord_proj, ← partialT_def, ← partialT_def, hHtt p hp,
      hKt p hp]
    simp
  · rw [partialX_def, hdiff 1, partialCoord_proj, ← partialX_def, ← partialX_def, hHt_x, hKx p hp]
    simp
  · rw [partialY_def, hdiff 2, partialCoord_proj, ← partialY_def, ← partialY_def]
    simp

/-- **Sufficiency direction of repaired Theorem 3.1 on arbitrary open subsets `U ⊆ ℝ³`**: if
`(H, K, N)` satisfies `IsWalkerReducedSolitonSystem U f H K N ε lam`, then `X = A ∂_t + B ∂_x +
C ∂_y` given by `walkerSolitonA/B/C` defines a Ricci soliton on `(U, g_f)`. -/
theorem isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem {U : Opens E3} {f H K N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ)
    (hsys : IsWalkerReducedSolitonSystem U f H K N ε lam) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
      (walkerField U (fun q ↦ mkWalkerPt (walkerSolitonA f H K N ε lam q)
        (walkerSolitonB H lam q) (walkerSolitonC H K ε q))) lam := by
  obtain ⟨hH, hK, hN, hcond⟩ := hsys
  obtain ⟨hA, hB, hC⟩ := contDiffOn_walkerSoliton_components hf hH hK hN ε lam
  rw [isPseudoRicciSoliton_walkerField_iff hf hA hB hC hε lam, isWalkerSolitonPDE_def]
  intro p hp
  have hHx : ∀ q ∈ (U : Set E3), partialX H q = 0 := fun q hq ↦ (hcond q hq).1
  have hKt : ∀ q ∈ (U : Set E3), partialT K q = 0 := fun q hq ↦ (hcond q hq).2.1
  have hKx : ∀ q ∈ (U : Set E3), partialX K q = 0 := fun q hq ↦ (hcond q hq).2.2.1
  have hNt : ∀ q ∈ (U : Set E3), partialT N q = 0 := fun q hq ↦ (hcond q hq).2.2.2.1
  have hHtt : ∀ q ∈ (U : Set E3), partialT (partialT H) q = 0 :=
    fun q hq ↦ (hcond q hq).2.2.2.2.1
  obtain ⟨hAt, hAx, hAy⟩ := partialCoord_walkerSolitonA hf hH hK hN ε lam hp hHx hKt hKx hNt
  obtain ⟨hBt, hBx, hBy⟩ := partialCoord_walkerSolitonB hH lam hp hHx
  obtain ⟨hCt, hCx, hCy⟩ := partialCoord_walkerSolitonC hH hK ε hp hHx hKt hKx hHtt
  have hc5 := (hcond p hp).2.2.2.2.2.1
  have hc6 := (hcond p hp).2.2.2.2.2.2
  have hHy_t : partialT (partialY H) p = partialY (partialT H) p := by
    rw [partialT_eq, partialY_eq, partialCoord_comm hH hp 0 2, ← partialY_eq, ← partialT_eq]
  have hft_x : partialX (partialT f) p = partialT (partialX f) p := by
    rw [partialX_eq, partialT_eq, partialCoord_comm hf hp 1 0, ← partialT_eq, ← partialX_eq]
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  refine ⟨hCt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBt, hCx]; ring
  · rw [hAt, hCy, hCt, hHy_t]; ring
  · rw [hBx]; field_simp
  · rw [hBy, hCx, hAx, hft_x] at *; linarith
  · have hmul_eps : (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p -
        partialX (partialX f) p) =
        (1 / 2 : ℝ) * f p * partialT (partialT f) p -
          (1 / (2 * ε)) * partialX (partialX f) p := by
      field_simp [hε0]
    rw [hAt, hAx, hAy, hBt, hBx, hBy, hCt, hCx, hCy] at *
    change (walkerSolitonA f H K N ε lam p * partialT f p +
        walkerSolitonB H lam p * partialX f p +
        walkerSolitonC H K ε p * partialY f p) +
      2 * (f p * (-ε * partialY (partialT H) p * p 1 + partialY K p) +
        (-partialY (partialY K) p * p 0 + ε * partialY (partialY H) p * p 1 -
          (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p)) +
      (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p - partialX (partialX f) p) =
      lam * f p
    rw [hmul_eps]
    dsimp only [walkerSolitonB, walkerSolitonC]
    linarith

/-- **Repaired Theorem 3.1 (full equivalence on open coordinate boxes)**: on any open box
`U = walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁` (`t₀ < t₁`, `x₀ < x₁`), a vector field `X` defines a Ricci
soliton `(U, g_f, X, λ)` if and only if `X` is smooth and has coordinate functions
`(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for smooth functions `(H, K, N)` satisfying
`IsWalkerReducedSolitonSystem`. -/
theorem isPseudoRicciSoliton_walkerBox3_iff {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁, TangentSpace I3 p)
    (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞
        (fun p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∃ H K N : E3 → ℝ,
        IsWalkerReducedSolitonSystem (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f H K N ε lam ∧
        ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 0 p =
            walkerSolitonA f H K N ε lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 1 p =
            walkerSolitonB H lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 2 p =
            walkerSolitonC H K ε p := by
  let U := walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  constructor
  · intro hsol
    rw [isPseudoRicciSoliton_walkerMetric_iff hf hε] at hsol
    obtain ⟨hX, hPDE⟩ := hsol
    rw [isWalkerSolitonPDE_def] at hPDE
    let A := walkerFieldCoeff U X 0
    let B := walkerFieldCoeff U X 1
    let C := walkerFieldCoeff U X 2
    have hA : ContDiffOn ℝ ∞ A (U : Set E3) := contDiffOn_walkerFieldCoeff hX 0
    have hB : ContDiffOn ℝ ∞ B (U : Set E3) := contDiffOn_walkerFieldCoeff hX 1
    have hC : ContDiffOn ℝ ∞ C (U : Set E3) := contDiffOn_walkerFieldCoeff hX 2
    let tStar := (t₀ + t₁) / 2
    let xStar := (x₀ + x₁) / 2
    have htStar : tStar ∈ Set.Ioo t₀ t₁ := ⟨by dsimp [tStar]; linarith, by dsimp [tStar]; linarith⟩
    have hxStar : xStar ∈ Set.Ioo x₀ x₁ := ⟨by dsimp [xStar]; linarith, by dsimp [xStar]; linarith⟩
    let H : E3 → ℝ := fun q ↦ B (sliceXMap xStar q) - (lam / 2) * xStar
    have hH_smooth : ContDiffOn ℝ ∞ H (U : Set E3) :=
      (contDiffOn_comp_sliceX hxStar hB).sub contDiffOn_const
    have hHx : ∀ p ∈ (U : Set E3), partialX H p = 0 := by
      intro p hp
      rw [partialX_def]
      change partialCoord 1 (fun y ↦ B (sliceXMap xStar y) - (lam / 2) * xStar) p = 0
      rw [partialCoord_sub (differentiableAt_of_contDiffOn (contDiffOn_comp_sliceX hxStar hB) hp)
          (differentiableAt_const ((lam / 2) * xStar)) 1, partialCoord_const, sub_zero,
        ← partialX_def]
      exact partialX_comp_sliceX_eq_zero hxStar hB hp
    have hBx : ∀ p ∈ (U : Set E3), partialX B p = lam / 2 := by
      intro p hp
      have hc4 := (hPDE p hp).2.2.2.1
      have hmul : ε * (2 * partialX B p) = ε * lam := by linarith
      have h2 := mul_left_cancel₀ hε0 hmul
      linarith
    have hB_eq : ∀ p ∈ (U : Set E3), B p = walkerSolitonB H lam p := by
      intro p hp
      have heq := eq_affineX_of_partialX_eq_const hxStar hB hBx hp
      simpa [H, walkerSolitonB_def] using heq
    have hBt_eq : ∀ p ∈ (U : Set E3), partialT B p = partialT H p := by
      intro p hp
      have heq : partialT B p = partialT (walkerSolitonB H lam) p :=
        partialT_eqOn_of_eqOn hB_eq hp
      rw [heq]
      exact (partialCoord_walkerSolitonB hH_smooth lam hp hHx).1
    have hBy_eq : ∀ p ∈ (U : Set E3), partialY B p = partialY H p := by
      intro p hp
      have heq : partialY B p = partialY (walkerSolitonB H lam) p :=
        partialY_eqOn_of_eqOn hB_eq hp
      rw [heq]
      exact (partialCoord_walkerSolitonB hH_smooth lam hp hHx).2.2
    have hHtt : ∀ p ∈ (U : Set E3), partialT (partialT H) p = 0 := by
      intro p hp
      have hc2_on : ∀ q ∈ (U : Set E3), ε * partialT H q + partialX C q = 0 := fun q hq ↦ by
        rw [← hBt_eq q hq]
        exact (hPDE q hq).2.1
      have hd := partialCoord_eq_zero_of_eqOn_zero hc2_on 0 hp
      have hHt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hH_smooth) hp
      have hCx_d := differentiableAt_of_contDiffOn (contDiffOn_partialX hC) hp
      have h1 : DifferentiableAt ℝ (fun y : E3 ↦ ε * partialT H y) p :=
        (differentiableAt_const ε).mul hHt_d
      rw [partialCoord_add h1 hCx_d 0, partialCoord_const_mul ε hHt_d 0,
        ← partialT_def, ← partialT_def] at hd
      have hCx_t : partialT (partialX C) p = 0 := by
        rw [partialT_eq, partialX_eq, partialCoord_comm hC hp 0 1, ← partialT_eq]
        exact partialCoord_eq_zero_of_eqOn_zero (fun q hq ↦ (hPDE q hq).1) 1 hp
      rw [hCx_t, add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hε0
    let R₁ : E3 → ℝ := fun q ↦ C q + ε * partialT H q * q 1
    have hR₁_smooth : ContDiffOn ℝ ∞ R₁ (U : Set E3) :=
      hC.add ((contDiffOn_const.mul (contDiffOn_partialT hH_smooth)).mul (contDiffOn_coord 1 _))
    have hR₁_t : ∀ p ∈ (U : Set E3), partialT R₁ p = 0 := by
      intro p hp
      have hC_d := differentiableAt_of_contDiffOn hC hp
      have hHt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hH_smooth) hp
      have h1_d : DifferentiableAt ℝ (fun q : E3 ↦ q 1) p := differentiableAt_coord 1 p
      rw [partialT_def]
      change partialCoord 0 (fun q ↦ C q + ε * partialT H q * q 1) p = 0
      rw [partialCoord_add hC_d (((differentiableAt_const ε).fun_mul hHt_d).fun_mul h1_d) 0,
        partialCoord_mul ((differentiableAt_const ε).fun_mul hHt_d) h1_d 0,
        partialCoord_const_mul ε hHt_d 0, partialCoord_proj, ← partialT_def, ← partialT_def,
        (hPDE p hp).1, hHtt p hp]
      simp
    have hR₁_x : ∀ p ∈ (U : Set E3), partialX R₁ p = 0 := by
      intro p hp
      have hC_d := differentiableAt_of_contDiffOn hC hp
      have hHt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hH_smooth) hp
      have h1_d : DifferentiableAt ℝ (fun q : E3 ↦ q 1) p := differentiableAt_coord 1 p
      have hHt_x : partialX (partialT H) p = 0 := by
        rw [partialX_eq, partialT_eq, partialCoord_comm hH_smooth hp 1 0, ← partialX_eq]
        exact partialCoord_eq_zero_of_eqOn_zero hHx 0 hp
      rw [partialX_def]
      change partialCoord 1 (fun q ↦ C q + ε * partialT H q * q 1) p = 0
      rw [partialCoord_add hC_d (((differentiableAt_const ε).fun_mul hHt_d).fun_mul h1_d) 1,
        partialCoord_mul ((differentiableAt_const ε).fun_mul hHt_d) h1_d 1,
        partialCoord_const_mul ε hHt_d 1, partialCoord_proj, ← partialX_def, ← partialX_def,
        hHt_x]
      have hc2 := (hPDE p hp).2.1
      rw [hBt_eq p hp] at hc2
      simp only [↓reduceIte, mul_zero, zero_mul, mul_one, zero_add]
      linarith
    let K : E3 → ℝ := fun q ↦ R₁ (sliceTXMap tStar xStar q)
    have hK_smooth : ContDiffOn ℝ ∞ K (U : Set E3) :=
      contDiffOn_comp_sliceTX htStar hxStar hR₁_smooth
    have hKt : ∀ p ∈ (U : Set E3), partialT K p = 0 :=
      fun p hp ↦ partialT_comp_sliceTX_eq_zero htStar hxStar hR₁_smooth hp
    have hKx : ∀ p ∈ (U : Set E3), partialX K p = 0 :=
      fun p hp ↦ partialX_comp_sliceTX_eq_zero htStar hxStar hR₁_smooth hp
    have hC_eq : ∀ p ∈ (U : Set E3), C p = walkerSolitonC H K ε p := by
      intro p hp
      have hp_box := hp
      rw [SetLike.mem_coe, mem_walkerBox3] at hp_box
      have hT : R₁ p = R₁ (sliceTMap tStar p) :=
        eq_sliceT_of_partialT_eq_zero htStar hR₁_smooth hR₁_t hp
      have hs_mem : sliceTMap tStar p ∈ (U : Set E3) := by
        rw [SetLike.mem_coe, mem_walkerBox3, sliceTMap_apply]
        simp only [mkWalkerPt_zero, mkWalkerPt_one, mkWalkerPt_two]
        exact ⟨htStar, hp_box.2.1, hp_box.2.2⟩
      have hX_sl : R₁ (sliceTMap tStar p) = R₁ (sliceXMap xStar (sliceTMap tStar p)) :=
        eq_sliceX_of_partialX_eq_zero hxStar hR₁_smooth hR₁_x hs_mem
      rw [sliceXMap_sliceTMap] at hX_sl
      have hR_eq : R₁ p = K p := hT.trans hX_sl
      dsimp only [R₁] at hR_eq
      rw [walkerSolitonC_def]
      linarith
    have hCy_eq : ∀ p ∈ (U : Set E3), partialY C p = partialY (walkerSolitonC H K ε) p :=
      fun p hp ↦ partialY_eqOn_of_eqOn hC_eq hp
    let R₂ : E3 → ℝ := fun q ↦
      A q - ((lam - partialY K q) * q 0 + ε * partialY H q * q 1 - (1 / 2 : ℝ) * partialT f q)
    have hR₂_smooth : ContDiffOn ℝ ∞ R₂ (U : Set E3) := by
      have hsub : ContDiffOn ℝ ∞ (fun q ↦ (lam - partialY K q) * q 0 +
          ε * partialY H q * q 1 - (1 / 2 : ℝ) * partialT f q) (U : Set E3) :=
        (((contDiffOn_const.sub (contDiffOn_partialY hK_smooth)).mul (contDiffOn_coord 0 _)).add
          ((contDiffOn_const.mul (contDiffOn_partialY hH_smooth)).mul (contDiffOn_coord 1 _))).sub
          (contDiffOn_const.mul (contDiffOn_partialT hf))
      exact hA.sub hsub
    have hR₂_t : ∀ p ∈ (U : Set E3), partialT R₂ p = 0 := by
      intro p hp
      have h0_eq : (fun q ↦ (lam - partialY K q) * q 0 + ε * partialY H q * q 1 -
          (1 / 2 : ℝ) * partialT f q) = walkerSolitonA f H K (fun _ ↦ 0) ε lam := by
        funext q; simp [walkerSolitonA_def]
      have hA_d := differentiableAt_of_contDiffOn hA hp
      have hzero_d : ContDiffOn ℝ ∞ (fun _ : E3 ↦ (0 : ℝ)) (U : Set E3) := contDiffOn_const
      have hSt := (partialCoord_walkerSolitonA hf hH_smooth hK_smooth hzero_d ε lam hp hHx hKt hKx
        (fun q _ ↦ by rw [partialT_def]; exact partialCoord_const 0 0 q)).1
      rw [partialT_def]
      have hR₂_sub : partialCoord 0 R₂ p =
          partialCoord 0 A p - partialCoord 0 (walkerSolitonA f H K (fun _ ↦ 0) ε lam) p := by
        have hfun : R₂ = fun q ↦ A q - walkerSolitonA f H K (fun _ ↦ 0) ε lam q := by
          funext q; simp [R₂, walkerSolitonA_def]
        rw [hfun, partialCoord_sub hA_d _ 0]
        exact differentiableAt_of_contDiffOn
          (contDiffOn_walkerSoliton_components hf hH_smooth hK_smooth hzero_d ε lam).1 hp
      rw [hR₂_sub, ← partialT_def, ← partialT_def, hSt]
      have hc3 := (hPDE p hp).2.2.1
      have hCy := (partialCoord_walkerSolitonC hH_smooth hK_smooth ε hp hHx hKt hKx hHtt).2.2
      rw [hCy_eq p hp] at hc3
      rw [hCy, (hPDE p hp).1, mul_zero, add_zero] at hc3
      have hHy_t : partialT (partialY H) p = partialY (partialT H) p := by
        rw [partialT_eq, partialY_eq, partialCoord_comm hH_smooth hp 0 2, ← partialY_eq,
          ← partialT_eq]
      rw [hHy_t]
      linarith
    let N : E3 → ℝ := fun q ↦ R₂ (sliceTMap tStar q)
    have hN_smooth : ContDiffOn ℝ ∞ N (U : Set E3) :=
      contDiffOn_comp_sliceT htStar hR₂_smooth
    have hNt : ∀ p ∈ (U : Set E3), partialT N p = 0 :=
      fun p hp ↦ partialT_comp_sliceT_eq_zero htStar hR₂_smooth hp
    have hA_eq : ∀ p ∈ (U : Set E3), A p = walkerSolitonA f H K N ε lam p := by
      intro p hp
      have heq := eq_sliceT_of_partialT_eq_zero htStar hR₂_smooth hR₂_t hp
      change R₂ p = N p at heq
      dsimp only [R₂] at heq
      rw [walkerSolitonA_def]
      linarith
    refine ⟨hX, H, K, N, ⟨hH_smooth, hK_smooth, hN_smooth, fun p hp ↦ ?_⟩,
      fun p hp ↦ ⟨hA_eq p hp, hB_eq p hp, hC_eq p hp⟩⟩
    obtain ⟨_, hAx, hAy⟩ :=
      partialCoord_walkerSolitonA hf hH_smooth hK_smooth hN_smooth ε lam hp hHx hKt hKx hNt
    obtain ⟨_, _, hCy⟩ :=
      partialCoord_walkerSolitonC hH_smooth hK_smooth ε hp hHx hKt hKx hHtt
    have hAx_eq : partialX A p = partialX (walkerSolitonA f H K N ε lam) p :=
      partialX_eqOn_of_eqOn hA_eq hp
    have hAy_eq : partialY A p = partialY (walkerSolitonA f H K N ε lam) p :=
      partialY_eqOn_of_eqOn hA_eq hp
    have hCx_eq : partialX C p = partialX (walkerSolitonC H K ε) p :=
      partialX_eqOn_of_eqOn hC_eq hp
    have hCx := (partialCoord_walkerSolitonC hH_smooth hK_smooth ε hp hHx hKt hKx hHtt).2.1
    have hft_x : partialX (partialT f) p = partialT (partialX f) p := by
      rw [partialX_eq, partialT_eq, partialCoord_comm hf hp 1 0, ← partialT_eq, ← partialX_eq]
    have hc5 := (hPDE p hp).2.2.2.2.1
    have hc6 := (hPDE p hp).2.2.2.2.2
    change ε * partialY B p + f p * partialX C p + partialX A p +
        (1 / 2 : ℝ) * partialT (partialX f) p = 0 at hc5
    change (A p * partialT f p + B p * partialX f p + C p * partialY f p) +
        2 * (f p * partialY C p + partialY A p) +
        (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p - partialX (partialX f) p) =
        lam * f p at hc6
    rw [hBy_eq p hp, hCx_eq, hCx, hAx_eq, hAx, hft_x] at hc5
    rw [hA_eq p hp, hB_eq p hp, hC_eq p hp, hCy_eq p hp, hCy, hAy_eq, hAy] at hc6
    have hmul_eps : (1 / (2 * ε)) * (ε * f p * partialT (partialT f) p -
        partialX (partialX f) p) =
        (1 / 2 : ℝ) * f p * partialT (partialT f) p -
          (1 / (2 * ε)) * partialX (partialX f) p := by
      field_simp [hε0]
    rw [hmul_eps] at hc6
    dsimp only [walkerSolitonB, walkerSolitonC] at hc6
    refine ⟨hHx p hp, hKt p hp, hKx p hp, hNt p hp, hHtt p hp, by linarith, by linarith⟩
  · rintro ⟨_, H, K, N, hsys, heq⟩
    have hsol' := isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf hε lam hsys
    refine hsol'.congr_field ?_
    funext p
    apply (walkerTangentEquiv p).injective
    rw [walkerTangentEquiv_walkerField]
    obtain ⟨hAp, hBp, hCp⟩ := heq p.1 p.2
    simp only [walkerFieldCoeff_coe] at hAp hBp hCp
    ext i
    fin_cases i
    · simpa using hAp.symm
    · simpa using hBp.symm
    · simpa using hCp.symm

private theorem exists_walkerBox3_subset_of_mem_opens {U : Opens E3} {p : E3}
    (hp : p ∈ (U : Set E3)) :
    ∃ (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ),
      t₀ < t₁ ∧ x₀ < x₁ ∧
        p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) ∧
        (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) ⊆ (U : Set E3) := by
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  let δ : ℝ := r / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨p 0 - δ, p 0 + δ, p 1 - δ, p 1 + δ, p 2 - δ, p 2 + δ, by linarith, by linarith, ?_, ?_⟩
  · simp only [SetLike.mem_coe, mem_walkerBox3, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro q hq
    rw [SetLike.mem_coe, mem_walkerBox3, Set.mem_Ioo, Set.mem_Ioo, Set.mem_Ioo] at hq
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : ‖(q - p) 0‖ ^ 2 < δ ^ 2 := by
      have hi : |q 0 - p 0| < δ := abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply, sq_lt_sq, abs_abs, abs_of_pos hδ]
      exact hi
    have h1 : ‖(q - p) 1‖ ^ 2 < δ ^ 2 := by
      have hi : |q 1 - p 1| < δ := abs_lt.mpr ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply, sq_lt_sq, abs_abs, abs_of_pos hδ]
      exact hi
    have h2 : ‖(q - p) 2‖ ^ 2 < δ ^ 2 := by
      have hi : |q 2 - p 2| < δ := abs_lt.mpr ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply, sq_lt_sq, abs_abs, abs_of_pos hδ]
      exact hi
    have hsq : ‖q - p‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hs : (∑ i : Fin 3, ‖(q - p) i‖ ^ 2) < 3 * δ ^ 2 := by
        rw [Fin.sum_univ_three]
        linarith
      have hr : (3 * δ ^ 2 : ℝ) < r ^ 2 := by
        dsimp [δ]
        nlinarith [hrpos]
      exact hs.trans hr
    have hn : ‖q - p‖ < r := by
      nlinarith [norm_nonneg (q - p), hrpos]
    exact hn

/-- **Repaired Theorem 3.1 (local equivalence on arbitrary open subsets `U ⊆ ℝ³`)**: on any
open subset `U : Opens E3`, `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is smooth and
around every point `p ∈ U` there is an open neighborhood `V ⊆ U` on which `X` has coordinate
functions `(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for smooth `(H, K, N)` solving
`IsWalkerReducedSolitonSystem V f H K N ε lam`. -/
theorem isPseudoRicciSoliton_walkerMetric_local_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∀ p ∈ (U : Set E3), ∃ V : Opens E3, p ∈ (V : Set E3) ∧ (V : Set E3) ⊆ (U : Set E3) ∧
        ∃ H K N : E3 → ℝ,
          IsWalkerReducedSolitonSystem V f H K N ε lam ∧
          ∀ q ∈ (V : Set E3),
            walkerFieldCoeff U X 0 q = walkerSolitonA f H K N ε lam q ∧
            walkerFieldCoeff U X 1 q = walkerSolitonB H lam q ∧
            walkerFieldCoeff U X 2 q = walkerSolitonC H K ε q := by
  constructor
  · intro hsol
    rw [isPseudoRicciSoliton_walkerMetric_iff hf hε] at hsol
    obtain ⟨hX, hPDE⟩ := hsol
    rw [isWalkerSolitonPDE_def] at hPDE
    refine ⟨hX, fun p hp ↦ ?_⟩
    obtain ⟨t₀, t₁, x₀, x₁, y₀, y₁, ht, hx, hpV, hVU⟩ := exists_walkerBox3_subset_of_mem_opens hp
    let V : Opens E3 := walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁
    let X_V := walkerField V (fun q ↦ mkWalkerPt
      (walkerFieldCoeff U X 0 q) (walkerFieldCoeff U X 1 q) (walkerFieldCoeff U X 2 q))
    have hA : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 0) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 0).mono hVU
    have hB : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 1) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 1).mono hVU
    have hC : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 2) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 2).mono hVU
    have hsolV : IsPseudoRicciSoliton (walkerMetric V f (hf.mono hVU) ε hε) X_V lam := by
      rw [isPseudoRicciSoliton_walkerField_iff (hf.mono hVU) hA hB hC hε lam,
        isWalkerSolitonPDE_def]
      exact fun q hq ↦ hPDE q (hVU hq)
    obtain ⟨_, H, K, N, hsys, heq⟩ :=
      (isPseudoRicciSoliton_walkerBox3_iff ht hx (hf.mono hVU) hε X_V lam).1 hsolV
    refine ⟨V, hpV, hVU, H, K, N, hsys, fun q hq ↦ ?_⟩
    obtain ⟨h0, h1, h2⟩ := heq q hq
    have hcoeff (i : Fin 3) : walkerFieldCoeff V X_V i q = walkerFieldCoeff U X i q := by
      change walkerFieldCoeff V X_V i (⟨q, hq⟩ : V).1 = walkerFieldCoeff U X i q
      rw [walkerFieldCoeff_coe]
      dsimp only [X_V]
      rw [walkerTangentEquiv_walkerField]
      fin_cases i <;> simp
    change walkerFieldCoeff V X_V 0 q = _ at h0
    change walkerFieldCoeff V X_V 1 q = _ at h1
    change walkerFieldCoeff V X_V 2 q = _ at h2
    rw [hcoeff 0] at h0
    rw [hcoeff 1] at h1
    rw [hcoeff 2] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨hX, hloc⟩
    rw [isPseudoRicciSoliton_walkerMetric_iff hf hε]
    refine ⟨hX, ?_⟩
    rw [isWalkerSolitonPDE_def]
    intro p hp
    obtain ⟨V, hpV, hVU, H, K, N, hsys, heq⟩ := hloc p hp
    have hsolV := isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem (hf.mono hVU) hε lam hsys
    have hfield_eq :
        walkerField V (fun q ↦ mkWalkerPt (walkerSolitonA f H K N ε lam q)
          (walkerSolitonB H lam q) (walkerSolitonC H K ε q)) =
        walkerField V (fun q ↦ mkWalkerPt (walkerFieldCoeff U X 0 q)
          (walkerFieldCoeff U X 1 q) (walkerFieldCoeff U X 2 q)) := by
      funext q
      obtain ⟨h0, h1, h2⟩ := heq q.1 q.2
      simp [walkerField_def, h0, h1, h2]
    have hsolV' := hsolV.congr_field hfield_eq
    have hA : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 0) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 0).mono hVU
    have hB : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 1) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 1).mono hVU
    have hC : ContDiffOn ℝ ∞ (walkerFieldCoeff U X 2) (V : Set E3) :=
      (contDiffOn_walkerFieldCoeff hX 2).mono hVU
    rw [isPseudoRicciSoliton_walkerField_iff (hf.mono hVU) hA hB hC hε lam,
      isWalkerSolitonPDE_def] at hsolV'
    exact hsolV' p hpV

/-! ### 3. Quadratic-in-`y` Specialization (`f(t,x,y) = a(t,x) y² + b(t,x) y + d(t,x)`) -/

/-- **Quadratic-in-`y` specialization of Theorem 3.1**: when `f(t,x,y) = a(t,x) y² + b(t,x) y +
d(t,x)` with smooth `a, b, d` independent of `y`, the repaired `(C5)` and `(C6)` conditions take
their explicit polynomial form in `y`. -/
theorem isWalkerReducedSolitonSystem_quadY_iff {U : Opens E3} {f a b d H K N : E3 → ℝ}
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hay : ∀ q ∈ (U : Set E3), partialY a q = 0)
    (hby : ∀ q ∈ (U : Set E3), partialY b q = 0)
    (hdy : ∀ q ∈ (U : Set E3), partialY d q = 0)
    (ε lam : ℝ) :
    IsWalkerReducedSolitonSystem U f H K N ε lam ↔
      ContDiffOn ℝ ∞ H (U : Set E3) ∧
      ContDiffOn ℝ ∞ K (U : Set E3) ∧
      ContDiffOn ℝ ∞ N (U : Set E3) ∧
      (∀ p ∈ (U : Set E3),
        partialX H p = 0 ∧
        partialT K p = 0 ∧
        partialX K p = 0 ∧
        partialT N p = 0 ∧
        partialT (partialT H) p = 0 ∧
        (-ε * a p * partialT H p) * p 2 ^ 2 + (-ε * b p * partialT H p) * p 2 +
          (-ε * d p * partialT H p + 2 * ε * partialY H p + partialX N p) = 0 ∧
        (-ε * partialT H p * p 1 + K p) * partialY f p +
          f p * (-2 * ε * partialY (partialT H) p * p 1 + 2 * partialY K p - lam +
            (1 / 2 : ℝ) * partialT (partialT f) p) +
          ((lam - partialY K p) * p 0 + ε * partialY H p * p 1 -
            (1 / 2 : ℝ) * (partialT a p * p 2 ^ 2 + partialT b p * p 2 + partialT d p) + N p) *
            partialT f p +
          ((lam / 2) * p 1 + H p) * partialX f p +
          2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
            partialT a p * p 2 - (1 / 2 : ℝ) * partialT b p + partialY N p) -
          (1 / (2 * ε)) * partialX (partialX f) p = 0) := by
  have hft_on : ∀ p ∈ (U : Set E3),
      partialT f p = partialT a p * p 2 ^ 2 + partialT b p * p 2 + partialT d p := by
    intro p hp
    have heq := partialCoord_eqOn_of_eqOn hf_eq 0 hp
    have ha_d := differentiableAt_of_contDiffOn ha hp
    have hb_d := differentiableAt_of_contDiffOn hb hp
    have hd_d := differentiableAt_of_contDiffOn hd hp
    have hy_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2) p := differentiableAt_coord 2 p
    have hy2_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2 ^ 2) p := by
      simpa only [sq] using hy_d.fun_mul hy_d
    have hterm1 : DifferentiableAt ℝ (fun q : E3 ↦ a q * q 2 ^ 2) p := ha_d.fun_mul hy2_d
    have hterm2 : DifferentiableAt ℝ (fun q : E3 ↦ b q * q 2) p := hb_d.fun_mul hy_d
    rw [partialT_def, heq, partialCoord_add (hterm1.fun_add hterm2) hd_d 0,
      partialCoord_add hterm1 hterm2 0, partialCoord_mul ha_d hy2_d 0, partialCoord_mul hb_d hy_d 0]
    have hy2_t : partialCoord 0 (fun q : E3 ↦ q 2 ^ 2) p = 0 := by
      have hsq : (fun q : E3 ↦ q 2 ^ 2) = fun q : E3 ↦ q 2 * q 2 := by funext q; ring
      rw [hsq, partialCoord_mul hy_d hy_d 0, partialCoord_proj]
      simp
    rw [hy2_t, partialCoord_proj, ← partialT_def, ← partialT_def, ← partialT_def]
    simp
  have hfty_on : ∀ p ∈ (U : Set E3),
      partialY (partialT f) p = 2 * partialT a p * p 2 + partialT b p := by
    intro p hp
    have heq := partialCoord_eqOn_of_eqOn hft_on 2 hp
    have hat_d := differentiableAt_of_contDiffOn (contDiffOn_partialT ha) hp
    have hbt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hb) hp
    have hdt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hd) hp
    have hy_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2) p := differentiableAt_coord 2 p
    have hy2_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2 ^ 2) p := by
      simpa only [sq] using hy_d.fun_mul hy_d
    have hterm1 : DifferentiableAt ℝ (fun q : E3 ↦ partialT a q * q 2 ^ 2) p := hat_d.fun_mul hy2_d
    have hterm2 : DifferentiableAt ℝ (fun q : E3 ↦ partialT b q * q 2) p := hbt_d.fun_mul hy_d
    have hat_y : partialY (partialT a) p = 0 := by
      rw [partialY_eq, partialT_eq, partialCoord_comm ha hp 2 0, ← partialY_eq]
      exact partialCoord_eq_zero_of_eqOn_zero hay 0 hp
    have hbt_y : partialY (partialT b) p = 0 := by
      rw [partialY_eq, partialT_eq, partialCoord_comm hb hp 2 0, ← partialY_eq]
      exact partialCoord_eq_zero_of_eqOn_zero hby 0 hp
    have hdt_y : partialY (partialT d) p = 0 := by
      rw [partialY_eq, partialT_eq, partialCoord_comm hd hp 2 0, ← partialY_eq]
      exact partialCoord_eq_zero_of_eqOn_zero hdy 0 hp
    rw [partialY_def, heq, partialCoord_add (hterm1.fun_add hterm2) hdt_d 2,
      partialCoord_add hterm1 hterm2 2, partialCoord_mul hat_d hy2_d 2,
      partialCoord_mul hbt_d hy_d 2]
    have hy2_y : partialCoord 2 (fun q : E3 ↦ q 2 ^ 2) p = 2 * p 2 := by
      have hsq : (fun q : E3 ↦ q 2 ^ 2) = fun q : E3 ↦ q 2 * q 2 := by funext q; ring
      rw [hsq, partialCoord_mul hy_d hy_d 2, partialCoord_proj]
      simp; ring
    rw [hy2_y, partialCoord_proj, ← partialY_def, ← partialY_def, ← partialY_def,
      hat_y, hbt_y, hdt_y]
    simp; ring
  simp only [IsWalkerReducedSolitonSystem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun p hp ↦ ?_
  have hfp := hf_eq p hp
  have hftp := hft_on p hp
  have hftyp := hfty_on p hp
  simp only [walkerSolitonA_def]
  rw [hfp, hftp, hftyp]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;> refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- **Repaired Theorem 3.1 (box equivalence for `f(t, x, y) = a(t, x) y² + b(t, x) y + d(t, x)`)**:
on any open box `U = walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁` (`t₀ < t₁`, `x₀ < x₁`), when `a, b, d` are
smooth and independent of `y`, `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is smooth
and has coordinate functions `(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for smooth
`(H, K, N)` satisfying the explicit polynomial-in-`y` reduced equations. -/
theorem isPseudoRicciSoliton_quadY_walkerBox3_iff {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (ha : ContDiffOn ℝ ∞ a (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hb : ContDiffOn ℝ ∞ b (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ContDiffOn ℝ ∞ d (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hf_eq : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
      f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hay : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialY a q = 0)
    (hby : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialY b q = 0)
    (hdy : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialY d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁, TangentSpace I3 p)
    (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞
        (fun p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∃ H K N : E3 → ℝ,
        (ContDiffOn ℝ ∞ H (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) ∧
          ContDiffOn ℝ ∞ K (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) ∧
          ContDiffOn ℝ ∞ N (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) ∧
          ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
            partialX H p = 0 ∧
            partialT K p = 0 ∧
            partialX K p = 0 ∧
            partialT N p = 0 ∧
            partialT (partialT H) p = 0 ∧
            (-ε * a p * partialT H p) * p 2 ^ 2 + (-ε * b p * partialT H p) * p 2 +
              (-ε * d p * partialT H p + 2 * ε * partialY H p + partialX N p) = 0 ∧
            (-ε * partialT H p * p 1 + K p) * partialY f p +
              f p * (-2 * ε * partialY (partialT H) p * p 1 + 2 * partialY K p - lam +
                (1 / 2 : ℝ) * partialT (partialT f) p) +
              ((lam - partialY K p) * p 0 + ε * partialY H p * p 1 -
                (1 / 2 : ℝ) * (partialT a p * p 2 ^ 2 + partialT b p * p 2 + partialT d p) +
                N p) * partialT f p +
              ((lam / 2) * p 1 + H p) * partialX f p +
              2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
                partialT a p * p 2 - (1 / 2 : ℝ) * partialT b p + partialY N p) -
              (1 / (2 * ε)) * partialX (partialX f) p = 0) ∧
        ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 0 p =
            walkerSolitonA f H K N ε lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 1 p =
            walkerSolitonB H lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 2 p =
            walkerSolitonC H K ε p := by
  rw [isPseudoRicciSoliton_walkerBox3_iff ht hx hf hε X lam]
  refine and_congr_right fun _ ↦ exists₃_congr fun H K N ↦ ?_
  rw [isWalkerReducedSolitonSystem_quadY_iff ha hb hd hf_eq hay hby hdy ε lam]

/-- **Sufficiency direction of repaired Theorem 3.1 (quadratic-in-`y`) on arbitrary open subsets
`U ⊆ ℝ³`**: if `(H, K, N)` satisfies the polynomial-in-`y` reduced equations for
`f(t,x,y) = a(t,x) y² + b(t,x) y + d(t,x)` on `U`, then `X` defines a Ricci soliton on
`(U, g_f)`. -/
theorem isPseudoRicciSoliton_quadY_of_reduced {U : Opens E3} {f a b d H K N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hay : ∀ q ∈ (U : Set E3), partialY a q = 0)
    (hby : ∀ q ∈ (U : Set E3), partialY b q = 0)
    (hdy : ∀ q ∈ (U : Set E3), partialY d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ)
    (hH : ContDiffOn ℝ ∞ H (U : Set E3)) (hK : ContDiffOn ℝ ∞ K (U : Set E3))
    (hN : ContDiffOn ℝ ∞ N (U : Set E3))
    (hcond : ∀ p ∈ (U : Set E3),
      partialX H p = 0 ∧
      partialT K p = 0 ∧
      partialX K p = 0 ∧
      partialT N p = 0 ∧
      partialT (partialT H) p = 0 ∧
      (-ε * a p * partialT H p) * p 2 ^ 2 + (-ε * b p * partialT H p) * p 2 +
        (-ε * d p * partialT H p + 2 * ε * partialY H p + partialX N p) = 0 ∧
      (-ε * partialT H p * p 1 + K p) * partialY f p +
        f p * (-2 * ε * partialY (partialT H) p * p 1 + 2 * partialY K p - lam +
          (1 / 2 : ℝ) * partialT (partialT f) p) +
        ((lam - partialY K p) * p 0 + ε * partialY H p * p 1 -
          (1 / 2 : ℝ) * (partialT a p * p 2 ^ 2 + partialT b p * p 2 + partialT d p) +
          N p) * partialT f p +
        ((lam / 2) * p 1 + H p) * partialX f p +
        2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
          partialT a p * p 2 - (1 / 2 : ℝ) * partialT b p + partialY N p) -
        (1 / (2 * ε)) * partialX (partialX f) p = 0) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
      (walkerField U (fun q ↦ mkWalkerPt (walkerSolitonA f H K N ε lam q)
        (walkerSolitonB H lam q) (walkerSolitonC H K ε q))) lam := by
  apply isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf hε lam
  exact (isWalkerReducedSolitonSystem_quadY_iff ha hb hd hf_eq hay hby hdy ε lam).2
    ⟨hH, hK, hN, hcond⟩

/-- **Repaired Theorem 3.1 (local equivalence on arbitrary open subsets `U ⊆ ℝ³` for
`f(t, x, y) = a(t, x) y² + b(t, x) y + d(t, x)`)**: on any open subset `U : Opens E3`, when
`a, b, d` are smooth and independent of `y`, `(U, g_f, X, λ)` is a Ricci soliton if and only if
`X` is smooth and locally on open neighborhoods `V ⊆ U` has coordinate functions
`(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for smooth `(H, K, N)` satisfying the explicit
polynomial-in-`y` reduced equations. -/
theorem isPseudoRicciSoliton_quadY_local_iff {U : Opens E3} {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hay : ∀ q ∈ (U : Set E3), partialY a q = 0)
    (hby : ∀ q ∈ (U : Set E3), partialY b q = 0)
    (hdy : ∀ q ∈ (U : Set E3), partialY d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∀ p ∈ (U : Set E3), ∃ V : Opens E3, p ∈ (V : Set E3) ∧ (V : Set E3) ⊆ (U : Set E3) ∧
        ∃ H K N : E3 → ℝ,
          (ContDiffOn ℝ ∞ H (V : Set E3) ∧
            ContDiffOn ℝ ∞ K (V : Set E3) ∧
            ContDiffOn ℝ ∞ N (V : Set E3) ∧
            ∀ q ∈ (V : Set E3),
              partialX H q = 0 ∧
              partialT K q = 0 ∧
              partialX K q = 0 ∧
              partialT N q = 0 ∧
              partialT (partialT H) q = 0 ∧
              (-ε * a q * partialT H q) * q 2 ^ 2 + (-ε * b q * partialT H q) * q 2 +
                (-ε * d q * partialT H q + 2 * ε * partialY H q + partialX N q) = 0 ∧
              (-ε * partialT H q * q 1 + K q) * partialY f q +
                f q * (-2 * ε * partialY (partialT H) q * q 1 + 2 * partialY K q - lam +
                  (1 / 2 : ℝ) * partialT (partialT f) q) +
                ((lam - partialY K q) * q 0 + ε * partialY H q * q 1 -
                  (1 / 2 : ℝ) * (partialT a q * q 2 ^ 2 + partialT b q * q 2 + partialT d q) +
                  N q) * partialT f q +
                ((lam / 2) * q 1 + H q) * partialX f q +
                2 * (ε * partialY (partialY H) q * q 1 - partialY (partialY K) q * q 0 -
                  partialT a q * q 2 - (1 / 2 : ℝ) * partialT b q + partialY N q) -
                (1 / (2 * ε)) * partialX (partialX f) q = 0) ∧
          ∀ q ∈ (V : Set E3),
            walkerFieldCoeff U X 0 q = walkerSolitonA f H K N ε lam q ∧
            walkerFieldCoeff U X 1 q = walkerSolitonB H lam q ∧
            walkerFieldCoeff U X 2 q = walkerSolitonC H K ε q := by
  rw [isPseudoRicciSoliton_walkerMetric_local_iff hf hε X lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦
    exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr_right fun hVU ↦
      exists₃_congr fun H K N ↦ ?_
  rw [isWalkerReducedSolitonSystem_quadY_iff (ha.mono hVU) (hb.mono hVU) (hd.mono hVU)
    (fun q hq ↦ hf_eq q (hVU hq)) (fun q hq ↦ hay q (hVU hq))
    (fun q hq ↦ hby q (hVU hq)) (fun q hq ↦ hdy q (hVU hq)) ε lam]

end Papers.arxiv_2508_10217

end
