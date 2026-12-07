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

public import Papers.arxiv_2508_10217.SolitonReduction

/-!
# Specializations to `x`-Independent, Flat, and Strict 3D Walker Manifolds & Soliton Witnesses

This module formalizes Corollaries 3.2, 3.3, and 3.4 (`eq3.7`, `eq3.8`, `eq3.12`) of Section 3 of
Diatta, Ciss, and Diallo (`arXiv:2508.10217`), together with explicit constructive existence
theorems for non-trivial (non-Einstein) shrinking, steady, and expanding Ricci solitons on
three-dimensional Lorentzian Walker manifolds.

## Main declarations

* `Papers.arxiv_2508_10217.IsWalkerReducedSolitonSystemIndepX`,
  `Papers.arxiv_2508_10217.isWalkerReducedSolitonSystem_of_partialX_eq_zero_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_of_isWalkerReducedSolitonSystemIndepX`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_indepX_quadY_walkerBox3_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_indepX_quadY_local_iff`: repaired
  Corollary 3.2 (`eq3.7`) for `f(t,x,y) = a(t) y² + b(t) y + d(t)`.
* `Papers.arxiv_2508_10217.walkerFlatSolitonA`,
  `Papers.arxiv_2508_10217.IsFlatWalkerReducedSolitonSystem`,
  `Papers.arxiv_2508_10217.isWalkerReducedSolitonSystem_flat_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_of_isFlatWalkerReducedSolitonSystem`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_flat_quadY_walkerBox3_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_flat_quadY_local_iff`: repaired
  Corollary 3.3 (`eq3.8`) for flat 3D Walker manifolds `f(y) = α y² + β y + γ`.
* `Papers.arxiv_2508_10217.IsStrictWalkerReducedSolitonSystem`,
  `Papers.arxiv_2508_10217.isWalkerReducedSolitonSystem_strict_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_of_isStrictWalkerReducedSolitonSystem`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_strict_quadY_walkerBox3_iff`,
  `Papers.arxiv_2508_10217.isPseudoRicciSoliton_strict_quadY_local_iff`: repaired
  Corollary 3.4 (`eq3.12`) for strict 3D Walker manifolds `f(x,y) = a(x) y² + b(x) y + d(x)`.
* `Papers.arxiv_2508_10217.exists_nontrivial_lorentzian_walker_ricciSoliton`,
  `Papers.arxiv_2508_10217.exists_nontrivial_lorentzian_walker_shrinking_soliton`,
  `Papers.arxiv_2508_10217.exists_nontrivial_lorentzian_walker_steady_soliton`,
  `Papers.arxiv_2508_10217.exists_nontrivial_lorentzian_walker_expanding_soliton`,
  `Papers.arxiv_2508_10217.exists_nontrivial_nonstrict_lorentzian_walker_shrinking_soliton`:
  explicit non-Einstein shrinking (`λ > 0`), steady (`λ = 0`), and expanding (`λ < 0`) Ricci
  solitons on 3D Lorentzian Walker manifolds (`ε = 1`, signature `(2, 1)`).

## Source correspondence

* Section 3 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Corollary 3.2: `IsWalkerReducedSolitonSystemIndepX`,
    `isPseudoRicciSoliton_of_isWalkerReducedSolitonSystemIndepX`,
    `isPseudoRicciSoliton_indepX_quadY_walkerBox3_iff`,
    `isPseudoRicciSoliton_indepX_quadY_local_iff`.
  - Corollary 3.3: `IsFlatWalkerReducedSolitonSystem`,
    `isPseudoRicciSoliton_of_isFlatWalkerReducedSolitonSystem`,
    `isPseudoRicciSoliton_flat_quadY_walkerBox3_iff`,
    `isPseudoRicciSoliton_flat_quadY_local_iff`.
  - Corollary 3.4: `IsStrictWalkerReducedSolitonSystem`,
    `isPseudoRicciSoliton_of_isStrictWalkerReducedSolitonSystem`,
    `isPseudoRicciSoliton_strict_quadY_walkerBox3_iff`,
    `isPseudoRicciSoliton_strict_quadY_local_iff`.
  - Abstract and Section 2 existence of non-trivial (non-Einstein) Ricci solitons on 3D
    Lorentzian Walker manifolds: `exists_nontrivial_lorentzian_walker_ricciSoliton` and
    shrinking/steady/expanding specializations.

## Formalization Notes

In `arXiv:2508.10217`:
1. Corollary 3.2 (`eq3.7`) inherits the typos from Theorem 3.1 (`x` missing on `ε H_y` in `A`,
   `-(1/2) a_t(t) y²` instead of `-(1/2) f_t`, `ε H_y` instead of `2 ε H_y` in `(C5)`, `+ λ`
   instead of `- λ` and factor `4` instead of `2` in `(C6)`).
2. Corollary 3.3 (`eq3.8`) drops `ε H_y(y) x` from `A` and replaces `(λ - K_y(y)) t` by
   `(λ / 2) t` in `eq3.8` (contradicting `eq3.11` in its own proof), and writes `+ λ` instead of
   `- λ` in `(C''6)`.
3. Corollary 3.4 (`eq3.12`) omits `x` on `ε H_y` in `A`, writes `ε H_y` instead of `2 ε H_y` in
   `(C5)`, omits the `(B f_x)` directional-derivative term `((λ / 2) x + H) f_x`, uses `+ λ`
   instead of `- λ`, and uses factor `4` instead of `2` in `(C6)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold hiding IsShrinkingSoliton IsSteadySoliton IsExpandingSoliton
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. Corollary 3.2: `x`-Independent Defining Function `f(t, y)` (`eq3.7`) -/

/-- Reduced PDE system for `(H, K, N)` in repaired Corollary 3.2 when `∂_x f = 0`
(`f = f(t, y)`). -/
def IsWalkerReducedSolitonSystemIndepX (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) : Prop :=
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
      2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
        (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p) = 0)

theorem isWalkerReducedSolitonSystemIndepX_def (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) :
    IsWalkerReducedSolitonSystemIndepX U f H K N ε lam ↔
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
          2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 -
            (1 / 2 : ℝ) * partialY (partialT f) p + partialY N p) = 0) :=
  Iff.rfl

/-- Equivalence between `IsWalkerReducedSolitonSystem` and `IsWalkerReducedSolitonSystemIndepX`
whenever `∂_x f = 0` on `U`. -/
theorem isWalkerReducedSolitonSystem_of_partialX_eq_zero_iff {U : Opens E3} {f H K N : E3 → ℝ}
    (hfx : ∀ q ∈ (U : Set E3), partialX f q = 0) (ε lam : ℝ) :
    IsWalkerReducedSolitonSystem U f H K N ε lam ↔
      IsWalkerReducedSolitonSystemIndepX U f H K N ε lam := by
  have hfxx : ∀ p ∈ (U : Set E3), partialX (partialX f) p = 0 := by
    intro p hp
    rw [partialX_def]
    exact partialCoord_eq_zero_of_eqOn_zero hfx 1 hp
  rw [isWalkerReducedSolitonSystem_def, isWalkerReducedSolitonSystemIndepX_def]
  constructor
  · rintro ⟨hH, hK, hN, hcond⟩
    refine ⟨hH, hK, hN, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcond p hp
    rw [hfx p hp, hfxx p hp] at h7
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    linarith
  · rintro ⟨hH, hK, hN, hcond⟩
    refine ⟨hH, hK, hN, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcond p hp
    rw [hfx p hp, hfxx p hp]
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    linarith

private theorem partialCoord_quadY_eq_zero {U : Opens E3} {f a b d : E3 → ℝ}
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (i : Fin 3) (hi : i ≠ 2)
    (hai : ∀ q ∈ (U : Set E3), partialCoord i a q = 0)
    (hbi : ∀ q ∈ (U : Set E3), partialCoord i b q = 0)
    (hdi : ∀ q ∈ (U : Set E3), partialCoord i d q = 0)
    {p : E3} (hp : p ∈ (U : Set E3)) :
    partialCoord i f p = 0 := by
  have heq := partialCoord_eqOn_of_eqOn hf_eq i hp
  have ha_d := differentiableAt_of_contDiffOn ha hp
  have hb_d := differentiableAt_of_contDiffOn hb hp
  have hd_d := differentiableAt_of_contDiffOn hd hp
  have hy_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2) p := differentiableAt_coord 2 p
  have hy2_d : DifferentiableAt ℝ (fun q : E3 ↦ q 2 ^ 2) p := by
    simpa only [sq] using hy_d.fun_mul hy_d
  have hy2_i : partialCoord i (fun q : E3 ↦ q 2 ^ 2) p = 0 := by
    have hsq : (fun q : E3 ↦ q 2 ^ 2) = fun q : E3 ↦ q 2 * q 2 := by funext q; ring
    rw [hsq, partialCoord_mul hy_d hy_d i, partialCoord_proj]
    simp [hi]
  rw [heq,
    partialCoord_add ((ha_d.fun_mul hy2_d).fun_add (hb_d.fun_mul hy_d)) hd_d i,
    partialCoord_add (ha_d.fun_mul hy2_d) (hb_d.fun_mul hy_d) i,
    partialCoord_mul ha_d hy2_d i, partialCoord_mul hb_d hy_d i,
    hy2_i, partialCoord_proj, hai p hp, hbi p hp, hdi p hp]
  simp [hi]

/-- **Repaired Corollary 3.2 (box equivalence for `f(t, x, y) = a y² + b y + d` with
`∂_x a = ∂_x b = ∂_x d = 0`)**: on any open box `U = walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁` (`t₀ < t₁`,
`x₀ < x₁`), when `a, b, d` are smooth and independent of `x` (in particular for
`f(t, x, y) = a(t) y² + b(t) y + d`), `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is
smooth and has coordinate functions `(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for
`(H, K, N)` solving the repaired `x`-independent reduced system. -/
theorem isPseudoRicciSoliton_indepX_quadY_walkerBox3_iff {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (ha : ContDiffOn ℝ ∞ a (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hb : ContDiffOn ℝ ∞ b (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ContDiffOn ℝ ∞ d (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hf_eq : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
      f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hax : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX a q = 0)
    (hbx : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX b q = 0)
    (hdx : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁, TangentSpace I3 p)
    (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞
        (fun p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∃ H K N : E3 → ℝ,
        IsWalkerReducedSolitonSystemIndepX (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f H K N ε lam ∧
        ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 0 p =
            walkerSolitonA f H K N ε lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 1 p =
            walkerSolitonB H lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 2 p =
            walkerSolitonC H K ε p := by
  let U := walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁
  have hfx : ∀ p ∈ (U : Set E3), partialX f p = 0 := fun p hp ↦
    (partialX_def f p).trans (partialCoord_quadY_eq_zero ha hb hd hf_eq 1 (by decide)
      (fun q hq ↦ (partialX_def a q).symm.trans (hax q hq))
      (fun q hq ↦ (partialX_def b q).symm.trans (hbx q hq))
      (fun q hq ↦ (partialX_def d q).symm.trans (hdx q hq)) hp)
  rw [isPseudoRicciSoliton_walkerBox3_iff ht hx hf hε X lam]
  refine and_congr_right fun _ ↦ exists₃_congr fun H K N ↦ ?_
  rw [isWalkerReducedSolitonSystem_of_partialX_eq_zero_iff hfx ε lam]

/-- **Sufficiency direction of repaired Corollary 3.2 on arbitrary open subsets `U ⊆ ℝ³`**: when
`∂_x f = 0` on `U` and `(H, K, N)` satisfies `IsWalkerReducedSolitonSystemIndepX U f H K N ε lam`,
`X` defines a Ricci soliton on `(U, g_f)`. -/
theorem isPseudoRicciSoliton_of_isWalkerReducedSolitonSystemIndepX {U : Opens E3}
    {f H K N : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hfx : ∀ q ∈ (U : Set E3), partialX f q = 0) {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ)
    (hsys : IsWalkerReducedSolitonSystemIndepX U f H K N ε lam) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
      (walkerField U (fun q ↦ mkWalkerPt (walkerSolitonA f H K N ε lam q)
        (walkerSolitonB H lam q) (walkerSolitonC H K ε q))) lam :=
  isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf hε lam
    ((isWalkerReducedSolitonSystem_of_partialX_eq_zero_iff hfx ε lam).2 hsys)

/-- **Repaired Corollary 3.2 (local equivalence on arbitrary open subsets `U ⊆ ℝ³` for
`f(t, x, y) = a y² + b y + d` with `∂_x a = ∂_x b = ∂_x d = 0`)**: on any open subset
`U : Opens E3`, `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is smooth and locally on
open neighborhoods `V ⊆ U` has coordinate functions
`(walkerSolitonA, walkerSolitonB, walkerSolitonC)` for `(H, K, N)` solving the repaired
`x`-independent reduced system. -/
theorem isPseudoRicciSoliton_indepX_quadY_local_iff {U : Opens E3} {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hax : ∀ q ∈ (U : Set E3), partialX a q = 0)
    (hbx : ∀ q ∈ (U : Set E3), partialX b q = 0)
    (hdx : ∀ q ∈ (U : Set E3), partialX d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∀ p ∈ (U : Set E3), ∃ V : Opens E3, p ∈ (V : Set E3) ∧ (V : Set E3) ⊆ (U : Set E3) ∧
        ∃ H K N : E3 → ℝ,
          IsWalkerReducedSolitonSystemIndepX V f H K N ε lam ∧
          ∀ q ∈ (V : Set E3),
            walkerFieldCoeff U X 0 q = walkerSolitonA f H K N ε lam q ∧
            walkerFieldCoeff U X 1 q = walkerSolitonB H lam q ∧
            walkerFieldCoeff U X 2 q = walkerSolitonC H K ε q := by
  have hfx : ∀ p ∈ (U : Set E3), partialX f p = 0 := fun p hp ↦
    (partialX_def f p).trans (partialCoord_quadY_eq_zero ha hb hd hf_eq 1 (by decide)
      (fun q hq ↦ (partialX_def a q).symm.trans (hax q hq))
      (fun q hq ↦ (partialX_def b q).symm.trans (hbx q hq))
      (fun q hq ↦ (partialX_def d q).symm.trans (hdx q hq)) hp)
  rw [isPseudoRicciSoliton_walkerMetric_local_iff hf hε X lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦
    exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr_right fun hVU ↦
      exists₃_congr fun H K N ↦ ?_
  rw [isWalkerReducedSolitonSystem_of_partialX_eq_zero_iff (fun q hq ↦ hfx q (hVU hq)) ε lam]

/-! ### 2. Corollary 3.3: Flat 3D Walker Manifolds `f(y) = α y² + β y + γ` (`eq3.8`) -/

/-- Repaired first component `A(t, x, y) = (λ - K_y(y)) t + ε H_y(t, y) x + F(x, y)` for
time-independent Walker defining functions (`∂_t f = 0`, Corollaries 3.3 and 3.4). -/
def walkerFlatSolitonA (H K F : E3 → ℝ) (ε lam : ℝ) (q : E3) : ℝ :=
  (lam - partialY K q) * q 0 + ε * partialY H q * q 1 + F q

theorem walkerFlatSolitonA_def (H K F : E3 → ℝ) (ε lam : ℝ) (q : E3) :
    walkerFlatSolitonA H K F ε lam q =
      (lam - partialY K q) * q 0 + ε * partialY H q * q 1 + F q := by
  rfl

theorem walkerSolitonA_eq_walkerFlatSolitonA {f H K F : E3 → ℝ} (ε lam : ℝ) {q : E3}
    (hft : partialT f q = 0) :
    walkerSolitonA f H K F ε lam q = walkerFlatSolitonA H K F ε lam q := by
  rw [walkerSolitonA_def, walkerFlatSolitonA_def, hft]
  ring

/-- Reduced PDE system for `(H, K, F)` in repaired Corollary 3.3 when `∂_t f = 0` and `∂_x f = 0`
(`f = f(y)`). Differentiating `(C5)` in `t` forces `H_{ty} = 0` automatically. -/
def IsFlatWalkerReducedSolitonSystem (U : Opens E3) (f H K F : E3 → ℝ) (ε lam : ℝ) : Prop :=
  ContDiffOn ℝ ∞ H (U : Set E3) ∧
  ContDiffOn ℝ ∞ K (U : Set E3) ∧
  ContDiffOn ℝ ∞ F (U : Set E3) ∧
  (∀ p ∈ (U : Set E3),
    partialX H p = 0 ∧
    partialT K p = 0 ∧
    partialX K p = 0 ∧
    partialT F p = 0 ∧
    partialT (partialT H) p = 0 ∧
    partialY (partialT H) p = 0 ∧
    2 * ε * partialY H p - ε * f p * partialT H p + partialX F p = 0 ∧
    (-ε * partialT H p * p 1 + K p) * partialY f p +
      f p * (2 * partialY K p - lam) +
      2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 + partialY F p) = 0)

theorem isFlatWalkerReducedSolitonSystem_def (U : Opens E3) (f H K F : E3 → ℝ) (ε lam : ℝ) :
    IsFlatWalkerReducedSolitonSystem U f H K F ε lam ↔
      ContDiffOn ℝ ∞ H (U : Set E3) ∧
      ContDiffOn ℝ ∞ K (U : Set E3) ∧
      ContDiffOn ℝ ∞ F (U : Set E3) ∧
      (∀ p ∈ (U : Set E3),
        partialX H p = 0 ∧
        partialT K p = 0 ∧
        partialX K p = 0 ∧
        partialT F p = 0 ∧
        partialT (partialT H) p = 0 ∧
        partialY (partialT H) p = 0 ∧
        2 * ε * partialY H p - ε * f p * partialT H p + partialX F p = 0 ∧
        (-ε * partialT H p * p 1 + K p) * partialY f p +
          f p * (2 * partialY K p - lam) +
          2 * (ε * partialY (partialY H) p * p 1 -
            partialY (partialY K) p * p 0 + partialY F p) = 0) :=
  Iff.rfl

private theorem partialY_partialT_eq_zero_of_c5_time_indep {U : Opens E3} {f H N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hH : ContDiffOn ℝ ∞ H (U : Set E3)) (hN : ContDiffOn ℝ ∞ N (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1)
    (hft : ∀ q ∈ (U : Set E3), partialT f q = 0)
    (hNt : ∀ q ∈ (U : Set E3), partialT N q = 0)
    (hHtt : ∀ q ∈ (U : Set E3), partialT (partialT H) q = 0)
    (hc5 : ∀ q ∈ (U : Set E3), 2 * ε * partialY H q - ε * f q * partialT H q + partialX N q = 0)
    {p : E3} (hp : p ∈ (U : Set E3)) :
    partialY (partialT H) p = 0 := by
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  have hd := partialCoord_eq_zero_of_eqOn_zero hc5 0 hp
  have hHy_d := differentiableAt_of_contDiffOn (contDiffOn_partialY hH) hp
  have hHt_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hH) hp
  have hNx_d := differentiableAt_of_contDiffOn (contDiffOn_partialX hN) hp
  have hf_d := differentiableAt_of_contDiffOn hf hp
  rw [partialCoord_add
    (((differentiableAt_const (2 * ε)).fun_mul hHy_d).fun_sub
      (((differentiableAt_const ε).fun_mul hf_d).fun_mul hHt_d)) hNx_d 0,
    partialCoord_sub ((differentiableAt_const (2 * ε)).fun_mul hHy_d)
      (((differentiableAt_const ε).fun_mul hf_d).fun_mul hHt_d) 0,
    partialCoord_const_mul (2 * ε) hHy_d 0,
    partialCoord_mul ((differentiableAt_const ε).fun_mul hf_d) hHt_d 0,
    partialCoord_const_mul ε hf_d 0,
    ← partialT_def, ← partialT_def, ← partialT_def, ← partialT_def] at hd
  have hNx_t : partialT (partialX N) p = 0 := by
    rw [partialT_eq, partialX_eq, partialCoord_comm hN hp 0 1, ← partialT_eq]
    exact partialCoord_eq_zero_of_eqOn_zero hNt 1 hp
  rw [hft p hp, hHtt p hp, hNx_t] at hd
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at hd
  have hHy_t : partialT (partialY H) p = 0 :=
    (mul_eq_zero.mp hd).resolve_left (mul_ne_zero two_ne_zero hε0)
  rw [partialY_eq, partialT_eq, partialCoord_comm hH hp 2 0]
  rw [partialT_eq, partialY_eq] at hHy_t
  exact hHy_t

/-- Equivalence between `IsWalkerReducedSolitonSystem` and `IsFlatWalkerReducedSolitonSystem`
whenever `∂_t f = 0` and `∂_x f = 0` on `U` (`ε² = 1`). -/
theorem isWalkerReducedSolitonSystem_flat_iff {U : Opens E3} {f H K F : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hft : ∀ q ∈ (U : Set E3), partialT f q = 0)
    (hfx : ∀ q ∈ (U : Set E3), partialX f q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ) :
    IsWalkerReducedSolitonSystem U f H K F ε lam ↔
      IsFlatWalkerReducedSolitonSystem U f H K F ε lam := by
  have hftt : ∀ p ∈ (U : Set E3), partialT (partialT f) p = 0 := fun p hp ↦ by
    rw [partialT_def]; exact partialCoord_eq_zero_of_eqOn_zero hft 0 hp
  have hfxx : ∀ p ∈ (U : Set E3), partialX (partialX f) p = 0 := fun p hp ↦ by
    rw [partialX_def]; exact partialCoord_eq_zero_of_eqOn_zero hfx 1 hp
  have hfty : ∀ p ∈ (U : Set E3), partialY (partialT f) p = 0 := fun p hp ↦ by
    rw [partialY_def]; exact partialCoord_eq_zero_of_eqOn_zero hft 2 hp
  rw [isWalkerReducedSolitonSystem_def, isFlatWalkerReducedSolitonSystem_def]
  constructor
  · rintro ⟨hH, hK, hF, hcond⟩
    refine ⟨hH, hK, hF, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcond p hp
    have hHty : partialY (partialT H) p = 0 :=
      partialY_partialT_eq_zero_of_c5_time_indep hf hH hF hε hft
        (fun q hq ↦ (hcond q hq).2.2.2.1) (fun q hq ↦ (hcond q hq).2.2.2.2.1)
        (fun q hq ↦ (hcond q hq).2.2.2.2.2.1) hp
    rw [hft p hp, hfx p hp, hftt p hp, hfxx p hp, hfty p hp, hHty] at h7
    refine ⟨h1, h2, h3, h4, h5, hHty, h6, ?_⟩
    linarith
  · rintro ⟨hH, hK, hF, hcond⟩
    refine ⟨hH, hK, hF, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, hHty, h6, h7⟩ := hcond p hp
    rw [hft p hp, hfx p hp, hftt p hp, hfxx p hp, hfty p hp, hHty]
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    linarith

/-- **Repaired Corollary 3.3 (box equivalence for flat 3D Walker manifolds
`f(y) = α y² + β y + γ`)**: on any open box `U = walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁` (`t₀ < t₁`,
`x₀ < x₁`), `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is smooth and has coordinate
functions `(walkerFlatSolitonA, walkerSolitonB, walkerSolitonC)` for `(H, K, F)` solving
`IsFlatWalkerReducedSolitonSystem`. -/
theorem isPseudoRicciSoliton_flat_quadY_walkerBox3_iff {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) (α β γ : ℝ)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁, TangentSpace I3 p)
    (lam : ℝ) :
    IsPseudoRicciSoliton
        (walkerMetric (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁)
          (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ)
          (contDiff_quadY α β γ).contDiffOn ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞
        (fun p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∃ H K F : E3 → ℝ,
        IsFlatWalkerReducedSolitonSystem (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁)
          (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ) H K F ε lam ∧
        ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 0 p =
            walkerFlatSolitonA H K F ε lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 1 p =
            walkerSolitonB H lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 2 p =
            walkerSolitonC H K ε p := by
  let f : E3 → ℝ := fun q ↦ α * q 2 ^ 2 + β * q 2 + γ
  have hf : ContDiffOn ℝ ∞ f (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) :=
    (contDiff_quadY α β γ).contDiffOn
  have hft : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT f p = 0 := by
    intro p _
    rw [← mkWalkerPt_eta p]
    refine partialT_eq_of_hasDerivAt
      ((contDiff_quadY α β γ).differentiable (by simp) _).hasFDerivAt.differentiableAt ?_
    dsimp [f]; simp [hasDerivAt_const]
  have hfx : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX f p = 0 := by
    intro p _
    rw [← mkWalkerPt_eta p]
    refine partialX_eq_of_hasDerivAt
      ((contDiff_quadY α β γ).differentiable (by simp) _).hasFDerivAt.differentiableAt ?_
    dsimp [f]; simp [hasDerivAt_const]
  rw [isPseudoRicciSoliton_walkerBox3_iff ht hx hf hε X lam]
  refine and_congr_right fun _ ↦ exists₃_congr fun H K F ↦ ?_
  rw [isWalkerReducedSolitonSystem_flat_iff hf hft hfx hε lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  rw [walkerSolitonA_eq_walkerFlatSolitonA ε lam (hft p hp)]

/-- **Sufficiency direction of repaired Corollary 3.3 on arbitrary open subsets `U ⊆ ℝ³`**: when
`∂_t f = 0` and `∂_x f = 0` on `U` and `(H, K, F)` satisfies
`IsFlatWalkerReducedSolitonSystem U f H K F ε lam`, `X` defines a Ricci soliton on `(U, g_f)`.
-/
theorem isPseudoRicciSoliton_of_isFlatWalkerReducedSolitonSystem {U : Opens E3}
    {f H K F : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hft : ∀ q ∈ (U : Set E3), partialT f q = 0)
    (hfx : ∀ q ∈ (U : Set E3), partialX f q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ)
    (hsys : IsFlatWalkerReducedSolitonSystem U f H K F ε lam) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
      (walkerField U (fun q ↦ mkWalkerPt (walkerFlatSolitonA H K F ε lam q)
        (walkerSolitonB H lam q) (walkerSolitonC H K ε q))) lam := by
  have hsys' : IsWalkerReducedSolitonSystem U f H K F ε lam :=
    (isWalkerReducedSolitonSystem_flat_iff hf hft hfx hε lam).2 hsys
  have hsol := isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf hε lam hsys'
  refine hsol.congr_field ?_
  funext p
  simp [walkerField_def, walkerSolitonA_eq_walkerFlatSolitonA ε lam (hft p.1 p.2)]

/-- **Repaired Corollary 3.3 (local equivalence on arbitrary open subsets `U ⊆ ℝ³` for flat 3D
Walker manifolds `f(y) = α y² + β y + γ`)**: on any open subset `U : Opens E3`, `(U, g_f, X, λ)`
is a Ricci soliton if and only if `X` is smooth and locally on open neighborhoods `V ⊆ U` has
coordinate functions `(walkerFlatSolitonA, walkerSolitonB, walkerSolitonC)` for `(H, K, F)`
solving `IsFlatWalkerReducedSolitonSystem`. -/
theorem isPseudoRicciSoliton_flat_quadY_local_iff {U : Opens E3} (α β γ : ℝ)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton
        (walkerMetric U (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ)
          (contDiff_quadY α β γ).contDiffOn ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∀ p ∈ (U : Set E3), ∃ V : Opens E3, p ∈ (V : Set E3) ∧ (V : Set E3) ⊆ (U : Set E3) ∧
        ∃ H K F : E3 → ℝ,
          IsFlatWalkerReducedSolitonSystem V
            (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ) H K F ε lam ∧
          ∀ q ∈ (V : Set E3),
            walkerFieldCoeff U X 0 q = walkerFlatSolitonA H K F ε lam q ∧
            walkerFieldCoeff U X 1 q = walkerSolitonB H lam q ∧
            walkerFieldCoeff U X 2 q = walkerSolitonC H K ε q := by
  let f : E3 → ℝ := fun q ↦ α * q 2 ^ 2 + β * q 2 + γ
  have hf : ContDiffOn ℝ ∞ f (U : Set E3) := (contDiff_quadY α β γ).contDiffOn
  have hft : ∀ p : E3, partialT f p = 0 := by
    intro p
    rw [← mkWalkerPt_eta p]
    refine partialT_eq_of_hasDerivAt
      ((contDiff_quadY α β γ).differentiable (by simp) _).hasFDerivAt.differentiableAt ?_
    dsimp [f]; simp [hasDerivAt_const]
  have hfx : ∀ p : E3, partialX f p = 0 := by
    intro p
    rw [← mkWalkerPt_eta p]
    refine partialX_eq_of_hasDerivAt
      ((contDiff_quadY α β γ).differentiable (by simp) _).hasFDerivAt.differentiableAt ?_
    dsimp [f]; simp [hasDerivAt_const]
  rw [isPseudoRicciSoliton_walkerMetric_local_iff hf hε X lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦
    exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr_right fun hVU ↦
      exists₃_congr fun H K F ↦ ?_
  rw [isWalkerReducedSolitonSystem_flat_iff (hf.mono hVU) (fun q _ ↦ hft q)
    (fun q _ ↦ hfx q) hε lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
  rw [walkerSolitonA_eq_walkerFlatSolitonA ε lam (hft q)]

/-! ### 3. Corollary 3.4: Strict 3D Walker Manifolds `f(x, y) = a(x) y² + b(x) y + d(x)` -/

/-- Reduced PDE system for `(H, K, N)` in repaired Corollary 3.4 when `∂_t f = 0` (`f = f(x, y)`,
strict Walker manifold). Differentiating `(C5)` in `t` forces `H_{ty} = 0` automatically. -/
def IsStrictWalkerReducedSolitonSystem (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) : Prop :=
  ContDiffOn ℝ ∞ H (U : Set E3) ∧
  ContDiffOn ℝ ∞ K (U : Set E3) ∧
  ContDiffOn ℝ ∞ N (U : Set E3) ∧
  (∀ p ∈ (U : Set E3),
    partialX H p = 0 ∧
    partialT K p = 0 ∧
    partialX K p = 0 ∧
    partialT N p = 0 ∧
    partialT (partialT H) p = 0 ∧
    partialY (partialT H) p = 0 ∧
    2 * ε * partialY H p - ε * f p * partialT H p + partialX N p = 0 ∧
    (-ε * partialT H p * p 1 + K p) * partialY f p +
      f p * (2 * partialY K p - lam) +
      ((lam / 2) * p 1 + H p) * partialX f p +
      2 * (ε * partialY (partialY H) p * p 1 - partialY (partialY K) p * p 0 + partialY N p) -
      (1 / (2 * ε)) * partialX (partialX f) p = 0)

theorem isStrictWalkerReducedSolitonSystem_def (U : Opens E3) (f H K N : E3 → ℝ) (ε lam : ℝ) :
    IsStrictWalkerReducedSolitonSystem U f H K N ε lam ↔
      ContDiffOn ℝ ∞ H (U : Set E3) ∧
      ContDiffOn ℝ ∞ K (U : Set E3) ∧
      ContDiffOn ℝ ∞ N (U : Set E3) ∧
      (∀ p ∈ (U : Set E3),
        partialX H p = 0 ∧
        partialT K p = 0 ∧
        partialX K p = 0 ∧
        partialT N p = 0 ∧
        partialT (partialT H) p = 0 ∧
        partialY (partialT H) p = 0 ∧
        2 * ε * partialY H p - ε * f p * partialT H p + partialX N p = 0 ∧
        (-ε * partialT H p * p 1 + K p) * partialY f p +
          f p * (2 * partialY K p - lam) +
          ((lam / 2) * p 1 + H p) * partialX f p +
          2 * (ε * partialY (partialY H) p * p 1 -
            partialY (partialY K) p * p 0 + partialY N p) -
          (1 / (2 * ε)) * partialX (partialX f) p = 0) :=
  Iff.rfl

/-- Equivalence between `IsWalkerReducedSolitonSystem` and `IsStrictWalkerReducedSolitonSystem`
whenever `∂_t f = 0` on `U` (`ε² = 1`). -/
theorem isWalkerReducedSolitonSystem_strict_iff {U : Opens E3} {f H K N : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hft : ∀ q ∈ (U : Set E3), partialT f q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ) :
    IsWalkerReducedSolitonSystem U f H K N ε lam ↔
      IsStrictWalkerReducedSolitonSystem U f H K N ε lam := by
  have hftt : ∀ p ∈ (U : Set E3), partialT (partialT f) p = 0 := fun p hp ↦ by
    rw [partialT_def]; exact partialCoord_eq_zero_of_eqOn_zero hft 0 hp
  have hfty : ∀ p ∈ (U : Set E3), partialY (partialT f) p = 0 := fun p hp ↦ by
    rw [partialY_def]; exact partialCoord_eq_zero_of_eqOn_zero hft 2 hp
  rw [isWalkerReducedSolitonSystem_def, isStrictWalkerReducedSolitonSystem_def]
  constructor
  · rintro ⟨hH, hK, hN, hcond⟩
    refine ⟨hH, hK, hN, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcond p hp
    have hHty : partialY (partialT H) p = 0 :=
      partialY_partialT_eq_zero_of_c5_time_indep hf hH hN hε hft
        (fun q hq ↦ (hcond q hq).2.2.2.1) (fun q hq ↦ (hcond q hq).2.2.2.2.1)
        (fun q hq ↦ (hcond q hq).2.2.2.2.2.1) hp
    rw [hft p hp, hftt p hp, hfty p hp, hHty] at h7
    refine ⟨h1, h2, h3, h4, h5, hHty, h6, ?_⟩
    linarith
  · rintro ⟨hH, hK, hN, hcond⟩
    refine ⟨hH, hK, hN, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, hHty, h6, h7⟩ := hcond p hp
    rw [hft p hp, hftt p hp, hfty p hp, hHty]
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    linarith

/-- **Repaired Corollary 3.4 (box equivalence for strict 3D Walker manifolds
`f(x, y) = a y² + b y + d` with `∂_t a = ∂_t b = ∂_t d = 0`)**: on any open box
`U = walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁` (`t₀ < t₁`, `x₀ < x₁`), when `a, b, d` are smooth and
independent of `t` (in particular for `f(x, y) = a(x) y² + b(x) y + d(x)`), `(U, g_f, X, λ)` is a
Ricci soliton if and only if `X` is smooth and has coordinate functions `(walkerFlatSolitonA,
walkerSolitonB, walkerSolitonC)` for `(H, K, N)` solving `IsStrictWalkerReducedSolitonSystem`. -/
theorem isPseudoRicciSoliton_strict_quadY_walkerBox3_iff {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (ha : ContDiffOn ℝ ∞ a (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hb : ContDiffOn ℝ ∞ b (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ContDiffOn ℝ ∞ d (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hf_eq : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
      f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hat : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT a q = 0)
    (hbt : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT b q = 0)
    (hdt : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁, TangentSpace I3 p)
    (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞
        (fun p : walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∃ H K N : E3 → ℝ,
        IsStrictWalkerReducedSolitonSystem (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) f H K N ε lam ∧
        ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3),
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 0 p =
            walkerFlatSolitonA H K N ε lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 1 p =
            walkerSolitonB H lam p ∧
          walkerFieldCoeff (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) X 2 p =
            walkerSolitonC H K ε p := by
  let U := walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁
  have hft : ∀ p ∈ (U : Set E3), partialT f p = 0 := fun p hp ↦
    (partialT_def f p).trans (partialCoord_quadY_eq_zero ha hb hd hf_eq 0 (by decide)
      (fun q hq ↦ (partialT_def a q).symm.trans (hat q hq))
      (fun q hq ↦ (partialT_def b q).symm.trans (hbt q hq))
      (fun q hq ↦ (partialT_def d q).symm.trans (hdt q hq)) hp)
  rw [isPseudoRicciSoliton_walkerBox3_iff ht hx hf hε X lam]
  refine and_congr_right fun _ ↦ exists₃_congr fun H K N ↦ ?_
  rw [isWalkerReducedSolitonSystem_strict_iff hf hft hε lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  rw [walkerSolitonA_eq_walkerFlatSolitonA ε lam (hft p hp)]

/-- **Sufficiency direction of repaired Corollary 3.4 on arbitrary open subsets `U ⊆ ℝ³`**: when
`∂_t f = 0` on `U` (strict Walker manifold) and `(H, K, N)` satisfies
`IsStrictWalkerReducedSolitonSystem U f H K N ε lam`, `X` defines a Ricci soliton on `(U, g_f)`.
-/
theorem isPseudoRicciSoliton_of_isStrictWalkerReducedSolitonSystem {U : Opens E3}
    {f H K N : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (hft : ∀ q ∈ (U : Set E3), partialT f q = 0) {ε : ℝ} (hε : ε ^ 2 = 1) (lam : ℝ)
    (hsys : IsStrictWalkerReducedSolitonSystem U f H K N ε lam) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε)
      (walkerField U (fun q ↦ mkWalkerPt (walkerFlatSolitonA H K N ε lam q)
        (walkerSolitonB H lam q) (walkerSolitonC H K ε q))) lam := by
  have hsys' : IsWalkerReducedSolitonSystem U f H K N ε lam :=
    (isWalkerReducedSolitonSystem_strict_iff hf hft hε lam).2 hsys
  have hsol := isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf hε lam hsys'
  refine hsol.congr_field ?_
  funext p
  simp [walkerField_def, walkerSolitonA_eq_walkerFlatSolitonA ε lam (hft p.1 p.2)]

/-- **Repaired Corollary 3.4 (local equivalence on arbitrary open subsets `U ⊆ ℝ³` for strict
3D Walker manifolds `f(x, y) = a y² + b y + d` with `∂_t a = ∂_t b = ∂_t d = 0`)**: on any open
subset `U : Opens E3`, `(U, g_f, X, λ)` is a Ricci soliton if and only if `X` is smooth and
locally on open neighborhoods `V ⊆ U` has coordinate functions
`(walkerFlatSolitonA, walkerSolitonB, walkerSolitonC)` for `(H, K, N)` solving
`IsStrictWalkerReducedSolitonSystem`. -/
theorem isPseudoRicciSoliton_strict_quadY_local_iff {U : Opens E3} {f a b d : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (ha : ContDiffOn ℝ ∞ a (U : Set E3)) (hb : ContDiffOn ℝ ∞ b (U : Set E3))
    (hd : ContDiffOn ℝ ∞ d (U : Set E3))
    (hf_eq : ∀ q ∈ (U : Set E3), f q = a q * q 2 ^ 2 + b q * q 2 + d q)
    (hat : ∀ q ∈ (U : Set E3), partialT a q = 0)
    (hbt : ∀ q ∈ (U : Set E3), partialT b q = 0)
    (hdt : ∀ q ∈ (U : Set E3), partialT d q = 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) (X : Π p : U, TangentSpace I3 p) (lam : ℝ) :
    IsPseudoRicciSoliton (walkerMetric U f hf ε hε) X lam ↔
      ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (X p)) ∧
      ∀ p ∈ (U : Set E3), ∃ V : Opens E3, p ∈ (V : Set E3) ∧ (V : Set E3) ⊆ (U : Set E3) ∧
        ∃ H K N : E3 → ℝ,
          IsStrictWalkerReducedSolitonSystem V f H K N ε lam ∧
          ∀ q ∈ (V : Set E3),
            walkerFieldCoeff U X 0 q = walkerFlatSolitonA H K N ε lam q ∧
            walkerFieldCoeff U X 1 q = walkerSolitonB H lam q ∧
            walkerFieldCoeff U X 2 q = walkerSolitonC H K ε q := by
  have hft : ∀ p ∈ (U : Set E3), partialT f p = 0 := fun p hp ↦
    (partialT_def f p).trans (partialCoord_quadY_eq_zero ha hb hd hf_eq 0 (by decide)
      (fun q hq ↦ (partialT_def a q).symm.trans (hat q hq))
      (fun q hq ↦ (partialT_def b q).symm.trans (hbt q hq))
      (fun q hq ↦ (partialT_def d q).symm.trans (hdt q hq)) hp)
  rw [isPseudoRicciSoliton_walkerMetric_local_iff hf hε X lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦
    exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr_right fun hVU ↦
      exists₃_congr fun H K N ↦ ?_
  have hftV : ∀ q ∈ (V : Set E3), partialT f q = 0 := fun q hq ↦ hft q (hVU hq)
  rw [isWalkerReducedSolitonSystem_strict_iff (hf.mono hVU) hftV hε lam]
  refine and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ ?_
  rw [walkerSolitonA_eq_walkerFlatSolitonA ε lam (hftV q hq)]

/-! ### 4. Constructive Existence of Non-Trivial (Non-Einstein) 3D Lorentzian Ricci Solitons -/

private theorem partialCoord_coordSq (i j : Fin 3) (q : E3) :
    partialCoord i (fun z : E3 ↦ z j ^ 2) q = if i = j then 2 * q j else 0 := by
  have hsq : (fun z : E3 ↦ z j ^ 2) = fun z : E3 ↦ z j * z j := by funext z; ring
  have hjd : DifferentiableAt ℝ (fun z : E3 ↦ z j) q := differentiableAt_coord j q
  rw [hsq, partialCoord_mul hjd hjd i, partialCoord_proj]
  split_ifs with hij
  · subst hij; ring
  · ring

/-- **Existence of non-trivial (non-Einstein) Ricci solitons for arbitrary `λ : ℝ` on a 3D
Lorentzian Walker manifold**: on `U = walkerBox3 (-1) 1 (-1) 1 (-1) 1` with `ε = 1` (Lorentzian
signature `(2, 1)`) and strict Walker defining function `f(t, x, y) = x²`, the metric `g_f` is
not Einstein (`ρ_{yy} = -1 ≠ 0` while `ρ_{xx} = 0`), and `X = (λ t + (1/2) y) ∂_t + (λ/2) x ∂_x`
defines a genuine non-trivial Ricci soliton for every `λ : ℝ`. -/
theorem exists_nontrivial_lorentzian_walker_ricciSoliton (lam : ℝ) :
    let U : Opens E3 := walkerBox3 (-1) 1 (-1) 1 (-1) 1
    let f : E3 → ℝ := fun q ↦ q 1 ^ 2
    let hf : ContDiffOn ℝ ∞ f (U : Set E3) := ((contDiff_coord 1).pow 2).contDiffOn
    let g := walkerMetric U f hf 1 (by norm_num)
    IsLorentzianMetric 2 g ∧
      ∃ X : Π p : U, TangentSpace I3 p, IsNontrivialPseudoRicciSoliton g X lam := by
  let U : Opens E3 := walkerBox3 (-1) 1 (-1) 1 (-1) 1
  let f : E3 → ℝ := fun q ↦ q 1 ^ 2
  have hf : ContDiffOn ℝ ∞ f (U : Set E3) := ((contDiff_coord 1).pow 2).contDiffOn
  let g := walkerMetric U f hf 1 (by norm_num)
  refine ⟨walkerMetric_isLorentzian hf, ?_⟩
  let H : E3 → ℝ := fun _ ↦ 0
  let K : E3 → ℝ := fun _ ↦ 0
  let N : E3 → ℝ := fun q ↦ (1 / 2 : ℝ) * q 2
  have hN : ContDiffOn ℝ ∞ N (U : Set E3) :=
    (contDiff_const.mul (contDiff_coord 2)).contDiffOn
  have hsys : IsWalkerReducedSolitonSystem U f H K N 1 lam := by
    rw [isWalkerReducedSolitonSystem_def]
    refine ⟨contDiffOn_const, contDiffOn_const, hN, fun p _ ↦ ?_⟩
    have hft : partialT f p = 0 := by simp [f, partialT_def, partialCoord_coordSq]
    have hfx : partialX f p = 2 * p 1 := by simp [f, partialX_def, partialCoord_coordSq]
    have hfy : partialY f p = 0 := by simp [f, partialY_def, partialCoord_coordSq]
    have hftt : partialT (partialT f) p = 0 := by
      have h0 : partialT f = fun _ ↦ 0 := funext fun q ↦ by
        simp [f, partialT_def, partialCoord_coordSq]
      rw [h0, partialT_const]
    have hfty : partialY (partialT f) p = 0 := by
      have h0 : partialT f = fun _ ↦ 0 := funext fun q ↦ by
        simp [f, partialT_def, partialCoord_coordSq]
      rw [h0, partialY_const]
    have hfxx : partialX (partialX f) p = 2 := by
      have h1 : partialX f = fun q : E3 ↦ 2 * q 1 := funext fun q ↦ by
        simp [f, partialX_def, partialCoord_coordSq]
      rw [h1, partialX_def, partialCoord_const_mul 2 (differentiableAt_coord 1 p) 1,
        partialCoord_proj]
      norm_num
    have hNt : partialT N p = 0 := by
      rw [partialT_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 p) 0,
        partialCoord_proj]
      norm_num
    have hNx : partialX N p = 0 := by
      rw [partialX_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 p) 1,
        partialCoord_proj]
      norm_num
    have hNy : partialY N p = 1 / 2 := by
      rw [partialY_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 p) 2,
        partialCoord_proj]
      norm_num
    refine ⟨partialX_const 0 p, partialT_const 0 p, partialX_const 0 p, hNt,
      by rw [partialT_const_fun, partialT_const], ?_, ?_⟩
    · rw [partialY_const, partialT_const, hNx]; ring
    · rw [walkerSolitonA_def, partialT_const, partialY_const, partialT_const_fun,
        partialY_const_fun, partialY_const, hft, hfx, hfy, hftt, hfty, hfxx, hNy]
      dsimp [H, K]
      ring
  refine ⟨_, (isNontrivialPseudoRicciSoliton_iff ..).2
    ⟨isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf (by norm_num) lam hsys, ?_⟩⟩
  rw [isEinsteinMetric_walkerMetric_iff]
  intro hric
  let p₀ : U := ⟨walkerBox3Mid (-1) 1 (-1) 1 (-1) 1,
    walkerBox3Mid_mem (by norm_num) (by norm_num) (by norm_num)⟩
  have hyy := congrArg (fun B : TangentSpace I3 p₀ →ₗ[ℝ] TangentSpace I3 p₀ →ₗ[ℝ] ℝ ↦
    B (walkerFrameVec U 2 p₀) (walkerFrameVec U 2 p₀)) (hric p₀)
  rw [ricciTensor_dy_dy hf (by norm_num) p₀] at hyy
  have hfxx0 : partialX (partialX f) p₀.1 = 2 := by
    have h1 : partialX f = fun q : E3 ↦ 2 * q 1 := funext fun q ↦ by
      simp [f, partialX_def, partialCoord_coordSq]
    rw [h1, partialX_def, partialCoord_const_mul 2 (differentiableAt_coord 1 p₀.1) 1,
      partialCoord_proj]
    norm_num
  rw [hfxx0] at hyy
  simp only [LinearMap.zero_apply, f, p₀, walkerBox3Mid_def, mkWalkerPt_one] at hyy
  norm_num at hyy

/-- Existence of a non-trivial (non-Einstein) **shrinking** (`λ > 0`) Ricci soliton on a 3D
Lorentzian Walker manifold. -/
theorem exists_nontrivial_lorentzian_walker_shrinking_soliton :
    ∃ (U : Opens E3) (f : E3 → ℝ) (hf : ContDiffOn ℝ ∞ f (U : Set E3))
      (X : Π p : U, TangentSpace I3 p) (lam : ℝ),
      IsLorentzianMetric 2 (walkerMetric U f hf 1 (by norm_num)) ∧
        IsShrinkingSoliton lam ∧
        IsNontrivialPseudoRicciSoliton (walkerMetric U f hf 1 (by norm_num)) X lam := by
  obtain ⟨hLor, X, hsol⟩ := exists_nontrivial_lorentzian_walker_ricciSoliton 1
  exact ⟨_, _, _, X, 1, hLor, (isShrinkingSoliton_iff 1).2 zero_lt_one, hsol⟩

/-- Existence of a non-trivial (non-Einstein) **steady** (`λ = 0`) Ricci soliton on a 3D
Lorentzian Walker manifold. -/
theorem exists_nontrivial_lorentzian_walker_steady_soliton :
    ∃ (U : Opens E3) (f : E3 → ℝ) (hf : ContDiffOn ℝ ∞ f (U : Set E3))
      (X : Π p : U, TangentSpace I3 p) (lam : ℝ),
      IsLorentzianMetric 2 (walkerMetric U f hf 1 (by norm_num)) ∧
        IsSteadySoliton lam ∧
        IsNontrivialPseudoRicciSoliton (walkerMetric U f hf 1 (by norm_num)) X lam := by
  obtain ⟨hLor, X, hsol⟩ := exists_nontrivial_lorentzian_walker_ricciSoliton 0
  exact ⟨_, _, _, X, 0, hLor, (isSteadySoliton_iff 0).2 rfl, hsol⟩

/-- Existence of a non-trivial (non-Einstein) **expanding** (`λ < 0`) Ricci soliton on a 3D
Lorentzian Walker manifold. -/
theorem exists_nontrivial_lorentzian_walker_expanding_soliton :
    ∃ (U : Opens E3) (f : E3 → ℝ) (hf : ContDiffOn ℝ ∞ f (U : Set E3))
      (X : Π p : U, TangentSpace I3 p) (lam : ℝ),
      IsLorentzianMetric 2 (walkerMetric U f hf 1 (by norm_num)) ∧
        IsExpandingSoliton lam ∧
        IsNontrivialPseudoRicciSoliton (walkerMetric U f hf 1 (by norm_num)) X lam := by
  obtain ⟨hLor, X, hsol⟩ := exists_nontrivial_lorentzian_walker_ricciSoliton (-1)
  exact ⟨_, _, _, X, -1, hLor, (isExpandingSoliton_iff (-1)).2 (by norm_num), hsol⟩

/-- Existence of a non-trivial (non-Einstein) **non-strict** (`∂_t f ≠ 0`) shrinking Ricci soliton
on a 3D Lorentzian Walker manifold: on `U = walkerBox3 (-1) 1 (-1) 1 (-1) 1` with `ε = 1` and
`f(t, x, y) = t²`, `g_f` is non-Einstein (`ρ_{ty} = 1 ≠ 0` while `ρ_{xx} = 0`) and `(U, g_f,
(1/2) x ∂_x, 1)` is a shrinking Ricci soliton. -/
theorem exists_nontrivial_nonstrict_lorentzian_walker_shrinking_soliton :
    let U : Opens E3 := walkerBox3 (-1) 1 (-1) 1 (-1) 1
    let f : E3 → ℝ := fun q ↦ q 0 ^ 2
    let hf : ContDiffOn ℝ ∞ f (U : Set E3) := ((contDiff_coord 0).pow 2).contDiffOn
    let g := walkerMetric U f hf 1 (by norm_num)
    IsLorentzianMetric 2 g ∧
      (∃ p ∈ (U : Set E3), partialT f p ≠ 0) ∧
      ∃ X : Π p : U, TangentSpace I3 p,
        IsShrinkingSoliton 1 ∧ IsNontrivialPseudoRicciSoliton g X 1 := by
  let U : Opens E3 := walkerBox3 (-1) 1 (-1) 1 (-1) 1
  let f : E3 → ℝ := fun q ↦ q 0 ^ 2
  have hf : ContDiffOn ℝ ∞ f (U : Set E3) := ((contDiff_coord 0).pow 2).contDiffOn
  let g := walkerMetric U f hf 1 (by norm_num)
  refine ⟨walkerMetric_isLorentzian hf, ?_, ?_⟩
  · refine ⟨mkWalkerPt (1 / 2) 0 0, ?_, ?_⟩
    · simp [mem_walkerBox3]; norm_num
    · simp [partialT_def, partialCoord_coordSq]
  · let H : E3 → ℝ := fun _ ↦ 0
    let K : E3 → ℝ := fun _ ↦ 0
    let N : E3 → ℝ := fun _ ↦ 0
    have hsys : IsWalkerReducedSolitonSystem U f H K N 1 1 := by
      rw [isWalkerReducedSolitonSystem_def]
      refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, fun p _ ↦ ?_⟩
      have hft : partialT f p = 2 * p 0 := by simp [f, partialT_def, partialCoord_coordSq]
      have hfx : partialX f p = 0 := by simp [f, partialX_def, partialCoord_coordSq]
      have hfy : partialY f p = 0 := by simp [f, partialY_def, partialCoord_coordSq]
      have hftt : partialT (partialT f) p = 2 := by
        have h0 : partialT f = fun q : E3 ↦ 2 * q 0 := funext fun q ↦ by
          simp [f, partialT_def, partialCoord_coordSq]
        rw [h0, partialT_def, partialCoord_const_mul 2 (differentiableAt_coord 0 p) 0,
          partialCoord_proj]
        norm_num
      have hfty : partialY (partialT f) p = 0 := by
        have h0 : partialT f = fun q : E3 ↦ 2 * q 0 := funext fun q ↦ by
          simp [f, partialT_def, partialCoord_coordSq]
        rw [h0, partialY_def, partialCoord_const_mul 2 (differentiableAt_coord 0 p) 2,
          partialCoord_proj]
        norm_num
      have hfxx : partialX (partialX f) p = 0 := by
        have h1 : partialX f = fun _ ↦ 0 := funext fun q ↦ by
          simp [f, partialX_def, partialCoord_coordSq]
        rw [h1, partialX_const]
      refine ⟨partialX_const 0 p, partialT_const 0 p, partialX_const 0 p,
        partialT_const 0 p, by rw [partialT_const_fun, partialT_const], ?_, ?_⟩
      · rw [partialY_const, partialT_const, partialX_const]; ring
      · rw [walkerSolitonA_def, partialT_const, partialY_const, partialT_const_fun,
          partialY_const_fun, partialY_const, hft, hfx, hfy, hftt, hfty, hfxx]
        dsimp [H, K, N]
        ring
    refine ⟨_, (isShrinkingSoliton_iff 1).2 zero_lt_one,
      (isNontrivialPseudoRicciSoliton_iff ..).2
        ⟨isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf (by norm_num) 1 hsys, ?_⟩⟩
    rw [isEinsteinMetric_walkerMetric_iff]
    intro hric
    let p₀ : U := ⟨walkerBox3Mid (-1) 1 (-1) 1 (-1) 1,
      walkerBox3Mid_mem (by norm_num) (by norm_num) (by norm_num)⟩
    have hty := congrArg (fun B : TangentSpace I3 p₀ →ₗ[ℝ] TangentSpace I3 p₀ →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec U 0 p₀) (walkerFrameVec U 2 p₀)) (hric p₀)
    rw [ricciTensor_dt_dy hf (by norm_num) p₀] at hty
    have hftt0 : partialT (partialT f) p₀.1 = 2 := by
      have h0 : partialT f = fun q : E3 ↦ 2 * q 0 := funext fun q ↦ by
        simp [f, partialT_def, partialCoord_coordSq]
      rw [h0, partialT_def, partialCoord_const_mul 2 (differentiableAt_coord 0 p₀.1) 0,
        partialCoord_proj]
      norm_num
    rw [hftt0] at hty
    simp only [LinearMap.zero_apply] at hty
    norm_num at hty

end Papers.arxiv_2508_10217

end
