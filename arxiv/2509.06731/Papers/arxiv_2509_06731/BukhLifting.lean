module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty and Arijit Ghosh,
   "No Infinite (p,q)-Theorem for Piercing Compact Convex Sets in R^3 with Lines",
   arXiv:2509.06731 (v2), https://arxiv.org/abs/2509.06731v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06731.Defs

import Papers.arxiv_2509_06731.FiniteImpossibility

/-!
# Bukh's Dimension-and-Flat Lifting Operators and Higher-Dimensional $(p, q)$ Impossibility

This module formalizes under standard Lean axioms the two geometric lifting operators underlying
the extension of three-dimensional line-transversal impossibility constructions to general ambient
dimension $\mathbb{R}^d$ and flat dimension $k$ ($1 \le k \le d - 2$), corresponding to Bukh's
hyperplane-stacking technique cited in Section 1 and the general impossibility discussion in
Section 2 of Sutanoya Chakraborty and Arijit Ghosh, *No Infinite $(p, q)$-Theorem for Piercing
Compact Convex Sets in $\mathbb{R}^3$ with Lines* (`arXiv:2509.06731v2`):

1. **Isometric coordinate inclusion $(d_1, k) \mapsto (d_2, k)$ (`d₁ ≤ d₂`)**:
   Embedding $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$ into the first $d_1$ coordinates
   (`Papers.arxiv_2509_06731.embedDimLinear`, `Papers.arxiv_2509_06731.embedDimFamily`)
   preserves compactness, convexity, nonemptiness, infinitude, countability, the finite
   $(p, q)$-property, and the infinite $(\aleph_0, q)$-property with respect to $k$-flats, while
   orthogonal projection (`Papers.arxiv_2509_06731.projDimLinear`) pulls finite $k$-transversals
   in $\mathbb{R}^{d_2}$ back to finite $k$-transversals in $\mathbb{R}^{d_1}$ whenever
   $k \le d_1$.
2. **Bukh hyperplane-stacking operator $(d, k) \mapsto (d + 1, k + 1)$**:
   Placing copies of every set $C \in \mathcal{F}$ inside the parallel horizontal hyperplanes
   $\{z \in \mathbb{R}^{d+1} \mid z_d = n\}$ across all heights $n \in \mathbb{N}$
   (`Papers.arxiv_2509_06731.liftAtHeight`, `Papers.arxiv_2509_06731.bukhStackFamily`)
   preserves compactness, convexity, nonemptiness, and countability, produces an infinite family
   whenever $\mathcal{F}$ contains a nonempty set, lifts `HasFlatAleph0Property d k q` to
   `HasFlatAleph0Property (d + 1) (k + 1) q` via vertical cylinder flats over $k$-flats
   ($k \le d$), and reflects finite $(k + 1)$-transversals back to finite $k$-transversals via
   horizontal slice intersections at a height avoiding all horizontal flats of the transversal.
3. **Unconditional finite $(p, q)$ impossibility for all $1 \le k$ and $k + 2 \le d$**:
   Iterating the finite $m$-layer Bukh stack (`Papers.arxiv_2509_06731.bukhFinStack`) from the
   three-dimensional (and $d \ge 3$) line base case in
   `Papers.arxiv_2509_06731.FiniteImpossibility` proves that for every $1 \le k$, $k + 2 \le d$,
   and arbitrary $n, m, t \in \mathbb{N}$, there exists a finite family of more than $n$ nonempty
   compact convex sets in $\mathbb{R}^d$ every $t$ of which are pierced by a common $k$-flat, yet
   every $k$-transversal has size at least $m$. The dimension hypotheses $1 \le k$ and
   $k + 2 \le d$ are sharp because the Alon–Kleitman $(p, q)$-theorem holds at $k = 0$ (points) and
   the Alon–Kalai $(p, q)$-theorem holds at $k = d - 1$ (hyperplanes).

## Main declarations

* `Papers.arxiv_2509_06731.embedDimLinear`, `Papers.arxiv_2509_06731.projDimLinear`,
  `Papers.arxiv_2509_06731.embedDimFamily`: coordinate inclusion
  $\mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$, orthogonal coordinate projection
  $\mathbb{R}^{d_2} \to \mathbb{R}^{d_1}$, and embedded set family for $d_1 \le d_2$.
* `Papers.arxiv_2509_06731.HasFlatPQProperty.embedDimFamily`,
  `Papers.arxiv_2509_06731.HasFlatAleph0Property.embedDimFamily`,
  `Papers.arxiv_2509_06731.HasFiniteKTransversal.of_embedDimFamily`,
  `Papers.arxiv_2509_06731.not_hasFiniteKTransversal_embedDimFamily`: transfer of $(p, q)$,
  $(\aleph_0, q)$, and non-existence of finite $k$-transversals across ambient dimension
  $d_1 \le d_2$.
* `Papers.arxiv_2509_06731.inclInit`, `Papers.arxiv_2509_06731.projInit`,
  `Papers.arxiv_2509_06731.lastUnit`, `Papers.arxiv_2509_06731.projLast`,
  `Papers.arxiv_2509_06731.liftAtHeight`, `Papers.arxiv_2509_06731.bukhStackFamily`:
  horizontal hyperplane embedding at height $y$ and countable Bukh stack in $\mathbb{R}^{d+1}$.
* `Papers.arxiv_2509_06731.exists_isKFlat_cyl_of_isKFlat`,
  `Papers.arxiv_2509_06731.isKFlat_succ_projLast_eq_or_exists_slice`: vertical cylinder lift of
  $k$-flats and horizontal slice dichotomy for $(k + 1)$-flats in $\mathbb{R}^{d+1}$.
* `Papers.arxiv_2509_06731.HasFlatAleph0Property.bukhStackFamily`,
  `Papers.arxiv_2509_06731.HasFiniteKTransversal.of_bukhStackFamily`,
  `Papers.arxiv_2509_06731.not_hasFiniteKTransversal_bukhStackFamily`: preservation of the
  $(\aleph_0, q)$-property and non-existence of finite transversals under
  $(d, k) \mapsto (d + 1, k + 1)$.
* `Papers.arxiv_2509_06731.bukhFinStack`,
  `Papers.arxiv_2509_06731.exists_finset_compact_convex_kFlats`,
  `Papers.arxiv_2509_06731.exists_finite_compact_convex_kFlats`: finite $m$-layer Bukh stack and
  unconditional finite $(p, q)$ impossibility for $k$-flats in $\mathbb{R}^d$ whenever $1 \le k$
  and $k + 2 \le d$.

## Source correspondence

* `intro.tex` (line 34): Bukh's lifting technique extending
  three-dimensional line-transversal impossibility theorems to higher dimensions
  (`Papers.arxiv_2509_06731.embedDimFamily`, `Papers.arxiv_2509_06731.bukhStackFamily`,
  `Papers.arxiv_2509_06731.bukhFinStack`,
  `Papers.arxiv_2509_06731.exists_finset_compact_convex_kFlats`,
  `Papers.arxiv_2509_06731.exists_finite_compact_convex_kFlats`).
* `our_result.tex` (lines 5–6): impossibility of general
  $(\aleph_0, q)$-theorems for piercing compact convex sets in $\mathbb{R}^d$ with $k$-flats
  (`Papers.arxiv_2509_06731.HasFlatAleph0Property.embedDimFamily`,
  `Papers.arxiv_2509_06731.HasFlatAleph0Property.bukhStackFamily`,
  `Papers.arxiv_2509_06731.not_hasFiniteKTransversal_embedDimFamily`,
  `Papers.arxiv_2509_06731.not_hasFiniteKTransversal_bukhStackFamily`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

/-! ### Part 1: Ambient Coordinate Embedding $(d_1, k) \mapsto (d_2, k)$ for $d_1 \le d_2$ -/

section AmbientEmbedding

/-- Isometric coordinate inclusion `ℝ^{d₁} →ₗ[ℝ] ℝ^{d₂}` for `d₁ ≤ d₂`, mapping each basis
coordinate `j : Fin d₁` to `Fin.castLE hd j : Fin d₂` and padding trailing coordinates with zero. -/
noncomputable def embedDimLinear {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    EuclideanSpace ℝ (Fin d₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  ∑ j : Fin d₁,
    (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.smulRight
      (EuclideanSpace.single (Fin.castLE hd j) (1 : ℝ))

theorem embedDimLinear_def {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    embedDimLinear hd =
      ∑ j : Fin d₁,
        (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.smulRight
          (EuclideanSpace.single (Fin.castLE hd j) (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem embedDimLinear_apply {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : EuclideanSpace ℝ (Fin d₁))
    (i : Fin d₂) :
    embedDimLinear hd x i = if hi : i.1 < d₁ then x ⟨i.1, hi⟩ else 0 := by
  change EuclideanSpace.proj (𝕜 := ℝ) i (embedDimLinear hd x) = _
  rw [embedDimLinear_def, LinearMap.sum_apply, map_sum]
  by_cases hi : i.1 < d₁
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1, hi⟩]
    · have hcast : Fin.castLE hd ⟨i.1, hi⟩ = i := Fin.ext rfl
      simp [hcast]
    · intro j _ hji
      have hcast : Fin.castLE hd j ≠ i := by
        intro heq
        apply hji
        exact Fin.ext (congrArg (Fin.val : Fin d₂ → ℕ) heq)
      simp [hcast.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcast : Fin.castLE hd j ≠ i := by
      intro heq
      exact hi (heq ▸ j.2)
    simp [hcast.symm]

/-- Coordinate evaluation of `embedDimLinear hd x` on an embedded index `Fin.castLE hd j`. -/
theorem embedDimLinear_apply_castLE {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : EuclideanSpace ℝ (Fin d₁))
    (j : Fin d₁) :
    embedDimLinear hd x (Fin.castLE hd j) = x j := by
  simp [j.2]

/-- Orthogonal coordinate projection `ℝ^{d₂} →ₗ[ℝ] ℝ^{d₁}` onto the first `d₁` coordinates for
`d₁ ≤ d₂`. -/
noncomputable def projDimLinear {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₁) where
  toFun y := WithLp.toLp 2 fun j : Fin d₁ ↦ y (Fin.castLE hd j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projDimLinear_def {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (y : EuclideanSpace ℝ (Fin d₂)) :
    projDimLinear hd y = WithLp.toLp 2 fun j : Fin d₁ ↦ y (Fin.castLE hd j) := by
  rfl

@[simp, grind =]
theorem projDimLinear_apply {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (y : EuclideanSpace ℝ (Fin d₂))
    (j : Fin d₁) :
    projDimLinear hd y j = y (Fin.castLE hd j) := by
  rfl

/-- `projDimLinear hd` is a left inverse to `embedDimLinear hd`. -/
@[simp]
theorem projDimLinear_embedDimLinear {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    projDimLinear hd (embedDimLinear hd x) = x := by
  ext j
  simp [j.2]

/-- `embedDimLinear hd` is injective for every `d₁ ≤ d₂`. -/
theorem embedDimLinear_injective {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    Function.Injective (embedDimLinear hd) :=
  Function.LeftInverse.injective (projDimLinear_embedDimLinear hd)

/-- Image of a family `ℱ` of sets in `EuclideanSpace ℝ (Fin d₁)` under the coordinate inclusion
`embedDimLinear hd : EuclideanSpace ℝ (Fin d₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂)`. -/
noncomputable def embedDimFamily {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))) : Set (Set (EuclideanSpace ℝ (Fin d₂))) :=
  (fun C ↦ embedDimLinear hd '' C) '' ℱ

theorem embedDimFamily_def {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))) :
    embedDimFamily hd ℱ = (fun C ↦ embedDimLinear hd '' C) '' ℱ := by
  rfl

@[simp, grind =]
theorem mem_embedDimFamily_iff {d₁ d₂ : ℕ} {hd : d₁ ≤ d₂}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} {C' : Set (EuclideanSpace ℝ (Fin d₂))} :
    C' ∈ embedDimFamily hd ℱ ↔ ∃ C ∈ ℱ, embedDimLinear hd '' C = C' := by
  rfl

/-- Compactness of every set in `ℱ` is preserved by `embedDimFamily hd`. -/
theorem isCompact_of_mem_embedDimFamily {d₁ d₂ : ℕ} {hd : d₁ ≤ d₂}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (hcomp : ∀ C ∈ ℱ, IsCompact C)
    {C' : Set (EuclideanSpace ℝ (Fin d₂))} (hC' : C' ∈ embedDimFamily hd ℱ) :
    IsCompact C' := by
  obtain ⟨C, hC, rfl⟩ := mem_embedDimFamily_iff.mp hC'
  exact (hcomp C hC).image (embedDimLinear hd).continuous_of_finiteDimensional

/-- Convexity of every set in `ℱ` is preserved by `embedDimFamily hd`. -/
theorem convex_of_mem_embedDimFamily {d₁ d₂ : ℕ} {hd : d₁ ≤ d₂}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (hconv : ∀ C ∈ ℱ, Convex ℝ C)
    {C' : Set (EuclideanSpace ℝ (Fin d₂))} (hC' : C' ∈ embedDimFamily hd ℱ) :
    Convex ℝ C' := by
  obtain ⟨C, hC, rfl⟩ := mem_embedDimFamily_iff.mp hC'
  exact (hconv C hC).linear_image (embedDimLinear hd)

/-- Nonemptiness of every set in `ℱ` is preserved by `embedDimFamily hd`. -/
theorem nonempty_of_mem_embedDimFamily {d₁ d₂ : ℕ} {hd : d₁ ≤ d₂}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (hne : ∀ C ∈ ℱ, C.Nonempty)
    {C' : Set (EuclideanSpace ℝ (Fin d₂))} (hC' : C' ∈ embedDimFamily hd ℱ) :
    C'.Nonempty := by
  obtain ⟨C, hC, rfl⟩ := mem_embedDimFamily_iff.mp hC'
  exact (hne C hC).image (embedDimLinear hd)

/-- Infinitude of a family `ℱ` is preserved by `embedDimFamily hd`. -/
theorem infinite_embedDimFamily {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (hinf : ℱ.Infinite) :
    (embedDimFamily hd ℱ).Infinite :=
  hinf.image (Set.image_injective.mpr (embedDimLinear_injective hd)).injOn

/-- Countability of a family `ℱ` is preserved by `embedDimFamily hd`. -/
theorem countable_embedDimFamily {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (hcnt : ℱ.Countable) :
    (embedDimFamily hd ℱ).Countable :=
  hcnt.image _

/-- Every `k`-flat `K` in `ℝ^{d₁}` maps under `embedDimLinear hd` into a `k`-flat `K'` in `ℝ^{d₂}`.
-/
theorem exists_isKFlat_embedDimLinear {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂)
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₁))} (hK : IsKFlat d₁ k K) :
    ∃ K' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₂)),
      IsKFlat d₂ k K' ∧
      embedDimLinear hd '' (K : Set (EuclideanSpace ℝ (Fin d₁))) ⊆
        (K' : Set (EuclideanSpace ℝ (Fin d₂))) := by
  obtain ⟨p, hp⟩ := hK.nonempty
  let V' : Submodule ℝ (EuclideanSpace ℝ (Fin d₂)) := K.direction.map (embedDimLinear hd)
  let K' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₂)) :=
    AffineSubspace.mk' (embedDimLinear hd p) V'
  refine ⟨K', ?_, ?_⟩
  · rw [isKFlat_iff_ne_bot_and_finrank]
    refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp
      ⟨embedDimLinear hd p, AffineSubspace.self_mem_mk' _ V'⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact (K.direction.equivMapOfInjective (embedDimLinear hd)
      (embedDimLinear_injective hd)).finrank_eq.symm.trans hK.finrank_direction
  · rintro _ ⟨x, hxK, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub]
    refine Submodule.mem_map_of_mem ?_
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxK hp

private lemma exists_submodule_le_and_finrank_eq {d k : ℕ} (hk : k ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W ≤ k) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≤ V ∧ Module.finrank ℝ V = k := by
  suffices ∀ m : ℕ, ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ W ≤ k → k - Module.finrank ℝ W = m →
        ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≤ V ∧ Module.finrank ℝ V = k from
    this (k - Module.finrank ℝ W) W hW rfl
  intro m
  induction m with
  | zero =>
    intro W hWk hsub
    exact ⟨W, le_rfl, by omega⟩
  | succ n ih =>
    intro W hWk hsub
    have hlt_d : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hW_ne_top : W ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at hlt_d
      exact lt_irrefl _ hlt_d
    have hex_notMem : ∃ v : EuclideanSpace ℝ (Fin d), v ∉ W := by
      by_contra! hall
      exact hW_ne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hvW⟩ := hex_notMem
    have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
    have hinf_bot : W ⊓ (ℝ ∙ v) = ⊥ := by
      rw [eq_bot_iff]
      intro u ⟨huW, huv⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp huv
      by_cases hr : r = 0
      · simp [hr]
      · exfalso
        exact hvW (by simpa [inv_smul_smul₀ hr] using W.smul_mem r⁻¹ huW)
    let W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊔ (ℝ ∙ v)
    have hsup_finrank : Module.finrank ℝ W' = Module.finrank ℝ W + 1 := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
      rw [hinf_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
      exact hadd
    obtain ⟨V, hWV, hVfin⟩ :=
      ih W' (by omega) (by omega)
    exact ⟨V, le_sup_left.trans hWV, hVfin⟩

/-- For `d₁ ≤ d₂` and `k ≤ d₁`, the coordinate projection `projDimLinear hd` of any `k`-flat `F'`
in `ℝ^{d₂}` is contained in a `k`-flat `K` in `ℝ^{d₁}`. -/
theorem exists_isKFlat_projDimLinear_subset {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂) (hk : k ≤ d₁)
    {F' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₂))} (hF' : IsKFlat d₂ k F') :
    ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₁)),
      IsKFlat d₁ k K ∧
      projDimLinear hd '' (F' : Set (EuclideanSpace ℝ (Fin d₂))) ⊆
        (K : Set (EuclideanSpace ℝ (Fin d₁))) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d₁)) := F'.direction.map (projDimLinear hd)
  have hW_le : Module.finrank ℝ W ≤ k :=
    (Submodule.finrank_map_le (projDimLinear hd) F'.direction).trans_eq hF'.finrank_direction
  obtain ⟨V, hWV, hVfin⟩ := exists_submodule_le_and_finrank_eq hk W hW_le
  obtain ⟨p', hp'⟩ := hF'.nonempty
  let K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₁)) :=
    AffineSubspace.mk' (projDimLinear hd p') V
  refine ⟨K, ?_, ?_⟩
  · rw [isKFlat_iff_ne_bot_and_finrank]
    refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp
      ⟨projDimLinear hd p', AffineSubspace.self_mem_mk' _ V⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact hVfin
  · rintro _ ⟨y, hyF', rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub]
    refine hWV (Submodule.mem_map_of_mem ?_)
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyF' hp'

private lemma image_embedDimLinear_preimage_eq {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} {𝒮' : Set (Set (EuclideanSpace ℝ (Fin d₂)))}
    (h𝒮'sub : 𝒮' ⊆ embedDimFamily hd ℱ) :
    (fun C ↦ embedDimLinear hd '' C) '' {C ∈ ℱ | embedDimLinear hd '' C ∈ 𝒮'} = 𝒮' := by
  ext C'
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun hC' ↦ ?_⟩
  · rintro ⟨C, ⟨-, hC'⟩, rfl⟩
    exact hC'
  · obtain ⟨C, hCℱ, rfl⟩ := mem_embedDimFamily_iff.mp (h𝒮'sub hC')
    exact ⟨C, ⟨hCℱ, hC'⟩, rfl⟩

private lemma exists_isKFlat_pierces_image_embedDimLinear {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂)
    {𝒬 : Set (Set (EuclideanSpace ℝ (Fin d₁)))}
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₁))} (hK : IsKFlat d₁ k K)
    (hpierce : ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d₁))) C) :
    ∃ K' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₂)),
      IsKFlat d₂ k K' ∧
      ∀ C' ∈ (fun C ↦ embedDimLinear hd '' C) '' 𝒬,
        Pierces (K' : Set (EuclideanSpace ℝ (Fin d₂))) C' := by
  obtain ⟨K', hK', hK'sub⟩ := exists_isKFlat_embedDimLinear hd hK
  refine ⟨K', hK', ?_⟩
  rintro C' ⟨C, hC𝒬, rfl⟩
  obtain ⟨x, hxK, hxC⟩ := pierces_iff_exists.mp (hpierce C hC𝒬)
  exact pierces_iff_exists.mpr
    ⟨embedDimLinear hd x, hK'sub (Set.mem_image_of_mem _ hxK), Set.mem_image_of_mem _ hxC⟩

/-- Coordinate inclusion `embedDimFamily hd` preserves `HasFlatPQProperty` with respect to
`k`-flats. -/
theorem HasFlatPQProperty.embedDimFamily {d₁ d₂ k p q : ℕ} (hd : d₁ ≤ d₂)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (h : HasFlatPQProperty d₁ k p q ℱ) :
    HasFlatPQProperty d₂ k p q (Papers.arxiv_2509_06731.embedDimFamily hd ℱ) := by
  refine hasFlatPQProperty_iff.mpr fun 𝒮' h𝒮'sub h𝒮'fin h𝒮'card ↦ ?_
  let f : Set (EuclideanSpace ℝ (Fin d₁)) → Set (EuclideanSpace ℝ (Fin d₂)) :=
    fun C ↦ embedDimLinear hd '' C
  have hf_inj : Function.Injective f := Set.image_injective.mpr (embedDimLinear_injective hd)
  let 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d₁))) := {C ∈ ℱ | f C ∈ 𝒮'}
  have hf𝒮 : f '' 𝒮 = 𝒮' := image_embedDimLinear_preimage_eq hd h𝒮'sub
  have h𝒮fin : 𝒮.Finite := Set.Finite.of_finite_image (hf𝒮.symm ▸ h𝒮'fin) hf_inj.injOn
  have h𝒮card : 𝒮.ncard = p := by
    rw [← Set.ncard_image_of_injective 𝒮 hf_inj, hf𝒮, h𝒮'card]
  obtain ⟨𝒬, h𝒬sub, h𝒬fin, h𝒬card, K, hK, hpierce⟩ :=
    hasFlatPQProperty_iff.mp h 𝒮 (fun C hC ↦ hC.1) h𝒮fin h𝒮card
  exact ⟨f '' 𝒬, hf𝒮 ▸ Set.image_mono h𝒬sub, h𝒬fin.image f,
    (Set.ncard_image_of_injective 𝒬 hf_inj).trans h𝒬card,
    exists_isKFlat_pierces_image_embedDimLinear hd hK hpierce⟩

/-- Coordinate inclusion `embedDimFamily hd` preserves `HasFlatAleph0Property` with respect to
`k`-flats. -/
theorem HasFlatAleph0Property.embedDimFamily {d₁ d₂ k q : ℕ} (hd : d₁ ≤ d₂)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (h : HasFlatAleph0Property d₁ k q ℱ) :
    HasFlatAleph0Property d₂ k q (Papers.arxiv_2509_06731.embedDimFamily hd ℱ) := by
  refine hasFlatAleph0Property_iff.mpr fun 𝒮' h𝒮'sub h𝒮'inf ↦ ?_
  let f : Set (EuclideanSpace ℝ (Fin d₁)) → Set (EuclideanSpace ℝ (Fin d₂)) :=
    fun C ↦ embedDimLinear hd '' C
  have hf_inj : Function.Injective f := Set.image_injective.mpr (embedDimLinear_injective hd)
  let 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d₁))) := {C ∈ ℱ | f C ∈ 𝒮'}
  have hf𝒮 : f '' 𝒮 = 𝒮' := image_embedDimLinear_preimage_eq hd h𝒮'sub
  have h𝒮inf : 𝒮.Infinite := fun hfin ↦ h𝒮'inf (hf𝒮 ▸ hfin.image f)
  obtain ⟨𝒬, h𝒬sub, h𝒬fin, h𝒬card, K, hK, hpierce⟩ :=
    hasFlatAleph0Property_iff.mp h 𝒮 (fun C hC ↦ hC.1) h𝒮inf
  exact ⟨f '' 𝒬, hf𝒮 ▸ Set.image_mono h𝒬sub, h𝒬fin.image f,
    (Set.ncard_image_of_injective 𝒬 hf_inj).trans h𝒬card,
    exists_isKFlat_pierces_image_embedDimLinear hd hK hpierce⟩

/-- For `d₁ ≤ d₂` and `k ≤ d₁`, any finite `k`-transversal of `embedDimFamily hd ℱ` in `ℝ^{d₂}`
projects to a finite `k`-transversal of `ℱ` in `ℝ^{d₁}`. -/
theorem HasFiniteKTransversal.of_embedDimFamily {d₁ d₂ k : ℕ} {hd : d₁ ≤ d₂} (hk : k ≤ d₁)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))}
    (h : HasFiniteKTransversal d₂ k (embedDimFamily hd ℱ)) :
    HasFiniteKTransversal d₁ k ℱ := by
  obtain ⟨𝒦', h𝒦'fin, htr'⟩ := hasFiniteKTransversal_iff.mp h
  obtain ⟨hflats', hpierce'⟩ := isKTransversal_iff.mp htr'
  let projFlat : 𝒦' → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d₁)) :=
    fun F' ↦ (exists_isKFlat_projDimLinear_subset hd hk (hflats' F'.1 F'.2)).choose
  have : Finite 𝒦' := h𝒦'fin.to_subtype
  refine hasFiniteKTransversal_iff.mpr ⟨Set.range projFlat, Set.finite_range projFlat, ?_⟩
  refine isKTransversal_iff.mpr ⟨?_, ?_⟩
  · rintro K ⟨F', rfl⟩
    exact (exists_isKFlat_projDimLinear_subset hd hk (hflats' F'.1 F'.2)).choose_spec.1
  · intro C hC
    obtain ⟨F', hF'𝒦, hF'C⟩ := hpierce' (embedDimLinear hd '' C) ⟨C, hC, rfl⟩
    obtain ⟨y, hyF', x, hxC, rfl⟩ := pierces_iff_exists.mp hF'C
    let idx : 𝒦' := ⟨F', hF'𝒦⟩
    have hsub :=
      (exists_isKFlat_projDimLinear_subset hd hk (hflats' idx.1 idx.2)).choose_spec.2
    have hxK : projDimLinear hd (embedDimLinear hd x) ∈ projFlat idx :=
      hsub (Set.mem_image_of_mem (projDimLinear hd) hyF')
    rw [projDimLinear_embedDimLinear hd x] at hxK
    exact ⟨projFlat idx, ⟨idx, rfl⟩, pierces_iff_exists.mpr ⟨x, hxK, hxC⟩⟩

/-- For `d₁ ≤ d₂` and `k ≤ d₁`, if `ℱ` admits no finite `k`-transversal in `ℝ^{d₁}`, then
`embedDimFamily hd ℱ` admits no finite `k`-transversal in `ℝ^{d₂}`. -/
theorem not_hasFiniteKTransversal_embedDimFamily {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂) (hk : k ≤ d₁)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d₁)))} (h : ¬ HasFiniteKTransversal d₁ k ℱ) :
    ¬ HasFiniteKTransversal d₂ k (embedDimFamily hd ℱ) :=
  fun h' ↦ h (h'.of_embedDimFamily hk)

end AmbientEmbedding

/-! ### Part 2: Bukh Hyperplane-Stacking Operator $(d, k) \mapsto (d + 1, k + 1)$ -/

section BukhStacking

/-- Coordinate inclusion `ℝ^d →ₗ[ℝ] ℝ^{d+1}` into the initial `d` coordinates (`z_d = 0`). -/
noncomputable def inclInit (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  embedDimLinear (Nat.le_succ d)

theorem inclInit_def (d : ℕ) :
    inclInit d = embedDimLinear (Nat.le_succ d) := by
  rfl

@[simp, grind =]
theorem inclInit_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    inclInit d x i = if hi : i.1 < d then x ⟨i.1, hi⟩ else 0 :=
  embedDimLinear_apply (Nat.le_succ d) x i

/-- Evaluation of `inclInit d x` on an initial coordinate `Fin.castSucc j`. -/
theorem inclInit_apply_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inclInit d x (Fin.castSucc j) = x j := by
  simp [j.2]

/-- Evaluation of `inclInit d x` at the last coordinate `Fin.last d`. -/
theorem inclInit_apply_last (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    inclInit d x (Fin.last d) = 0 := by
  simp

/-- Orthogonal projection `ℝ^{d+1} →ₗ[ℝ] ℝ^d` onto the initial `d` coordinates. -/
noncomputable def projInit (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  projDimLinear (Nat.le_succ d)

theorem projInit_def (d : ℕ) :
    projInit d = projDimLinear (Nat.le_succ d) := by
  rfl

@[simp, grind =]
theorem projInit_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    projInit d z j = z (Fin.castSucc j) := by
  rfl

/-- `projInit d` is a left inverse to `inclInit d`. -/
@[simp]
theorem projInit_inclInit (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    projInit d (inclInit d x) = x :=
  projDimLinear_embedDimLinear (Nat.le_succ d) x

/-- `inclInit d` is injective. -/
theorem inclInit_injective (d : ℕ) : Function.Injective (inclInit d) :=
  embedDimLinear_injective (Nat.le_succ d)

/-- Standard unit vector `e_d` along the last coordinate `Fin.last d` in `ℝ^{d+1}`. -/
noncomputable def lastUnit (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

theorem lastUnit_def (d : ℕ) :
    lastUnit d = EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem lastUnit_apply (d : ℕ) (i : Fin (d + 1)) :
    lastUnit d i = if i = Fin.last d then 1 else 0 := by
  rw [lastUnit_def]
  simp

/-- `projInit d` annihilates `lastUnit d`. -/
@[simp]
theorem projInit_lastUnit (d : ℕ) : projInit d (lastUnit d) = 0 := by
  ext j
  simp [Fin.castSucc_ne_last j]

/-- Linear coordinate functional `ℝ^{d+1} →ₗ[ℝ] ℝ` extracting the last coordinate `z_d`. -/
noncomputable def projLast (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).toLinearMap

theorem projLast_def (d : ℕ) :
    projLast d = (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).toLinearMap := by
  rfl

@[simp, grind =]
theorem projLast_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    projLast d z = z (Fin.last d) := by
  rfl

/-- `projLast d` annihilates `inclInit d x`. -/
theorem projLast_inclInit (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    projLast d (inclInit d x) = 0 := by
  simp

/-- `projLast d` evaluates to `1` on `lastUnit d`. -/
theorem projLast_lastUnit (d : ℕ) : projLast d (lastUnit d) = 1 := by
  simp

/-- Orthogonal decomposition `z = inclInit d (projInit d z) + projLast d z • lastUnit d` of every
vector in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem inclInit_projInit_add_projLast_smul_lastUnit (d : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    inclInit d (projInit d z) + projLast d z • lastUnit d = z := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [j.2, Fin.castSucc_ne_last j]

/-- Lifts a set `C ⊆ ℝ^d` into the horizontal hyperplane `{z ∈ ℝ^{d+1} | z_d = y}` at height `y`,
sending each `x ∈ C` to `inclInit d x + y • lastUnit d`. -/
noncomputable def liftAtHeight (d : ℕ) (y : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  (fun x ↦ inclInit d x + y • lastUnit d) '' C

theorem liftAtHeight_def (d : ℕ) (y : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    liftAtHeight d y C = (fun x ↦ inclInit d x + y • lastUnit d) '' C := by
  rfl

@[simp, grind =]
theorem mem_liftAtHeight_iff {d : ℕ} {y : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ liftAtHeight d y C ↔ ∃ x ∈ C, inclInit d x + y • lastUnit d = z := by
  rfl

/-- Projection characterization of membership in `liftAtHeight d y C`. -/
theorem mem_liftAtHeight_iff_proj {d : ℕ} {y : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ liftAtHeight d y C ↔ projLast d z = y ∧ projInit d z ∈ C := by
  rw [mem_liftAtHeight_iff]
  refine ⟨?_, fun ⟨hy, hx⟩ ↦ ?_⟩
  · rintro ⟨x, hxC, rfl⟩
    simp [hxC]
  · refine ⟨projInit d z, hx, ?_⟩
    rw [← hy]
    exact inclInit_projInit_add_projLast_smul_lastUnit d z

/-- `liftAtHeight d y` preserves compactness. -/
theorem isCompact_liftAtHeight (d : ℕ) (y : ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) :
    IsCompact (liftAtHeight d y C) :=
  hC.image ((inclInit d).continuous_of_finiteDimensional.add continuous_const)

/-- `liftAtHeight d y` preserves convexity. -/
theorem convex_liftAtHeight (d : ℕ) (y : ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) :
    Convex ℝ (liftAtHeight d y C) := by
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (inclInit d).toAffineMap + AffineMap.const ℝ _ (y • lastUnit d)
  exact hC.affine_image f

/-- `liftAtHeight d y` preserves nonemptiness. -/
theorem nonempty_liftAtHeight (d : ℕ) (y : ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C.Nonempty) :
    (liftAtHeight d y C).Nonempty :=
  hC.image _

/-- Uniqueness of height and base set for nonempty horizontal lifts: if `C₁` is nonempty and
`liftAtHeight d y₁ C₁ = liftAtHeight d y₂ C₂`, then `y₁ = y₂` and `C₁ = C₂`. -/
theorem eq_and_eq_of_liftAtHeight_eq {d : ℕ} {y₁ y₂ : ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))} (hC₁ : C₁.Nonempty)
    (heq : liftAtHeight d y₁ C₁ = liftAtHeight d y₂ C₂) :
    y₁ = y₂ ∧ C₁ = C₂ := by
  obtain ⟨x₁, hx₁⟩ := hC₁
  have hz₁ : inclInit d x₁ + y₁ • lastUnit d ∈ liftAtHeight d y₂ C₂ := by
    rw [← heq]
    exact ⟨x₁, hx₁, rfl⟩
  obtain ⟨hy_raw, -⟩ := mem_liftAtHeight_iff_proj.mp hz₁
  have hy : y₁ = y₂ := by simpa using hy_raw
  subst hy
  refine ⟨rfl, ?_⟩
  ext x
  have hmem₁ : inclInit d x + y₁ • lastUnit d ∈ liftAtHeight d y₁ C₁ ↔ x ∈ C₁ := by
    rw [mem_liftAtHeight_iff_proj]
    simp
  have hmem₂ : inclInit d x + y₁ • lastUnit d ∈ liftAtHeight d y₁ C₂ ↔ x ∈ C₂ := by
    rw [mem_liftAtHeight_iff_proj]
    simp
  rw [← hmem₁, heq, hmem₂]

/-- Bukh's countable hyperplane-stacking operator, placing copies of every `C ∈ ℱ` in the parallel
horizontal hyperplanes `{z ∈ ℝ^{d+1} | z_d = n}` across all natural-number heights `n : ℕ`. -/
noncomputable def bukhStackFamily (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Set (Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  {C' | ∃ C ∈ ℱ, ∃ n : ℕ, C' = liftAtHeight d (n : ℝ) C}

theorem bukhStackFamily_def (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    bukhStackFamily d ℱ = {C' | ∃ C ∈ ℱ, ∃ n : ℕ, C' = liftAtHeight d (n : ℝ) C} := by
  rfl

@[simp, grind =]
theorem mem_bukhStackFamily_iff {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {C' : Set (EuclideanSpace ℝ (Fin (d + 1)))} :
    C' ∈ bukhStackFamily d ℱ ↔ ∃ C ∈ ℱ, ∃ n : ℕ, C' = liftAtHeight d (n : ℝ) C := by
  rfl

/-- Compactness of every set in `ℱ` is preserved by `bukhStackFamily d`. -/
theorem isCompact_of_mem_bukhStackFamily {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ C ∈ ℱ, IsCompact C) {C' : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hC' : C' ∈ bukhStackFamily d ℱ) :
    IsCompact C' := by
  obtain ⟨C, hC, n, rfl⟩ := mem_bukhStackFamily_iff.mp hC'
  exact isCompact_liftAtHeight d (n : ℝ) (hcomp C hC)

/-- Convexity of every set in `ℱ` is preserved by `bukhStackFamily d`. -/
theorem convex_of_mem_bukhStackFamily {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ C ∈ ℱ, Convex ℝ C) {C' : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hC' : C' ∈ bukhStackFamily d ℱ) :
    Convex ℝ C' := by
  obtain ⟨C, hC, n, rfl⟩ := mem_bukhStackFamily_iff.mp hC'
  exact convex_liftAtHeight d (n : ℝ) (hconv C hC)

/-- Nonemptiness of every set in `ℱ` is preserved by `bukhStackFamily d`. -/
theorem nonempty_of_mem_bukhStackFamily {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hne : ∀ C ∈ ℱ, C.Nonempty) {C' : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hC' : C' ∈ bukhStackFamily d ℱ) :
    C'.Nonempty := by
  obtain ⟨C, hC, n, rfl⟩ := mem_bukhStackFamily_iff.mp hC'
  exact nonempty_liftAtHeight d (n : ℝ) (hne C hC)

/-- Whenever `ℱ` contains at least one nonempty set, `bukhStackFamily d ℱ` is infinite. -/
theorem infinite_bukhStackFamily {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hex : ∃ C ∈ ℱ, C.Nonempty) :
    (bukhStackFamily d ℱ).Infinite := by
  obtain ⟨C₀, hC₀ℱ, hC₀ne⟩ := hex
  have hinj : Function.Injective (fun n : ℕ ↦ liftAtHeight d (n : ℝ) C₀) := by
    intro n₁ n₂ hn
    exact Nat.cast_injective (eq_and_eq_of_liftAtHeight_eq hC₀ne hn).1
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨C₀, hC₀ℱ, n, rfl⟩

/-- Countability of `ℱ` implies countability of `bukhStackFamily d ℱ`. -/
theorem countable_bukhStackFamily {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcnt : ℱ.Countable) :
    (bukhStackFamily d ℱ).Countable := by
  have heq : bukhStackFamily d ℱ = ⋃ n : ℕ, (fun C ↦ liftAtHeight d (n : ℝ) C) '' ℱ := by
    ext C'
    simp only [mem_bukhStackFamily_iff, Set.mem_iUnion, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hC, n, rfl⟩
      exact ⟨n, C, hC, rfl⟩
    · rintro ⟨n, C, hC, rfl⟩
      exact ⟨C, hC, n, rfl⟩
  rw [heq]
  exact Set.countable_iUnion fun n ↦ hcnt.image _

/-- Vertical cylinder lift: every `k`-flat `K` in `ℝ^d` lifts to a `(k + 1)`-flat `K_cyl` in
`ℝ^{d+1}` containing `inclInit d x + y • lastUnit d` for every `x ∈ K` and every height `y : ℝ`. -/
theorem exists_isKFlat_cyl_of_isKFlat {d k : ℕ}
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hK : IsKFlat d k K) :
    ∃ K_cyl : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      IsKFlat (d + 1) (k + 1) K_cyl ∧
      ∀ x ∈ K, ∀ y : ℝ, inclInit d x + y • lastUnit d ∈ K_cyl := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := K.direction.map (inclInit d)
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := ℝ ∙ lastUnit d
  let W_cyl : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := W₁ ⊔ W₂
  let K_cyl : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    AffineSubspace.mk' (inclInit d p₀) W_cyl
  have hlast_ne : lastUnit d ≠ 0 := by
    intro h0
    have h1 := congrArg (projLast d) h0
    simp at h1
  have hinf_bot : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw₁, hw₂⟩
    obtain ⟨u, -, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨t, htw⟩ := Submodule.mem_span_singleton.mp hw₂
    have ht0 : t = 0 := by
      have hproj := congrArg (projLast d) htw
      simpa using hproj
    rw [← htw, ht0, zero_smul]
    exact Submodule.zero_mem _
  have hW₁_finrank : Module.finrank ℝ W₁ = k :=
    (K.direction.equivMapOfInjective (inclInit d)
      (inclInit_injective d)).finrank_eq.symm.trans hK.finrank_direction
  have hsup_finrank : Module.finrank ℝ W_cyl = k + 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hinf_bot, finrank_bot, add_zero, hW₁_finrank, finrank_span_singleton hlast_ne] at hadd
    exact hadd
  refine ⟨K_cyl, ?_, ?_⟩
  · rw [isKFlat_iff_ne_bot_and_finrank]
    refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp
      ⟨inclInit d p₀, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact hsup_finrank
  · intro x hxK y
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have hdecomp :
        inclInit d x + y • lastUnit d - inclInit d p₀ =
          inclInit d (x - p₀) + y • lastUnit d := by
      rw [map_sub]
      abel
    rw [hdecomp]
    refine Submodule.add_mem_sup ?_
      (Submodule.smul_mem W₂ y (Submodule.mem_span_singleton_self (lastUnit d)))
    refine Submodule.mem_map_of_mem ?_
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxK hp₀

/-- Horizontal slice dichotomy for any `(k + 1)`-flat `F` in `ℝ^{d+1}`: either `F` is horizontal
(`projLast d` vanishes on `F.direction` and takes a single constant value `y₀` across `F`), or
`projLast d` is nontrivial on `F.direction` and for every height `y : ℝ` the horizontal slice of
`F` at height `y` is a `k`-flat `K` in `ℝ^d`. -/
theorem isKFlat_succ_projLast_eq_or_exists_slice {d k : ℕ}
    {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))} (hF : IsKFlat (d + 1) (k + 1) F) :
    ((∀ v ∈ F.direction, projLast d v = 0) ∧ ∃ y₀ : ℝ, ∀ z ∈ F, projLast d z = y₀) ∨
    ((∃ v₁ ∈ F.direction, projLast d v₁ ≠ 0) ∧
      ∀ y : ℝ, ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsKFlat d k K ∧
        ∀ x : EuclideanSpace ℝ (Fin d), inclInit d x + y • lastUnit d ∈ F → x ∈ K) := by
  obtain ⟨z₀, hz₀⟩ := hF.nonempty
  by_cases hhoriz : ∀ v ∈ F.direction, projLast d v = 0
  · refine Or.inl ⟨hhoriz, projLast d z₀, fun z hz ↦ ?_⟩
    have hsub : projLast d (z - z₀) = 0 :=
      hhoriz (z - z₀) (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz hz₀)
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  · push Not at hhoriz
    obtain ⟨v₁, hv₁, hv₁_ne⟩ := hhoriz
    refine Or.inr ⟨⟨v₁, hv₁, hv₁_ne⟩, fun y ↦ ?_⟩
    let φ : F.direction →ₗ[ℝ] ℝ := (projLast d).comp F.direction.subtype
    have hrange_ne_bot : LinearMap.range φ ≠ ⊥ := by
      intro hbot
      have hmem : φ ⟨v₁, hv₁⟩ ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self φ ⟨v₁, hv₁⟩
      exact hv₁_ne (by simpa [φ] using hmem)
    have hrange_finrank_ne_zero : Module.finrank ℝ (LinearMap.range φ) ≠ 0 :=
      Submodule.finrank_eq_zero.not.mpr hrange_ne_bot
    have hrange_finrank_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    have hker_finrank : Module.finrank ℝ (LinearMap.ker φ) = k := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hF.finrank_direction] at hrk
      omega
    let ψ : LinearMap.ker φ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (projInit d).comp (F.direction.subtype.comp (LinearMap.ker φ).subtype)
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      have hinit : projInit d u.1.1 = 0 := hu
      have hlast : projLast d u.1.1 = 0 := u.2
      have hu0 : u.1.1 = 0 := by
        rw [← inclInit_projInit_add_projLast_smul_lastUnit d u.1.1, hinit, hlast, map_zero,
          zero_smul, add_zero]
      exact Subtype.ext (Subtype.ext hu0)
    let V_F : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range ψ
    have hVF_finrank : Module.finrank ℝ V_F = k :=
      (LinearMap.finrank_range_of_inj hψ_inj).trans hker_finrank
    let t : ℝ := (y - projLast d z₀) / projLast d v₁
    let z_y : EuclideanSpace ℝ (Fin (d + 1)) := z₀ + t • v₁
    have hz_y_mem : z_y ∈ F := by
      have hvadd : t • v₁ +ᵥ z₀ ∈ F :=
        AffineSubspace.vadd_mem_of_mem_direction (F.direction.smul_mem t hv₁) hz₀
      simpa [z_y, vadd_eq_add, add_comm] using hvadd
    have hz_y_last : projLast d z_y = y := by
      simp only [z_y, t, map_add, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hv₁_ne]
      ring
    let K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' (projInit d z_y) V_F
    refine ⟨K, ?_, ?_⟩
    · rw [isKFlat_iff_ne_bot_and_finrank]
      refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp
        ⟨projInit d z_y, AffineSubspace.self_mem_mk' _ V_F⟩, ?_⟩
      rw [AffineSubspace.direction_mk']
      exact hVF_finrank
    · intro x hxF
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      let w : EuclideanSpace ℝ (Fin (d + 1)) := (inclInit d x + y • lastUnit d) - z_y
      have hw_dir : w ∈ F.direction := by
        simpa [w, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxF hz_y_mem
      have hw_ker : (⟨w, hw_dir⟩ : F.direction) ∈ LinearMap.ker φ := by
        change projLast d w = 0
        rw [projLast_apply] at hz_y_last
        simp [w, hz_y_last]
      have hw_init : projInit d w = x - projInit d z_y := by
        simp [w]
      exact ⟨⟨⟨w, hw_dir⟩, hw_ker⟩, hw_init⟩

/-- For `k ≤ d`, Bukh's hyperplane-stacking operator lifts `HasFlatAleph0Property d k q ℱ` to
`HasFlatAleph0Property (d + 1) (k + 1) q (bukhStackFamily d ℱ)`. -/
theorem HasFlatAleph0Property.bukhStackFamily {d k q : ℕ} (hk : k ≤ d)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (h : HasFlatAleph0Property d k q ℱ) :
    HasFlatAleph0Property (d + 1) (k + 1) q (Papers.arxiv_2509_06731.bukhStackFamily d ℱ) := by
  classical
  refine hasFlatAleph0Property_iff.mpr fun 𝒮' h𝒮'sub h𝒮'inf ↦ ?_
  let baseSet : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {C ∈ ℱ | ∃ n : ℕ, liftAtHeight d (n : ℝ) C ∈ 𝒮'}
  by_cases hbase_inf : baseSet.Infinite
  · obtain ⟨𝒬₀, h𝒬₀sub, h𝒬₀fin, h𝒬₀card, K, hK, hpierce⟩ :=
      hasFlatAleph0Property_iff.mp h baseSet (fun C hC ↦ hC.1) hbase_inf
    obtain ⟨K_cyl, hK_cyl, hK_cyl_mem⟩ := exists_isKFlat_cyl_of_isKFlat hK
    let nOf : Set (EuclideanSpace ℝ (Fin d)) → ℕ :=
      fun C ↦ if hex : ∃ n : ℕ, liftAtHeight d (n : ℝ) C ∈ 𝒮' then hex.choose else 0
    let g : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      fun C ↦ liftAtHeight d (nOf C : ℝ) C
    have hg_mem : ∀ C ∈ 𝒬₀, g C ∈ 𝒮' := by
      intro C hC
      have hex : ∃ n : ℕ, liftAtHeight d (n : ℝ) C ∈ 𝒮' := (h𝒬₀sub hC).2
      dsimp only [g, nOf]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hg_injOn : Set.InjOn g 𝒬₀ := by
      intro C₁ hC₁ C₂ _ hg_eq
      obtain ⟨x₁, -, hx₁⟩ := pierces_iff_exists.mp (hpierce C₁ hC₁)
      exact (eq_and_eq_of_liftAtHeight_eq ⟨x₁, hx₁⟩ hg_eq).2
    refine ⟨g '' 𝒬₀, ?_, h𝒬₀fin.image g,
      hg_injOn.ncard_image.trans h𝒬₀card, K_cyl, hK_cyl, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      exact hg_mem C hC
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨x, hxK, hxC⟩ := pierces_iff_exists.mp (hpierce C hC)
      exact pierces_iff_exists.mpr
        ⟨inclInit d x + (nOf C : ℝ) • lastUnit d,
          hK_cyl_mem x hxK (nOf C : ℝ), ⟨x, hxC, rfl⟩⟩
  · have hbase_fin : baseSet.Finite := Set.not_infinite.mp hbase_inf
    have h𝒮'_union :
        𝒮' ⊆ ⋃ C ∈ baseSet, {C' ∈ 𝒮' | ∃ n : ℕ, C' = liftAtHeight d (n : ℝ) C} := by
      intro C' hC'
      obtain ⟨C, hCℱ, n, rfl⟩ := mem_bukhStackFamily_iff.mp (h𝒮'sub hC')
      exact Set.mem_iUnion₂.mpr ⟨C, ⟨hCℱ, n, hC'⟩, hC', n, rfl⟩
    have hex_inf :
        ∃ C₀ ∈ baseSet, {C' ∈ 𝒮' | ∃ n : ℕ, C' = liftAtHeight d (n : ℝ) C₀}.Infinite := by
      by_contra! hall_fin
      exact h𝒮'inf ((hbase_fin.biUnion fun C hC ↦ hall_fin C hC).subset h𝒮'_union)
    obtain ⟨C₀, -, hC₀_layers_inf⟩ := hex_inf
    have hC₀_ne : C₀.Nonempty := by
      by_contra hC₀_emp
      rw [Set.not_nonempty_iff_eq_empty] at hC₀_emp
      subst hC₀_emp
      refine hC₀_layers_inf ((Set.finite_singleton ∅).subset ?_)
      rintro C' ⟨-, n, rfl⟩
      simp [liftAtHeight_def]
    obtain ⟨x₀, hx₀⟩ := hC₀_ne
    obtain ⟨K, hK, hx₀K⟩ := exists_isKFlat_mem hk x₀
    obtain ⟨K_cyl, hK_cyl, hK_cyl_mem⟩ := exists_isKFlat_cyl_of_isKFlat hK
    obtain ⟨𝒬', h𝒬'sub, h𝒬'card⟩ := hC₀_layers_inf.exists_subset_card_eq q
    refine ⟨𝒬', fun C' hC' ↦ (h𝒬'sub hC').1, 𝒬'.finite_toSet,
      by simpa [Set.ncard_coe_finset] using h𝒬'card, K_cyl, hK_cyl, ?_⟩
    intro C' hC'
    obtain ⟨-, n, rfl⟩ := h𝒬'sub hC'
    exact pierces_iff_exists.mpr
      ⟨inclInit d x₀ + (n : ℝ) • lastUnit d, hK_cyl_mem x₀ hx₀K (n : ℝ), ⟨x₀, hx₀, rfl⟩⟩

private lemma exists_nat_lt_avoiding_horiz {d k L : ℕ}
    (𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))))
    (hcard : 𝒦.card < L)
    (hflats : ∀ F ∈ 𝒦, IsKFlat (d + 1) (k + 1) F) :
    ∃ j < L, ∀ F ∈ 𝒦, (∀ v ∈ F.direction, projLast d v = 0) → ∀ z ∈ F, projLast d z ≠ (j : ℝ) := by
  classical
  let 𝒦_horiz := 𝒦.filter fun F ↦ ∀ v ∈ F.direction, projLast d v = 0
  let yOf : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) → ℝ :=
    fun F ↦ if hne : (F : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty
      then projLast d hne.choose else 0
  let Y : Finset ℝ := 𝒦_horiz.image yOf
  have hY_lt : Y.card < L :=
    Finset.card_image_le.trans_lt ((Finset.card_filter_le _ _).trans_lt hcard)
  have hnot_sub : ¬ (Finset.range L).image (Nat.cast : ℕ → ℝ) ⊆ Y := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
    omega
  obtain ⟨y, hy_range, hyY⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hy_range
  refine ⟨j, Finset.mem_range.mp hj_mem, fun F hF𝒦 hhor z hzF hz_eq ↦ hyY ?_⟩
  have hF_ne : (F : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty := (hflats F hF𝒦).nonempty
  have hy_eq : (j : ℝ) = yOf F := by
    dsimp only [yOf]
    rw [dite_eq_left hF_ne]
    have hsub : projLast d (z - hF_ne.choose) = 0 :=
      hhor _ (by simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hzF hF_ne.choose_spec)
    rw [map_sub, sub_eq_zero, hz_eq] at hsub
    exact hsub
  exact hy_eq ▸ Finset.mem_image_of_mem yOf (Finset.mem_filter.mpr ⟨hF𝒦, hhor⟩)

private lemma exists_kTransversal_encard_le_of_pierces_height {d k : ℕ} (y : ℝ)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))))}
    (hflats : ∀ F ∈ 𝒦, IsKFlat (d + 1) (k + 1) F)
    (havoid : ∀ F ∈ 𝒦, (∀ v ∈ F.direction, projLast d v = 0) → ∀ z ∈ F, projLast d z ≠ y)
    (hpierce : ∀ C ∈ ℱ, ∃ F ∈ 𝒦,
      Pierces (F : Set (EuclideanSpace ℝ (Fin (d + 1)))) (liftAtHeight d y C)) :
    ∃ 𝒦₀ : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      𝒦₀.encard ≤ 𝒦.encard ∧ IsKTransversal d k ℱ 𝒦₀ := by
  let 𝒦_non : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
    {F ∈ 𝒦 | ∃ v₁ ∈ F.direction, projLast d v₁ ≠ 0}
  have hslice : ∀ F : 𝒦_non,
      ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsKFlat d k K ∧
        ∀ x : EuclideanSpace ℝ (Fin d), inclInit d x + y • lastUnit d ∈ F.1 → x ∈ K := by
    intro F
    rcases isKFlat_succ_projLast_eq_or_exists_slice (hflats F.1 F.2.1) with
      ⟨hhor, -⟩ | ⟨-, hsl⟩
    · obtain ⟨v₁, hv₁, hv₁_ne⟩ := F.2.2
      exact False.elim (hv₁_ne (hhor v₁ hv₁))
    · exact hsl y
  let sliceMap : 𝒦_non → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun F ↦ (hslice F).choose
  refine ⟨Set.range sliceMap, ?_, isKTransversal_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← Set.image_univ]
    calc
      (sliceMap '' Set.univ).encard ≤ (Set.univ : Set 𝒦_non).encard := Set.encard_image_le _ _
      _ = 𝒦_non.encard := by rw [← Subtype.val_injective.encard_image, Subtype.coe_image_univ]
      _ ≤ 𝒦.encard := Set.encard_le_encard fun F hF ↦ hF.1
  · rintro K ⟨F, rfl⟩
    exact (hslice F).choose_spec.1
  · intro C hC
    obtain ⟨F, hF𝒦, hFC⟩ := hpierce C hC
    obtain ⟨z, hzF, x, hxC, rfl⟩ := pierces_iff_exists.mp hFC
    have hF_non : ∃ v₁ ∈ F.direction, projLast d v₁ ≠ 0 := by
      by_contra hnot_non
      push Not at hnot_non
      exact havoid F hF𝒦 hnot_non (inclInit d x + y • lastUnit d) hzF (by simp)
    let Fsub : 𝒦_non := ⟨F, hF𝒦, hF_non⟩
    exact ⟨sliceMap Fsub, ⟨Fsub, rfl⟩,
      pierces_iff_exists.mpr ⟨x, (hslice Fsub).choose_spec.2 x hzF, hxC⟩⟩

/-- Any finite `(k + 1)`-transversal of `bukhStackFamily d ℱ` in `ℝ^{d+1}` yields a finite
`k`-transversal of `ℱ` in `ℝ^d`. -/
theorem HasFiniteKTransversal.of_bukhStackFamily {d k : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h : HasFiniteKTransversal (d + 1) (k + 1) (bukhStackFamily d ℱ)) :
    HasFiniteKTransversal d k ℱ := by
  obtain ⟨𝒦, htr⟩ := hasFiniteKTransversal_iff_exists_finset.mp h
  obtain ⟨hflats, hpierce⟩ := isKTransversal_iff.mp htr
  obtain ⟨N, -, havoid⟩ := exists_nat_lt_avoiding_horiz 𝒦 (Nat.lt_succ_self 𝒦.card) hflats
  obtain ⟨𝒦₀, henc_le, htr₀⟩ :=
    exists_kTransversal_encard_le_of_pierces_height (N : ℝ) hflats havoid
      fun C hC ↦ hpierce (liftAtHeight d (N : ℝ) C) ⟨C, hC, N, rfl⟩
  have h𝒦₀_fin : 𝒦₀.Finite :=
    Set.encard_lt_top_iff.mp (henc_le.trans_lt (Set.encard_lt_top_iff.mpr 𝒦.finite_toSet))
  exact hasFiniteKTransversal_iff.mpr ⟨𝒦₀, h𝒦₀_fin, htr₀⟩

/-- Contrapositive form: if `ℱ` admits no finite `k`-transversal in `ℝ^d`, then
`bukhStackFamily d ℱ` admits no finite `(k + 1)`-transversal in `ℝ^{d+1}`. -/
theorem not_hasFiniteKTransversal_bukhStackFamily {d k : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (h : ¬ HasFiniteKTransversal d k ℱ) :
    ¬ HasFiniteKTransversal (d + 1) (k + 1) (bukhStackFamily d ℱ) :=
  fun h' ↦ h h'.of_bukhStackFamily

end BukhStacking

/-! ### Part 3: Unconditional Finite $(p, q)$ Impossibility for $1 \le k$ and $k + 2 \le d$ -/

section FiniteImpossibilityKFlats

/-- Finite `m`-layer Bukh stack, placing copies of a finite family `ℱ` of sets in `ℝ^d` into the
`m` horizontal hyperplanes `{z ∈ ℝ^{d+1} | z_d = j}` for `0 ≤ j < m`. -/
noncomputable def bukhFinStack (d m : ℕ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    Finset (Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  classical
  exact (Finset.range m).biUnion fun j ↦ ℱ.image fun C ↦ liftAtHeight d (j : ℝ) C

@[simp, grind =]
theorem mem_bukhFinStack_iff {d m : ℕ} {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {C' : Set (EuclideanSpace ℝ (Fin (d + 1)))} :
    C' ∈ bukhFinStack d m ℱ ↔ ∃ j < m, ∃ C ∈ ℱ, C' = liftAtHeight d (j : ℝ) C := by
  classical
  change C' ∈ ((Finset.range m).biUnion fun j ↦ ℱ.image fun C ↦ liftAtHeight d (j : ℝ) C) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, C, hC, rfl⟩
    exact ⟨j, hj, C, hC, rfl⟩
  · rintro ⟨j, hj, C, hC, rfl⟩
    exact ⟨j, hj, C, hC, rfl⟩

/-- Set coercion of `bukhFinStack d m ℱ`. -/
theorem coe_bukhFinStack (d m : ℕ) (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    (bukhFinStack d m ℱ : Set (Set (EuclideanSpace ℝ (Fin (d + 1))))) =
      {C' | ∃ j < m, ∃ C ∈ ℱ, C' = liftAtHeight d (j : ℝ) C} := by
  ext C'
  simp only [Finset.mem_coe, mem_bukhFinStack_iff, Set.mem_ofPred_eq]

private lemma exists_isKFlat_pierces_of_card_le {d k t : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))} (ht : t ≤ ℱ.card)
    (hpq : HasFlatPQProperty d k t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))))
    {𝒮₀ : Finset (Set (EuclideanSpace ℝ (Fin d)))} (h𝒮₀_sub : 𝒮₀ ⊆ ℱ)
    (h𝒮₀_card : 𝒮₀.card ≤ t) :
    ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      IsKFlat d k K ∧ ∀ C ∈ 𝒮₀, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C := by
  classical
  have hsdiff_card : t - 𝒮₀.card ≤ (ℱ \ 𝒮₀).card := by
    rw [Finset.card_sdiff_of_subset h𝒮₀_sub]
    omega
  obtain ⟨𝒯, h𝒯_sub, h𝒯_card⟩ := Finset.exists_subset_card_eq hsdiff_card
  let 𝒮₁ : Finset (Set (EuclideanSpace ℝ (Fin d))) := 𝒮₀ ∪ 𝒯
  have hdisj : Disjoint 𝒮₀ 𝒯 :=
    Finset.disjoint_left.mpr fun C hC₀ hC𝒯 ↦ (Finset.mem_sdiff.mp (h𝒯_sub hC𝒯)).2 hC₀
  have h𝒮₁_sub : (𝒮₁ : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ℱ := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC₀ | hC𝒯
    · exact h𝒮₀_sub hC₀
    · exact (Finset.mem_sdiff.mp (h𝒯_sub hC𝒯)).1
  have h𝒮₁_card : 𝒮₁.card = t := by
    rw [Finset.card_union_of_disjoint hdisj, h𝒯_card]
    omega
  obtain ⟨𝒬₁, h𝒬₁_sub, h𝒬₁_card, K, hK, hpierce⟩ :=
    hasFlatPQProperty_iff_finset.mp hpq 𝒮₁ h𝒮₁_sub h𝒮₁_card
  have h𝒬₁_eq : 𝒬₁ = 𝒮₁ := Finset.eq_of_subset_of_card_le h𝒬₁_sub (by omega)
  subst h𝒬₁_eq
  exact ⟨K, hK, fun C hC ↦ hpierce C (Finset.mem_union_left 𝒯 hC)⟩

private lemma step_bukhFinStack {d k n m t : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hcard : max n t < ℱ.card)
    (hprops : ∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty)
    (hpq : HasFlatPQProperty d k t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))))
    (htrans : ∀ 𝒦₀ : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      IsKTransversal d k (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) 𝒦₀ →
        (m : ENat) ≤ 𝒦₀.encard) :
    n < (bukhFinStack d (m + 1) ℱ).card ∧
    (∀ C' ∈ bukhFinStack d (m + 1) ℱ, IsCompact C' ∧ Convex ℝ C' ∧ C'.Nonempty) ∧
    HasFlatPQProperty (d + 1) (k + 1) t t
      (bukhFinStack d (m + 1) ℱ : Set (Set (EuclideanSpace ℝ (Fin (d + 1))))) ∧
    ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))),
      IsKTransversal (d + 1) (k + 1)
        (bukhFinStack d (m + 1) ℱ : Set (Set (EuclideanSpace ℝ (Fin (d + 1))))) 𝒦 →
        (m : ENat) ≤ 𝒦.encard := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinj₀ : Set.InjOn (fun C ↦ liftAtHeight d ((0 : ℕ) : ℝ) C)
        (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) := by
      intro C₁ hC₁ C₂ _ heq
      exact (eq_and_eq_of_liftAtHeight_eq (hprops C₁ hC₁).2.2 heq).2
    have hsub₀ :
        ℱ.image (fun C ↦ liftAtHeight d ((0 : ℕ) : ℝ) C) ⊆ bukhFinStack d (m + 1) ℱ := by
      intro C' hC'
      obtain ⟨C, hCℱ, rfl⟩ := Finset.mem_image.mp hC'
      exact mem_bukhFinStack_iff.mpr ⟨0, Nat.zero_lt_succ m, C, hCℱ, rfl⟩
    have hcard_le : ℱ.card ≤ (bukhFinStack d (m + 1) ℱ).card := by
      rw [← Finset.card_image_of_injOn hinj₀]
      exact Finset.card_le_card hsub₀
    omega
  · intro C' hC'
    obtain ⟨j, -, C, hCℱ, rfl⟩ := mem_bukhFinStack_iff.mp hC'
    obtain ⟨hcomp, hconv, hne⟩ := hprops C hCℱ
    exact ⟨isCompact_liftAtHeight d (j : ℝ) hcomp,
      convex_liftAtHeight d (j : ℝ) hconv,
      nonempty_liftAtHeight d (j : ℝ) hne⟩
  · refine hasFlatPQProperty_iff_finset.mpr fun 𝒮' h𝒮'_sub h𝒮'_card ↦ ?_
    let 𝒮₀ : Finset (Set (EuclideanSpace ℝ (Fin d))) :=
      ℱ.filter fun C ↦ ∃ j < m + 1, liftAtHeight d (j : ℝ) C ∈ 𝒮'
    let jOf : Set (EuclideanSpace ℝ (Fin d)) → ℕ :=
      fun C ↦ if hex : ∃ j < m + 1, liftAtHeight d (j : ℝ) C ∈ 𝒮' then hex.choose else 0
    let g : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      fun C ↦ liftAtHeight d (jOf C : ℝ) C
    have hg_sub : 𝒮₀.image g ⊆ 𝒮' := by
      intro C' hC'
      obtain ⟨C, hC₀, rfl⟩ := Finset.mem_image.mp hC'
      have hex : ∃ j < m + 1, liftAtHeight d (j : ℝ) C ∈ 𝒮' := (Finset.mem_filter.mp hC₀).2
      dsimp only [g, jOf]
      rw [dite_eq_left hex]
      exact hex.choose_spec.2
    have hg_injOn : Set.InjOn g (𝒮₀ : Set (Set (EuclideanSpace ℝ (Fin d)))) := by
      intro C₁ hC₁ C₂ _ heq
      have hC₁ℱ : C₁ ∈ ℱ := (Finset.mem_filter.mp hC₁).1
      exact (eq_and_eq_of_liftAtHeight_eq (hprops C₁ hC₁ℱ).2.2 heq).2
    have h𝒮₀_card : 𝒮₀.card ≤ t := by
      rw [← Finset.card_image_of_injOn hg_injOn, ← h𝒮'_card]
      exact Finset.card_le_card hg_sub
    obtain ⟨K, hK, hpierce₀⟩ :=
      exists_isKFlat_pierces_of_card_le (by omega) hpq
        (Finset.filter_subset _ ℱ) h𝒮₀_card
    obtain ⟨K_cyl, hK_cyl, hK_cyl_mem⟩ := exists_isKFlat_cyl_of_isKFlat hK
    refine ⟨𝒮', Finset.Subset.rfl, h𝒮'_card, K_cyl, hK_cyl, ?_⟩
    intro C' hC'
    obtain ⟨j, hj, C, hCℱ, rfl⟩ := mem_bukhFinStack_iff.mp (h𝒮'_sub hC')
    have hC₀ : C ∈ 𝒮₀ := Finset.mem_filter.mpr ⟨hCℱ, j, hj, hC'⟩
    obtain ⟨x, hxK, hxC⟩ := pierces_iff_exists.mp (hpierce₀ C hC₀)
    exact pierces_iff_exists.mpr
      ⟨inclInit d x + (j : ℝ) • lastUnit d, hK_cyl_mem x hxK (j : ℝ), ⟨x, hxC, rfl⟩⟩
  · intro 𝒦 htr
    by_cases h𝒦_inf : 𝒦.Infinite
    · rw [h𝒦_inf.encard_eq]
      exact le_top
    · have h𝒦_fin : 𝒦.Finite := Set.not_infinite.mp h𝒦_inf
      by_cases hm_le : m ≤ 𝒦.ncard
      · rw [← h𝒦_fin.cast_ncard_eq]
        exact Nat.cast_le.mpr hm_le
      · obtain ⟨hflats, hpierce⟩ := isKTransversal_iff.mp htr
        have hcard_lt : h𝒦_fin.toFinset.card < m + 1 := by
          rw [← Set.ncard_eq_toFinset_card 𝒦 h𝒦_fin]
          omega
        obtain ⟨j₀, hj₀, havoid⟩ := exists_nat_lt_avoiding_horiz h𝒦_fin.toFinset hcard_lt
          fun F hF ↦ hflats F (h𝒦_fin.mem_toFinset.mp hF)
        obtain ⟨𝒦₀, henc_le, htr₀⟩ :=
          exists_kTransversal_encard_le_of_pierces_height (j₀ : ℝ) hflats
            (fun F hF ↦ havoid F (h𝒦_fin.mem_toFinset.mpr hF))
            fun C hCℱ ↦ hpierce _
              (Finset.mem_coe.mpr (mem_bukhFinStack_iff.mpr ⟨j₀, hj₀, C, hCℱ, rfl⟩))
        exact (htrans 𝒦₀ htr₀).trans henc_le

/-- Unconditional finite `(p, q)` impossibility theorem for piercing compact convex sets in `ℝ^d`
with `k`-flats (`Finset` formulation): for every `1 ≤ k`, `k + 2 ≤ d`, and `n, m, t : ℕ`, there
exists a finite family `ℱ` of nonempty compact convex sets in `EuclideanSpace ℝ (Fin d)` with
`n < ℱ.card` such that every `t` sets of `ℱ` are pierced by a common `k`-flat
(`HasFlatPQProperty d k t t`), while every `k`-transversal `𝒦` of `ℱ` satisfies
`(m : ENat) ≤ 𝒦.encard`. -/
theorem exists_finset_compact_convex_kFlats {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 2 ≤ d)
    (n m t : ℕ) :
    ∃ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
      n < ℱ.card ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      HasFlatPQProperty d k t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        IsKTransversal d k (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) 𝒦 →
          (m : ENat) ≤ 𝒦.encard := by
  induction k generalizing d n m t with
  | zero => omega
  | succ k' ih =>
    rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
    · have hk'_zero : k' = 0 := by omega
      subst hk'_zero
      obtain ⟨ℱ, hcard, hprops, hpq, htrans⟩ :=
        exists_finset_compact_convex_lines_of_three_le hkd n m t
      exact ⟨ℱ, hcard, hprops, hpq, fun 𝒦 htr ↦ htrans 𝒦 (isLineTransversal_iff.mpr htr)⟩
    · rcases d with _ | d'
      · omega
      · obtain ⟨ℱ', hcard', hprops', hpq', htrans'⟩ :=
          ih (d := d') (by omega) (by omega) (max n t) m t
        exact ⟨bukhFinStack d' (m + 1) ℱ',
          step_bukhFinStack hcard' hprops' hpq' htrans'⟩

/-- Unconditional finite `(p, q)` impossibility theorem for piercing compact convex sets in `ℝ^d`
with `k`-flats (`Set` and `Set.ncard` formulation): for every `1 ≤ k`, `k + 2 ≤ d`, and
`n, m, t : ℕ`, there exists a finite family `ℱ` of nonempty compact convex sets in
`EuclideanSpace ℝ (Fin d)` with `n < ℱ.ncard` such that every `t` sets of `ℱ` are pierced by a
common `k`-flat, while every finite `k`-transversal `𝒦` of `ℱ` satisfies `m ≤ 𝒦.ncard`. -/
theorem exists_finite_compact_convex_kFlats {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 2 ≤ d)
    (n m t : ℕ) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Finite ∧ n < ℱ.ncard ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      (∀ 𝒬 ⊆ ℱ, 𝒬.Finite → 𝒬.ncard = t →
        ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.Finite → IsKTransversal d k ℱ 𝒦 → m ≤ 𝒦.ncard := by
  obtain ⟨ℱ, hcard, hprops, hpq, htrans⟩ :=
    exists_finset_compact_convex_kFlats hk1 hkd n m t
  refine ⟨(ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))), ℱ.finite_toSet, ?_, hprops, ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hcard
  · intro 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    obtain ⟨𝒬', h𝒬'sub, -, h𝒬'card, K, hK, hpierce⟩ :=
      hasFlatPQProperty_iff.mp hpq 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    have h𝒬_eq : 𝒬' = 𝒬 := Set.eq_of_subset_of_ncard_le h𝒬'sub (by omega) h𝒬_fin
    subst h𝒬_eq
    exact ⟨K, hK, hpierce⟩
  · intro 𝒦 h𝒦_fin h𝒦_tr
    have henc := htrans 𝒦 h𝒦_tr
    rw [← h𝒦_fin.cast_ncard_eq] at henc
    exact Nat.cast_le.mp henc

end FiniteImpossibilityKFlats

end Papers.arxiv_2509_06731
