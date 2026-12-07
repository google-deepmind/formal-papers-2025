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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Dimension

/-!
# Definitions and Foundational API for Piercing Families by $k$-Flats

Core definitions, characterizations, and foundational API for piercing families of sets in
Euclidean $d$-space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) by $k$-dimensional affine subspaces
(`AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))`), adapted from Sections 1–2 of Sutanoya Chakraborty
and Arijit Ghosh, *No Infinite $(p,q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$
with Lines* (`arXiv:2509.06731v2`).

## Main declarations

* **Piercing**:
  * `Papers.arxiv_2509_06731.Pierces`: set $A$ pierces set $B$ when
    $(A \cap B).\mathrm{Nonempty}$, with symmetry, monotonicity, and singleton characterizations
    (`pierces_def`, `pierces_iff`, `pierces_iff_exists`, `Pierces.symm`, `pierces_comm`,
    `Pierces.mono_left`, `Pierces.mono_right`, `pierces_singleton_left`,
    `pierces_singleton_right`).
* **$k$-flats and $k$-transversals**:
  * `Papers.arxiv_2509_06731.IsKFlat`: $k$-dimensional affine subspaces $K \subseteq \mathbb{R}^d$
    characterized by `K.finDim = (k : WithBot ℕ)`, with nonemptiness, direction dimension, ambient
    dimension bound $k \le d$, and explicit point ($k = 0$) and line ($k = 1$) characterizations
    (`IsKFlat.ne_bot`, `IsKFlat.nonempty`, `IsKFlat.finrank_direction`,
    `isKFlat_iff_ne_bot_and_finrank`, `IsKFlat.le_dim`, `isKFlat_zero_mk'_bot`, `isKFlat_zero_iff`,
    `isKFlat_zero_iff_coe_eq_singleton`, `isKFlat_one_mk'_span_singleton`, `isKFlat_one_iff`,
    `exists_isKFlat_mem`, `exists_isKFlat`).
  * `Papers.arxiv_2509_06731.IsKTransversal`,
    `Papers.arxiv_2509_06731.HasFiniteKTransversal`,
    `Papers.arxiv_2509_06731.HasKTransversalOfCardLE`: $k$-transversals, finite $k$-transversals,
    and cardinality-bounded $k$-transversals, together with point ($k = 0$) and line ($k = 1$)
    specializations (`IsPointTransversal`, `IsLineTransversal`, `HasFinitePointTransversal`,
    `HasFiniteLineTransversal`, `hasKTransversalOfCardLE_zero_iff_exists_finset_points`,
    `hasFinitePointTransversal_iff_exists_finset_points`).
* **$(p, q)$-property and $(\aleph_0, q)$-property**:
  * `Papers.arxiv_2509_06731.HasFlatPQProperty` and
    `Papers.arxiv_2509_06731.HasFlatAleph0Property`: finite $(p, q)$-property and infinite
    $(\aleph_0, q)$-property with respect to $k$-flats, finset reformulation
    (`hasFlatPQProperty_iff_finset`), point-intersection equivalences at $k = 0$
    (`hasFlatPQProperty_zero_iff_inter_nonempty`, `hasFlatAleph0Property_zero_iff_inter_nonempty`),
    forward implication $(p, q) \Rightarrow (\aleph_0, q)$
    (`HasFlatPQProperty.hasFlatAleph0Property`), and vacuous $q = 0$ satisfaction when $k \le d$
    (`hasFlatAleph0Property_zero`).
* **Fat sets and near-balls**:
  * `Papers.arxiv_2509_06731.IsFatSet` and `Papers.arxiv_2509_06731.IsNearBall`: $\rho$-fat
    sets and $\rho$-near-balls in $\mathbb{R}^d$, inclusion `IsNearBall.isFatSet`, nonemptiness and
    monotonicity (`IsFatSet.nonempty`, `IsFatSet.one_le`, `IsFatSet.mono`, `IsNearBall.nonempty`,
    `IsNearBall.mono`), and closed-ball instances (`isNearBall_closedBall`, `isFatSet_closedBall`).
  * Closed-ball collapse and the planar square near-ball inequality reversal witness, Helly's
    theorem in the base case $p = q = d + 1$, and moment-curve separation between $(\aleph_0, q)$
    and $(p, q)$ live in `Papers.arxiv_2509_06731.BackgroundProperties`.

## Source correspondence

* `intro.tex` (lines 1–13, 36–51, 62–72): $k$-transversals, point and
  line transversals, piercing, $(p, q)$-property, $(\aleph_0, q)$-property, $(p, q) \Rightarrow
  (\aleph_0, q)$, near-balls, and $\rho$-fat sets.

## Formalization Notes

* In `intro.tex` (line 47, `arXiv:2509.06731v2`), the background
  definition of near-balls prints a typographical inequality reversal $0 < r_B \ge R_B$ in place of
  $0 < r_B \le R_B$ (as printed in the parallel $\rho$-fat set definition on line 66).
  `Papers.arxiv_2509_06731.IsNearBall` uses the intended inequality $r \le R$; the closed-ball
  collapse proof and planar square witness live in `Papers.arxiv_2509_06731.BackgroundProperties`.
-/

public section

namespace Papers.arxiv_2509_06731

/-! ### Piercing -/

section Piercing

/-- Set `A` pierces set `B` when their intersection `A ∩ B` is nonempty. -/
def Pierces {α : Type*} (A B : Set α) : Prop :=
  (A ∩ B).Nonempty

theorem pierces_def {α : Type*} (A B : Set α) :
    Pierces A B = (A ∩ B).Nonempty := by
  rfl

@[simp, grind =]
theorem pierces_iff {α : Type*} {A B : Set α} :
    Pierces A B ↔ (A ∩ B).Nonempty :=
  Iff.rfl

/-- Set `A` pierces set `B` if and only if they share a common element. -/
theorem pierces_iff_exists {α : Type*} {A B : Set α} :
    Pierces A B ↔ ∃ x, x ∈ A ∧ x ∈ B :=
  Iff.rfl

/-- Symmetry of the piercing relation. -/
theorem Pierces.symm {α : Type*} {A B : Set α} (h : Pierces A B) : Pierces B A := by
  rw [pierces_iff, Set.inter_comm]
  exact h

/-- Commutativity of the piercing relation. -/
theorem pierces_comm {α : Type*} {A B : Set α} : Pierces A B ↔ Pierces B A :=
  ⟨Pierces.symm, Pierces.symm⟩

/-- Monotonicity of `Pierces` in the first argument. -/
theorem Pierces.mono_left {α : Type*} {A A' B : Set α} (hAA' : A ⊆ A') (h : Pierces A B) :
    Pierces A' B :=
  h.mono (Set.inter_subset_inter_left B hAA')

/-- Monotonicity of `Pierces` in the second argument. -/
theorem Pierces.mono_right {α : Type*} {A B B' : Set α} (hBB' : B ⊆ B') (h : Pierces A B) :
    Pierces A B' :=
  h.mono (Set.inter_subset_inter_right A hBB')

/-- A singleton `{x}` pierces `B` if and only if `x ∈ B`. -/
theorem pierces_singleton_left {α : Type*} {x : α} {B : Set α} :
    Pierces {x} B ↔ x ∈ B := by
  simp [pierces_iff]

/-- Set `A` pierces `{x}` if and only if `x ∈ A`. -/
theorem pierces_singleton_right {α : Type*} {A : Set α} {x : α} :
    Pierces A {x} ↔ x ∈ A := by
  simp [pierces_iff]

end Piercing

/-! ### $k$-Flats and $k$-Transversals -/

section KFlats

/-- An affine subspace `K` of Euclidean `d`-space `EuclideanSpace ℝ (Fin d)` is a `k`-flat when its
affine dimension `K.finDim` equals `(k : WithBot ℕ)`. Because `(⊥ : AffineSubspace ℝ _).finDim = ⊥`,
every `k`-flat is nonempty and has direction of dimension `k`. -/
def IsKFlat (d k : ℕ) (K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  K.finDim = (k : WithBot ℕ)

theorem isKFlat_def (d k : ℕ) (K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    IsKFlat d k K = (K.finDim = (k : WithBot ℕ)) := by
  rfl

@[simp, grind =]
theorem isKFlat_iff {d k : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsKFlat d k K ↔ K.finDim = (k : WithBot ℕ) :=
  Iff.rfl

/-- Every `k`-flat is distinct from the empty affine subspace `⊥`. -/
theorem IsKFlat.ne_bot {d k : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hK : IsKFlat d k K) : K ≠ ⊥ := by
  rintro rfl
  simp [IsKFlat] at hK

/-- Every `k`-flat is nonempty as a subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem IsKFlat.nonempty {d k : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hK : IsKFlat d k K) : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  (AffineSubspace.nonempty_iff_ne_bot K).mpr hK.ne_bot

/-- The direction submodule of a `k`-flat has real vector-space dimension `k`. -/
theorem IsKFlat.finrank_direction {d k : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hK : IsKFlat d k K) : Module.finrank ℝ K.direction = k := by
  have hdim : K.finDim = (Module.finrank ℝ K.direction : WithBot ℕ) :=
    AffineSubspace.finDim_eq_finrank hK.ne_bot
  exact Nat.cast_injective (hdim.symm.trans hK)

/-- An affine subspace `K` of `EuclideanSpace ℝ (Fin d)` is a `k`-flat if and only if `K ≠ ⊥` and
`Module.finrank ℝ K.direction = k`. -/
theorem isKFlat_iff_ne_bot_and_finrank {d k : ℕ}
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsKFlat d k K ↔ K ≠ ⊥ ∧ Module.finrank ℝ K.direction = k := by
  refine ⟨fun hK ↦ ⟨hK.ne_bot, hK.finrank_direction⟩, fun ⟨hne, hfin⟩ ↦ ?_⟩
  rw [isKFlat_iff, AffineSubspace.finDim_eq_finrank hne, hfin]

/-- Any `k`-flat in `EuclideanSpace ℝ (Fin d)` satisfies `k ≤ d`. -/
theorem IsKFlat.le_dim {d k : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hK : IsKFlat d k K) : k ≤ d := by
  calc
    k = Module.finrank ℝ K.direction := hK.finrank_direction.symm
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le K.direction
    _ = d := finrank_euclideanSpace_fin

/-- The `0`-dimensional affine subspace `AffineSubspace.mk' p ⊥` through `p` is a `0`-flat. -/
theorem isKFlat_zero_mk'_bot (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    IsKFlat d 0 (AffineSubspace.mk' p ⊥) := by
  rw [isKFlat_iff_ne_bot_and_finrank]
  refine ⟨?_, ?_⟩
  · exact (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨p, AffineSubspace.self_mem_mk' p ⊥⟩
  · simp [AffineSubspace.direction_mk']

/-- An affine subspace `K` is a `0`-flat if and only if `K = AffineSubspace.mk' p ⊥` for some
point `p`. -/
theorem isKFlat_zero_iff {d : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsKFlat d 0 K ↔ ∃ p : EuclideanSpace ℝ (Fin d), K = AffineSubspace.mk' p ⊥ := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hK.nonempty
    have hdir : K.direction = ⊥ := Submodule.finrank_eq_zero.mp hK.finrank_direction
    refine ⟨p, ?_⟩
    rw [← hdir]
    exact (AffineSubspace.mk'_eq hp).symm
  · rintro ⟨p, rfl⟩
    exact isKFlat_zero_mk'_bot d p

/-- An affine subspace `K` is a `0`-flat if and only if its underlying point set is a singleton
`{p}`. -/
theorem isKFlat_zero_iff_coe_eq_singleton {d : ℕ}
    {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsKFlat d 0 K ↔ ∃ p : EuclideanSpace ℝ (Fin d), (K : Set (EuclideanSpace ℝ (Fin d))) = {p} := by
  rw [isKFlat_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    ext x
    simp [AffineSubspace.mem_mk', sub_eq_zero]
  · rintro ⟨p, hcoe⟩
    refine ⟨p, SetLike.ext' ?_⟩
    rw [hcoe]
    ext x
    simp [AffineSubspace.mem_mk', sub_eq_zero]

/-- The `1`-dimensional affine subspace `AffineSubspace.mk' p (ℝ ∙ v)` through `p` in nonzero
direction `v` is a `1`-flat (line). -/
theorem isKFlat_one_mk'_span_singleton {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    IsKFlat d 1 (AffineSubspace.mk' p (ℝ ∙ v)) := by
  rw [isKFlat_iff_ne_bot_and_finrank]
  refine ⟨?_, ?_⟩
  · exact (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨p, AffineSubspace.self_mem_mk' p _⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hv]

/-- An affine subspace `K` is a `1`-flat (line) if and only if its underlying point set has the
parametric form `{x | ∃ t : ℝ, x = p + t • v}` for some point `p` and nonzero vector `v`. -/
theorem isKFlat_one_iff {d : ℕ} {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsKFlat d 1 K ↔
      ∃ p v : EuclideanSpace ℝ (Fin d),
        v ≠ 0 ∧ (K : Set (EuclideanSpace ℝ (Fin d))) = {x | ∃ t : ℝ, x = p + t • v} := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hK.nonempty
    obtain ⟨w, hw0, hwspan⟩ := finrank_eq_one_iff'.mp hK.finrank_direction
    have hv0 : (w : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    refine ⟨p, w, hv0, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    have hmem : x ∈ K ↔ x - p ∈ K.direction := by
      conv_lhs => rw [← AffineSubspace.mk'_eq hp, AffineSubspace.mem_mk', vsub_eq_sub]
    rw [hmem]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hwspan ⟨x - p, hx⟩
      refine ⟨t, ?_⟩
      have hval : t • (w : EuclideanSpace ℝ (Fin d)) = x - p := congrArg Subtype.val ht
      rw [hval, add_sub_cancel]
    · rintro ⟨t, rfl⟩
      rw [add_sub_cancel_left]
      exact Submodule.smul_mem K.direction t w.2
  · rintro ⟨p, v, hv, hcoe⟩
    have hKeq : K = AffineSubspace.mk' p (ℝ ∙ v) := by
      refine SetLike.ext' ?_
      rw [hcoe]
      ext x
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_span_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, (add_sub_cancel_left p (t • v)).symm⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, by rw [ht, add_sub_cancel]⟩
    rw [hKeq]
    exact isKFlat_one_mk'_span_singleton p hv

/-- For every `k ≤ d` and every point `x : EuclideanSpace ℝ (Fin d)`, there exists a `k`-flat
containing `x`. -/
theorem exists_isKFlat_mem {d k : ℕ} (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsKFlat d k K ∧ x ∈ K := by
  let f : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 (Pi.single (Fin.castLE hk j) (1 : ℝ))
  have hli : LinearIndependent ℝ f := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord : EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hk j) (∑ i, g i • f i) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at hcoord
    rw [Finset.sum_eq_single j] at hcoord
    · simpa [f] using hcoord
    · intro b _ hbj
      simp [f, hbj.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range f)
  refine ⟨AffineSubspace.mk' x V, ?_, AffineSubspace.self_mem_mk' x V⟩
  rw [isKFlat_iff_ne_bot_and_finrank]
  refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp ⟨x, AffineSubspace.self_mem_mk' x V⟩, ?_⟩
  rw [AffineSubspace.direction_mk', finrank_span_eq_card hli, Fintype.card_fin]

/-- A `k`-flat exists in `EuclideanSpace ℝ (Fin d)` whenever `k ≤ d`. -/
theorem exists_isKFlat {d k : ℕ} (hk : k ≤ d) :
    ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsKFlat d k K := by
  obtain ⟨K, hK, -⟩ := exists_isKFlat_mem hk 0
  exact ⟨K, hK⟩

/-- A family `𝒦` of affine subspaces is a `k`-transversal of a collection `ℱ` of subsets of
`EuclideanSpace ℝ (Fin d)` when every `K ∈ 𝒦` is a `k`-flat and every `C ∈ ℱ` is pierced by some
`K ∈ 𝒦`. -/
def IsKTransversal (d k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ K ∈ 𝒦, IsKFlat d k K) ∧
    ∀ C ∈ ℱ, ∃ K ∈ 𝒦, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C

theorem isKTransversal_def (d k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsKTransversal d k ℱ 𝒦 =
      ((∀ K ∈ 𝒦, IsKFlat d k K) ∧
        ∀ C ∈ ℱ, ∃ K ∈ 𝒦, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C) := by
  rfl

@[simp, grind =]
theorem isKTransversal_iff {d k : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsKTransversal d k ℱ 𝒦 ↔
      (∀ K ∈ 𝒦, IsKFlat d k K) ∧
        ∀ C ∈ ℱ, ∃ K ∈ 𝒦, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C :=
  Iff.rfl

/-- Any `k`-transversal of `ℱ` is also a `k`-transversal of any subfamily `ℱ' ⊆ ℱ`. -/
theorem IsKTransversal.anti_left {d k : ℕ} {ℱ' ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ' ⊆ ℱ) (h : IsKTransversal d k ℱ 𝒦) : IsKTransversal d k ℱ' 𝒦 :=
  ⟨h.1, fun C hC ↦ h.2 C (hsub hC)⟩

/-- A collection `ℱ` of subsets of `EuclideanSpace ℝ (Fin d)` has a finite `k`-transversal when
there exists a finite set `𝒦` of `k`-flats piercing every member of `ℱ`. -/
def HasFiniteKTransversal (d k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))), 𝒦.Finite ∧ IsKTransversal d k ℱ 𝒦

theorem hasFiniteKTransversal_def (d k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFiniteKTransversal d k ℱ =
      ∃ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.Finite ∧ IsKTransversal d k ℱ 𝒦 := by
  rfl

@[simp, grind =]
theorem hasFiniteKTransversal_iff {d k : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFiniteKTransversal d k ℱ ↔
      ∃ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.Finite ∧ IsKTransversal d k ℱ 𝒦 :=
  Iff.rfl

/-- Characterization of `HasFiniteKTransversal` via a `Finset` of `k`-flats. -/
theorem hasFiniteKTransversal_iff_exists_finset {d k : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFiniteKTransversal d k ℱ ↔
      ∃ 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        IsKTransversal d k ℱ (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒦, hfin, htr⟩
    exact ⟨hfin.toFinset, by simpa using htr⟩
  · rintro ⟨𝒦, htr⟩
    exact ⟨𝒦, 𝒦.finite_toSet, htr⟩

/-- Subfamilies inherit finite `k`-transversals. -/
theorem HasFiniteKTransversal.anti {d k : ℕ} {ℱ' ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ' ⊆ ℱ) (h : HasFiniteKTransversal d k ℱ) : HasFiniteKTransversal d k ℱ' := by
  obtain ⟨𝒦, hfin, htr⟩ := h
  exact ⟨𝒦, hfin, htr.anti_left hsub⟩

/-- A collection `ℱ` has a `k`-transversal of cardinality at most `c` when there exists a `Finset`
`𝒦` of `k`-flats with `𝒦.card ≤ c` piercing every member of `ℱ`. -/
def HasKTransversalOfCardLE (d k c : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    𝒦.card ≤ c ∧ IsKTransversal d k ℱ (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))))

theorem hasKTransversalOfCardLE_def (d k c : ℕ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasKTransversalOfCardLE d k c ℱ =
      ∃ 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.card ≤ c ∧
          IsKTransversal d k ℱ (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) := by
  rfl

@[simp, grind =]
theorem hasKTransversalOfCardLE_iff {d k c : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasKTransversalOfCardLE d k c ℱ ↔
      ∃ 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.card ≤ c ∧
          IsKTransversal d k ℱ (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :=
  Iff.rfl

/-- Equivalence between `HasKTransversalOfCardLE` and existence of a finite set `𝒮` of `k`-flats
satisfying `𝒮.ncard ≤ c`. -/
theorem hasKTransversalOfCardLE_iff_exists_set_ncard_le {d k c : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasKTransversalOfCardLE d k c ℱ ↔
      ∃ 𝒮 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒮.Finite ∧ 𝒮.ncard ≤ c ∧ IsKTransversal d k ℱ 𝒮 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒦, hcard, htr⟩
    refine ⟨𝒦, 𝒦.finite_toSet, ?_, htr⟩
    simpa [Set.ncard_coe_finset] using hcard
  · rintro ⟨𝒮, hfin, hncard, htr⟩
    refine ⟨hfin.toFinset, ?_, by simpa using htr⟩
    rwa [← Set.ncard_eq_toFinset_card 𝒮 hfin]

/-- Any cardinality-bounded `k`-transversal is a finite `k`-transversal. -/
theorem HasKTransversalOfCardLE.hasFiniteKTransversal {d k c : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (h : HasKTransversalOfCardLE d k c ℱ) :
    HasFiniteKTransversal d k ℱ := by
  obtain ⟨𝒦, -, htr⟩ := h
  exact hasFiniteKTransversal_iff_exists_finset.mpr ⟨𝒦, htr⟩

/-- A collection `ℱ` has a finite `k`-transversal if and only if it has a `k`-transversal of
cardinality at most `c` for some `c : ℕ`. -/
theorem hasFiniteKTransversal_iff_exists_card_le {d k : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFiniteKTransversal d k ℱ ↔ ∃ c : ℕ, HasKTransversalOfCardLE d k c ℱ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hc⟩ ↦ hc.hasFiniteKTransversal⟩
  obtain ⟨𝒦, htr⟩ := hasFiniteKTransversal_iff_exists_finset.mp h
  exact ⟨𝒦.card, 𝒦, le_rfl, htr⟩

/-- Monotonicity of `HasKTransversalOfCardLE` in the cardinality bound `c`. -/
theorem HasKTransversalOfCardLE.mono_card {d k c₁ c₂ : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hc : c₁ ≤ c₂) (h : HasKTransversalOfCardLE d k c₁ ℱ) :
    HasKTransversalOfCardLE d k c₂ ℱ := by
  obtain ⟨𝒦, hcard, htr⟩ := h
  exact ⟨𝒦, hcard.trans hc, htr⟩

/-- Antitonicity of `HasKTransversalOfCardLE` under taking subfamilies. -/
theorem HasKTransversalOfCardLE.anti {d k c : ℕ} {ℱ' ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ' ⊆ ℱ) (h : HasKTransversalOfCardLE d k c ℱ) :
    HasKTransversalOfCardLE d k c ℱ' := by
  obtain ⟨𝒦, hcard, htr⟩ := h
  exact ⟨𝒦, hcard, htr.anti_left hsub⟩

/-- A point transversal (`0`-transversal) of a collection of sets in `EuclideanSpace ℝ (Fin d)`. -/
def IsPointTransversal (d : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) →
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) → Prop :=
  IsKTransversal d 0

theorem isPointTransversal_def (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsPointTransversal d ℱ 𝒦 = IsKTransversal d 0 ℱ 𝒦 := by
  rfl

@[simp, grind =]
theorem isPointTransversal_iff {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsPointTransversal d ℱ 𝒦 ↔ IsKTransversal d 0 ℱ 𝒦 :=
  Iff.rfl

/-- A line transversal (`1`-transversal) of a collection of sets in `EuclideanSpace ℝ (Fin d)`. -/
def IsLineTransversal (d : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) →
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) → Prop :=
  IsKTransversal d 1

theorem isLineTransversal_def (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d))))
    (𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsLineTransversal d ℱ 𝒦 = IsKTransversal d 1 ℱ 𝒦 := by
  rfl

@[simp, grind =]
theorem isLineTransversal_iff {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsLineTransversal d ℱ 𝒦 ↔ IsKTransversal d 1 ℱ 𝒦 :=
  Iff.rfl

/-- Existence of a finite point transversal (`0`-transversal) in `EuclideanSpace ℝ (Fin d)`. -/
def HasFinitePointTransversal (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) → Prop :=
  HasFiniteKTransversal d 0

theorem hasFinitePointTransversal_def (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFinitePointTransversal d ℱ = HasFiniteKTransversal d 0 ℱ := by
  rfl

@[simp, grind =]
theorem hasFinitePointTransversal_iff {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFinitePointTransversal d ℱ ↔ HasFiniteKTransversal d 0 ℱ :=
  Iff.rfl

/-- Existence of a finite line transversal (`1`-transversal) in `EuclideanSpace ℝ (Fin d)`. -/
def HasFiniteLineTransversal (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) → Prop :=
  HasFiniteKTransversal d 1

theorem hasFiniteLineTransversal_def (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFiniteLineTransversal d ℱ = HasFiniteKTransversal d 1 ℱ := by
  rfl

@[simp, grind =]
theorem hasFiniteLineTransversal_iff {d : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFiniteLineTransversal d ℱ ↔ HasFiniteKTransversal d 1 ℱ :=
  Iff.rfl

/-- Equivalence between `HasKTransversalOfCardLE d 0 c ℱ` and existence of a `Finset` `P` of at
most `c` points in `EuclideanSpace ℝ (Fin d)` meeting every set `C ∈ ℱ`. -/
theorem hasKTransversalOfCardLE_zero_iff_exists_finset_points {d c : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasKTransversalOfCardLE d 0 c ℱ ↔
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card ≤ c ∧ ∀ C ∈ ℱ, ∃ p ∈ P, p ∈ C := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒦, hcard, hflats, hpierce⟩
    have hpt : ∀ K : 𝒦, ∃ p : EuclideanSpace ℝ (Fin d),
        (K.1 : Set (EuclideanSpace ℝ (Fin d))) = {p} :=
      fun K ↦ isKFlat_zero_iff_coe_eq_singleton.mp (hflats K.1 K.2)
    let P : Finset (EuclideanSpace ℝ (Fin d)) :=
      𝒦.attach.image (fun K ↦ (hpt K).choose)
    refine ⟨P, ?_, ?_⟩
    · calc
        P.card ≤ 𝒦.attach.card := Finset.card_image_le
        _ = 𝒦.card := Finset.card_attach
        _ ≤ c := hcard
    · intro C hC
      obtain ⟨K, hKmem, hKC⟩ := hpierce C hC
      let Ksub : 𝒦 := ⟨K, hKmem⟩
      have hKcoe : (K : Set (EuclideanSpace ℝ (Fin d))) = {(hpt Ksub).choose} :=
        (hpt Ksub).choose_spec
      refine ⟨(hpt Ksub).choose, Finset.mem_image.mpr ⟨Ksub, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rw [hKcoe, pierces_singleton_left] at hKC
      exact hKC
  · rintro ⟨P, hcard, hhit⟩
    let 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
      P.image (fun p ↦ AffineSubspace.mk' p ⊥)
    refine ⟨𝒦, Finset.card_image_le.trans hcard, ?_, ?_⟩
    · intro K hK
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hK
      exact isKFlat_zero_mk'_bot d p
    · intro C hC
      obtain ⟨p, hpP, hpC⟩ := hhit C hC
      refine ⟨AffineSubspace.mk' p ⊥, Finset.mem_image.mpr ⟨p, hpP, rfl⟩, ?_⟩
      exact ⟨p, AffineSubspace.self_mem_mk' p ⊥, hpC⟩

/-- Equivalence between `HasFinitePointTransversal d ℱ` and existence of a `Finset` `P` of points in
`EuclideanSpace ℝ (Fin d)` meeting every set `C ∈ ℱ`. -/
theorem hasFinitePointTransversal_iff_exists_finset_points {d : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFinitePointTransversal d ℱ ↔
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)), ∀ C ∈ ℱ, ∃ p ∈ P, p ∈ C := by
  rw [hasFinitePointTransversal_iff, hasFiniteKTransversal_iff_exists_card_le]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨P, -, hP⟩ := hasKTransversalOfCardLE_zero_iff_exists_finset_points.mp hc
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.card, hasKTransversalOfCardLE_zero_iff_exists_finset_points.mpr ⟨P, le_rfl, hP⟩⟩

end KFlats

/-! ### $(p, q)$-Property and $(\aleph_0, q)$-Property -/

section PQAndAleph0

/-- A family `ℱ` of sets in `EuclideanSpace ℝ (Fin d)` satisfies the `(p, q)`-property with respect
to `k`-flats when every finite subset `𝒮 ⊆ ℱ` of cardinality `p` contains a finite subset `𝒬 ⊆ 𝒮`
of cardinality `q` pierced by a common `k`-flat. -/
def HasFlatPQProperty (d k p q : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ 𝒮 ⊆ ℱ, 𝒮.Finite → 𝒮.ncard = p →
    ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
      ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C

theorem hasFlatPQProperty_def (d k p q : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFlatPQProperty d k p q ℱ =
      (∀ 𝒮 ⊆ ℱ, 𝒮.Finite → 𝒮.ncard = p →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
          ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C) := by
  rfl

@[simp, grind =]
theorem hasFlatPQProperty_iff {d k p q : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFlatPQProperty d k p q ℱ ↔
      ∀ 𝒮 ⊆ ℱ, 𝒮.Finite → 𝒮.ncard = p →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
          ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C :=
  Iff.rfl

/-- Subfamilies inherit `HasFlatPQProperty`. -/
theorem HasFlatPQProperty.anti {d k p q : ℕ} {ℱ' ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ' ⊆ ℱ) (h : HasFlatPQProperty d k p q ℱ) :
    HasFlatPQProperty d k p q ℱ' :=
  fun 𝒮 h𝒮 hfin hcard ↦ h 𝒮 (h𝒮.trans hsub) hfin hcard

/-- Reformulation of `HasFlatPQProperty` over `Finset` subfamilies. -/
theorem hasFlatPQProperty_iff_finset {d k p q : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFlatPQProperty d k p q ℱ ↔
      ∀ 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin d))),
        (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ℱ → 𝒮.card = p →
          ∃ 𝒬 : Finset (Set (EuclideanSpace ℝ (Fin d))),
            𝒬 ⊆ 𝒮 ∧ 𝒬.card = q ∧
              ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C := by
  refine ⟨fun h 𝒮 h𝒮 hcard ↦ ?_, fun h 𝒮 h𝒮 hfin hcard ↦ ?_⟩
  · obtain ⟨𝒬, h𝒬𝒮, h𝒬fin, h𝒬card, K, hK, hpierce⟩ :=
      h 𝒮 h𝒮 𝒮.finite_toSet (by simpa [Set.ncard_coe_finset] using hcard)
    refine ⟨h𝒬fin.toFinset, ?_, ?_, K, hK, ?_⟩
    · intro C hC
      exact h𝒬𝒮 ((h𝒬fin.mem_toFinset).mp hC)
    · rw [← Set.ncard_eq_toFinset_card 𝒬 h𝒬fin]
      exact h𝒬card
    · intro C hC
      exact hpierce C ((h𝒬fin.mem_toFinset).mp hC)
  · have hcard' : hfin.toFinset.card = p := by
      rw [← Set.ncard_eq_toFinset_card 𝒮 hfin]
      exact hcard
    obtain ⟨𝒬, h𝒬𝒮, h𝒬card, K, hK, hpierce⟩ :=
      h hfin.toFinset (by simpa using h𝒮) hcard'
    refine ⟨𝒬, ?_, 𝒬.finite_toSet, by simpa [Set.ncard_coe_finset] using h𝒬card, K, hK, ?_⟩
    · intro C hC
      exact (hfin.mem_toFinset).mp (h𝒬𝒮 hC)
    · intro C hC
      exact hpierce C hC

/-- Piercing every set in `𝒬` by a `0`-flat is equivalent to `(⋂ C ∈ 𝒬, C).Nonempty`. -/
theorem exists_isKFlat_zero_pierces_iff_biInter_nonempty {d : ℕ}
    {𝒬 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    (∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      IsKFlat d 0 K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C) ↔
      (⋂ C ∈ 𝒬, C).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, hpierce⟩
    obtain ⟨p, hp⟩ := isKFlat_zero_iff_coe_eq_singleton.mp hK
    refine ⟨p, Set.mem_iInter₂.mpr fun C hC ↦ ?_⟩
    have hC' := hpierce C hC
    rwa [hp, pierces_singleton_left] at hC'
  · rintro ⟨p, hp⟩
    refine ⟨AffineSubspace.mk' p ⊥, isKFlat_zero_mk'_bot d p, fun C hC ↦ ?_⟩
    exact ⟨p, AffineSubspace.self_mem_mk' p ⊥, Set.mem_iInter₂.mp hp C hC⟩

/-- At `k = 0`, `HasFlatPQProperty d 0 p q ℱ` is equivalent to the classical Alon–Kleitman `(p, q)`
intersection condition that every finite subset of `ℱ` of size `p` contains `q` sets whose common
intersection is nonempty. -/
theorem hasFlatPQProperty_zero_iff_inter_nonempty {d p q : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFlatPQProperty d 0 p q ℱ ↔
      ∀ 𝒮 ⊆ ℱ, 𝒮.Finite → 𝒮.ncard = p →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧ (⋂ C ∈ 𝒬, C).Nonempty := by
  simp only [hasFlatPQProperty_def, exists_isKFlat_zero_pierces_iff_biInter_nonempty]

/-- A family `ℱ` of sets in `EuclideanSpace ℝ (Fin d)` satisfies the `(ℵ₀, q)`-property with
respect to `k`-flats when every infinite subset `𝒮 ⊆ ℱ` contains `q` sets pierced by a common
`k`-flat. -/
def HasFlatAleph0Property (d k q : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ 𝒮 ⊆ ℱ, 𝒮.Infinite →
    ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
      ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C

theorem hasFlatAleph0Property_def (d k q : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFlatAleph0Property d k q ℱ =
      (∀ 𝒮 ⊆ ℱ, 𝒮.Infinite →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
          ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C) := by
  rfl

@[simp, grind =]
theorem hasFlatAleph0Property_iff {d k q : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFlatAleph0Property d k q ℱ ↔
      ∀ 𝒮 ⊆ ℱ, 𝒮.Infinite →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧
          ∃ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            IsKFlat d k K ∧ ∀ C ∈ 𝒬, Pierces (K : Set (EuclideanSpace ℝ (Fin d))) C :=
  Iff.rfl

/-- Subfamilies inherit `HasFlatAleph0Property`. -/
theorem HasFlatAleph0Property.anti {d k q : ℕ} {ℱ' ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ' ⊆ ℱ) (h : HasFlatAleph0Property d k q ℱ) :
    HasFlatAleph0Property d k q ℱ' :=
  fun 𝒮 h𝒮 hinf ↦ h 𝒮 (h𝒮.trans hsub) hinf

/-- Every finite family vacuously satisfies `HasFlatAleph0Property`. -/
theorem HasFlatAleph0Property.of_finite {d k q : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hfin : ℱ.Finite) : HasFlatAleph0Property d k q ℱ :=
  fun _ h𝒮 hinf ↦ False.elim (hinf (hfin.subset h𝒮))

/-- Monotonicity of `HasFlatAleph0Property` downward in `q`: if every infinite subfamily contains
`q₂` sets pierced by a `k`-flat and `q₁ ≤ q₂`, then every infinite subfamily also contains `q₁`
sets pierced by a `k`-flat. -/
theorem HasFlatAleph0Property.of_le {d k q₁ q₂ : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hq : q₁ ≤ q₂) (h : HasFlatAleph0Property d k q₂ ℱ) :
    HasFlatAleph0Property d k q₁ ℱ := by
  intro 𝒮 h𝒮 hinf
  obtain ⟨𝒬₂, h𝒬₂𝒮, h𝒬₂fin, h𝒬₂card, K, hK, hpierce⟩ := h 𝒮 h𝒮 hinf
  have hcard' : q₁ ≤ h𝒬₂fin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card 𝒬₂ h𝒬₂fin, h𝒬₂card]
  obtain ⟨𝒬₁, h𝒬₁sub, h𝒬₁card⟩ := Finset.exists_subset_card_eq hcard'
  refine ⟨𝒬₁, ?_, 𝒬₁.finite_toSet, by simpa [Set.ncard_coe_finset] using h𝒬₁card, K, hK, ?_⟩
  · intro C hC
    exact h𝒬₂𝒮 ((h𝒬₂fin.mem_toFinset).mp (h𝒬₁sub hC))
  · intro C hC
    exact hpierce C ((h𝒬₂fin.mem_toFinset).mp (h𝒬₁sub hC))

/-- At `q = 0`, every family of sets in `EuclideanSpace ℝ (Fin d)` satisfies
`HasFlatAleph0Property d k 0 ℱ` whenever `k ≤ d`. -/
theorem hasFlatAleph0Property_zero {d k : ℕ} (hk : k ≤ d)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    HasFlatAleph0Property d k 0 ℱ := by
  intro _ _ _
  obtain ⟨K, hK⟩ := exists_isKFlat hk
  exact ⟨∅, Set.empty_subset _, Set.finite_empty, Set.ncard_empty _, K, hK, by simp⟩

/-- At `k = 0`, `HasFlatAleph0Property d 0 q ℱ` is equivalent to every infinite subset of `ℱ`
containing `q` sets with nonempty intersection. -/
theorem hasFlatAleph0Property_zero_iff_inter_nonempty {d q : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    HasFlatAleph0Property d 0 q ℱ ↔
      ∀ 𝒮 ⊆ ℱ, 𝒮.Infinite →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = q ∧ (⋂ C ∈ 𝒬, C).Nonempty := by
  simp only [hasFlatAleph0Property_def, exists_isKFlat_zero_pierces_iff_biInter_nonempty]

/-- If a family `ℱ` satisfies the `(p, q)`-property with respect to `k`-flats, then it also
satisfies the `(ℵ₀, q)`-property with respect to `k`-flats. -/
theorem HasFlatPQProperty.hasFlatAleph0Property {d k p q : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (h : HasFlatPQProperty d k p q ℱ) :
    HasFlatAleph0Property d k q ℱ := by
  intro 𝒮 h𝒮 hinf
  obtain ⟨𝒮₀, h𝒮₀sub, h𝒮₀card⟩ := hinf.exists_subset_card_eq p
  obtain ⟨𝒬, h𝒬sub, h𝒬fin, h𝒬card, K, hK, hpierce⟩ :=
    h 𝒮₀ (h𝒮₀sub.trans h𝒮) 𝒮₀.finite_toSet (by simpa [Set.ncard_coe_finset] using h𝒮₀card)
  exact ⟨𝒬, h𝒬sub.trans h𝒮₀sub, h𝒬fin, h𝒬card, K, hK, hpierce⟩

end PQAndAleph0

/-! ### Fat Sets and Near-Balls -/

section FatSetsAndNearBalls

/-- A subset `B` of `EuclideanSpace ℝ (Fin d)` is `ρ`-fat when there exist a center `b ∈ B` and
radii `0 < r ≤ R ≤ ρ * r` such that `Metric.closedBall b r ⊆ B ⊆ Metric.closedBall b R`. -/
def IsFatSet (d : ℕ) (ρ : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b ∈ B, ∃ r R : ℝ,
    0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R

theorem isFatSet_def (d : ℕ) (ρ : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsFatSet d ρ B =
      (∃ b ∈ B, ∃ r R : ℝ,
        0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R) := by
  rfl

@[simp, grind =]
theorem isFatSet_iff {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} :
    IsFatSet d ρ B ↔
      ∃ b ∈ B, ∃ r R : ℝ,
        0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R :=
  Iff.rfl

/-- Every `ρ`-fat set is nonempty. -/
theorem IsFatSet.nonempty {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsFatSet d ρ B) : B.Nonempty := by
  obtain ⟨b, hb, -⟩ := h
  exact ⟨b, hb⟩

/-- Any `ρ`-fat set satisfies `1 ≤ ρ`. -/
theorem IsFatSet.one_le {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsFatSet d ρ B) : 1 ≤ ρ := by
  obtain ⟨_, _, r, R, hr, hrR, hRρ, -, -⟩ := h
  nlinarith

/-- Monotonicity of `IsFatSet` in the fatness parameter `ρ`. -/
theorem IsFatSet.mono {d : ℕ} {ρ₁ ρ₂ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hρ : ρ₁ ≤ ρ₂) (h : IsFatSet d ρ₁ B) : IsFatSet d ρ₂ B := by
  obtain ⟨b, hb, r, R, hr, hrR, hRρ, hsub₁, hsub₂⟩ := h
  refine ⟨b, hb, r, R, hr, hrR, hRρ.trans ?_, hsub₁, hsub₂⟩
  exact mul_le_mul_of_nonneg_right hρ hr.le

/-- A subset `B` of `EuclideanSpace ℝ (Fin d)` is a near-ball with parameter `ρ` when there exist a
center `b ∈ B` and radii `0 < r ≤ R` satisfying both `R ≤ ρ * r` and `R ≤ ρ + r` with
`Metric.closedBall b r ⊆ B ⊆ Metric.closedBall b R`.

Note: the background statement in `intro.tex` (line 47) prints the typographical reversal
`0 < r_B ≥ R_B` in place of `0 < r_B ≤ R_B` (compare line 66 and
`Papers.arxiv_2509_06731.BackgroundProperties`). -/
def IsNearBall (d : ℕ) (ρ : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b ∈ B, ∃ r R : ℝ,
    0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ R ≤ ρ + r ∧
      Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R

theorem isNearBall_def (d : ℕ) (ρ : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsNearBall d ρ B =
      (∃ b ∈ B, ∃ r R : ℝ,
        0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ R ≤ ρ + r ∧
          Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R) := by
  rfl

@[simp, grind =]
theorem isNearBall_iff {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} :
    IsNearBall d ρ B ↔
      ∃ b ∈ B, ∃ r R : ℝ,
        0 < r ∧ r ≤ R ∧ R ≤ ρ * r ∧ R ≤ ρ + r ∧
          Metric.closedBall b r ⊆ B ∧ B ⊆ Metric.closedBall b R :=
  Iff.rfl

/-- Every `ρ`-near-ball is `ρ`-fat. -/
theorem IsNearBall.isFatSet {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNearBall d ρ B) : IsFatSet d ρ B := by
  obtain ⟨b, hb, r, R, hr, hrR, hRmul, -, hsub₁, hsub₂⟩ := h
  exact ⟨b, hb, r, R, hr, hrR, hRmul, hsub₁, hsub₂⟩

/-- Every `ρ`-near-ball is nonempty. -/
theorem IsNearBall.nonempty {d : ℕ} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNearBall d ρ B) : B.Nonempty :=
  h.isFatSet.nonempty

/-- Monotonicity of `IsNearBall` in the parameter `ρ`. -/
theorem IsNearBall.mono {d : ℕ} {ρ₁ ρ₂ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hρ : ρ₁ ≤ ρ₂) (h : IsNearBall d ρ₁ B) : IsNearBall d ρ₂ B := by
  obtain ⟨b, hb, r, R, hr, hrR, hRmul, hRadd, hsub₁, hsub₂⟩ := h
  refine ⟨b, hb, r, R, hr, hrR, hRmul.trans ?_, by linarith, hsub₁, hsub₂⟩
  exact mul_le_mul_of_nonneg_right hρ hr.le

/-- Every closed Euclidean ball of positive radius `r > 0` is a `ρ`-near-ball for every `1 ≤ ρ`. -/
theorem isNearBall_closedBall {d : ℕ} {ρ r : ℝ} (b : EuclideanSpace ℝ (Fin d))
    (hr : 0 < r) (hρ : 1 ≤ ρ) : IsNearBall d ρ (Metric.closedBall b r) :=
  ⟨b, Metric.mem_closedBall_self hr.le, r, r, hr, le_rfl,
    le_mul_of_one_le_left hr.le hρ, by linarith, Set.Subset.rfl, Set.Subset.rfl⟩

/-- Every closed Euclidean ball of positive radius `r > 0` is `ρ`-fat for every `1 ≤ ρ`. -/
theorem isFatSet_closedBall {d : ℕ} {ρ r : ℝ} (b : EuclideanSpace ℝ (Fin d))
    (hr : 0 < r) (hρ : 1 ≤ ρ) : IsFatSet d ρ (Metric.closedBall b r) :=
  (isNearBall_closedBall b hr hρ).isFatSet

end FatSetsAndNearBalls

end Papers.arxiv_2509_06731
