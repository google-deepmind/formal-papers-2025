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
public import Papers.arxiv_2509_06731.IntervalFamily
public import Papers.arxiv_2509_06731.Paraboloid
public import Papers.arxiv_2509_06731.RationalClusters

import Papers.arxiv_2509_06731.BukhLifting

/-!
# No Infinite $(p, q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines

This module proves unconditionally under standard Lean axioms the main theorem of Sutanoya
Chakraborty and Arijit Ghosh, *No Infinite $(p, q)$-Theorem for Piercing Compact Convex Sets in
$\mathbb{R}^3$ with Lines* (`arXiv:2509.06731v2`): there exists a countably infinite collection
$\mathcal{F}$ of nonempty compact convex subsets of $[0, 2]^3 \subseteq \mathbb{R}^3$ such that for
every $t \in \mathbb{N}$, every infinite subset of $\mathcal{F}$ contains $t$ sets pierced by a
common straight line, yet $\mathcal{F}$ does not admit a finite line transversal.

The construction assembles the one-dimensional compact subset family $\mathcal{K}$ from
`Papers.arxiv_2509_06731.IntervalFamily` and dense rational cluster parameterization
$T \subseteq [0, 1]$ from `Papers.arxiv_2509_06731.RationalClusters` with the three-dimensional
geometry of the hyperbolic paraboloid $\Sigma = \{z = x y\}$ and its tilted planar slices from
`Papers.arxiv_2509_06731.Paraboloid`:

1. **Step III slice family**: For $\delta \in (0, 1)$, a positive tilt sequence
   $(\varepsilon_n)_{n \in \mathbb{N}}$ tending to $0$, and each parameter $q \in T$ (`paramSet`),
   `chakrabortyGhoshSlice` forms the compact convex parabolic slice
   $C_q = \mathrm{conv}(\rho_q \cap \bigcup_{r \in g(q)} l_r)$ inside the tilted plane
   $\rho_q = \{y = q + \varepsilon_{f(q)} x\}$, and `chakrabortyGhoshFamily` collects all slices
   $\mathcal{F} = \{C_q : q \in T\}$.
2. **$(\aleph_0, t)$-property for lines**: By the positive-measure multiplicity theorem on
   $\mathcal{K}$, any infinite subfamily of $\mathcal{F}$ has $t$ members whose underlying compact
   subsets $g(q) \subseteq [0, 1]$ share a common parameter $r \in [0, 1]$; the first-family ruling
   line $l_r$ then pierces all $t$ slices
   (`exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily`,
   `hasFlatAleph0Property_chakrabortyGhoshFamily`).
3. **Elimination of finite line transversals**: Any finite family $\mathcal{L}$ of affine lines in
   $\mathbb{R}^3$ splits via `line_hyperbolicParaboloid_trichotomy` into first-family ruling lines
   $\mathcal{L}_1$, second-family ruling lines $\mathcal{L}_2$, and lines $\mathcal{L}_3$ meeting
   $\Sigma$ in at most two points. Combining open-interval vertical separation away from
   $\mathcal{L}_3$ with rational-cluster finite-set avoidance and vanishing tilt leaves infinitely
   many members of $\mathcal{F}$ unpierced by every line in $\mathcal{L}$
   (`infinite_unpierced_chakrabortyGhoshFamily`,
   `not_hasFiniteLineTransversal_chakrabortyGhoshFamily`).
4. **Canonical instantiation and main theorem**: Specializing $\delta = 1 / 2$ and
   $\varepsilon_n = (1 / 4)^{n + 1}$ (`canonicalTiltSeq`, `canonicalCounterexampleFamily`) yields
   the main existence theorems `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`,
   `exists_compact_convex_family_infinite_pierced_no_finite_line_transversal`, and
   `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteLineTransversal`.
5. **Extension to general $(d, k)$ via Bukh lifting**: Combining `canonicalCounterexampleFamily`
   with coordinate inclusion (`embedDimFamily`) and iterated hyperplane stacking
   (`bukhStackFamily`) from `Papers.arxiv_2509_06731.BukhLifting` proves that for every
   $1 \le k$ and $k + 2 \le d$, no $(\aleph_0, t)$-theorem holds for piercing compact convex sets
   in $\mathbb{R}^d$ with $k$-flats
   (`exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal`,
   `exists_compact_convex_family_aleph0_not_hasFiniteKTransversal`).

## Main declarations (`namespace Papers.arxiv_2509_06731`)

* `chakrabortyGhoshSlice`, `chakrabortyGhoshFamily`: parameterized Step III parabolic slice
  $C_q \subseteq \mathbb{R}^3$ and slice family $\mathcal{F} = \{C_q : q \in T\}$, together with
  compactness, convexity, nonemptiness, $[0, 2]^3$ containment, vertical distance bound from
  $\Sigma$, exact first-ruling-line piercing characterization, injectivity, infinitude, and
  countability.
* `exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily`,
  `hasFlatAleph0Property_chakrabortyGhoshFamily`: every infinite subfamily of
  `chakrabortyGhoshFamily` contains $t$ members pierced by a first-family ruling line $l_r$ with
  $r \in [0, 1]$, establishing `HasFlatAleph0Property 3 1 t` for all $t \in \mathbb{N}$.
* `infinite_unpierced_chakrabortyGhoshFamily`,
  `not_hasFiniteLineTransversal_chakrabortyGhoshFamily`: every finite set of lines leaves
  infinitely many slices of `chakrabortyGhoshFamily` unpierced, so `chakrabortyGhoshFamily` admits
  no finite line transversal.
* `canonicalTiltSeq`, `canonicalCounterexampleFamily`: concrete geometric tilt sequence
  $\varepsilon_n = (1 / 4)^{n + 1}$ and canonical counterexample family at $\delta = 1 / 2$.
* `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`,
  `exists_compact_convex_family_infinite_pierced_no_finite_line_transversal`,
  `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteLineTransversal`: main theorem of the
  paper in `HasFlatAleph0Property` / `HasFiniteLineTransversal` form, unpacked primitive form, and
  strengthened bounded nonempty countably infinite form.
* `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal`,
  `exists_compact_convex_family_aleph0_not_hasFiniteKTransversal`: general $(d, k)$ infinite
  $(\aleph_0, t)$ impossibility theorems in $\mathbb{R}^d$ for $1 \le k$ and $k + 2 \le d$,
  obtained by combining `canonicalCounterexampleFamily` with Bukh's lifting operators.

## Source correspondence (`namespace Papers.arxiv_2509_06731`)

* `our_result.tex` (, lines 9–12):
  `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`,
  `exists_compact_convex_family_infinite_pierced_no_finite_line_transversal`,
  `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteLineTransversal`.
* `our_result.tex` (lines 5–6) and
  `intro.tex` (line 34):
  `exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal`,
  `exists_compact_convex_family_aleph0_not_hasFiniteKTransversal`.
* `example.tex` (Step III family definition and $(\aleph_0, t)$
  piercing property, lines 66–102): `chakrabortyGhoshSlice`, `chakrabortyGhoshFamily`,
  `chakrabortyGhoshSlice_subset_boxZeroTwo`,
  `abs_vertical_dist_le_of_mem_chakrabortyGhoshSlice`,
  `rulingLine1_pierces_chakrabortyGhoshSlice_iff`, `isCompact_of_mem_chakrabortyGhoshFamily`,
  `convex_of_mem_chakrabortyGhoshFamily`, `nonempty_of_mem_chakrabortyGhoshFamily`,
  `subset_boxZeroTwo_of_mem_chakrabortyGhoshFamily`,
  `exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily`,
  `hasFlatAleph0Property_chakrabortyGhoshFamily`, `canonicalTiltSeq`,
  `canonicalCounterexampleFamily`.
* `example.tex` (Step III elimination of $\mathcal{L}_1$,
  $\mathcal{L}_2$, and $\mathcal{L}_3$, lines 87–174):
  `infinite_unpierced_chakrabortyGhoshFamily`,
  `not_hasFiniteLineTransversal_chakrabortyGhoshFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

open scoped ENNReal Topology

/-! ### Step III Family of Tilted Parabolic Slices -/

/-- For $0 < \delta < 1$, a tilt sequence `εSeq : ℕ → ℝ`, and a parameter $q \in T$ (`paramSet`),
`chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is the compact convex parabolic slice
$C_q = \mathrm{conv}(\rho_q \cap \bigcup_{r \in g(q)} l_r)$ in $\mathbb{R}^3$, where $\rho_q$ is
the tilted plane $y = q + \varepsilon_{f(q)} x$, $g : T \simeq \mathcal{K}$ is
`paramSetToFamilyEquiv`, and $f : T \simeq \mathbb{N}$ is `paramSetToNatEquiv`. -/
noncomputable def chakrabortyGhoshSlice {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ)
    (q : paramSet) : Set (EuclideanSpace ℝ (Fin 3)) :=
  paraboloidSlice q.1 (εSeq (paramSetToNatEquiv q)) (paramSetToFamilyEquiv hδ0 hδ1 q).1

theorem chakrabortyGhoshSlice_def {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ)
    (q : paramSet) :
    chakrabortyGhoshSlice hδ0 hδ1 εSeq q =
      paraboloidSlice q.1 (εSeq (paramSetToNatEquiv q)) (paramSetToFamilyEquiv hδ0 hδ1 q).1 := by
  rfl

/-- The Step III family $\mathcal{F} = \{C_q : q \in T\}$ of compact convex parabolic slices in
$\mathbb{R}^3$ associated with $0 < \delta < 1$ and tilt sequence `εSeq : ℕ → ℝ`. -/
noncomputable def chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ) :
    Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  Set.range (chakrabortyGhoshSlice hδ0 hδ1 εSeq)

theorem chakrabortyGhoshFamily_def {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ) :
    chakrabortyGhoshFamily hδ0 hδ1 εSeq = Set.range (chakrabortyGhoshSlice hδ0 hδ1 εSeq) := by
  rfl

@[simp, grind =]
theorem mem_chakrabortyGhoshFamily_iff {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1} {εSeq : ℕ → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} :
    C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq ↔
      ∃ q : paramSet, chakrabortyGhoshSlice hδ0 hδ1 εSeq q = C := by
  rfl

/-- Every slice `chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is compact in $\mathbb{R}^3$. -/
theorem isCompact_chakrabortyGhoshSlice {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ)
    (q : paramSet) :
    IsCompact (chakrabortyGhoshSlice hδ0 hδ1 εSeq q) := by
  rw [chakrabortyGhoshSlice_def]
  exact isCompact_paraboloidSlice _ _
    (isCompact_of_mem_stepOneFamily (paramSetToFamilyEquiv hδ0 hδ1 q).2)

/-- Every slice `chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is convex in $\mathbb{R}^3$. -/
theorem convex_chakrabortyGhoshSlice {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ)
    (q : paramSet) :
    Convex ℝ (chakrabortyGhoshSlice hδ0 hδ1 εSeq q) := by
  rw [chakrabortyGhoshSlice_def]
  exact convex_paraboloidSlice _ _ _

/-- Every slice `chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is nonempty. -/
theorem nonempty_chakrabortyGhoshSlice {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (εSeq : ℕ → ℝ)
    (q : paramSet) :
    (chakrabortyGhoshSlice hδ0 hδ1 εSeq q).Nonempty := by
  rw [chakrabortyGhoshSlice_def]
  exact nonempty_paraboloidSlice _ _
    (nonempty_of_mem_stepOneFamily hδ0 hδ1 (paramSetToFamilyEquiv hδ0 hδ1 q).2)

/-- Every slice `chakrabortyGhoshSlice hδ0 hδ1 εSeq q` lies inside its defining tilted plane
$\rho_q = \{y = q + \varepsilon_{f(q)} x\}$. -/
theorem chakrabortyGhoshSlice_subset_tiltedPlane {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (εSeq : ℕ → ℝ) (q : paramSet) :
    chakrabortyGhoshSlice hδ0 hδ1 εSeq q ⊆
      tiltedPlane q.1 (εSeq (paramSetToNatEquiv q)) := by
  rw [chakrabortyGhoshSlice_def]
  exact paraboloidSlice_subset_tiltedPlane _ _ _

/-- When $0 \le \varepsilon_{f(q)} \le 1$, the slice `chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is
contained in the cube $[0, 2]^3$ (`boxZeroTwo`). -/
theorem chakrabortyGhoshSlice_subset_boxZeroTwo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} {q : paramSet}
    (hε0 : 0 ≤ εSeq (paramSetToNatEquiv q)) (hε1 : εSeq (paramSetToNatEquiv q) ≤ 1) :
    chakrabortyGhoshSlice hδ0 hδ1 εSeq q ⊆ boxZeroTwo := by
  rw [chakrabortyGhoshSlice_def]
  exact paraboloidSlice_subset_boxZeroTwo (subset_Icc_paramSet q.2) ⟨hε0, hε1⟩
    (subset_Icc_of_mem_stepOneFamily (paramSetToFamilyEquiv hδ0 hδ1 q).2)

/-- When $0 \le \varepsilon_{f(q)}$, the vertical distance $|p_2 - p_0 p_1|$ of any point
$p \in C_q$ from the hyperbolic paraboloid $\Sigma = \{z = x y\}$ is bounded above by
$\varepsilon_{f(q)}$. -/
theorem abs_vertical_dist_le_of_mem_chakrabortyGhoshSlice {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {εSeq : ℕ → ℝ} {q : paramSet} {p : EuclideanSpace ℝ (Fin 3)}
    (hε : 0 ≤ εSeq (paramSetToNatEquiv q))
    (hp : p ∈ chakrabortyGhoshSlice hδ0 hδ1 εSeq q) :
    |p 2 - p 0 * p 1| ≤ εSeq (paramSetToNatEquiv q) := by
  rw [chakrabortyGhoshSlice_def] at hp
  exact abs_vertical_dist_le_of_mem_paraboloidSlice hε
    (subset_Icc_of_mem_stepOneFamily (paramSetToFamilyEquiv hδ0 hδ1 q).2) hp

/-- When $0 < \varepsilon_{f(q)}$, the first-family ruling line $l_r$ pierces
`chakrabortyGhoshSlice hδ0 hδ1 εSeq q` if and only if $r \in g(q)$. -/
theorem rulingLine1_pierces_chakrabortyGhoshSlice_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} {q : paramSet} {r : ℝ}
    (hε : 0 < εSeq (paramSetToNatEquiv q)) :
    Pierces (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3)))
      (chakrabortyGhoshSlice hδ0 hδ1 εSeq q) ↔
      r ∈ (paramSetToFamilyEquiv hδ0 hδ1 q).1 := by
  rw [pierces_iff, chakrabortyGhoshSlice_def]
  exact rulingLine1_inter_paraboloidSlice_nonempty_iff hε _

/-- When every term of `εSeq` is strictly positive, the parameterization
`q ↦ chakrabortyGhoshSlice hδ0 hδ1 εSeq q` is injective on `paramSet`. -/
theorem chakrabortyGhoshSlice_injective {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) :
    Function.Injective (chakrabortyGhoshSlice hδ0 hδ1 εSeq) := by
  intro q₁ q₂ heq
  have hK_eq :
      (paramSetToFamilyEquiv hδ0 hδ1 q₁).1 = (paramSetToFamilyEquiv hδ0 hδ1 q₂).1 := by
    ext r
    rw [← rulingLine1_pierces_chakrabortyGhoshSlice_iff hδ0 hδ1 (hε_pos _), heq,
      rulingLine1_pierces_chakrabortyGhoshSlice_iff hδ0 hδ1 (hε_pos _)]
  exact (paramSetToFamilyEquiv hδ0 hδ1).injective (Subtype.ext hK_eq)

/-- When every term of `εSeq` is strictly positive, `chakrabortyGhoshFamily hδ0 hδ1 εSeq` is
infinite. -/
theorem infinite_chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) :
    (chakrabortyGhoshFamily hδ0 hδ1 εSeq).Infinite := by
  rw [chakrabortyGhoshFamily_def]
  have hinj :
      Function.Injective
        (fun k : ℕ ↦ chakrabortyGhoshSlice hδ0 hδ1 εSeq (paramSetToNatEquiv.symm k)) :=
    (chakrabortyGhoshSlice_injective hδ0 hδ1 hε_pos).comp paramSetToNatEquiv.symm.injective
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_comp_subset_range _ _)

/-- The family `chakrabortyGhoshFamily hδ0 hδ1 εSeq` is countable. -/
theorem countable_chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (εSeq : ℕ → ℝ) :
    (chakrabortyGhoshFamily hδ0 hδ1 εSeq).Countable := by
  rw [chakrabortyGhoshFamily_def, ← paramSetToNatEquiv.symm.surjective.range_comp]
  exact Set.countable_range _

/-- Every member of `chakrabortyGhoshFamily hδ0 hδ1 εSeq` is compact in $\mathbb{R}^3$. -/
theorem isCompact_of_mem_chakrabortyGhoshFamily {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {εSeq : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq) : IsCompact C := by
  obtain ⟨q, rfl⟩ := mem_chakrabortyGhoshFamily_iff.mp hC
  exact isCompact_chakrabortyGhoshSlice hδ0 hδ1 εSeq q

/-- Every member of `chakrabortyGhoshFamily hδ0 hδ1 εSeq` is convex in $\mathbb{R}^3$. -/
theorem convex_of_mem_chakrabortyGhoshFamily {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {εSeq : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq) : Convex ℝ C := by
  obtain ⟨q, rfl⟩ := mem_chakrabortyGhoshFamily_iff.mp hC
  exact convex_chakrabortyGhoshSlice hδ0 hδ1 εSeq q

/-- Every member of `chakrabortyGhoshFamily hδ0 hδ1 εSeq` is nonempty. -/
theorem nonempty_of_mem_chakrabortyGhoshFamily {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {εSeq : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq) : C.Nonempty := by
  obtain ⟨q, rfl⟩ := mem_chakrabortyGhoshFamily_iff.mp hC
  exact nonempty_chakrabortyGhoshSlice hδ0 hδ1 εSeq q

/-- When every term of `εSeq` lies in $[0, 1]$, every member of
`chakrabortyGhoshFamily hδ0 hδ1 εSeq` is contained in $[0, 2]^3$ (`boxZeroTwo`). -/
theorem subset_boxZeroTwo_of_mem_chakrabortyGhoshFamily {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {εSeq : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εSeq n) (hε1 : ∀ n, εSeq n ≤ 1)
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq) : C ⊆ boxZeroTwo := by
  obtain ⟨q, rfl⟩ := mem_chakrabortyGhoshFamily_iff.mp hC
  exact chakrabortyGhoshSlice_subset_boxZeroTwo hδ0 hδ1 (hε0 _) (hε1 _)

/-! ### Step II to Step III: The $(\aleph_0, t)$-Property for Lines -/

/-- For $0 < \delta < 1$, any strictly positive tilt sequence `εSeq : ℕ → ℝ`, and any
$t \in \mathbb{N}$, every infinite subfamily `𝒮` of `chakrabortyGhoshFamily hδ0 hδ1 εSeq` contains
a finite subset `𝒬 ⊆ 𝒮` of cardinality `t` pierced by some first-family ruling line $l_r$ with
$r \in [0, 1]$. -/
theorem exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (t : ℕ)
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin 3)))}
    (h𝒮_sub : 𝒮 ⊆ chakrabortyGhoshFamily hδ0 hδ1 εSeq) (h𝒮_inf : 𝒮.Infinite) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = t ∧
      ∀ C ∈ 𝒬, Pierces (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) C := by
  let slice := chakrabortyGhoshSlice hδ0 hδ1 εSeq
  have hslice_inj : Function.Injective slice := chakrabortyGhoshSlice_injective hδ0 hδ1 hε_pos
  let T' : Set paramSet := slice ⁻¹' 𝒮
  have hT'_img : slice '' T' = 𝒮 := by
    apply Set.image_preimage_eq_of_subset
    rwa [← chakrabortyGhoshFamily_def]
  have hT'_inf : T'.Infinite := fun hfin ↦ h𝒮_inf (hT'_img ▸ hfin.image slice)
  let φ : paramSet → Set ℝ := fun q ↦ (paramSetToFamilyEquiv hδ0 hδ1 q).1
  have hφ_inj : Function.Injective φ := fun q₁ q₂ h ↦
    (paramSetToFamilyEquiv hδ0 hδ1).injective (Subtype.ext h)
  let 𝒮_K : Set (Set ℝ) := φ '' T'
  have h𝒮_K_sub : 𝒮_K ⊆ stepOneFamily δ := by
    rintro _ ⟨q, -, rfl⟩
    exact (paramSetToFamilyEquiv hδ0 hδ1 q).2
  have h𝒮_K_inf : 𝒮_K.Infinite := hT'_inf.image hφ_inj.injOn
  obtain ⟨r, hrIcc, 𝒬_K, h𝒬_K_sub, h𝒬_K_fin, h𝒬_K_card, hr_mem⟩ :=
    exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily hδ0 hδ1 t h𝒮_K_sub h𝒮_K_inf
  let Q_param : Set paramSet := {q ∈ T' | φ q ∈ 𝒬_K}
  have hφ_Q : φ '' Q_param = 𝒬_K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, ⟨-, hq𝒬⟩, rfl⟩
      exact hq𝒬
    · intro K hK
      obtain ⟨q, hqT', rfl⟩ := h𝒬_K_sub hK
      exact ⟨q, ⟨hqT', hK⟩, rfl⟩
  have hQ_param_fin : Q_param.Finite :=
    Set.Finite.of_finite_image (by rwa [hφ_Q]) hφ_inj.injOn
  have hQ_param_card : Q_param.ncard = t := by
    rw [← Set.ncard_image_of_injective Q_param hφ_inj, hφ_Q, h𝒬_K_card]
  refine ⟨r, hrIcc, slice '' Q_param, ?_, hQ_param_fin.image slice, ?_, ?_⟩
  · rintro _ ⟨q, ⟨hqT', -⟩, rfl⟩
    exact hqT'
  · rw [Set.ncard_image_of_injective Q_param hslice_inj, hQ_param_card]
  · rintro _ ⟨q, ⟨-, hq𝒬⟩, rfl⟩
    exact (rulingLine1_pierces_chakrabortyGhoshSlice_iff hδ0 hδ1 (hε_pos _)).mpr
      (hr_mem (φ q) hq𝒬)

/-- For $0 < \delta < 1$, any strictly positive tilt sequence `εSeq : ℕ → ℝ`, and every
$t \in \mathbb{N}$, the family `chakrabortyGhoshFamily hδ0 hδ1 εSeq` satisfies the
$(\aleph_0, t)$-property with respect to lines in $\mathbb{R}^3$. -/
theorem hasFlatAleph0Property_chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (t : ℕ) :
    HasFlatAleph0Property 3 1 t (chakrabortyGhoshFamily hδ0 hδ1 εSeq) := by
  rw [hasFlatAleph0Property_iff]
  intro 𝒮 h𝒮_sub h𝒮_inf
  obtain ⟨r, -, 𝒬, h𝒬_sub, h𝒬_fin, h𝒬_card, hpierce⟩ :=
    exists_rulingLine1_pierces_of_infinite_subset_chakrabortyGhoshFamily hδ0 hδ1 hε_pos t
      h𝒮_sub h𝒮_inf
  exact ⟨𝒬, h𝒬_sub, h𝒬_fin, h𝒬_card, rulingLine1 r,
    isKFlat_iff.mpr (finDim_rulingLine1 r), hpierce⟩

/-! ### Step III Elimination of Finite Line Transversals -/

private lemma exists_unitRatSeq_ge_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (n₀ : ℕ) : ∃ n ≥ n₀, unitRatSeq n ∈ Set.Ioo a b := by
  classical
  let B : Finset ℝ := (Finset.range n₀).image unitRatSeq
  let V : Set ℝ := Set.Ioo a b \ (B : Set ℝ)
  have hV_open : IsOpen V := isOpen_Ioo.sdiff B.finite_toSet.isClosed
  have hB_zero : MeasureTheory.volume (B : Set ℝ) = 0 :=
    B.finite_toSet.measure_zero MeasureTheory.volume
  have hIoo_sub : Set.Ioo a b ⊆ V ∪ (B : Set ℝ) := fun x hx ↦ by
    by_cases hxB : x ∈ (B : Set ℝ)
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  have hV_pos : 0 < MeasureTheory.volume V := by
    calc
      0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      _ = MeasureTheory.volume (Set.Ioo a b) := Real.volume_Ioo.symm
      _ ≤ MeasureTheory.volume (V ∪ (B : Set ℝ)) := MeasureTheory.measure_mono hIoo_sub
      _ ≤ MeasureTheory.volume V + MeasureTheory.volume (B : Set ℝ) :=
            MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume V := by rw [hB_zero, add_zero]
  obtain ⟨x, hxV⟩ := MeasureTheory.nonempty_of_measure_ne_zero hV_pos.ne'
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - η < x + η by linarith)
  have hqV : (q : ℝ) ∈ V := by
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨hq1, hq2⟩
  have hq_rat : (q : ℝ) ∈ unitRatSet :=
    mem_unitRatSet_iff.mpr ⟨⟨ha.trans hqV.1.1.le, hqV.1.2.le.trans hb⟩, q, rfl⟩
  obtain ⟨n, hn_eq⟩ := mem_range_unitRatSeq_iff.mpr hq_rat
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    have hnB : unitRatSeq n ∈ (B : Set ℝ) :=
      Finset.mem_coe.mpr
        (Finset.mem_image_of_mem unitRatSeq (Finset.mem_range.mpr (not_le.mp hlt)))
    rw [hn_eq] at hnB
    exact hqV.2 hnB
  · rw [hn_eq]
    exact hqV.1

/-- For $0 < \delta < 1$, any tilt sequence `εSeq : ℕ → ℝ` in $(0, 1]$ converging to $0$, and any
finite collection `𝒦` of affine lines in $\mathbb{R}^3$, infinitely many members of
`chakrabortyGhoshFamily hδ0 hδ1 εSeq` are unpierced by every line in `𝒦`. -/
theorem infinite_unpierced_chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (hε_le : ∀ n, εSeq n ≤ 1)
    (hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))}
    (h𝒦_fin : 𝒦.Finite) (h𝒦_lines : ∀ L ∈ 𝒦, IsKFlat 3 1 L) :
    {C ∈ chakrabortyGhoshFamily hδ0 hδ1 εSeq |
      ∀ L ∈ 𝒦, ¬ Pierces (L : Set (EuclideanSpace ℝ (Fin 3))) C}.Infinite := by
  classical
  let 𝒦₀ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := h𝒦_fin.toFinset
  let ℒ₁ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦₀.filter fun L ↦ ∃ c : ℝ, L = rulingLine1 c
  let ℒ₂ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦₀.filter fun L ↦ ∃ b : ℝ, L = rulingLine2 b
  let ℒ₃ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦₀.filter fun L ↦ ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite
  let R₁ : Finset ℝ := Finset.univ.image fun L : ℒ₁ ↦ (Finset.mem_filter.mp L.2).2.choose
  let R₂ : Finset ℝ := Finset.univ.image fun L : ℒ₂ ↦ (Finset.mem_filter.mp L.2).2.choose
  have hℒ₃_prop : ∀ L ∈ ℒ₃, L.finDim = (1 : WithBot ℕ) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite := by
    intro L hL
    obtain ⟨hL𝒦₀, hLfin⟩ := Finset.mem_filter.mp hL
    exact ⟨isKFlat_iff.mp (h𝒦_lines L (h𝒦_fin.mem_toFinset.mp hL𝒦₀)), hLfin⟩
  obtain ⟨a, b, ε₀, ha, hab, hb, hε₀, hdisj₃⟩ := exists_open_interval_disjoint_lines ℒ₃ hℒ₃_prop
  obtain ⟨n'', hn''⟩ :=
    exists_nat_forall_ge_infinite_cluster_avoiding_and_close hδ0 hδ1 R₁ R₂ hε_tendsto
  obtain ⟨n, hn_ge, hqn_Ioo⟩ := exists_unitRatSeq_ge_mem_Ioo ha hab hb n''
  have hGn_inf := hn'' n hn_ge
  let B₁ : Set paramSet := {q : paramSet | q.1 ∈ unitRatClusterSet n ∧ q.1 ∉ Set.Ioo a b}
  have hB₁_fin : B₁.Finite := by
    have hev := (tendsto_unitRatClusterSeq n).eventually (isOpen_Ioo.mem_nhds hqn_Ioo)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    have himg_sub : Subtype.val '' B₁ ⊆ ↑((Finset.range K₀).image (unitRatClusterSeq n)) := by
      rintro _ ⟨q, ⟨hq_cl, hnot_Ioo⟩, rfl⟩
      obtain ⟨k, hk⟩ := mem_unitRatClusterSet_iff.mp hq_cl
      have hk_lt : k < K₀ := by
        by_contra hk_ge
        exact hnot_Ioo (hk ▸ hK₀ k (not_lt.mp hk_ge))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk⟩)
    exact Set.Finite.of_finite_image
      (((Finset.range K₀).image (unitRatClusterSeq n)).finite_toSet.subset himg_sub)
      Subtype.val_injective.injOn
  let B₂ : Set paramSet := {q : paramSet | ¬ εSeq (paramSetToNatEquiv q) < ε₀}
  have hB₂_fin : B₂.Finite := by
    have hev := (tendsto_order.mp hε_tendsto).2 ε₀ hε₀
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
    have himg_sub : paramSetToNatEquiv '' B₂ ⊆ ↑(Finset.range M₀) := by
      rintro _ ⟨q, hnot_lt, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      by_contra hge
      exact hnot_lt (hM₀ _ (not_lt.mp hge))
    exact Set.Finite.of_finite_image
      ((Finset.range M₀).finite_toSet.subset himg_sub)
      paramSetToNatEquiv.injective.injOn
  let G_good :=
    {q : paramSet |
      ((∀ r ∈ R₁, r ∉ (paramSetToFamilyEquiv hδ0 hδ1 q).1) ∧
        ∀ b' ∈ R₂, 2 * εSeq (paramSetToNatEquiv q) < |b' - q.1|) ∧
      q.1 ∈ unitRatClusterSet n} \ (B₁ ∪ B₂)
  have hG_good_inf : G_good.Infinite := hGn_inf.sdiff (hB₁_fin.union hB₂_fin)
  have hslice_inj := chakrabortyGhoshSlice_injective hδ0 hδ1 hε_pos
  refine (hG_good_inf.image hslice_inj.injOn).mono ?_
  rintro _ ⟨q, ⟨⟨⟨hq_R₁, hq_R₂⟩, hq_cl⟩, hq_notB⟩, rfl⟩
  have hq_Ioo : q.1 ∈ Set.Ioo a b := by
    by_contra hnot
    exact hq_notB (Or.inl ⟨hq_cl, hnot⟩)
  have hq_ε₀ : εSeq (paramSetToNatEquiv q) < ε₀ := by
    by_contra hnot
    exact hq_notB (Or.inr hnot)
  refine ⟨mem_chakrabortyGhoshFamily_iff.mpr ⟨q, rfl⟩, fun L hL hLC ↦ ?_⟩
  have hL𝒦₀ : L ∈ 𝒦₀ := h𝒦_fin.mem_toFinset.mpr hL
  have hL_dim : L.finDim = (1 : WithBot ℕ) := isKFlat_iff.mp (h𝒦_lines L hL)
  have hKq_sub : (paramSetToFamilyEquiv hδ0 hδ1 q).1 ⊆ Set.Icc (0 : ℝ) 1 :=
    subset_Icc_of_mem_stepOneFamily (paramSetToFamilyEquiv hδ0 hδ1 q).2
  have hεq_pos : 0 < εSeq (paramSetToNatEquiv q) := hε_pos _
  have hεq_le : εSeq (paramSetToNatEquiv q) ≤ 1 := hε_le _
  have hLC_ne :
      ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩
        paraboloidSlice q.1 (εSeq (paramSetToNatEquiv q))
          (paramSetToFamilyEquiv hδ0 hδ1 q).1).Nonempty := by
    rw [← chakrabortyGhoshSlice_def]
    exact pierces_iff.mp hLC
  rcases line_hyperbolicParaboloid_trichotomy L hL_dim with ⟨c, rfl⟩ | ⟨b', rfl⟩ | ⟨hL_fin, -⟩
  · have hL₁ : rulingLine1 c ∈ ℒ₁ := Finset.mem_filter.mpr ⟨hL𝒦₀, c, rfl⟩
    let idx : ℒ₁ := ⟨rulingLine1 c, hL₁⟩
    have hc_eq : (Finset.mem_filter.mp idx.2).2.choose = c :=
      rulingLine1_injective (Finset.mem_filter.mp idx.2).2.choose_spec.symm
    have hc_R₁ : c ∈ R₁ := Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hc_eq⟩
    have hc_in_K : c ∈ (paramSetToFamilyEquiv hδ0 hδ1 q).1 :=
      (rulingLine1_pierces_chakrabortyGhoshSlice_iff hδ0 hδ1 hεq_pos).mp hLC
    exact hq_R₁ c hc_R₁ hc_in_K
  · have hL₂ : rulingLine2 b' ∈ ℒ₂ := Finset.mem_filter.mpr ⟨hL𝒦₀, b', rfl⟩
    let idx : ℒ₂ := ⟨rulingLine2 b', hL₂⟩
    have hb_eq : (Finset.mem_filter.mp idx.2).2.choose = b' :=
      rulingLine2_injective (Finset.mem_filter.mp idx.2).2.choose_spec.symm
    have hb_R₂ : b' ∈ R₂ := Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hb_eq⟩
    have hdisj := disjoint_rulingLine2_paraboloidSlice (subset_Icc_paramSet q.2) hεq_pos.le
      hεq_le hKq_sub (hq_R₂ b' hb_R₂)
    exact Set.not_disjoint_iff_nonempty_inter.mpr hLC_ne hdisj
  · have hL₃ : L ∈ ℒ₃ := Finset.mem_filter.mpr ⟨hL𝒦₀, hL_fin⟩
    have hdisj := hdisj₃ q.1 hq_Ioo _ hεq_pos.le hq_ε₀ _ hKq_sub L hL₃
    exact Set.not_disjoint_iff_nonempty_inter.mpr hLC_ne hdisj

/-- For $0 < \delta < 1$ and any tilt sequence `εSeq : ℕ → ℝ` in $(0, 1]$ converging to $0$,
the family `chakrabortyGhoshFamily hδ0 hδ1 εSeq` does not admit a finite line transversal in
$\mathbb{R}^3$. -/
theorem not_hasFiniteLineTransversal_chakrabortyGhoshFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (hε_le : ∀ n, εSeq n ≤ 1)
    (hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0)) :
    ¬ HasFiniteLineTransversal 3 (chakrabortyGhoshFamily hδ0 hδ1 εSeq) := by
  intro hfin
  obtain ⟨𝒦, h𝒦_fin, htr⟩ :=
    hasFiniteKTransversal_iff.mp (hasFiniteLineTransversal_iff.mp hfin)
  obtain ⟨h𝒦_lines, hpierce⟩ := isKTransversal_iff.mp htr
  obtain ⟨C, hC_mem, hC_unpierced⟩ :=
    (infinite_unpierced_chakrabortyGhoshFamily hδ0 hδ1 hε_pos hε_le hε_tendsto
      h𝒦_fin h𝒦_lines).nonempty
  obtain ⟨L, hL𝒦, hLC⟩ := hpierce C hC_mem
  exact hC_unpierced L hL𝒦 hLC

/-! ### Canonical Tilt Sequence and Canonical Counterexample Family -/

/-- Canonical geometric tilt sequence $\varepsilon_n = (1 / 4)^{n + 1}$ in $(0, 1]$ converging
strictly monotonically to $0$. -/
noncomputable def canonicalTiltSeq (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (n + 1)

theorem canonicalTiltSeq_def :
    canonicalTiltSeq = fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1) := by
  rfl

@[simp, grind =]
theorem canonicalTiltSeq_apply (n : ℕ) :
    canonicalTiltSeq n = (1 / 4 : ℝ) ^ (n + 1) := by
  rfl

/-- Every term of `canonicalTiltSeq` is strictly positive. -/
theorem canonicalTiltSeq_pos (n : ℕ) : 0 < canonicalTiltSeq n := by
  rw [canonicalTiltSeq_apply]
  positivity

/-- Every term of `canonicalTiltSeq` is at most $1$. -/
theorem canonicalTiltSeq_le_one (n : ℕ) : canonicalTiltSeq n ≤ 1 := by
  rw [canonicalTiltSeq_apply]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The sequence `canonicalTiltSeq` is strictly decreasing. -/
theorem strictAnti_canonicalTiltSeq : StrictAnti canonicalTiltSeq := by
  intro m n hmn
  rw [canonicalTiltSeq_apply, canonicalTiltSeq_apply]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hmn 1)

/-- The sequence `canonicalTiltSeq` converges to $0$ as $n \to \infty$. -/
theorem tendsto_canonicalTiltSeq :
    Filter.Tendsto canonicalTiltSeq Filter.atTop (nhds 0) := by
  rw [canonicalTiltSeq_def]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (Filter.tendsto_add_atTop_nat 1)

/-- Canonical instance of `chakrabortyGhoshFamily` at measure threshold $\delta = 1 / 2$ and tilt
sequence `canonicalTiltSeq`. -/
noncomputable def canonicalCounterexampleFamily : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  chakrabortyGhoshFamily (δ := 1 / 2) (by norm_num) (by norm_num) canonicalTiltSeq

theorem canonicalCounterexampleFamily_def :
    canonicalCounterexampleFamily =
      chakrabortyGhoshFamily (δ := 1 / 2) (by norm_num) (by norm_num) canonicalTiltSeq := by
  rfl

/-- The canonical counterexample family `canonicalCounterexampleFamily` is infinite. -/
theorem infinite_canonicalCounterexampleFamily :
    canonicalCounterexampleFamily.Infinite := by
  rw [canonicalCounterexampleFamily_def]
  exact infinite_chakrabortyGhoshFamily _ _ canonicalTiltSeq_pos

/-- The canonical counterexample family `canonicalCounterexampleFamily` is countable. -/
theorem countable_canonicalCounterexampleFamily :
    canonicalCounterexampleFamily.Countable := by
  rw [canonicalCounterexampleFamily_def]
  exact countable_chakrabortyGhoshFamily _ _ canonicalTiltSeq

/-- Every member of `canonicalCounterexampleFamily` is compact in $\mathbb{R}^3$. -/
theorem isCompact_of_mem_canonicalCounterexampleFamily {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ canonicalCounterexampleFamily) : IsCompact C := by
  rw [canonicalCounterexampleFamily_def] at hC
  exact isCompact_of_mem_chakrabortyGhoshFamily hC

/-- Every member of `canonicalCounterexampleFamily` is convex in $\mathbb{R}^3$. -/
theorem convex_of_mem_canonicalCounterexampleFamily {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ canonicalCounterexampleFamily) : Convex ℝ C := by
  rw [canonicalCounterexampleFamily_def] at hC
  exact convex_of_mem_chakrabortyGhoshFamily hC

/-- Every member of `canonicalCounterexampleFamily` is nonempty. -/
theorem nonempty_of_mem_canonicalCounterexampleFamily {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C ∈ canonicalCounterexampleFamily) : C.Nonempty := by
  rw [canonicalCounterexampleFamily_def] at hC
  exact nonempty_of_mem_chakrabortyGhoshFamily hC

/-- Every member of `canonicalCounterexampleFamily` is contained in $[0, 2]^3$ (`boxZeroTwo`). -/
theorem subset_boxZeroTwo_of_mem_canonicalCounterexampleFamily
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C ∈ canonicalCounterexampleFamily) :
    C ⊆ boxZeroTwo := by
  rw [canonicalCounterexampleFamily_def] at hC
  exact subset_boxZeroTwo_of_mem_chakrabortyGhoshFamily
    (fun n ↦ (canonicalTiltSeq_pos n).le) canonicalTiltSeq_le_one hC

/-- For every $t \in \mathbb{N}$, `canonicalCounterexampleFamily` satisfies the
$(\aleph_0, t)$-property with respect to lines in $\mathbb{R}^3$. -/
theorem hasFlatAleph0Property_canonicalCounterexampleFamily (t : ℕ) :
    HasFlatAleph0Property 3 1 t canonicalCounterexampleFamily := by
  rw [canonicalCounterexampleFamily_def]
  exact hasFlatAleph0Property_chakrabortyGhoshFamily _ _ canonicalTiltSeq_pos t

/-- The canonical counterexample family `canonicalCounterexampleFamily` does not admit a finite
line transversal in $\mathbb{R}^3$. -/
theorem not_hasFiniteLineTransversal_canonicalCounterexampleFamily :
    ¬ HasFiniteLineTransversal 3 canonicalCounterexampleFamily := by
  rw [canonicalCounterexampleFamily_def]
  exact not_hasFiniteLineTransversal_chakrabortyGhoshFamily _ _
    canonicalTiltSeq_pos canonicalTiltSeq_le_one tendsto_canonicalTiltSeq

/-! ### Main Theorem: No Infinite $(p, q)$-Theorem for Lines in $\mathbb{R}^3$ -/

/-- **Chakraborty–Ghosh theorem**: there exists a collection `ℱ` of compact convex sets in
`EuclideanSpace ℝ (Fin 3)` such that for every `t : ℕ`, every infinite subset of `ℱ` contains `t`
sets pierced by a common line (`HasFlatAleph0Property 3 1 t ℱ`), yet `ℱ` does not admit a finite
line transversal (`¬ HasFiniteLineTransversal 3 ℱ`). -/
theorem exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin 3))),
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C) ∧
      (∀ t : ℕ, HasFlatAleph0Property 3 1 t ℱ) ∧
      ¬ HasFiniteLineTransversal 3 ℱ :=
  ⟨canonicalCounterexampleFamily,
    fun _C hC ↦
      ⟨isCompact_of_mem_canonicalCounterexampleFamily hC,
        convex_of_mem_canonicalCounterexampleFamily hC⟩,
    hasFlatAleph0Property_canonicalCounterexampleFamily,
    not_hasFiniteLineTransversal_canonicalCounterexampleFamily⟩

/-- Unpacked formulation of `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`:
there exists a collection `ℱ` of compact convex sets in `EuclideanSpace ℝ (Fin 3)` such that for
every `t : ℕ` and every infinite subfamily `𝒮 ⊆ ℱ`, there exists a finite subset `𝒬 ⊆ 𝒮` of
cardinality `t` pierced by a common affine line in $\mathbb{R}^3$, whereas no finite set of affine
lines is a line transversal of `ℱ`. -/
theorem exists_compact_convex_family_infinite_pierced_no_finite_line_transversal :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin 3))),
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C) ∧
      (∀ (t : ℕ), ∀ 𝒮 ⊆ ℱ, 𝒮.Infinite →
        ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = t ∧
          ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
            IsKFlat 3 1 L ∧ ∀ C ∈ 𝒬, Pierces (L : Set (EuclideanSpace ℝ (Fin 3))) C) ∧
      ¬ ∃ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
          𝒦.Finite ∧ IsLineTransversal 3 ℱ 𝒦 := by
  obtain ⟨ℱ, hcomp_conv, haleph0, hnot_fin⟩ :=
    exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal
  refine ⟨ℱ, hcomp_conv, fun t ↦ hasFlatAleph0Property_iff.mp (haleph0 t), ?_⟩
  rintro ⟨𝒦, h𝒦_fin, h𝒦_tr⟩
  exact hnot_fin (hasFiniteLineTransversal_iff.mpr
    (hasFiniteKTransversal_iff.mpr ⟨𝒦, h𝒦_fin, isLineTransversal_iff.mp h𝒦_tr⟩))

/-- Strengthened form of `exists_compact_convex_family_aleph0_not_hasFiniteLineTransversal`: there
exists a countably infinite collection `ℱ` of nonempty compact convex subsets of $[0, 2]^3$
(`boxZeroTwo`) in `EuclideanSpace ℝ (Fin 3)` satisfying `HasFlatAleph0Property 3 1 t ℱ` for every
`t : ℕ` while admitting no finite line transversal. -/
theorem exists_compact_convex_nonempty_family_aleph0_not_hasFiniteLineTransversal :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin 3))),
      ℱ.Infinite ∧ ℱ.Countable ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ C ⊆ boxZeroTwo) ∧
      (∀ t : ℕ, HasFlatAleph0Property 3 1 t ℱ) ∧
      ¬ HasFiniteLineTransversal 3 ℱ :=
  ⟨canonicalCounterexampleFamily,
    infinite_canonicalCounterexampleFamily,
    countable_canonicalCounterexampleFamily,
    fun _C hC ↦
      ⟨isCompact_of_mem_canonicalCounterexampleFamily hC,
        convex_of_mem_canonicalCounterexampleFamily hC,
        nonempty_of_mem_canonicalCounterexampleFamily hC,
        subset_boxZeroTwo_of_mem_canonicalCounterexampleFamily hC⟩,
    hasFlatAleph0Property_canonicalCounterexampleFamily,
    not_hasFiniteLineTransversal_canonicalCounterexampleFamily⟩

/-! ### General $(d, k)$ Impossibility via Bukh Lifting -/

/-- Strengthened general $(d, k)$ infinite $(\aleph_0, t)$ impossibility theorem: for every
`1 ≤ k` and `k + 2 ≤ d`, there exists a countably infinite collection `ℱ` of nonempty compact
convex sets in `EuclideanSpace ℝ (Fin d)` such that for every `t : ℕ`, every infinite subset of
`ℱ` contains `t` sets pierced by a common `k`-flat (`HasFlatAleph0Property d k t ℱ`), yet `ℱ`
does not admit a finite `k`-transversal (`¬ HasFiniteKTransversal d k ℱ`). -/
theorem exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 2 ≤ d) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Infinite ∧ ℱ.Countable ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      (∀ t : ℕ, HasFlatAleph0Property d k t ℱ) ∧
      ¬ HasFiniteKTransversal d k ℱ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  clear hk1
  induction m generalizing d with
  | zero =>
    have hd : 3 ≤ d := by omega
    have hnot3 : ¬ HasFiniteKTransversal 3 1 canonicalCounterexampleFamily := fun h ↦
      not_hasFiniteLineTransversal_canonicalCounterexampleFamily
        (hasFiniteLineTransversal_iff.mpr h)
    refine ⟨embedDimFamily hd canonicalCounterexampleFamily,
      infinite_embedDimFamily hd infinite_canonicalCounterexampleFamily,
      countable_embedDimFamily hd countable_canonicalCounterexampleFamily,
      fun C hC ↦ ⟨isCompact_of_mem_embedDimFamily
          (fun D hD ↦ isCompact_of_mem_canonicalCounterexampleFamily hD) hC,
        convex_of_mem_embedDimFamily
          (fun D hD ↦ convex_of_mem_canonicalCounterexampleFamily hD) hC,
        nonempty_of_mem_embedDimFamily
          (fun D hD ↦ nonempty_of_mem_canonicalCounterexampleFamily hD) hC⟩,
      fun t ↦ (hasFlatAleph0Property_canonicalCounterexampleFamily t).embedDimFamily hd,
      not_hasFiniteKTransversal_embedDimFamily hd (by decide : 1 ≤ 3) hnot3⟩
  | succ m ih =>
    obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    obtain ⟨ℱ₀, hinf₀, hcnt₀, hprops₀, haleph₀, hnot₀⟩ := ih (d := d') (by omega)
    obtain ⟨C₀, hC₀⟩ := hinf₀.nonempty
    refine ⟨bukhStackFamily d' ℱ₀,
      infinite_bukhStackFamily ⟨C₀, hC₀, (hprops₀ C₀ hC₀).2.2⟩,
      countable_bukhStackFamily hcnt₀,
      fun C hC ↦ ⟨isCompact_of_mem_bukhStackFamily (fun D hD ↦ (hprops₀ D hD).1) hC,
        convex_of_mem_bukhStackFamily (fun D hD ↦ (hprops₀ D hD).2.1) hC,
        nonempty_of_mem_bukhStackFamily (fun D hD ↦ (hprops₀ D hD).2.2) hC⟩,
      fun t ↦ (haleph₀ t).bukhStackFamily (by omega),
      not_hasFiniteKTransversal_bukhStackFamily hnot₀⟩

/-- General $(d, k)$ infinite $(\aleph_0, t)$ impossibility theorem: for every `1 ≤ k` and
`k + 2 ≤ d`, there exists a collection `ℱ` of compact convex sets in `EuclideanSpace ℝ (Fin d)`
such that for every `t : ℕ`, every infinite subset of `ℱ` contains `t` sets pierced by a common
`k`-flat (`HasFlatAleph0Property d k t ℱ`), yet `ℱ` does not admit a finite `k`-transversal
(`¬ HasFiniteKTransversal d k ℱ`). -/
theorem exists_compact_convex_family_aleph0_not_hasFiniteKTransversal
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 2 ≤ d) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C) ∧
      (∀ t : ℕ, HasFlatAleph0Property d k t ℱ) ∧
      ¬ HasFiniteKTransversal d k ℱ := by
  obtain ⟨ℱ, -, -, hprops, haleph0, hnot_fin⟩ :=
    exists_compact_convex_nonempty_family_aleph0_not_hasFiniteKTransversal hk1 hkd
  exact ⟨ℱ, fun C hC ↦ ⟨(hprops C hC).1, (hprops C hC).2.1⟩, haleph0, hnot_fin⟩

end Papers.arxiv_2509_06731
