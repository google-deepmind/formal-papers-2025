module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v2), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Core Definitions for Wedged and Inscribed Spheres in Continuous CSPs

This module defines the fundamental mathematical objects studied in
Jaron Kent-Dobias, *"Structure of solutions to continuous constraint satisfaction problems
through the statistics of wedged and inscribed spheres"* (`arXiv:2510.12926v2`):

* Continuous constraint satisfaction problems (`ContinuousCSP`) on a configuration manifold
  `Ω ⊆ EuclideanSpace ℝ (Fin N)` with `M` constraint functions `h^μ : EuclideanSpace ℝ (Fin N) → ℝ`,
  margin `κ`, and load `α = M / N` (Section 2, Eq. 1).
* Canonical physical/geometric models: hard-sphere jamming (`sphereJammingCSP`, Eqs. 2–3),
  the random Lorentz gas (`randomLorentzGasCSP`, Eq. 4), and the spherical perceptron
  (`sphericalPerceptronCSP`, Eqs. 5 and 23).
* Spheres and open balls in gap space (`gapSphere`, `gapOpenBall`, `IsEmbeddedGapSphere`,
  Section 3), wedged spheres of fixed radius (`wedgedCenters`, `wedgedCount`, Section 3.1),
  inscribed spheres of variable radius (`inscribedSpheres`, `inscribedCount`, Section 3.2),
  and their non-Euclidean constrained counterparts (Section 3.4).
* Centered Gaussian probability density `gaussianDensity` (`γ_Σ`) and cumulative distribution
  function `gaussianCdf` (`Γ_Σ`), together with exact bridge lemmas connecting them to
  `ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.cdf` (`ProbabilityTheory.gaussianReal`)
  (Section 4.1, Eq. 28).

## Main declarations

* `Papers.arxiv_2510_12926.ContinuousCSP`: continuous constraint satisfaction problem data.
* `Papers.arxiv_2510_12926.ContinuousCSP.solutionSet`: feasible solution set at margin `κ`.
* `Papers.arxiv_2510_12926.sphereJammingCSP`: hard-sphere jamming CSP (`N = D = P * d`,
  `M = P.choose 2`).
* `Papers.arxiv_2510_12926.randomLorentzGasCSP`: random Lorentz gas CSP.
* `Papers.arxiv_2510_12926.sphericalPerceptronCSP`: spherical perceptron CSP on `‖x‖² = N`.
* `Papers.arxiv_2510_12926.gapSphere` / `gapOpenBall`: spheres and open balls in gap space.
* `Papers.arxiv_2510_12926.wedgedCenters` / `inscribedSpheres`: wedged and inscribed sphere sets.
* `Papers.arxiv_2510_12926.gaussianDensity` / `gaussianCdf`: Gaussian PDF `γ_Σ` and CDF `Γ_Σ`,
  bridged via `gaussianDensity_eq_gaussianPDFReal` and `gaussianCdf_eq_cdf_gaussianReal`.

## Source correspondence

* `inscribed_spheres.tex`, Section 2,
  Eqs. (1)–(7).
* `inscribed_spheres.tex`, Section 3,
  Sections 3.1–3.4.
* `inscribed_spheres.tex`, Section 4.1, Eq. (28).
-/

public section

namespace Papers.arxiv_2510_12926

/-- A continuous constraint satisfaction problem in `N`-dimensional Euclidean space with
configuration space `Ω ⊆ EuclideanSpace ℝ (Fin N)`, intrinsic dimension `D`, and `M` real-valued
constraint functions `h^μ`. -/
structure ContinuousCSP (N M : ℕ) where
  /-- Intrinsic dimension `D` of the configuration manifold `Ω`. -/
  dim : ℕ
  /-- Configuration space `Ω` embedded in `EuclideanSpace ℝ (Fin N)`. -/
  configSpace : Set (EuclideanSpace ℝ (Fin N))
  /-- The `M` constraint functions `h^μ : EuclideanSpace ℝ (Fin N) → ℝ`. -/
  constraint : Fin M → EuclideanSpace ℝ (Fin N) → ℝ

namespace ContinuousCSP

/-- The load `α = M / N` of a continuous constraint satisfaction problem. -/
noncomputable def load {N M : ℕ} (_P : ContinuousCSP N M) : ℝ :=
  (M : ℝ) / (N : ℝ)

theorem load_def {N M : ℕ} (P : ContinuousCSP N M) :
    P.load = (M : ℝ) / (N : ℝ) := by rfl

/-- The set of solutions `S(κ) = {x ∈ Ω | ∀ μ, h^μ(x) ≥ κ}` at margin `κ`. -/
def solutionSet {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ P.configSpace | ∀ μ : Fin M, κ ≤ P.constraint μ x}

@[simp]
theorem mem_solutionSet_iff {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ P.solutionSet κ ↔ x ∈ P.configSpace ∧ ∀ μ : Fin M, κ ≤ P.constraint μ x := by rfl

/-- A continuous CSP is satisfiable (`SAT`) at margin `κ` if `solutionSet P κ` is nonempty. -/
def IsSat {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) : Prop :=
  (P.solutionSet κ).Nonempty

@[simp]
theorem isSat_iff {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) :
    P.IsSat κ ↔ (P.solutionSet κ).Nonempty := by rfl

/-- A continuous CSP is unsatisfiable (`UNSAT`) at margin `κ` if `solutionSet P κ` is empty. -/
def IsUnsat {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) : Prop :=
  P.solutionSet κ = ∅

@[simp]
theorem isUnsat_iff_not_isSat {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) :
    P.IsUnsat κ ↔ ¬P.IsSat κ := by
  change P.solutionSet κ = ∅ ↔ ¬(P.solutionSet κ).Nonempty
  exact Set.not_nonempty_iff_eq_empty.symm

/-- Increasing the margin shrinks the solution set: if `κ₁ ≤ κ₂`, then
`solutionSet P κ₂ ⊆ solutionSet P κ₁`. -/
theorem solutionSet_anti {N M : ℕ} (P : ContinuousCSP N M) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    P.solutionSet κ₂ ⊆ P.solutionSet κ₁ := by
  intro x hx
  rw [mem_solutionSet_iff] at hx ⊢
  exact ⟨hx.1, fun μ ↦ le_trans hκ (hx.2 μ)⟩

/-- If `P` is satisfiable at a larger margin `κ₂ ≥ κ₁`, it is satisfiable at `κ₁`. -/
theorem isSat_of_le {N M : ℕ} (P : ContinuousCSP N M) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂)
    (hsat : P.IsSat κ₂) : P.IsSat κ₁ :=
  hsat.mono (P.solutionSet_anti hκ)

end ContinuousCSP

/-- Configuration space for `P` spheres in `d`-dimensional Euclidean space:
`N = P * d`, represented as `EuclideanSpace ℝ (Fin P × Fin d)`. -/
def sphereCenter {P d : ℕ} (x : EuclideanSpace ℝ (Fin P × Fin d)) (i : Fin P) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ x (i, k)

@[simp]
theorem sphereCenter_apply {P d : ℕ} (x : EuclideanSpace ℝ (Fin P × Fin d))
    (i : Fin P) (k : Fin d) :
    sphereCenter x i k = x (i, k) := by
  unfold sphereCenter; rfl

/-- Hard-sphere jamming constraint function `h^{i,j}(x) = ‖r_i - r_j‖² - (R_i + R_j)²`
for a pair `(i, j)` of spheres with radii `R : Fin P → ℝ` (Section 2, Eq. 3). -/
noncomputable def sphereJammingConstraint {P d : ℕ} (R : Fin P → ℝ) (i j : Fin P)
    (x : EuclideanSpace ℝ (Fin P × Fin d)) : ℝ :=
  ‖sphereCenter x i - sphereCenter x j‖ ^ 2 - (R i + R j) ^ 2

theorem sphereJammingConstraint_def {P d : ℕ} (R : Fin P → ℝ) (i j : Fin P)
    (x : EuclideanSpace ℝ (Fin P × Fin d)) :
    sphereJammingConstraint R i j x =
      ‖sphereCenter x i - sphereCenter x j‖ ^ 2 - (R i + R j) ^ 2 := by
  unfold sphereJammingConstraint; rfl

theorem sphereJammingConstraint_comm {P d : ℕ} (R : Fin P → ℝ) (i j : Fin P)
    (x : EuclideanSpace ℝ (Fin P × Fin d)) :
    sphereJammingConstraint R i j x = sphereJammingConstraint R j i x := by
  rw [sphereJammingConstraint_def, sphereJammingConstraint_def, norm_sub_rev, add_comm (R i) (R j)]

/-- Extract the `i`-th sphere center in `EuclideanSpace ℝ (Fin d)` from a concatenated
configuration vector `x ∈ EuclideanSpace ℝ (Fin (P * d))` via `finProdFinEquiv`
(Section 2, Eq. 2). -/
def sphereCenterFlat {P d : ℕ} (x : EuclideanSpace ℝ (Fin (P * d))) (i : Fin P) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ x (finProdFinEquiv (i, k))

@[simp]
theorem sphereCenterFlat_apply {P d : ℕ} (x : EuclideanSpace ℝ (Fin (P * d)))
    (i : Fin P) (k : Fin d) :
    sphereCenterFlat x i k = x (finProdFinEquiv (i, k)) := by
  unfold sphereCenterFlat; rfl

/-- Unconcatenate `x ∈ EuclideanSpace ℝ (Fin (P * d))` into `EuclideanSpace ℝ (Fin P × Fin d)`
along `finProdFinEquiv` (Section 2, Eq. 2). -/
def unflattenSpheres {P d : ℕ} (x : EuclideanSpace ℝ (Fin (P * d))) :
    EuclideanSpace ℝ (Fin P × Fin d) :=
  WithLp.toLp 2 fun ik : Fin P × Fin d ↦ x (finProdFinEquiv ik)

@[simp]
theorem sphereCenter_unflattenSpheres {P d : ℕ} (x : EuclideanSpace ℝ (Fin (P * d))) (i : Fin P) :
    sphereCenter (unflattenSpheres x) i = sphereCenterFlat x i := by
  ext k
  rfl

private noncomputable def finPairsEquiv (P : ℕ) :
    Fin (P.choose 2) ≃ {s : Finset (Fin P) // s ∈ (Finset.univ : Finset (Fin P)).powersetCard 2} :=
  (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]))

/-- Hard-sphere jamming continuous CSP for `P` spheres in `d`-dimensional Euclidean space:
ambient and intrinsic dimension `N = D = P * d`, `M = P.choose 2` unordered pair constraints, and
constraint `h^{{i,j}}(x) = ‖r_i - r_j‖² - (R_i + R_j)²` (Section 2, Eqs. 2–3). -/
noncomputable def sphereJammingCSP {P d : ℕ} (R : Fin P → ℝ) :
    ContinuousCSP (P * d) (P.choose 2) where
  dim := P * d
  configSpace := Set.univ
  constraint μ x :=
    let s := (finPairsEquiv P μ).1
    let hs : s.card = 2 := Finset.mem_powersetCard.mp (finPairsEquiv P μ).2 |>.2
    let hne : s.Nonempty := Finset.card_pos.mp (by omega)
    sphereJammingConstraint R (s.min' hne) (s.max' hne) (unflattenSpheres x)

@[simp]
theorem sphereJammingCSP_dim {P d : ℕ} (R : Fin P → ℝ) :
    (sphereJammingCSP (d := d) R).dim = P * d := by
  unfold sphereJammingCSP; rfl

@[simp]
theorem sphereJammingCSP_configSpace {P d : ℕ} (R : Fin P → ℝ) :
    (sphereJammingCSP (d := d) R).configSpace = Set.univ := by
  unfold sphereJammingCSP; rfl

/-- A configuration `x ∈ EuclideanSpace ℝ (Fin (P * d))` satisfies `sphereJammingCSP R` at margin
`κ` if and only if every pair of distinct spheres `i ≠ j` satisfies
`‖r_i - r_j‖² - (R_i + R_j)² ≥ κ` (Section 2, Eqs. 2–3). -/
theorem mem_sphereJammingCSP_solutionSet_iff {P d : ℕ} (R : Fin P → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * d))) :
    x ∈ (sphereJammingCSP (d := d) R).solutionSet κ ↔
      ∀ i j : Fin P, i ≠ j →
        κ ≤ sphereJammingConstraint R i j (unflattenSpheres x) := by
  rw [ContinuousCSP.mem_solutionSet_iff, sphereJammingCSP_configSpace]
  simp only [Set.mem_univ, true_and]
  constructor
  · intro h i j hij
    have hcard2 : ({i, j} : Finset (Fin P)).card = 2 := Finset.card_pair hij
    have hmem : ({i, j} : Finset (Fin P)) ∈ (Finset.univ : Finset (Fin P)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2⟩
    let μ : Fin (P.choose 2) := (finPairsEquiv P).symm ⟨{i, j}, hmem⟩
    have hμ := h μ
    dsimp only [sphereJammingCSP] at hμ
    have hs : (finPairsEquiv P μ).1 = {i, j} := by
      simp [μ]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmin : ((finPairsEquiv P μ).1).min' (by simp [hs]) = i := by
        simp [hs, min_eq_left hlt.le]
      have hmax : ((finPairsEquiv P μ).1).max' (by simp [hs]) = j := by
        simp [hs, max_eq_right hlt.le]
      simpa [hmin, hmax] using hμ
    · have hmin : ((finPairsEquiv P μ).1).min' (by simp [hs]) = j := by
        simp [hs, min_eq_right hgt.le]
      have hmax : ((finPairsEquiv P μ).1).max' (by simp [hs]) = i := by
        simp [hs, max_eq_left hgt.le]
      rw [sphereJammingConstraint_comm]
      simpa [hmin, hmax] using hμ
  · intro h μ
    dsimp only [sphereJammingCSP]
    set s := (finPairsEquiv P μ).1
    have hs : s.card = 2 := Finset.mem_powersetCard.mp (finPairsEquiv P μ).2 |>.2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs
    have hne_minmax : s.min' hne ≠ s.max' hne := by
      intro heq
      have h1 : a ∈ s := by simp [hs_eq]
      have h2 : b ∈ s := by simp [hs_eq]
      have ha_le : s.min' hne ≤ a := Finset.min'_le s a h1
      have ha_ge : a ≤ s.max' hne := Finset.le_max' s a h1
      have hb_le : s.min' hne ≤ b := Finset.min'_le s b h2
      have hb_ge : b ≤ s.max' hne := Finset.le_max' s b h2
      exact hab (le_antisymm (ha_ge.trans (heq ▸ hb_le)) (hb_ge.trans (heq ▸ ha_le)))
    exact h (s.min' hne) (s.max' hne) hne_minmax

/-- Random Lorentz gas continuous CSP in `EuclideanSpace ℝ (Fin N)` with `M` spherical
obstacles centered at `obstacle μ` of radius `R` and constraint
`h^μ(x) = ‖x^μ - x‖² - R²` (Section 2, Eq. 4). -/
noncomputable def randomLorentzGasCSP {N M : ℕ}
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (R : ℝ) : ContinuousCSP N M where
  dim := N
  configSpace := Set.univ
  constraint μ x := ‖obstacle μ - x‖ ^ 2 - R ^ 2

@[simp]
theorem randomLorentzGasCSP_dim {N M : ℕ}
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (R : ℝ) :
    (randomLorentzGasCSP obstacle R).dim = N := by
  unfold randomLorentzGasCSP; rfl

@[simp]
theorem randomLorentzGasCSP_configSpace {N M : ℕ}
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (R : ℝ) :
    (randomLorentzGasCSP obstacle R).configSpace = Set.univ := by
  unfold randomLorentzGasCSP; rfl

@[simp]
theorem randomLorentzGasCSP_constraint {N M : ℕ}
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (R : ℝ)
    (μ : Fin M) (x : EuclideanSpace ℝ (Fin N)) :
    (randomLorentzGasCSP obstacle R).constraint μ x = ‖obstacle μ - x‖ ^ 2 - R ^ 2 := by
  unfold randomLorentzGasCSP; rfl

/-- The spherical configuration manifold `{x ∈ EuclideanSpace ℝ (Fin N) | ‖x‖² = N}` of
intrinsic dimension `D = N - 1` (Section 2, Eq. 5). -/
def perceptronSphere (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ‖x‖ ^ 2 = (N : ℝ)}

@[simp]
theorem mem_perceptronSphere_iff {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ perceptronSphere N ↔ ‖x‖ ^ 2 = (N : ℝ) := by
  unfold perceptronSphere; rfl

/-- The implicit spherical constraint `g(x) = (1 / 2) * (‖x‖² - N)` (Section 4, Eq. 22). -/
noncomputable def perceptronSphereConstraint (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (‖x‖ ^ 2 - (N : ℝ))

theorem perceptronSphereConstraint_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    perceptronSphereConstraint N x = (1 / 2 : ℝ) * (‖x‖ ^ 2 - (N : ℝ)) := by
  unfold perceptronSphereConstraint; rfl

@[simp]
theorem perceptronSphereConstraint_eq_zero_iff {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    perceptronSphereConstraint N x = 0 ↔ x ∈ perceptronSphere N := by
  rw [perceptronSphereConstraint_def, mem_perceptronSphere_iff]
  constructor
  · intro h
    have h1 : ‖x‖ ^ 2 - (N : ℝ) = 0 := by linarith
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- The spherical perceptron continuous CSP on `{x ∈ EuclideanSpace ℝ (Fin N) | ‖x‖² = N}`
with `M` patterns `ξ^μ` and linear constraints `h^μ(x) = ⟪ξ^μ, x⟫` (Section 2, Eq. 5). -/
noncomputable def sphericalPerceptronCSP {N M : ℕ}
    (pattern : Fin M → EuclideanSpace ℝ (Fin N)) : ContinuousCSP N M where
  dim := N - 1
  configSpace := perceptronSphere N
  constraint μ x := @inner ℝ _ _ (pattern μ) x

@[simp]
theorem sphericalPerceptronCSP_dim {N M : ℕ}
    (pattern : Fin M → EuclideanSpace ℝ (Fin N)) :
    (sphericalPerceptronCSP pattern).dim = N - 1 := by
  unfold sphericalPerceptronCSP; rfl

@[simp]
theorem sphericalPerceptronCSP_configSpace {N M : ℕ}
    (pattern : Fin M → EuclideanSpace ℝ (Fin N)) :
    (sphericalPerceptronCSP pattern).configSpace = perceptronSphere N := by
  unfold sphericalPerceptronCSP; rfl

@[simp]
theorem sphericalPerceptronCSP_constraint {N M : ℕ}
    (pattern : Fin M → EuclideanSpace ℝ (Fin N))
    (μ : Fin M) (x : EuclideanSpace ℝ (Fin N)) :
    (sphericalPerceptronCSP pattern).constraint μ x = @inner ℝ _ _ (pattern μ) x := by
  unfold sphericalPerceptronCSP; rfl

/-- The sphere of radius `r` in gap space centered at `x` with margin `κ`:
`{μ : Fin M | h^μ(x) - κ = r}` (Section 3, line 274). -/
noncomputable def gapSphere {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Finset (Fin M) :=
  Finset.univ.filter fun μ ↦ P.constraint μ x - κ = r

@[simp]
theorem mem_gapSphere_iff {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (μ : Fin M) :
    μ ∈ gapSphere P κ r x ↔ P.constraint μ x - κ = r := by
  change μ ∈ Finset.univ.filter (fun μ' ↦ P.constraint μ' x - κ = r) ↔ P.constraint μ x - κ = r
  simp

/-- The open ball of radius `r` in gap space centered at `x` with margin `κ`:
`{μ : Fin M | h^μ(x) - κ < r}` (Section 3, line 275). -/
noncomputable def gapOpenBall {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Finset (Fin M) :=
  Finset.univ.filter fun μ ↦ P.constraint μ x - κ < r

@[simp]
theorem mem_gapOpenBall_iff {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (μ : Fin M) :
    μ ∈ gapOpenBall P κ r x ↔ P.constraint μ x - κ < r := by
  change μ ∈ Finset.univ.filter (fun μ' ↦ P.constraint μ' x - κ < r) ↔ P.constraint μ x - κ < r
  simp

/-- A gap sphere of radius `r` centered at `x ∈ Ω` is embedded in the solution space iff
its open ball is empty (`∀ μ, κ + r ≤ h^μ(x)`) and its boundary is nonempty (Section 3). -/
def IsEmbeddedGapSphere {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  x ∈ P.configSpace ∧ gapOpenBall P κ r x = ∅ ∧ (gapSphere P κ r x).Nonempty

@[simp]
theorem isEmbeddedGapSphere_iff {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsEmbeddedGapSphere P κ r x ↔
      x ∈ P.configSpace ∧ (∀ μ : Fin M, κ + r ≤ P.constraint μ x) ∧
        ∃ μ : Fin M, P.constraint μ x - κ = r := by
  unfold IsEmbeddedGapSphere
  simp only [Finset.eq_empty_iff_forall_notMem, mem_gapOpenBall_iff P, not_lt, sub_lt_iff_lt_add',
    Finset.Nonempty, mem_gapSphere_iff P]

/-- The set of centers `x ∈ Ω` of wedged spheres of fixed radius `r` at margin `κ`:
configurations satisfying all constraints with margin `κ + r` and touching exactly `D`
constraint boundaries (Section 3.1). -/
def wedgedCenters {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ P.configSpace |
    (∀ μ : Fin M, κ + r ≤ P.constraint μ x) ∧ (gapSphere P κ r x).card = P.dim}

@[simp]
theorem mem_wedgedCenters_iff {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ wedgedCenters P κ r ↔
      x ∈ P.configSpace ∧ (∀ μ : Fin M, κ + r ≤ P.constraint μ x) ∧
        (gapSphere P κ r x).card = P.dim := by rfl

/-- The geometric count `#_r(κ)` of wedged sphere centers of radius `r` at margin `κ`
when finite (`Set.ncard`). -/
noncomputable def wedgedCount {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ) : ℕ :=
  (wedgedCenters P κ r).ncard

theorem wedgedCount_def {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ) :
    wedgedCount P κ r = (wedgedCenters P κ r).ncard := by rfl

/-- The set of inscribed spheres `(x, r) ∈ Ω × (0, ∞)` at margin `κ`: centers `x` and positive
radii `r` satisfying all constraints with margin `κ + r` and touching `D + 1` constraint
boundaries (Section 3.2). -/
def inscribedSpheres {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
  {p | p.1 ∈ P.configSpace ∧ 0 < p.2 ∧
    (∀ μ : Fin M, κ + p.2 ≤ P.constraint μ p.1) ∧
      (gapSphere P κ p.2 p.1).card = P.dim + 1}

@[simp]
theorem mem_inscribedSpheres_iff {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ) :
    p ∈ inscribedSpheres P κ ↔
      p.1 ∈ P.configSpace ∧ 0 < p.2 ∧
        (∀ μ : Fin M, κ + p.2 ≤ P.constraint μ p.1) ∧
          (gapSphere P κ p.2 p.1).card = P.dim + 1 := by rfl

/-- The geometric count `#_insc(κ)` of inscribed spheres at margin `κ` (`Set.ncard`). -/
noncomputable def inscribedCount {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) : ℕ :=
  (inscribedSpheres P κ).ncard

theorem inscribedCount_def {N M : ℕ} (P : ContinuousCSP N M) (κ : ℝ) :
    inscribedCount P κ = (inscribedSpheres P κ).ncard := by rfl

/-- Centered Gaussian probability density `γ_Σ(h) = (2πΣ)^{-1/2} exp(-h² / (2Σ))`
with variance `Σ` (Section 4.1, Eq. 28). -/
noncomputable def gaussianDensity (variance h : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * variance))⁻¹ * Real.exp (-(h ^ 2) / (2 * variance))

theorem gaussianDensity_def (variance h : ℝ) :
    gaussianDensity variance h =
      (Real.sqrt (2 * Real.pi * variance))⁻¹ * Real.exp (-(h ^ 2) / (2 * variance)) := by
  unfold gaussianDensity; rfl

/-- Centered Gaussian cumulative distribution function
`Γ_Σ(h) = (1 / 2) * erfc(-h / √(2Σ))` with variance `Σ` (Section 4.1, Eq. 28). -/
noncomputable def gaussianCdf (variance h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.Real.erfc (-h / Real.sqrt (2 * variance))

theorem gaussianCdf_def (variance h : ℝ) :
    gaussianCdf variance h =
      (1 / 2 : ℝ) * TauCeti.Real.erfc (-h / Real.sqrt (2 * variance)) := by
  unfold gaussianCdf; rfl

/-- Bridge from `gaussianDensity` (`γ_Σ`) to Mathlib's `ProbabilityTheory.gaussianPDFReal`
for positive variance `0 < variance` (Section 4.1, Eq. 28). -/
theorem gaussianDensity_eq_gaussianPDFReal {variance : ℝ} (hv : 0 < variance) (h : ℝ) :
    gaussianDensity variance h =
      ProbabilityTheory.gaussianPDFReal 0 (⟨variance, hv.le⟩ : NNReal) h := by
  let v : NNReal := ⟨variance, hv.le⟩
  change gaussianDensity variance h = ProbabilityTheory.gaussianPDFReal 0 v h
  rw [gaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero]
  rfl

/-- Bridge from `gaussianCdf` (`Γ_Σ`) to Mathlib's `ProbabilityTheory.cdf` on
`ProbabilityTheory.gaussianReal 0 ⟨variance, hv.le⟩` for `0 < variance` (Section 4.1, Eq. 28). -/
theorem gaussianCdf_eq_cdf_gaussianReal {variance : ℝ} (hv : 0 < variance) (h : ℝ) :
    gaussianCdf variance h =
      ProbabilityTheory.cdf
        (ProbabilityTheory.gaussianReal 0 (⟨variance, hv.le⟩ : NNReal)) h := by
  let v : NNReal := ⟨variance, hv.le⟩
  change gaussianCdf variance h = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) h
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact hv.ne' this
  rw [gaussianCdf_def, TauCeti.Probability.cdf_gaussianReal_eq 0 hv_ne h, TauCeti.Real.erfc_def]
  have hv_coe : (v : ℝ) = variance := rfl
  rw [hv_coe]
  have hneg : -h / Real.sqrt (2 * variance) = -(h / Real.sqrt (2 * variance)) := by ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

attribute [nolint defsWithUnderscore]
  ContinuousCSP.dim ContinuousCSP.configSpace ContinuousCSP.constraint
  ContinuousCSP.load ContinuousCSP.solutionSet ContinuousCSP.IsSat ContinuousCSP.IsUnsat
  sphereCenter sphereJammingConstraint sphereCenterFlat unflattenSpheres sphereJammingCSP
  randomLorentzGasCSP perceptronSphere perceptronSphereConstraint sphericalPerceptronCSP
  gapSphere gapOpenBall IsEmbeddedGapSphere wedgedCenters wedgedCount
  inscribedSpheres inscribedCount gaussianDensity gaussianCdf

end Papers.arxiv_2510_12926
