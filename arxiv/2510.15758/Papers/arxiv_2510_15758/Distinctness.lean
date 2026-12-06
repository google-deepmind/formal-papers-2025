module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hormazábal, Carlos
   Martínez-Ranero, "The Diophantine problem for addition and divisibility for rings of
   $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$", arXiv:2510.15758 (v1),
   https://arxiv.org/abs/2510.15758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_15758.LargeUnits
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Upper and Lower Dirichlet Density, Lenstra's Density Bound, and Nonzero Characterization

For any number field `K` and any finite set `S` of height-one prime ideals of `𝓞 K`, this module
develops the calculus of upper and lower Dirichlet density on sets of non-archimedean places of `K`,
proves that the unramified degree-one primes have Dirichlet density `1`, constructs the residue
unit reduction homomorphism on prime-free subgroups of `Kˣ`, proves Lenstra's upper-density bound
for finitely generated subgroups of `Kˣ` via Kummer extensions and the Chebotarev density theorem,
deduces the existence of a rational prime `p` and offset `0 < b < p` such that `p * x + b` is never
a unit in `S.integer K`, and establishes the resulting positive-existential divisibility and
addition characterization of `y ≠ 0` (and `y₁ ≠ y₂`) in `S.integer K`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_15758.dirichletRatio`,
  `Papers.arxiv_2510_15758.upperDirichletDensity`,
  `Papers.arxiv_2510_15758.lowerDirichletDensity`: the Dirichlet series ratio and its `limsup` and
  `liminf` as `s → 1⁺`, together with boundedness guards, order bounds, complement duality,
  invariance under density-zero and finite symmetric differences, and equivalence with
  `NumberField.Set.HasDirichletDensity`.
* `Papers.arxiv_2510_15758.unramifiedDegOnePrimes` and
  `Papers.arxiv_2510_15758.hasDirichletDensity_unramifiedDegOnePrimes`: the set of height-one
  primes of `𝓞 K` unramified over `ℤ` of inertia degree `1`, proved to have Dirichlet density `1`,
  together with `zmodEquivQuotient` (`ZMod p ≃+* 𝓞 K ⧸ 𝔭.asIdeal`) and integer unit lifting in
  `0 < b < p`.
* `Papers.arxiv_2510_15758.resSubgroupHom` and `Papers.arxiv_2510_15758.lenstraPrimeSet`:
  the residue reduction homomorphism `W →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ` for subgroups `W ≤ Kˣ` of
  `𝔭`-adic valuation `0` and the prime set `M(K, W)` where its image has index dividing `1`.
* `Papers.arxiv_2510_15758.upperDirichletDensity_lenstraPrimeSet_lt_one`: for every finitely
  generated subgroup `W : Subgroup Kˣ`, `upperDirichletDensity (lenstraPrimeSet W) < 1`.
* `Papers.arxiv_2510_15758.exists_prime_and_offset_not_isUnit_sInteger`: for any finite set `S`
  of height-one primes of `𝓞 K`, there exist a rational prime `p` and `0 < b < p` such that
  `(p : S.integer K) * x + (b : S.integer K)` is never a unit in `S.integer K`.
* `Papers.arxiv_2510_15758.ne_zero_iff_exists_dvd_add_eq_one` and
  `Papers.arxiv_2510_15758.exists_prime_offset_ne_zero_iff`: algebraic characterization of
  `y ≠ 0` (and `y₁ ≠ y₂`) in `S.integer K` using divisibility and addition.

## Source correspondence

* Section 2, Definition 2.1 (`main.tex` lines 138–148): `dirichletRatio`,
  `upperDirichletDensity`, `lowerDirichletDensity`, `hasDirichletDensity_iff_upper_and_lower_eq`,
  `hasDirichletDensity_of_upper_eq_lower`.
* Section 2, Lemma 2.2 (`main.tex` lines 154–156):
  `unramifiedDegOnePrimes`, `hasDirichletDensity_unramifiedDegOnePrimes`, `zmodEquivQuotient`,
  `exists_pos_lt_natCast_eq_unit_of_mem_unramifiedDegOnePrimes`.
* Section 2, Theorem 2.3 (`main.tex` lines 159–170):
  `resSubgroupHom`, `lenstraPrimeSet`, `upperDirichletDensity_lenstraPrimeSet_lt_one`.
* Section 2, Lemma 2.4 (`main.tex` lines 172–177):
  `exists_prime_and_offset_not_isUnit_sInteger`.
* Section 2, Lemma 2.5 (`main.tex` lines 179–194):
  `ne_zero_iff_exists_dvd_add_eq_one`, `ne_iff_exists_dvd_add_eq_one`,
  `exists_prime_offset_ne_zero_iff`, `exists_prime_offset_ne_iff`.
-/

public section

open Filter IsDedekindDomain NumberField Polynomial
open scoped NumberField symmDiff Topology nonZeroDivisors

namespace Papers.arxiv_2510_15758

section DirichletDensityCalculus

variable {K : Type*} [Field K] [NumberField K]

/-! ### Upper and lower Dirichlet density -/

/-- The ratio `P_M(s) / P_K(s)` of partial prime-ideal zeta sums defining Dirichlet density on a
number field `K`. For `1 < s`, both series converge absolutely and the denominator is strictly
positive. -/
noncomputable def dirichletRatio (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) : ℝ :=
  M.primeIdealZetaSum s / (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s

/-- Explicit unfolding formula for `dirichletRatio`. -/
theorem dirichletRatio_def (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    dirichletRatio M s =
      M.primeIdealZetaSum s / (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s := by
  rw [dirichletRatio]

/-- The upper Dirichlet density `δ₊(M) = limsup_{s → 1⁺} dirichletRatio M s` of a set `M` of
height-one prime ideals of `𝓞 K`. -/
noncomputable def upperDirichletDensity (M : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  Filter.limsup (dirichletRatio M) (𝓝[>] 1)

/-- Explicit unfolding formula for `upperDirichletDensity`. -/
theorem upperDirichletDensity_def (M : Set (HeightOneSpectrum (𝓞 K))) :
    upperDirichletDensity M = Filter.limsup (dirichletRatio M) (𝓝[>] 1) := by
  rw [upperDirichletDensity]

/-- The lower Dirichlet density `δ₋(M) = liminf_{s → 1⁺} dirichletRatio M s` of a set `M` of
height-one prime ideals of `𝓞 K`. -/
noncomputable def lowerDirichletDensity (M : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  Filter.liminf (dirichletRatio M) (𝓝[>] 1)

/-- Explicit unfolding formula for `lowerDirichletDensity`. -/
theorem lowerDirichletDensity_def (M : Set (HeightOneSpectrum (𝓞 K))) :
    lowerDirichletDensity M = Filter.liminf (dirichletRatio M) (𝓝[>] 1) := by
  rw [lowerDirichletDensity]

/-- `dirichletRatio M s` is nonnegative at every real parameter `s`. -/
theorem dirichletRatio_nonneg (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    0 ≤ dirichletRatio M s := by
  rw [dirichletRatio_def]
  exact NumberField.Set.primeIdealZetaSum_div_univ_nonneg M s

/-- `dirichletRatio M s` is bounded above by `1` at every real parameter `s`. -/
theorem dirichletRatio_le_one (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    dirichletRatio M s ≤ 1 := by
  rw [dirichletRatio_def]
  exact NumberField.Set.primeIdealZetaSum_div_univ_le_one M s

/-- `dirichletRatio M` is bounded above along `𝓝[>] 1`, ensuring `upperDirichletDensity` never
takes an unbounded junk value. -/
theorem isBoundedUnder_le_dirichletRatio (M : Set (HeightOneSpectrum (𝓞 K))) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ)) (dirichletRatio M) :=
  isBoundedUnder_of ⟨1, dirichletRatio_le_one M⟩

/-- `dirichletRatio M` is bounded below along `𝓝[>] 1`, ensuring `lowerDirichletDensity` never
takes an unbounded junk value. -/
theorem isBoundedUnder_ge_dirichletRatio (M : Set (HeightOneSpectrum (𝓞 K))) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (1 : ℝ)) (dirichletRatio M) :=
  isBoundedUnder_of ⟨0, dirichletRatio_nonneg M⟩

/-- `dirichletRatio M` is cobounded under `(· ≤ ·)` along `𝓝[>] 1`. -/
theorem isCoboundedUnder_le_dirichletRatio (M : Set (HeightOneSpectrum (𝓞 K))) :
    IsCoboundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ)) (dirichletRatio M) :=
  (isBoundedUnder_ge_dirichletRatio M).isCoboundedUnder_le

/-- `dirichletRatio M` is cobounded under `(· ≥ ·)` along `𝓝[>] 1`. -/
theorem isCoboundedUnder_ge_dirichletRatio (M : Set (HeightOneSpectrum (𝓞 K))) :
    IsCoboundedUnder (· ≥ ·) (𝓝[>] (1 : ℝ)) (dirichletRatio M) :=
  (isBoundedUnder_le_dirichletRatio M).isCoboundedUnder_ge

/-- `upperDirichletDensity M ≤ δ` holds if and only if `δ` is an upper Dirichlet-density bound for
`M` in the sense of `NumberField.Set.IsUpperDirichletDensityBound`. -/
theorem upperDirichletDensity_le_iff {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    upperDirichletDensity M ≤ δ ↔ NumberField.Set.IsUpperDirichletDensityBound M δ := by
  rw [upperDirichletDensity_def,
    limsup_le_iff (isCoboundedUnder_le_dirichletRatio M) (isBoundedUnder_le_dirichletRatio M),
    NumberField.Set.isUpperDirichletDensityBound_iff]
  constructor
  · intro h ε hε
    simpa [dirichletRatio_def] using h (δ + ε) (by linarith)
  · intro h y hy
    simpa [dirichletRatio_def] using h (y - δ) (sub_pos.mpr hy)

/-- `δ ≤ lowerDirichletDensity M` holds if and only if `δ` is a lower Dirichlet-density bound for
`M` in the sense of `NumberField.Set.IsLowerDirichletDensityBound`. -/
theorem le_lowerDirichletDensity_iff {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    δ ≤ lowerDirichletDensity M ↔ NumberField.Set.IsLowerDirichletDensityBound M δ := by
  rw [lowerDirichletDensity_def,
    le_liminf_iff (isCoboundedUnder_ge_dirichletRatio M) (isBoundedUnder_ge_dirichletRatio M),
    NumberField.Set.isLowerDirichletDensityBound_iff]
  constructor
  · intro h ε hε
    simpa [dirichletRatio_def] using h (δ - ε) (by linarith)
  · intro h y hy
    have h' := h (δ - y) (sub_pos.mpr hy)
    refine h'.mono fun s hs => ?_
    rw [dirichletRatio_def]
    linarith

/-- `upperDirichletDensity M` is itself an upper Dirichlet-density bound for `M`. -/
theorem isUpperDirichletDensityBound_upperDirichletDensity (M : Set (HeightOneSpectrum (𝓞 K))) :
    NumberField.Set.IsUpperDirichletDensityBound M (upperDirichletDensity M) :=
  upperDirichletDensity_le_iff.mp le_rfl

/-- `lowerDirichletDensity M` is itself a lower Dirichlet-density bound for `M`. -/
theorem isLowerDirichletDensityBound_lowerDirichletDensity (M : Set (HeightOneSpectrum (𝓞 K))) :
    NumberField.Set.IsLowerDirichletDensityBound M (lowerDirichletDensity M) :=
  le_lowerDirichletDensity_iff.mp le_rfl

/-- Lower Dirichlet density is nonnegative. -/
theorem lowerDirichletDensity_nonneg (M : Set (HeightOneSpectrum (𝓞 K))) :
    0 ≤ lowerDirichletDensity M :=
  le_lowerDirichletDensity_iff.mpr (NumberField.Set.isLowerDirichletDensityBound_zero M)

/-- Lower Dirichlet density is at most upper Dirichlet density. -/
theorem lowerDirichletDensity_le_upperDirichletDensity (M : Set (HeightOneSpectrum (𝓞 K))) :
    lowerDirichletDensity M ≤ upperDirichletDensity M :=
  (isLowerDirichletDensityBound_lowerDirichletDensity M).le_of_isUpperDirichletDensityBound
    (isUpperDirichletDensityBound_upperDirichletDensity M)

/-- Upper Dirichlet density is nonnegative. -/
theorem upperDirichletDensity_nonneg (M : Set (HeightOneSpectrum (𝓞 K))) :
    0 ≤ upperDirichletDensity M :=
  (lowerDirichletDensity_nonneg M).trans (lowerDirichletDensity_le_upperDirichletDensity M)

/-- Upper Dirichlet density is at most `1`. -/
theorem upperDirichletDensity_le_one (M : Set (HeightOneSpectrum (𝓞 K))) :
    upperDirichletDensity M ≤ 1 :=
  upperDirichletDensity_le_iff.mpr (NumberField.Set.isUpperDirichletDensityBound_one M)

/-- Lower Dirichlet density is at most `1`. -/
theorem lowerDirichletDensity_le_one (M : Set (HeightOneSpectrum (𝓞 K))) :
    lowerDirichletDensity M ≤ 1 :=
  (lowerDirichletDensity_le_upperDirichletDensity M).trans (upperDirichletDensity_le_one M)

/-- Monotonicity of `upperDirichletDensity` with respect to set inclusion. -/
theorem upperDirichletDensity_mono {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))} (h : M₁ ⊆ M₂) :
    upperDirichletDensity M₁ ≤ upperDirichletDensity M₂ :=
  upperDirichletDensity_le_iff.mpr
    ((isUpperDirichletDensityBound_upperDirichletDensity M₂).mono_set h)

/-- Monotonicity of `lowerDirichletDensity` with respect to set inclusion. -/
theorem lowerDirichletDensity_mono {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))} (h : M₁ ⊆ M₂) :
    lowerDirichletDensity M₁ ≤ lowerDirichletDensity M₂ :=
  le_lowerDirichletDensity_iff.mpr
    ((isLowerDirichletDensityBound_lowerDirichletDensity M₁).mono_set h)

/-- For `1 < s`, the Dirichlet ratios of `M` and `Mᶜ` sum to `1`. -/
theorem dirichletRatio_add_compl {M : Set (HeightOneSpectrum (𝓞 K))} {s : ℝ} (hs : 1 < s) :
    dirichletRatio M s + dirichletRatio Mᶜ s = 1 := by
  have hne : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≠ 0 :=
    (NumberField.Set.primeIdealZetaSum_univ_pos_of_one_lt hs).ne'
  have hdisj : ((↑({false, true} : Finset Bool)) : Set Bool).PairwiseDisjoint
      (fun b => if b then M else Mᶜ) := by
    intro i _ j _ hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · simpa [Function.onFun] using (disjoint_compl_left : Disjoint Mᶜ M)
    · simpa [Function.onFun] using (disjoint_compl_right : Disjoint M Mᶜ)
    · exact (hij rfl).elim
  have hsets : (⋃ b ∈ ({false, true} : Finset Bool), if b then M else Mᶜ) = Set.univ := by
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    simp
  have hzeta := NumberField.Set.primeIdealZetaSum_biUnion_of_pairwiseDisjoint
    ({false, true} : Finset Bool) (fun b => if b then M else Mᶜ) hdisj
    (fun i _ => by cases i <;> exact TauCeti.summable_absNorm_rpow_subtype_of_one_lt _ hs)
  rw [hsets] at hzeta
  have hsum : M.primeIdealZetaSum s + Mᶜ.primeIdealZetaSum s =
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s := by
    simpa [add_comm] using hzeta.symm
  rw [dirichletRatio_def, dirichletRatio_def, ← add_div, hsum, div_self hne]

/-- Complement duality between lower and upper Dirichlet density: `δ₋(Mᶜ) = 1 - δ₊(M)`. -/
theorem lowerDirichletDensity_compl (M : Set (HeightOneSpectrum (𝓞 K))) :
    lowerDirichletDensity Mᶜ = 1 - upperDirichletDensity M := by
  refine le_antisymm ?_ ?_
  · rw [le_sub_comm, upperDirichletDensity_le_iff, NumberField.Set.isUpperDirichletDensityBound_iff]
    intro ε hε
    have hlow := NumberField.Set.isLowerDirichletDensityBound_iff.mp
      (isLowerDirichletDensityBound_lowerDirichletDensity Mᶜ) ε hε
    filter_upwards [hlow, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
    have hadd := dirichletRatio_add_compl (M := M) hs1
    rw [dirichletRatio_def, dirichletRatio_def] at hadd
    linarith
  · rw [le_lowerDirichletDensity_iff, NumberField.Set.isLowerDirichletDensityBound_iff]
    intro ε hε
    have hup := NumberField.Set.isUpperDirichletDensityBound_iff.mp
      (isUpperDirichletDensityBound_upperDirichletDensity M) ε hε
    filter_upwards [hup, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
    have hadd := dirichletRatio_add_compl (M := M) hs1
    rw [dirichletRatio_def, dirichletRatio_def] at hadd
    linarith

/-- Complement duality for upper Dirichlet density: `δ₊(Mᶜ) = 1 - δ₋(M)`. -/
theorem upperDirichletDensity_compl (M : Set (HeightOneSpectrum (𝓞 K))) :
    upperDirichletDensity Mᶜ = 1 - lowerDirichletDensity M := by
  have h := lowerDirichletDensity_compl Mᶜ
  rw [compl_compl] at h
  linarith

/-- Equivalence between `NumberField.Set.HasDirichletDensity M δ` and matching upper and lower
Dirichlet densities equal to `δ`. -/
theorem hasDirichletDensity_iff_upper_and_lower_eq {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    M.HasDirichletDensity δ ↔
      upperDirichletDensity M = δ ∧ lowerDirichletDensity M = δ := by
  rw [NumberField.Set.hasDirichletDensity_iff_bounds, ← upperDirichletDensity_le_iff,
    ← le_lowerDirichletDensity_iff]
  have hle := lowerDirichletDensity_le_upperDirichletDensity M
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨le_rfl, h2.ge⟩

/-- If `M` has Dirichlet density `δ`, its upper Dirichlet density equals `δ`. -/
theorem upperDirichletDensity_of_hasDirichletDensity {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (h : M.HasDirichletDensity δ) : upperDirichletDensity M = δ :=
  (hasDirichletDensity_iff_upper_and_lower_eq.mp h).1

/-- If `M` has Dirichlet density `δ`, its lower Dirichlet density equals `δ`. -/
theorem lowerDirichletDensity_of_hasDirichletDensity {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (h : M.HasDirichletDensity δ) : lowerDirichletDensity M = δ :=
  (hasDirichletDensity_iff_upper_and_lower_eq.mp h).2

/-- When `upperDirichletDensity M = lowerDirichletDensity M`, `M` has Dirichlet density equal to
their common value. -/
theorem hasDirichletDensity_of_upper_eq_lower {M : Set (HeightOneSpectrum (𝓞 K))}
    (h : upperDirichletDensity M = lowerDirichletDensity M) :
    M.HasDirichletDensity (upperDirichletDensity M) :=
  hasDirichletDensity_iff_upper_and_lower_eq.mpr ⟨rfl, h.symm⟩

/-- When `upperDirichletDensity M = lowerDirichletDensity M`, Mathlib's `M.dirichletDensity` equals
`upperDirichletDensity M`. -/
theorem dirichletDensity_eq_upper_of_upper_eq_lower {M : Set (HeightOneSpectrum (𝓞 K))}
    (h : upperDirichletDensity M = lowerDirichletDensity M) :
    M.dirichletDensity = upperDirichletDensity M :=
  (hasDirichletDensity_of_upper_eq_lower h).dirichletDensity_eq

/-- Upper Dirichlet density is invariant under symmetric differences of Dirichlet density zero. -/
theorem upperDirichletDensity_eq_of_symmDiff {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))}
    (h : (M₁ ∆ M₂).HasDirichletDensity 0) :
    upperDirichletDensity M₁ = upperDirichletDensity M₂ := by
  have hub := h.isUpperDirichletDensityBound
  refine le_antisymm ?_ ?_
  · rw [upperDirichletDensity_le_iff,
      NumberField.Set.isUpperDirichletDensityBound_iff_of_symmDiff hub]
    exact isUpperDirichletDensityBound_upperDirichletDensity M₂
  · rw [upperDirichletDensity_le_iff,
      ← NumberField.Set.isUpperDirichletDensityBound_iff_of_symmDiff hub]
    exact isUpperDirichletDensityBound_upperDirichletDensity M₁

/-- Lower Dirichlet density is invariant under symmetric differences of Dirichlet density zero. -/
theorem lowerDirichletDensity_eq_of_symmDiff {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))}
    (h : (M₁ ∆ M₂).HasDirichletDensity 0) :
    lowerDirichletDensity M₁ = lowerDirichletDensity M₂ := by
  have hub := h.isUpperDirichletDensityBound
  refine le_antisymm ?_ ?_
  · rw [le_lowerDirichletDensity_iff,
      ← NumberField.Set.isLowerDirichletDensityBound_iff_of_symmDiff hub]
    exact isLowerDirichletDensityBound_lowerDirichletDensity M₁
  · rw [le_lowerDirichletDensity_iff,
      NumberField.Set.isLowerDirichletDensityBound_iff_of_symmDiff hub]
    exact isLowerDirichletDensityBound_lowerDirichletDensity M₂

/-- Upper Dirichlet density is invariant under finite symmetric differences. -/
theorem upperDirichletDensity_eq_of_finite_symmDiff {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))}
    (h : (M₁ ∆ M₂).Finite) :
    upperDirichletDensity M₁ = upperDirichletDensity M₂ :=
  upperDirichletDensity_eq_of_symmDiff (NumberField.Set.hasDirichletDensity_of_finite h)

/-- Lower Dirichlet density is invariant under finite symmetric differences. -/
theorem lowerDirichletDensity_eq_of_finite_symmDiff {M₁ M₂ : Set (HeightOneSpectrum (𝓞 K))}
    (h : (M₁ ∆ M₂).Finite) :
    lowerDirichletDensity M₁ = lowerDirichletDensity M₂ :=
  lowerDirichletDensity_eq_of_symmDiff (NumberField.Set.hasDirichletDensity_of_finite h)

/-- The empty set of primes has upper Dirichlet density `0`. -/
@[simp, grind =]
theorem upperDirichletDensity_empty :
    upperDirichletDensity (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 :=
  upperDirichletDensity_of_hasDirichletDensity NumberField.Set.hasDirichletDensity_empty

/-- The empty set of primes has lower Dirichlet density `0`. -/
@[simp, grind =]
theorem lowerDirichletDensity_empty :
    lowerDirichletDensity (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 :=
  lowerDirichletDensity_of_hasDirichletDensity NumberField.Set.hasDirichletDensity_empty

/-- The full spectrum of height-one primes has upper Dirichlet density `1`. -/
@[simp, grind =]
theorem upperDirichletDensity_univ :
    upperDirichletDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) = 1 :=
  upperDirichletDensity_of_hasDirichletDensity NumberField.Set.hasDirichletDensity_univ

/-- The full spectrum of height-one primes has lower Dirichlet density `1`. -/
@[simp, grind =]
theorem lowerDirichletDensity_univ :
    lowerDirichletDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) = 1 :=
  lowerDirichletDensity_of_hasDirichletDensity NumberField.Set.hasDirichletDensity_univ

end DirichletDensityCalculus

section UnramifiedDegOnePrimes

/-! ### Unramified primes of residue degree one -/

/-- The set of height-one primes `𝔭` of `𝓞 K` that are unramified over `ℤ`
(`𝔭.asIdeal.ramificationIdx ℤ = 1`) and have residue field degree `1`
(`𝔭.asIdeal.inertiaDeg ℤ = 1`). -/
def unramifiedDegOnePrimes (K : Type*) [Field K] :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | 𝔭.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1}

/-- Explicit set-builder definition of `unramifiedDegOnePrimes`. -/
theorem unramifiedDegOnePrimes_def (K : Type*) [Field K] :
    unramifiedDegOnePrimes K =
      {𝔭 | 𝔭.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1} := by
  rw [unramifiedDegOnePrimes]

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- Membership characterization for `unramifiedDegOnePrimes`. -/
@[simp, grind =]
theorem mem_unramifiedDegOnePrimes_iff {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ unramifiedDegOnePrimes K ↔
      𝔭.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1 := by
  rw [unramifiedDegOnePrimes_def]
  rfl

/-- Characterization of `unramifiedDegOnePrimes` via `Algebra.IsUnramifiedAt ℤ 𝔭.asIdeal`. -/
theorem mem_unramifiedDegOnePrimes_iff_isUnramifiedAt {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ unramifiedDegOnePrimes K ↔
      Algebra.IsUnramifiedAt ℤ 𝔭.asIdeal ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1 := by
  have : Ring.HasFiniteQuotients ℤ := .of_module_finite ℤ ℤ
  rw [mem_unramifiedDegOnePrimes_iff, Ideal.ramificationIdx_eq_one_iff]

private theorem finite_ramificationIdx_ne_one :
    {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.ramificationIdx ℤ ≠ 1}.Finite := by
  refine (TauCeti.primesDividing K (NumberField.discr K)
    (NumberField.discr_ne_zero K)).finite_toSet.subset fun 𝔭 h𝔭 => ?_
  rw [Set.mem_ofPred_eq] at h𝔭
  rw [Finset.mem_coe, TauCeti.mem_primesDividing]
  let p := TauCeti.rationalPrimeBelow 𝔭
  have hp : p.Prime := TauCeti.prime_rationalPrimeBelow 𝔭
  rw [← NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, NumberField.mem_ramifiedPrimes_iff]
  refine ⟨hp, fun hunr => h𝔭 ?_⟩
  have hlo : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨(TauCeti.under_eq_span_rationalPrimeBelow 𝔭).symm⟩
  exact hunr.ramificationIdx_eq_one hlo

/-- The set `unramifiedDegOnePrimes K` of height-one primes of `𝓞 K` unramified over `ℤ` with
residue degree `1` has Dirichlet density `1`. -/
theorem hasDirichletDensity_unramifiedDegOnePrimes :
    (unramifiedDegOnePrimes K).HasDirichletDensity 1 := by
  let R₁ : Set (HeightOneSpectrum (𝓞 K)) := {𝔭 | 𝔭.asIdeal.ramificationIdx ℤ ≠ 1}
  have hR₁ : R₁.HasDirichletDensity 0 :=
    NumberField.Set.hasDirichletDensity_of_finite finite_ramificationIdx_ne_one
  have hR₂ : (TauCeti.higherDegreePrimes K \ R₁).HasDirichletDensity 0 :=
    TauCeti.hasDirichletDensity_higherDegreePrimes.zero_of_subset Set.sdiff_subset
  have hunion : (R₁ ∪ (TauCeti.higherDegreePrimes K \ R₁)).HasDirichletDensity 0 := by
    simpa using hR₁.union hR₂ disjoint_sdiff_self_right
  have hcompl_zero : (unramifiedDegOnePrimes K)ᶜ.HasDirichletDensity 0 := by
    refine hunion.zero_of_subset fun 𝔭 h𝔭 => ?_
    rw [Set.mem_compl_iff, mem_unramifiedDegOnePrimes_iff, not_and_or] at h𝔭
    by_cases hram : 𝔭.asIdeal.ramificationIdx ℤ = 1
    · right
      refine ⟨?_, fun h => h hram⟩
      have hdeg_ne : 𝔭.asIdeal.inertiaDeg ℤ ≠ 1 := h𝔭.resolve_left (not_not.mpr hram)
      have hdeg_pos : 0 < 𝔭.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
      rw [TauCeti.mem_higherDegreePrimes]
      omega
    · exact Or.inl hram
  have h := hcompl_zero.compl
  rwa [compl_compl, sub_zero] at h

/-- The Dirichlet density of `unramifiedDegOnePrimes K` equals `1`. -/
@[simp, grind =]
theorem dirichletDensity_unramifiedDegOnePrimes :
    (unramifiedDegOnePrimes K).dirichletDensity = 1 :=
  hasDirichletDensity_unramifiedDegOnePrimes.dirichletDensity_eq

/-- The upper Dirichlet density of `unramifiedDegOnePrimes K` equals `1`. -/
@[simp, grind =]
theorem upperDirichletDensity_unramifiedDegOnePrimes :
    upperDirichletDensity (unramifiedDegOnePrimes K) = 1 :=
  upperDirichletDensity_of_hasDirichletDensity hasDirichletDensity_unramifiedDegOnePrimes

/-- The lower Dirichlet density of `unramifiedDegOnePrimes K` equals `1`. -/
@[simp, grind =]
theorem lowerDirichletDensity_unramifiedDegOnePrimes :
    lowerDirichletDensity (unramifiedDegOnePrimes K) = 1 :=
  lowerDirichletDensity_of_hasDirichletDensity hasDirichletDensity_unramifiedDegOnePrimes

/-- For `𝔭 ∈ unramifiedDegOnePrimes K`, the absolute norm of `𝔭.asIdeal` equals the rational prime
`TauCeti.rationalPrimeBelow 𝔭` lying below `𝔭`. -/
theorem absNorm_eq_rationalPrimeBelow_of_mem_unramifiedDegOnePrimes
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ unramifiedDegOnePrimes K) :
    Ideal.absNorm 𝔭.asIdeal = TauCeti.rationalPrimeBelow 𝔭 := by
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭, h𝔭.2, pow_one]

omit [NumberField K] in
/-- `TauCeti.rationalPrimeBelow 𝔭` is the unique natural prime `p` with `(p : 𝓞 K) ∈ 𝔭.asIdeal`. -/
theorem eq_rationalPrimeBelow_of_prime_of_natCast_mem {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ}
    (hp : p.Prime) (hmem : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    p = TauCeti.rationalPrimeBelow 𝔭 := by
  have hdvd : TauCeti.rationalPrimeBelow 𝔭 ∣ p := by
    have hmemZ : ((p : ℤ) : 𝓞 K) ∈ 𝔭.asIdeal := by simpa using hmem
    exact Int.natCast_dvd_natCast.mp ((𝔭.intCast_mem_asIdeal_iff (p : ℤ)).mp hmemZ)
  exact (((Nat.dvd_prime hp).mp hdvd).resolve_left
    (TauCeti.prime_rationalPrimeBelow 𝔭).ne_one).symm

/-- For any height-one prime `𝔭` of `𝓞 K` with residue field degree `1` over `ℤ`, the canonical
projection induces a ring isomorphism `ZMod (TauCeti.rationalPrimeBelow 𝔭) ≃+* (𝓞 K ⧸ 𝔭.asIdeal)`.
-/
noncomputable def zmodEquivQuotient {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hdeg : 𝔭.asIdeal.inertiaDeg ℤ = 1) :
    ZMod (TauCeti.rationalPrimeBelow 𝔭) ≃+* (𝓞 K ⧸ 𝔭.asIdeal) := by
  let p := TauCeti.rationalPrimeBelow 𝔭
  let _ : Fact p.Prime := ⟨TauCeti.prime_rationalPrimeBelow 𝔭⟩
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  let _ : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ 𝔭.asIdeal)
  have hcomap : Ideal.span {(p : ℤ)} ≤ 𝔭.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
    (TauCeti.under_eq_span_rationalPrimeBelow 𝔭).ge
  let φ : ZMod p →+* (𝓞 K ⧸ 𝔭.asIdeal) :=
    (Ideal.quotientMap 𝔭.asIdeal (algebraMap ℤ (𝓞 K)) hcomap).comp
      (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have hcard : Fintype.card (ZMod p) = Fintype.card (𝓞 K ⧸ 𝔭.asIdeal) := by
    rw [ZMod.card p, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_of_ne_bot 𝔭.ne_bot, TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭, hdeg,
      pow_one]
  exact RingEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard⟩)

/-- `zmodEquivQuotient` maps natural number casts to natural number casts. -/
theorem zmodEquivQuotient_natCast {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hdeg : 𝔭.asIdeal.inertiaDeg ℤ = 1) (n : ℕ) :
    zmodEquivQuotient hdeg (n : ZMod (TauCeti.rationalPrimeBelow 𝔭)) =
      (n : 𝓞 K ⧸ 𝔭.asIdeal) :=
  map_natCast (zmodEquivQuotient hdeg) n

/-- `zmodEquivQuotient` maps integer casts to integer casts. -/
theorem zmodEquivQuotient_intCast {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hdeg : 𝔭.asIdeal.inertiaDeg ℤ = 1) (z : ℤ) :
    zmodEquivQuotient hdeg (z : ZMod (TauCeti.rationalPrimeBelow 𝔭)) =
      (z : 𝓞 K ⧸ 𝔭.asIdeal) :=
  map_intCast (zmodEquivQuotient hdeg) z

/-- At any prime `𝔭 ∈ unramifiedDegOnePrimes K`, every unit `u : (𝓞 K ⧸ 𝔭.asIdeal)ˣ` of the residue
field lifts to a natural number `b` with `0 < b < TauCeti.rationalPrimeBelow 𝔭` and
`Ideal.Quotient.mk 𝔭.asIdeal (b : 𝓞 K) = (u : 𝓞 K ⧸ 𝔭.asIdeal)`. -/
theorem exists_pos_lt_natCast_eq_unit_of_mem_unramifiedDegOnePrimes
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ unramifiedDegOnePrimes K)
    (u : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) :
    ∃ b : ℕ, 0 < b ∧ b < TauCeti.rationalPrimeBelow 𝔭 ∧
      Ideal.Quotient.mk 𝔭.asIdeal (b : 𝓞 K) = (u : 𝓞 K ⧸ 𝔭.asIdeal) := by
  let p := TauCeti.rationalPrimeBelow 𝔭
  let _ : Fact p.Prime := ⟨TauCeti.prime_rationalPrimeBelow 𝔭⟩
  let e := zmodEquivQuotient h𝔭.2
  let a : ZMod p := e.symm (u : 𝓞 K ⧸ 𝔭.asIdeal)
  have ha_ne : a ≠ 0 := by
    intro h0
    apply u.ne_zero
    calc (u : 𝓞 K ⧸ 𝔭.asIdeal) = e a := (e.apply_symm_apply _).symm
      _ = e 0 := by rw [h0]
      _ = 0 := map_zero e
  refine ⟨a.val, Nat.pos_of_ne_zero fun hb0 => ha_ne ?_, ZMod.val_lt a, ?_⟩
  · rw [← ZMod.natCast_zmod_val a, hb0, Nat.cast_zero]
  · calc Ideal.Quotient.mk 𝔭.asIdeal (a.val : 𝓞 K)
        = (a.val : 𝓞 K ⧸ 𝔭.asIdeal) := map_natCast _ _
      _ = e (a.val : ZMod p) := (zmodEquivQuotient_natCast h𝔭.2 a.val).symm
      _ = e a := by rw [ZMod.natCast_zmod_val]
      _ = (u : 𝓞 K ⧸ 𝔭.asIdeal) := e.apply_symm_apply _

end UnramifiedDegOnePrimes

section LenstraDensityBound

variable {K : Type*} [Field K] [NumberField K]

/-! ### Residue reduction on prime-free subgroups and Lenstra's theorem -/

private noncomputable def localResRingHom (𝔭 : HeightOneSpectrum (𝓞 K)) :
    𝔭.valuationSubringAtPrime K →+* 𝓞 K ⧸ 𝔭.asIdeal :=
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  IsLocalization.lift (M := 𝔭.asIdeal.primeCompl) (g := Ideal.Quotient.mk 𝔭.asIdeal) fun y =>
    isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr y.2)

private theorem localResRingHom_algebraMap (𝔭 : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    localResRingHom 𝔭 (algebraMap (𝓞 K) (𝔭.valuationSubringAtPrime K) a) =
      Ideal.Quotient.mk 𝔭.asIdeal a :=
  IsLocalization.lift_eq _ a

private theorem mem_valuationSubringAtPrime_of_ord_nonneg (𝔭 : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x = 0 ∨ 0 ≤ ord 𝔭 x) : x ∈ 𝔭.valuationSubringAtPrime K := by
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
    Valuation.mem_valuationSubring_iff]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [valuation_eq_exp_neg_ord 𝔭 hx0, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have h := hx.resolve_left hx0
    omega

private noncomputable def toLocalUnitsHom (𝔭 : HeightOneSpectrum (𝓞 K)) (W : Subgroup Kˣ)
    (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) : W →* (𝔭.valuationSubringAtPrime K)ˣ where
  toFun w :=
    ⟨⟨((w : Kˣ) : K), mem_valuationSubringAtPrime_of_ord_nonneg 𝔭
        (Or.inr (hW w.1 w.2).ge)⟩,
     ⟨(((w⁻¹ : W) : Kˣ) : K), mem_valuationSubringAtPrime_of_ord_nonneg 𝔭
        (Or.inr (hW (w⁻¹ : W).1 (w⁻¹ : W).2).ge)⟩,
     Subtype.ext w.1.val_inv, Subtype.ext w.1.inv_val⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The residue reduction homomorphism `ψ_𝔭 : W →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ` for a subgroup `W ≤ Kˣ`
whose elements all have `𝔭`-adic valuation `0`. -/
noncomputable def resSubgroupHom (𝔭 : HeightOneSpectrum (𝓞 K)) (W : Subgroup Kˣ)
    (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) : W →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ :=
  (Units.map (localResRingHom 𝔭).toMonoidHom).comp (toLocalUnitsHom 𝔭 W hW)

private theorem resSubgroupHom_val_eq_localResRingHom (𝔭 : HeightOneSpectrum (𝓞 K))
    (W : Subgroup Kˣ) (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) (w : W) :
    ((resSubgroupHom 𝔭 W hW w : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) =
      localResRingHom 𝔭 ⟨((w : Kˣ) : K),
        mem_valuationSubringAtPrime_of_ord_nonneg 𝔭 (Or.inr (hW w.1 w.2).ge)⟩ := rfl

/-- Fractional evaluation identity for `resSubgroupHom`: if `(w : K) = (a : K) / (b : K)` with
`a, b : 𝓞 K` and `b ∉ 𝔭.asIdeal`, then `ψ_𝔭(w) * (b mod 𝔭) = (a mod 𝔭)` in `𝓞 K ⧸ 𝔭.asIdeal`. -/
theorem resSubgroupHom_coe_mul_mk_of_eq_div (𝔭 : HeightOneSpectrum (𝓞 K)) (W : Subgroup Kˣ)
    (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) (w : W) {a b : 𝓞 K} (hb : b ∉ 𝔭.asIdeal)
    (hdiv : ((w : Kˣ) : K) = (a : K) / (b : K)) :
    ((resSubgroupHom 𝔭 W hW w : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) *
      Ideal.Quotient.mk 𝔭.asIdeal b = Ideal.Quotient.mk 𝔭.asIdeal a := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ 𝔭.asIdeal.zero_mem)
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  let wA : 𝔭.valuationSubringAtPrime K :=
    ⟨((w : Kˣ) : K), mem_valuationSubringAtPrime_of_ord_nonneg 𝔭 (Or.inr (hW w.1 w.2).ge)⟩
  have hmulA : wA * algebraMap (𝓞 K) (𝔭.valuationSubringAtPrime K) b =
      algebraMap (𝓞 K) (𝔭.valuationSubringAtPrime K) a := by
    apply Subtype.ext
    change ((w : Kˣ) : K) * (b : K) = (a : K)
    rw [hdiv, div_mul_cancel₀ _ hbK]
  rw [resSubgroupHom_val_eq_localResRingHom, ← localResRingHom_algebraMap 𝔭 b, ← map_mul, hmulA,
    localResRingHom_algebraMap 𝔭 a]

/-- Evaluation of `resSubgroupHom` on an algebraic integer `a : 𝓞 K` outside `𝔭.asIdeal`: if
`(w : K) = algebraMap (𝓞 K) K a`, then `ψ_𝔭(w)` reduces to `Ideal.Quotient.mk 𝔭.asIdeal a`. -/
theorem resSubgroupHom_coe_of_eq_algebraMap (𝔭 : HeightOneSpectrum (𝓞 K)) (W : Subgroup Kˣ)
    (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) (w : W) {a : 𝓞 K}
    (ha : ((w : Kˣ) : K) = algebraMap (𝓞 K) K a) :
    ((resSubgroupHom 𝔭 W hW w : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) =
      Ideal.Quotient.mk 𝔭.asIdeal a := by
  have h1 : (1 : 𝓞 K) ∉ 𝔭.asIdeal := fun h1 => 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hdiv : ((w : Kˣ) : K) = (a : K) / ((1 : 𝓞 K) : K) := by
    simp [ha, ← RingOfIntegers.coe_eq_algebraMap]
  simpa using resSubgroupHom_coe_mul_mk_of_eq_div 𝔭 W hW w h1 hdiv

/-- Evaluation of `resSubgroupHom` on a unit `u : (𝓞 K)ˣ` of the ring of integers. -/
theorem resSubgroupHom_coe_of_ringOfIntegers_unit (𝔭 : HeightOneSpectrum (𝓞 K)) (W : Subgroup Kˣ)
    (hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0) (w : W) (u : (𝓞 K)ˣ)
    (hu : ((w : Kˣ) : K) = algebraMap (𝓞 K) K (u : 𝓞 K)) :
    ((resSubgroupHom 𝔭 W hW w : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) =
      Ideal.Quotient.mk 𝔭.asIdeal (u : 𝓞 K) :=
  resSubgroupHom_coe_of_eq_algebraMap 𝔭 W hW w hu

/-- Lenstra's prime set `M(K, W)` associated to a subgroup `W ≤ Kˣ`, consisting of all height-one
primes `𝔭` of `𝓞 K` at which every `w ∈ W` has `ord 𝔭 w = 0` and the image of `ψ_𝔭 : W →* k(𝔭)ˣ`
has index dividing `1` in `(𝓞 K ⧸ 𝔭.asIdeal)ˣ`. -/
def lenstraPrimeSet (W : Subgroup Kˣ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0, (resSubgroupHom 𝔭 W hW).range.index ∣ 1}

/-- Explicit set-builder definition of `lenstraPrimeSet`. -/
theorem lenstraPrimeSet_def (W : Subgroup Kˣ) :
    lenstraPrimeSet W =
      {𝔭 | ∃ hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0, (resSubgroupHom 𝔭 W hW).range.index ∣ 1} := by
  rw [lenstraPrimeSet]

/-- Membership characterization for `lenstraPrimeSet`. -/
@[simp, grind =]
theorem mem_lenstraPrimeSet_iff {W : Subgroup Kˣ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ lenstraPrimeSet W ↔
      ∃ hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0, (resSubgroupHom 𝔭 W hW).range.index ∣ 1 := by
  rw [lenstraPrimeSet_def]
  rfl

/-- Characterization of `lenstraPrimeSet` via `(resSubgroupHom 𝔭 W hW).range = ⊤`. -/
theorem mem_lenstraPrimeSet_iff_range_eq_top {W : Subgroup Kˣ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ lenstraPrimeSet W ↔
      ∃ hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0, (resSubgroupHom 𝔭 W hW).range = ⊤ := by
  simp_rw [mem_lenstraPrimeSet_iff, Nat.dvd_one, Subgroup.index_eq_one]

/-- Characterization of `lenstraPrimeSet` via surjectivity of `resSubgroupHom 𝔭 W hW`. -/
theorem mem_lenstraPrimeSet_iff_surjective {W : Subgroup Kˣ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ lenstraPrimeSet W ↔
      ∃ hW : ∀ w ∈ W, ord 𝔭 (w : K) = 0, Function.Surjective (resSubgroupHom 𝔭 W hW) := by
  simp_rw [mem_lenstraPrimeSet_iff_range_eq_top, MonoidHom.range_eq_top]

private theorem finite_heightOneSpectrum_mem_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | x ∈ 𝔭.asIdeal}.Finite := by
  refine Set.Finite.of_finite_image ?_ HeightOneSpectrum.asIdeal_injective.injOn
  refine (Ring.HasFiniteQuotients.finite_setOfPred_mem x hx).subset ?_
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  exact h𝔭

private theorem range_sq_ne_top_of_two_notMem {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h2 : (2 : 𝓞 K) ∉ 𝔭.asIdeal) :
    (powMonoidHom 2 : (𝓞 K ⧸ 𝔭.asIdeal)ˣ →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ).range ≠ ⊤ := by
  let _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  rw [ne_eq, MonoidHom.range_eq_top, ← Finite.injective_iff_surjective]
  intro hinj
  have hsq : powMonoidHom 2 (-1 : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) =
      powMonoidHom 2 (1 : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) := by
    ext; simp [powMonoidHom]
  have hneg_eq : ((-1 : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) : 𝓞 K ⧸ 𝔭.asIdeal) = 1 :=
    congrArg Units.val (hinj hsq)
  rw [Units.val_neg, Units.val_one] at hneg_eq
  have h2_zero : Ideal.Quotient.mk 𝔭.asIdeal (2 : 𝓞 K) = 0 := by
    change (2 : 𝓞 K ⧸ 𝔭.asIdeal) = 0
    linear_combination -hneg_eq
  exact h2 (Ideal.Quotient.eq_zero_iff_mem.mp h2_zero)

/-- **Lenstra's density bound for finitely generated multiplicative subgroups**: for any number
field `K` and any finitely generated subgroup `W : Subgroup Kˣ`, the set `lenstraPrimeSet W` of
height-one primes at which `W` maps onto `(𝓞 K ⧸ 𝔭.asIdeal)ˣ` has upper Dirichlet density strictly
less than `1`. -/
theorem upperDirichletDensity_lenstraPrimeSet_lt_one {W : Subgroup Kˣ} (hW_fg : W.FG) :
    upperDirichletDensity (lenstraPrimeSet W) < 1 := by
  classical
  have _ : Group.FG W := (Group.fg_iff_subgroup_fg W).mpr hW_fg
  obtain ⟨G, hG_closure⟩ := Group.exists_of_isMulFG W
  have hfrac : ∀ g : W, ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ ((g : Kˣ) : K) = (a : K) / (b : K) := by
    intro g
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) ((g : Kˣ) : K)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
    have hmul : ((g : Kˣ) : K) * (b : K) = (a : K) := hab
    have ha0 : a ≠ 0 := fun h0 =>
      mul_ne_zero g.1.ne_zero hbK (hmul.trans (by simp [h0]))
    exact ⟨a, b, ha0, hb0, (eq_div_iff hbK).mpr hmul⟩
  choose a b ha_ne hb_ne hdiv using hfrac
  let c : W → 𝓞 K := fun g => a g * b g
  have hg_eq_sq : ∀ g : W, ((g : Kˣ) : K) = (c g : K) / (b g : K) ^ 2 := by
    intro g
    have hbK : (b g : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hb_ne g)
    rw [hdiv g]
    change (a g : K) / (b g : K) = ((a g : K) * (b g : K)) / (b g : K) ^ 2
    field_simp [hbK]
  let P : K[X] := ∏ g ∈ G, (X ^ 2 - C (c g : K))
  let L := Polynomial.SplittingField P
  let _ : NumberField L := NumberField.of_module_finite K L
  let _ : IsGalois K L := ⟨⟩
  have hP_monic : P.Monic :=
    monic_prod_of_monic G (fun g => X ^ 2 - C (c g : K)) fun g _ =>
      monic_X_pow_sub_C (c g : K) (by decide)
  have hroot_OL : ∀ g ∈ G, ∃ β : 𝓞 L, β ^ 2 = algebraMap (𝓞 K) (𝓞 L) (c g) := by
    intro g hg
    have hdvdP : X ^ 2 - C (c g : K) ∣ P :=
      Finset.dvd_prod_of_mem (fun x : W => X ^ 2 - C (c x : K)) hg
    have hmap_ne : P.map (algebraMap K L) ≠ 0 := (hP_monic.map (algebraMap K L)).ne_zero
    have hsplits_factor : ((X ^ 2 - C (c g : K)).map (algebraMap K L)).Splits :=
      (Polynomial.SplittingField.splits P).of_dvd hmap_ne (Polynomial.map_dvd _ hdvdP)
    have hmap_eq : (X ^ 2 - C (c g : K)).map (algebraMap K L) =
        X ^ 2 - C (algebraMap K L (c g : K)) := by simp
    rw [hmap_eq] at hsplits_factor
    have hdeg : (X ^ 2 - C (algebraMap K L (c g : K))).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (by decide : 0 < 2)]
      decide
    obtain ⟨α, hα_eval⟩ := hsplits_factor.exists_eval_eq_zero hdeg
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα_eval
    have hα_int_OK : IsIntegral (𝓞 K) α := by
      refine ⟨X ^ 2 - C (c g), monic_X_pow_sub_C (c g) (by decide), ?_⟩
      simp [hα_eval, ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
    have hα_int_Z : IsIntegral ℤ α := Algebra.IsIntegral.isIntegral (R := ℤ) (A := 𝓞 K) |> fun _ =>
      isIntegral_trans (A := 𝓞 K) α hα_int_OK
    let β : 𝓞 L := ⟨α, hα_int_Z⟩
    refine ⟨β, RingOfIntegers.ext ?_⟩
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
    change α ^ 2 = algebraMap (𝓞 K) L (c g)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact hα_eval
  let Bad : Set (HeightOneSpectrum (𝓞 K)) :=
    {𝔭 | (2 : 𝓞 K) ∈ 𝔭.asIdeal} ∪
      ⋃ g ∈ G, ({𝔭 | a g ∈ 𝔭.asIdeal} ∪ {𝔭 | b g ∈ 𝔭.asIdeal})
  have hBad_fin : Bad.Finite := by
    refine (finite_heightOneSpectrum_mem_of_ne_zero (two_ne_zero : (2 : 𝓞 K) ≠ 0)).union ?_
    exact G.finite_toSet.biUnion fun g _ =>
      (finite_heightOneSpectrum_mem_of_ne_zero (ha_ne g)).union
        (finite_heightOneSpectrum_mem_of_ne_zero (hb_ne g))
  let T : Set (HeightOneSpectrum (𝓞 K)) := NumberField.Chebotarev.frobeniusPrimeSet K L 1 \ Bad
  have hdisj : Disjoint (lenstraPrimeSet W) T := by
    rw [Set.disjoint_left]
    intro 𝔭 h𝔭_len ⟨h𝔭_frob, h𝔭_notBad⟩
    obtain ⟨hW, hrange_top⟩ := mem_lenstraPrimeSet_iff_range_eq_top.mp h𝔭_len
    have h2_notMem : (2 : 𝓞 K) ∉ 𝔭.asIdeal := fun h2 => h𝔭_notBad (Or.inl h2)
    have ha_notMem : ∀ g ∈ G, a g ∉ 𝔭.asIdeal := fun g hg hmem =>
      h𝔭_notBad (Or.inr (Set.mem_biUnion hg (Or.inl hmem)))
    have hb_notMem : ∀ g ∈ G, b g ∉ 𝔭.asIdeal := fun g hg hmem =>
      h𝔭_notBad (Or.inr (Set.mem_biUnion hg (Or.inr hmem)))
    have hsplit : (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank (𝓞 K) (𝓞 L) := by
      rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
      exact NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp
        h𝔭_frob
    obtain ⟨⟨Q, hQ_prime, hQ_over⟩⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 L)))
    let _ := hQ_prime
    let _ := hQ_over
    let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
    have hbij : Function.Bijective (algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 L ⧸ Q)) :=
      Ideal.bijective_algebraMap_quotient_of_ncard_primesOver_eq_finrank 𝔭.asIdeal Q hsplit
    let e_res : (𝓞 K ⧸ 𝔭.asIdeal) ≃+* (𝓞 L ⧸ Q) := RingEquiv.ofBijective _ hbij
    let sqSub : Subgroup (𝓞 K ⧸ 𝔭.asIdeal)ˣ := (powMonoidHom 2).range
    let H : Subgroup W := sqSub.comap (resSubgroupHom 𝔭 W hW)
    have hG_sub : (G : Set W) ⊆ (H : Set W) := by
      intro g hgG
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      obtain ⟨β, hβ⟩ := hroot_OL g hgG
      have hmk_c_sq : Ideal.Quotient.mk 𝔭.asIdeal (c g) =
          (e_res.symm (Ideal.Quotient.mk Q β)) ^ 2 := by
        apply e_res.injective
        rw [map_pow, e_res.apply_symm_apply]
        change algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 L ⧸ Q)
          (algebraMap (𝓞 K) (𝓞 K ⧸ 𝔭.asIdeal) (c g)) = _
        rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 L ⧸ Q),
          IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) (𝓞 L ⧸ Q),
          Ideal.Quotient.algebraMap_eq, ← hβ, map_pow]
      have hc_notMem : c g ∉ 𝔭.asIdeal :=
        𝔭.isPrime.mul_notMem (ha_notMem g hgG) (hb_notMem g hgG)
      have hb2_notMem : (b g) ^ 2 ∉ 𝔭.asIdeal :=
        pow_two (b g) ▸ 𝔭.isPrime.mul_notMem (hb_notMem g hgG) (hb_notMem g hgG)
      have hdiv_g : ((g : Kˣ) : K) = (c g : K) / (((b g) ^ 2 : 𝓞 K) : K) := by
        simpa using hg_eq_sq g
      have hrel := resSubgroupHom_coe_mul_mk_of_eq_div 𝔭 W hW g hb2_notMem hdiv_g
      rw [map_pow] at hrel
      have hroot_ne : e_res.symm (Ideal.Quotient.mk Q β) ≠ 0 := by
        intro h0
        apply Ideal.Quotient.eq_zero_iff_mem.not.mpr hc_notMem
        rw [hmk_c_sq, h0, sq, mul_zero]
      have hb_mk_ne : Ideal.Quotient.mk 𝔭.asIdeal (b g) ≠ 0 :=
        Ideal.Quotient.eq_zero_iff_mem.not.mpr (hb_notMem g hgG)
      let u_root : (𝓞 K ⧸ 𝔭.asIdeal)ˣ := Units.mk0 _ hroot_ne
      let u_b : (𝓞 K ⧸ 𝔭.asIdeal)ˣ := Units.mk0 _ hb_mk_ne
      have hub2_ne : (Ideal.Quotient.mk 𝔭.asIdeal (b g)) ^ 2 ≠ 0 := pow_ne_zero 2 hb_mk_ne
      refine ⟨u_root * u_b⁻¹, ?_⟩
      ext
      simp only [u_root, u_b, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_pow, inv_pow]
      rw [← hmk_c_sq, ← hrel, mul_inv_cancel_right₀ hub2_ne]
    have hH_top : (⊤ : Subgroup W) ≤ H := by
      rw [← hG_closure, Subgroup.closure_le]
      exact hG_sub
    have hrange_le : (resSubgroupHom 𝔭 W hW).range ≤ sqSub := by
      rintro _ ⟨w, rfl⟩
      exact hH_top (Subgroup.mem_top w)
    rw [hrange_top, top_le_iff] at hrange_le
    exact range_sq_ne_top_of_two_notMem h2_notMem hrange_le
  have hT_symm : (T ∆ NumberField.Chebotarev.frobeniusPrimeSet K L 1).Finite := by
    refine hBad_fin.subset fun 𝔭 h𝔭 => ?_
    by_contra hnot
    simp only [T, Set.mem_symmDiff, Set.mem_sdiff, hnot, not_false_eq_true, and_true,
      and_not_self, or_self] at h𝔭
  have hT_dens : T.HasDirichletDensity (1 / (Module.finrank K L : ℝ)) :=
    (NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one K L).of_finite_symmDiff
      hT_symm
  have hTc_dens : Tᶜ.HasDirichletDensity (1 - 1 / (Module.finrank K L : ℝ)) := hT_dens.compl
  have hle : upperDirichletDensity (lenstraPrimeSet W) ≤ 1 - 1 / (Module.finrank K L : ℝ) :=
    (upperDirichletDensity_mono hdisj.subset_compl_right).trans
      (upperDirichletDensity_of_hasDirichletDensity hTc_dens).le
  have hpos : (0 : ℝ) < 1 / (Module.finrank K L : ℝ) := by
    have : 0 < Module.finrank K L := Module.finrank_pos
    positivity
  linarith

end LenstraDensityBound

section DistinctnessCharacterization

variable {K : Type*} [Field K] [NumberField K]

/-! ### Non-unit linear progressions and divisibility-addition characterization of `≠ 0` -/

/-- For any number field `K` and any finite set `S` of height-one primes of `𝓞 K`, there exist a
rational prime `p : ℕ` and an integer `0 < b < p` such that
`(p : S.integer K) * x + (b : S.integer K)` is never a unit of `S.integer K` as `x` ranges over
`S.integer K`. -/
theorem exists_prime_and_offset_not_isUnit_sInteger {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧
      ∀ x : S.integer K, ¬ IsUnit ((p : S.integer K) * x + (b : S.integer K)) := by
  let _ : Finite S := hS_fin.to_subtype
  have hW_fg : (S.unit K).FG := (Group.fg_iff_subgroup_fg (S.unit K)).mp inferInstance
  have hlenstra_lt : upperDirichletDensity (lenstraPrimeSet (S.unit K)) < 1 :=
    upperDirichletDensity_lenstraPrimeSet_lt_one hW_fg
  let U : Set (HeightOneSpectrum (𝓞 K)) := unramifiedDegOnePrimes K \ S
  have hU_symm : (U ∆ unramifiedDegOnePrimes K).Finite := by
    refine hS_fin.subset fun 𝔭 h𝔭 => ?_
    by_contra hnot
    simp only [U, Set.mem_symmDiff, Set.mem_sdiff, hnot, not_false_eq_true, and_true,
      and_not_self, or_self] at h𝔭
  have hU_upper : upperDirichletDensity U = 1 := by
    rw [upperDirichletDensity_eq_of_finite_symmDiff hU_symm,
      upperDirichletDensity_unramifiedDegOnePrimes]
  have hdiff_ne : (U \ lenstraPrimeSet (S.unit K)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hsub : U ⊆ lenstraPrimeSet (S.unit K) := Set.sdiff_eq_empty.mp hemp
    have hle := upperDirichletDensity_mono hsub
    rw [hU_upper] at hle
    linarith
  obtain ⟨𝔭, ⟨h𝔭_unram, h𝔭_notS⟩, h𝔭_notLen⟩ := hdiff_ne
  have hW_ord : ∀ w ∈ S.unit K, ord 𝔭 (w : K) = 0 :=
    fun w hw => (mem_sUnit_iff_ord_eq_zero S w).mp hw 𝔭 h𝔭_notS
  have hnot_surj : ¬ Function.Surjective (resSubgroupHom 𝔭 (S.unit K) hW_ord) :=
    fun hsurj => h𝔭_notLen (mem_lenstraPrimeSet_iff_surjective.mpr ⟨hW_ord, hsurj⟩)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : (𝓞 K ⧸ 𝔭.asIdeal)ˣ,
      u₀ ∉ (resSubgroupHom 𝔭 (S.unit K) hW_ord).range := by
    by_contra! hall
    exact hnot_surj fun u => hall u
  obtain ⟨b, hb0, hbp, hb_mk⟩ :=
    exists_pos_lt_natCast_eq_unit_of_mem_unramifiedDegOnePrimes h𝔭_unram u₀
  let p := TauCeti.rationalPrimeBelow 𝔭
  refine ⟨p, b, TauCeti.prime_rationalPrimeBelow 𝔭, hb0, hbp, ?_⟩
  intro x hx_unit
  let v : (S.integer K)ˣ := hx_unit.unit
  let w : S.unit K := (Set.unitEquivUnitsInteger S K).symm v
  have hw_coe : (((w : S.unit K) : Kˣ) : K) = (p : K) * (x : K) + (b : K) := by
    change ((v : S.integer K) : K) = (p : K) * (x : K) + (b : K)
    have hv_eq : (v : S.integer K) = (p : S.integer K) * x + (b : S.integer K) := rfl
    simpa using congrArg Subtype.val hv_eq
  have hx_val : (x : K) ∈ 𝔭.valuationSubringAtPrime K := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
    exact x.property 𝔭 h𝔭_notS
  let xA : 𝔭.valuationSubringAtPrime K := ⟨(x : K), hx_val⟩
  let wA : 𝔭.valuationSubringAtPrime K :=
    ⟨(((w : S.unit K) : Kˣ) : K),
      mem_valuationSubringAtPrime_of_ord_nonneg 𝔭 (Or.inr (hW_ord w.1 w.2).ge)⟩
  have hwA_eq : wA =
      algebraMap (𝓞 K) (𝔭.valuationSubringAtPrime K) (p : 𝓞 K) * xA +
        algebraMap (𝓞 K) (𝔭.valuationSubringAtPrime K) (b : 𝓞 K) := by
    apply Subtype.ext
    simpa using hw_coe
  have hp_mem : (p : 𝓞 K) ∈ 𝔭.asIdeal := by
    change (TauCeti.rationalPrimeBelow 𝔭 : 𝓞 K) ∈ 𝔭.asIdeal
    rw [TauCeti.rationalPrimeBelow_def]
    exact Int.absNorm_under_mem 𝔭.asIdeal
  have hp_mk : Ideal.Quotient.mk 𝔭.asIdeal (p : 𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
  have hres_eq : resSubgroupHom 𝔭 (S.unit K) hW_ord w = u₀ := by
    ext
    rw [resSubgroupHom_val_eq_localResRingHom]
    change localResRingHom 𝔭 wA = (u₀ : 𝓞 K ⧸ 𝔭.asIdeal)
    rw [hwA_eq, map_add, map_mul, localResRingHom_algebraMap, localResRingHom_algebraMap,
      hp_mk, zero_mul, zero_add, hb_mk]
  exact hu₀ ⟨w, hres_eq⟩

/-- **Algebraic characterization of `y ≠ 0` in `S.integer K`**: given a rational prime `p` and
offset `0 < b < p` such that `(p : S.integer K) * x + (b : S.integer K)` is never a unit in
`S.integer K`, an `S`-integer `y` is nonzero if and only if there exist `A, B, x : S.integer K`
satisfying `y ∣ A`, `((p : S.integer K) * x + (b : S.integer K)) ∣ B`, and `A + B = 1`. -/
theorem ne_zero_iff_exists_dvd_add_eq_one {S : Set (HeightOneSpectrum (𝓞 K))}
    {p b : ℕ} (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hnotUnit : ∀ x : S.integer K, ¬ IsUnit ((p : S.integer K) * x + (b : S.integer K)))
    (y : S.integer K) :
    y ≠ 0 ↔ ∃ A B x : S.integer K,
      y ∣ A ∧ ((p : S.integer K) * x + (b : S.integer K)) ∣ B ∧ A + B = 1 := by
  constructor
  · intro hy
    obtain ⟨⟨y₀, ⟨d, hd⟩⟩, hdy⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (y : K)
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    have hyK : (y : K) ≠ 0 := Subtype.coe_ne_coe.mpr hy
    have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
    have hy₀ : y₀ ≠ 0 := fun h0 =>
      mul_ne_zero hyK hdK (hdy.trans (by simp [h0]))
    have hy₀_eq : algebraMap (𝓞 K) (S.integer K) y₀ =
        y * algebraMap (𝓞 K) (S.integer K) d :=
      Subtype.ext hdy.symm
    let I : Ideal (𝓞 K) := Ideal.span {y₀}
    have hI_ne : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hy₀
    have hunder_ne : Ideal.under ℤ I ≠ ⊥ := Ideal.under_ne_bot (A := ℤ) hI_ne
    let m₀ : ℕ := Ideal.absNorm (Ideal.under ℤ I)
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hunder_ne)
    have hy₀_dvd_m₀ : y₀ ∣ (m₀ : 𝓞 K) :=
      Ideal.mem_span_singleton.mp (Int.absNorm_under_mem I)
    obtain ⟨c₀, hc₀⟩ := hy₀_dvd_m₀
    have hcop_bp : b.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact fun hdvd => (Nat.le_of_dvd hb0 hdvd).not_gt hbp
    obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max m₀ p) hp.ne_zero hcop_bp
    have hq_gt_m₀ : m₀ < q := (le_max_left m₀ p).trans_lt hq_gt
    have hq_mod_eq : q % p = b := by
      calc q % p = b % p := hq_mod
        _ = b := Nat.mod_eq_of_lt hbp
    have hq_decomp : p * (q / p) + b = q := by
      have hdiv := Nat.div_add_mod q p
      rw [hq_mod_eq] at hdiv
      exact hdiv
    have hcop_mq : IsCoprime (m₀ : ℤ) (q : ℤ) := by
      rw [Nat.isCoprime_iff_coprime, Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
      exact fun hdvd => (Nat.le_of_dvd hm₀_pos hdvd).not_gt hq_gt_m₀
    obtain ⟨u, v, huv⟩ := hcop_mq
    let x : S.integer K := ((q / p : ℕ) : S.integer K)
    let A : S.integer K := (u : S.integer K) * (m₀ : S.integer K)
    let B : S.integer K := (v : S.integer K) * (q : S.integer K)
    refine ⟨A, B, x, ?_, ?_, ?_⟩
    · have hm₀_S : (m₀ : S.integer K) =
          y * (algebraMap (𝓞 K) (S.integer K) d * algebraMap (𝓞 K) (S.integer K) c₀) := by
        calc (m₀ : S.integer K) = algebraMap (𝓞 K) (S.integer K) (m₀ : 𝓞 K) := by simp
          _ = algebraMap (𝓞 K) (S.integer K) (y₀ * c₀) := by rw [hc₀]
          _ = algebraMap (𝓞 K) (S.integer K) y₀ * algebraMap (𝓞 K) (S.integer K) c₀ := map_mul _ _ _
          _ = y * (algebraMap (𝓞 K) (S.integer K) d * algebraMap (𝓞 K) (S.integer K) c₀) := by
            rw [hy₀_eq, mul_assoc]
      exact dvd_mul_of_dvd_right ⟨_, hm₀_S⟩ (u : S.integer K)
    · have hq_S : (p : S.integer K) * x + (b : S.integer K) = (q : S.integer K) := by
        simpa [x] using congrArg (Nat.cast (R := S.integer K)) hq_decomp
      rw [hq_S]
      exact dvd_mul_left (q : S.integer K) (v : S.integer K)
    · have hcast := congrArg (Int.cast (R := S.integer K)) huv
      simpa [A, B] using hcast
  · rintro ⟨A, B, x, hyA, hxB, hAB⟩ rfl
    obtain rfl : A = 0 := zero_dvd_iff.mp hyA
    rw [zero_add] at hAB
    subst hAB
    exact hnotUnit x (isUnit_of_dvd_one hxB)

/-- Binary distinctness characterization `y₁ ≠ y₂` in `S.integer K` from a non-unit progression
`p * x + b`. -/
theorem ne_iff_exists_dvd_add_eq_one {S : Set (HeightOneSpectrum (𝓞 K))}
    {p b : ℕ} (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hnotUnit : ∀ x : S.integer K, ¬ IsUnit ((p : S.integer K) * x + (b : S.integer K)))
    (y₁ y₂ : S.integer K) :
    y₁ ≠ y₂ ↔ ∃ A B x : S.integer K,
      (y₁ - y₂) ∣ A ∧ ((p : S.integer K) * x + (b : S.integer K)) ∣ B ∧ A + B = 1 := by
  rw [← sub_ne_zero]
  exact ne_zero_iff_exists_dvd_add_eq_one hp hb0 hbp hnotUnit (y₁ - y₂)

/-- Combined existence of fixed progression parameters `(p, b)` uniformly characterizing `y ≠ 0`
across all `y : S.integer K` for any finite set `S` of height-one primes of `𝓞 K`. -/
theorem exists_prime_offset_ne_zero_iff {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧
      ∀ y : S.integer K,
        (y ≠ 0 ↔ ∃ A B x : S.integer K,
          y ∣ A ∧ ((p : S.integer K) * x + (b : S.integer K)) ∣ B ∧ A + B = 1) := by
  obtain ⟨p, b, hp, hb0, hbp, hnotUnit⟩ := exists_prime_and_offset_not_isUnit_sInteger hS_fin
  exact ⟨p, b, hp, hb0, hbp, ne_zero_iff_exists_dvd_add_eq_one hp hb0 hbp hnotUnit⟩

/-- Combined existence of fixed progression parameters `(p, b)` uniformly characterizing `y₁ ≠ y₂`
across all `y₁, y₂ : S.integer K` for any finite set `S` of height-one primes of `𝓞 K`. -/
theorem exists_prime_offset_ne_iff {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧
      ∀ y₁ y₂ : S.integer K,
        (y₁ ≠ y₂ ↔ ∃ A B x : S.integer K,
          (y₁ - y₂) ∣ A ∧ ((p : S.integer K) * x + (b : S.integer K)) ∣ B ∧ A + B = 1) := by
  obtain ⟨p, b, hp, hb0, hbp, hnotUnit⟩ := exists_prime_and_offset_not_isUnit_sInteger hS_fin
  exact ⟨p, b, hp, hb0, hbp, ne_iff_exists_dvd_add_eq_one hp hb0 hbp hnotUnit⟩

end DistinctnessCharacterization

end Papers.arxiv_2510_15758

end
