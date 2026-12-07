module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Angelini, Ursula Molter, "Two-Scale
   Frostman Measures", arXiv:2511.04302, https://arxiv.org/abs/2511.04302. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.ChoksiContent
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.IntermediateDimension.Basic
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.LowerDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Definitions for Two-Scale Frostman Measures (`arXiv:2511.04302`)

This module formalizes the core definitions of Nicolás Angelini and Úrsula Molter,
*Two-Scale Frostman Measures* (`arXiv:2511.04302v2`), inside `namespace Papers.arxiv_2511_04302`
on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin d)`:

1. **Classical dyadic partition `𝒟_n` of `ℝ^d`** (Section 2, line 135):
   - `dyadicCoord`: level-`n` dyadic coordinate tuple `⌊x_i / 2^{-n}⌋` in `Fin d → ℤ`
     (bridged to `TauCeti.dyadicIndex (-(n : ℤ))`).
   - `dyadicCubeSet`: the half-open dyadic cube `∏_{i=1}^d [m_i 2^{-n}, (m_i + 1) 2^{-n})` in
     `EuclideanSpace ℝ (Fin d)` (bridged to `TauCeti.dyadicCube (-(n : ℤ))`).
   - `dyadicAncestor`: the `i`-th ancestor index `Q^{*_i} ∈ 𝒟_{n-i}` obtained by floor division
     by `2^i` (Section 3, line 239).
   - `activeDyadicCubes`: finite set of level-`n` dyadic cubes intersecting a bounded set `E`.
2. **Intermediate dimension covers and intermediate dimensions** (Definition 2.1, lines 154–167;
   paired with canonical `Metric.lowerIntermediateDim` and `Metric.upperIntermediateDim` from
   `PaperLib.Topology.MetricSpace.IntermediateDimension.Basic`):
   - `lowerDiamBound`: scale lower bound `δ^{1/θ}` for `θ > 0` (and `0` at `θ = 0` to avoid
     division-by-zero totalization).
   - `IsIntermediateCover`: countable admissible cover `{U_i}_{i ∈ I}` of `F` by bounded sets
     with `δ^{1/θ} ≤ |U_i| ≤ δ`, and `coverDiamSum` (`∑' i, |U_i|^s`).
   - `lowerIntermediateDimSet`, `lowerIntermediateDim` (`\underline{\dim}_\theta F`),
     `upperIntermediateDimSet`, and `upperIntermediateDim` (`\overline{\dim}_\theta F`).
3. **Dyadic branching number `\mathcal{N}_n(E)` and dyadic dimension `\mathcal{D}(E)`**
   (Definition 3.1, lines 197–203):
   - `dyadicChildren`: the `2^d` level-`(n+1)` dyadic subcubes of a level-`n` cube `Q`.
   - `activeChildCount`: number `#\{Q' ∈ 𝒟_{n+1} : Q' ∩ (E ∩ Q) ≠ ∅\}` of active children of `Q`.
   - `dyadicMinBranching` (`\mathcal{N}_n(E)`) and `dyadicDim` (`\mathcal{D}(E)`).
4. **Frostman measure predicates and Question 3.1** (Sections 1 & 3, lines 79–128, 208–214,
   404–407):
   - `IsClassicalFrostmanMeasure` (Eq. (1), line 81).
   - `IsIntermediateFrostmanMeasure` (Proposition 1.1, lines 96–105).
   - `twoScaleFrostmanBound` and `IsTwoScaleFrostmanMeasure` (`(\delta, s, t)`-Frostman measure,
     Eqs. (3) and (4), lines 117–128, 210).
   - `TwoScaleLowerDimQuestion` and `TwoScaleHausdorffDimQuestion` (Question 3.1, lines 404–407).

## Main declarations

- `Papers.arxiv_2511_04302.dyadicCoord`, `Papers.arxiv_2511_04302.dyadicCubeSet`,
  `Papers.arxiv_2511_04302.dyadicAncestor`, `Papers.arxiv_2511_04302.activeDyadicCubes`
- `Papers.arxiv_2511_04302.IsIntermediateCover`,
  `Papers.arxiv_2511_04302.coverDiamSum`,
  `Papers.arxiv_2511_04302.lowerIntermediateDim`,
  `Papers.arxiv_2511_04302.upperIntermediateDim`
- `Papers.arxiv_2511_04302.activeChildCount`,
  `Papers.arxiv_2511_04302.dyadicMinBranching`,
  `Papers.arxiv_2511_04302.dyadicDim`
- `Papers.arxiv_2511_04302.IsClassicalFrostmanMeasure`,
  `Papers.arxiv_2511_04302.IsIntermediateFrostmanMeasure`,
  `Papers.arxiv_2511_04302.twoScaleFrostmanBound`,
  `Papers.arxiv_2511_04302.IsTwoScaleFrostmanMeasure`
- `Papers.arxiv_2511_04302.TwoScaleLowerDimQuestion`,
  `Papers.arxiv_2511_04302.TwoScaleHausdorffDimQuestion`
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04302

/-! ### Section 2: Classical Dyadic Partition `\mathcal{D}_n` of `ℝ^d` -/

/-- The level-`n` dyadic coordinate tuple `m ∈ ℤ^d` of a point `x ∈ ℝ^d`, defined via
`TauCeti.dyadicIndex (-(n : ℤ)) x.ofLp`, i.e., `m_i = ⌊x_i / 2^{-n}⌋`. -/
noncomputable def dyadicCoord {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  TauCeti.dyadicIndex (-(n : ℤ)) x.ofLp

/-- Unfolding lemma for `dyadicCoord`. -/
theorem dyadicCoord_def {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicCoord n x = TauCeti.dyadicIndex (-(n : ℤ)) x.ofLp := by
  rfl

/-- Evaluation of `dyadicCoord` at coordinate `i`. -/
@[simp]
theorem dyadicCoord_apply {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dyadicCoord n x i = ⌊x i / (2 : ℝ) ^ (-(n : ℤ))⌋ := by
  rw [dyadicCoord_def, TauCeti.dyadicIndex_apply]

/-- The half-open level-`n` dyadic cube `Q(n, m) = ∏_{i=1}^d [m_i 2^{-n}, (m_i + 1) 2^{-n})` in
`EuclideanSpace ℝ (Fin d)`, defined as the preimage of `TauCeti.dyadicCube (-(n : ℤ)) m` under
`WithLp.ofLp`. -/
def dyadicCubeSet {d : ℕ} (n : ℕ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' TauCeti.dyadicCube (-(n : ℤ)) m

/-- Unfolding lemma for `dyadicCubeSet`. -/
theorem dyadicCubeSet_def {d : ℕ} (n : ℕ) (m : Fin d → ℤ) :
    dyadicCubeSet n m = WithLp.ofLp ⁻¹' TauCeti.dyadicCube (-(n : ℤ)) m := by
  rfl

/-- Membership in `dyadicCubeSet n m` is equivalent to `dyadicCoord n x = m`. -/
@[simp]
theorem mem_dyadicCubeSet_iff {d : ℕ} {n : ℕ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicCubeSet n m ↔ dyadicCoord n x = m := by
  rw [dyadicCubeSet_def, mem_preimage, TauCeti.mem_dyadicCube, dyadicCoord_def]

/-- Every point `x ∈ ℝ^d` belongs to its own level-`n` dyadic cube
`dyadicCubeSet n (dyadicCoord n x)`. -/
theorem mem_dyadicCubeSet_dyadicCoord {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dyadicCubeSet n (dyadicCoord n x) := by
  rw [mem_dyadicCubeSet_iff]

/-- Coordinatewise interval characterization of `dyadicCubeSet n m`. -/
theorem mem_dyadicCubeSet_iff_Ico {d : ℕ} {n : ℕ} {m : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicCubeSet n m ↔
      ∀ i : Fin d, x i ∈ Ico ((m i : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((m i : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) := by
  rw [dyadicCubeSet_def, mem_preimage, TauCeti.dyadicCube_eq_pi, mem_univ_pi]

/-- Every dyadic cube `dyadicCubeSet n m` is Borel measurable. -/
theorem measurableSet_dyadicCubeSet {d : ℕ} (n : ℕ) (m : Fin d → ℤ) :
    MeasurableSet (dyadicCubeSet n m) := by
  have heq : dyadicCubeSet n m =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ico ((m i : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) := by
    ext x
    rw [mem_dyadicCubeSet_iff_Ico, mem_iInter]
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

/-- Every dyadic cube `dyadicCubeSet n m` is nonempty (containing its lower corner `m 2^{-n}`). -/
theorem dyadicCubeSet_nonempty {d : ℕ} (n : ℕ) (m : Fin d → ℤ) :
    (dyadicCubeSet n m).Nonempty := by
  obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty (-(n : ℤ)) m
  exact ⟨WithLp.toLp 2 y, hy⟩

/-- Two level-`n` dyadic cubes are disjoint if and only if their index tuples differ. -/
@[simp]
theorem disjoint_dyadicCubeSet_iff {d : ℕ} {n : ℕ} {m m' : Fin d → ℤ} :
    Disjoint (dyadicCubeSet n m) (dyadicCubeSet n m') ↔ m ≠ m' := by
  refine ⟨fun h hm ↦ ?_, fun h ↦ Set.disjoint_left.mpr fun x hx hx' ↦ ?_⟩
  · subst hm
    exact (dyadicCubeSet_nonempty n m).ne_empty (disjoint_self.mp h)
  · rw [mem_dyadicCubeSet_iff] at hx hx'
    exact h (hx.symm.trans hx')

/-- The `i`-th ancestor index `Q^{*_i} ∈ 𝒟_{n-i}` of a dyadic cube index `m ∈ ℤ^d`, obtained by
coordinatewise integer floor division by `2^i` (Section 3, line 239). -/
def dyadicAncestor {d : ℕ} (i : ℕ) (m : Fin d → ℤ) : Fin d → ℤ :=
  fun r ↦ m r / (2 : ℤ) ^ i

/-- Unfolding lemma for `dyadicAncestor`. -/
theorem dyadicAncestor_def {d : ℕ} (i : ℕ) (m : Fin d → ℤ) :
    dyadicAncestor i m = fun r ↦ m r / (2 : ℤ) ^ i := by
  rfl

/-- Evaluation of `dyadicAncestor` at coordinate `r`. -/
@[simp]
theorem dyadicAncestor_apply {d : ℕ} (i : ℕ) (m : Fin d → ℤ) (r : Fin d) :
    dyadicAncestor i m r = m r / (2 : ℤ) ^ i := by
  rfl

/-- The `0`-th ancestor of `m` is `m` itself (`Q^{*_0} = Q`, line 239). -/
@[simp]
theorem dyadicAncestor_zero {d : ℕ} (m : Fin d → ℤ) :
    dyadicAncestor 0 m = m := by
  ext r
  simp [dyadicAncestor]

/-- Composition of `dyadicAncestor`: `(Q^{*_i})^{*_j} = Q^{*_{i+j}}`. -/
theorem dyadicAncestor_add {d : ℕ} (i j : ℕ) (m : Fin d → ℤ) :
    dyadicAncestor j (dyadicAncestor i m) = dyadicAncestor (i + j) m := by
  ext r
  simp only [dyadicAncestor_apply, pow_add]
  rw [Int.ediv_ediv_of_nonneg (by positivity)]

/-- The dyadic coordinate at level `n - i` is the `i`-th ancestor of the dyadic coordinate at
level `n` (`i ≤ n`). -/
theorem dyadicCoord_sub {d : ℕ} {n i : ℕ} (hi : i ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicCoord (n - i) x = dyadicAncestor i (dyadicCoord n x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    have hsub : (-((n - (i + 1) : ℕ) : ℤ)) = (-((n - i : ℕ) : ℤ)) + 1 := by omega
    ext r
    change TauCeti.dyadicIndex (-((n - (i + 1) : ℕ) : ℤ)) x.ofLp r = _
    rw [hsub, TauCeti.dyadicIndex_add_one]
    change dyadicCoord (n - i) x r / 2 = _
    rw [ih hi', dyadicAncestor_apply, dyadicAncestor_apply, pow_succ,
      ← Int.ediv_ediv_of_nonneg (by positivity)]

/-- Every level-`n` dyadic cube `Q` is contained in its `i`-th ancestor `Q^{*_i}` at level `n - i`
(`i ≤ n`). -/
theorem dyadicCubeSet_subset_dyadicAncestor {d : ℕ} {n i : ℕ} (hi : i ≤ n) (m : Fin d → ℤ) :
    dyadicCubeSet n m ⊆ dyadicCubeSet (n - i) (dyadicAncestor i m) := by
  intro x hx
  rw [mem_dyadicCubeSet_iff] at hx ⊢
  rw [dyadicCoord_sub hi x, hx]

/-- Nesting dichotomy for `dyadicCubeSet`: if `j ≤ n`, then a level-`n` cube is either contained in
or disjoint from a level-`j` cube. -/
theorem dyadicCubeSet_subset_or_disjoint {d : ℕ} {j n : ℕ} (hjn : j ≤ n)
    (m m' : Fin d → ℤ) :
    dyadicCubeSet n m ⊆ dyadicCubeSet j m' ∨
      Disjoint (dyadicCubeSet n m) (dyadicCubeSet j m') := by
  have hle : (-(n : ℤ)) ≤ (-(j : ℤ)) := by omega
  rcases TauCeti.dyadicCube_subset_or_disjoint hle m m' with hsub | hdisj
  · exact Or.inl (preimage_mono hsub)
  · exact Or.inr (hdisj.preimage _)

/-- For `j ≤ n`, a level-`n` dyadic cube `dyadicCubeSet n m` is contained in `dyadicCubeSet j m'`
if and only if `dyadicAncestor (n - j) m = m'`. -/
theorem dyadicCubeSet_subset_iff_dyadicAncestor_eq {d : ℕ} {j n : ℕ} (hjn : j ≤ n)
    (m m' : Fin d → ℤ) :
    dyadicCubeSet n m ⊆ dyadicCubeSet j m' ↔ dyadicAncestor (n - j) m = m' := by
  have hsub : n - (n - j) = j := Nat.sub_sub_self hjn
  constructor
  · intro h
    obtain ⟨x, hx⟩ := dyadicCubeSet_nonempty n m
    have hx' : x ∈ dyadicCubeSet j m' := h hx
    have hanc : x ∈ dyadicCubeSet j (dyadicAncestor (n - j) m) := by
      simpa [hsub] using dyadicCubeSet_subset_dyadicAncestor (Nat.sub_le n j) m hx
    rw [mem_dyadicCubeSet_iff] at hx' hanc
    exact hanc.symm.trans hx'
  · rintro rfl
    simpa [hsub] using dyadicCubeSet_subset_dyadicAncestor (Nat.sub_le n j) m

/-- The finite set of `2^d` level-`(n+1)` dyadic children indices of a level-`n` dyadic cube index
`m ∈ ℤ^d`. -/
def dyadicChildren {d : ℕ} (m : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (2 * m i) (2 * m i + 1)

/-- Unfolding lemma for `dyadicChildren`. -/
theorem dyadicChildren_def {d : ℕ} (m : Fin d → ℤ) :
    dyadicChildren m = Fintype.piFinset fun i : Fin d ↦ Finset.Icc (2 * m i) (2 * m i + 1) := by
  rfl

/-- Membership in `dyadicChildren m` is equivalent to having parent `dyadicAncestor 1 m' = m`. -/
@[simp]
theorem mem_dyadicChildren_iff {d : ℕ} {m m' : Fin d → ℤ} :
    m' ∈ dyadicChildren m ↔ dyadicAncestor 1 m' = m := by
  simp only [dyadicChildren, Fintype.mem_piFinset, Finset.mem_Icc, funext_iff,
    dyadicAncestor_apply, pow_one]
  refine forall_congr' fun i ↦ ?_
  omega

/-- Every level-`n` dyadic cube has exactly `2^d` dyadic children at level `n + 1`. -/
@[simp]
theorem card_dyadicChildren {d : ℕ} (m : Fin d → ℤ) :
    (dyadicChildren m).card = 2 ^ d := by
  have hcard : ∀ i : Fin d, (Finset.Icc (2 * m i) (2 * m i + 1)).card = 2 := fun i ↦ by
    rw [Int.card_Icc]
    omega
  simp only [dyadicChildren_def, Fintype.card_piFinset, hcard, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The `5^d` level-`n` dyadic cubes within coordinate distance `2` of `dyadicCoord n x`, used to
cover open metric balls `B(x, r)` with `r ≤ 2 ⋅ 2^{-n}` (Section 3, lines 350 and 371). -/
noncomputable def nearbyDyadicCubes {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦
    Finset.Icc (dyadicCoord n x i - 2) (dyadicCoord n x i + 2)

/-- Unfolding lemma for `nearbyDyadicCubes`. -/
theorem nearbyDyadicCubes_def {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    nearbyDyadicCubes n x =
      Fintype.piFinset fun i : Fin d ↦
        Finset.Icc (dyadicCoord n x i - 2) (dyadicCoord n x i + 2) := by
  rfl

/-- Cardinality of `nearbyDyadicCubes n x` is `5^d` (`c_d = 5^d` depending only on `d`). -/
@[simp]
theorem card_nearbyDyadicCubes {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (nearbyDyadicCubes n x).card = 5 ^ d := by
  have hcard : ∀ i : Fin d,
      (Finset.Icc (dyadicCoord n x i - 2) (dyadicCoord n x i + 2)).card = 5 := fun i ↦ by
    rw [Int.card_Icc]
    omega
  simp only [nearbyDyadicCubes_def, Fintype.card_piFinset, hcard, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Any open ball `Metric.ball x r` with `r ≤ 2 ⋅ 2^{-n}` is covered by the `5^d` level-`n` dyadic
cubes in `nearbyDyadicCubes n x` (Section 3, lines 350 and 371). -/
theorem ball_subset_biUnion_nearbyDyadicCubes {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : r ≤ 2 * (2 : ℝ) ^ (-(n : ℤ))) :
    Metric.ball x r ⊆ ⋃ m ∈ nearbyDyadicCubes n x, dyadicCubeSet n m := by
  intro y hy
  rw [Metric.mem_ball] at hy
  refine mem_iUnion₂.mpr ⟨dyadicCoord n y, ?_, mem_dyadicCubeSet_dyadicCoord n y⟩
  rw [nearbyDyadicCubes_def, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hcoord : |y i - x i| < 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
    have h1 : |y i - x i| ≤ ‖y - x‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) i
    rw [← dist_eq_norm] at h1
    linarith
  rw [abs_sub_lt_iff] at hcoord
  have hlo : x i / (2 : ℝ) ^ (-(n : ℤ)) - 2 < y i / (2 : ℝ) ^ (-(n : ℤ)) := by
    have hdiv : (x i - 2 * (2 : ℝ) ^ (-(n : ℤ))) / (2 : ℝ) ^ (-(n : ℤ)) <
        y i / (2 : ℝ) ^ (-(n : ℤ)) :=
      (div_lt_div_iff_of_pos_right hpow).mpr (by linarith [hcoord.2])
    rwa [sub_div, mul_div_cancel_right₀ _ hpow.ne'] at hdiv
  have hhi : y i / (2 : ℝ) ^ (-(n : ℤ)) < x i / (2 : ℝ) ^ (-(n : ℤ)) + 2 := by
    have hdiv : y i / (2 : ℝ) ^ (-(n : ℤ)) <
        (x i + 2 * (2 : ℝ) ^ (-(n : ℤ))) / (2 : ℝ) ^ (-(n : ℤ)) :=
      (div_lt_div_iff_of_pos_right hpow).mpr (by linarith [hcoord.1])
    rwa [add_div, mul_div_cancel_right₀ _ hpow.ne'] at hdiv
  simp only [dyadicCoord_apply]
  constructor
  · have h1 : ⌊x i / (2 : ℝ) ^ (-(n : ℤ))⌋ - 2 =
        ⌊x i / (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℤ)⌋ := by
      rw [Int.floor_sub_intCast]
    rw [h1]
    exact Int.floor_le_floor (by exact_mod_cast hlo.le)
  · have h2 : (y i / (2 : ℝ) ^ (-(n : ℤ))) <
        (⌊x i / (2 : ℝ) ^ (-(n : ℤ))⌋ + 2 + 1 : ℤ) := by
      have hlt : x i / (2 : ℝ) ^ (-(n : ℤ)) < ⌊x i / (2 : ℝ) ^ (-(n : ℤ))⌋ + 1 :=
        Int.lt_floor_add_one _
      push_cast
      linarith
    exact Int.le_of_lt_add_one (Int.floor_lt.mpr h2)

/-- For a bounded set `E ⊆ ℝ^d` and level `n : ℕ`, the set of level-`n` dyadic cube indices whose
cube intersects `E` is finite. -/
theorem finite_activeDyadicCubes_set {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (n : ℕ) :
    {m : Fin d → ℤ | (E ∩ dyadicCubeSet n m).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall 0
  let B : ℤ := ⌈max R 0 / (2 : ℝ) ^ (-(n : ℤ))⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B
  refine box.finite_toSet.subset fun m hm ↦ ?_
  obtain ⟨x, hxE, hxm⟩ := hm
  rw [mem_dyadicCubeSet_iff] at hxm
  subst hxm
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hxE)).trans (le_max_left R 0)
  have hxi : |x i| ≤ max R 0 := by
    have h1 : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact h1.trans hxR
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hdiv_le : x i / (2 : ℝ) ^ (-(n : ℤ)) ≤ max R 0 / (2 : ℝ) ^ (-(n : ℤ)) :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans hxi) hpow.le
  have hdiv_ge : -(max R 0 / (2 : ℝ) ^ (-(n : ℤ))) ≤ x i / (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_of_abs_le hxi) hpow.le
  rw [dyadicCoord_apply]
  have hceil : max R 0 / (2 : ℝ) ^ (-(n : ℤ)) ≤ (⌈max R 0 / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ) :=
    Int.le_ceil _
  constructor
  · have hlt : ((-B : ℤ) : ℝ) < x i / (2 : ℝ) ^ (-(n : ℤ)) := by
      dsimp only [B]
      push_cast
      linarith
    exact Int.le_floor.mpr hlt.le
  · exact (Int.floor_le_ceil _).trans (by
      have : ⌈x i / (2 : ℝ) ^ (-(n : ℤ))⌉ ≤ ⌈max R 0 / (2 : ℝ) ^ (-(n : ℤ))⌉ :=
        Int.ceil_le_ceil hdiv_le
      dsimp only [B]
      omega)

/-- For a bounded set `E ⊆ ℝ^d` and level `n : ℕ`, the finite set of level-`n` dyadic cube indices
`m ∈ ℤ^d` whose cube intersects `E` (`Q ∩ E ≠ ∅`). Returns `∅` if `E` is unbounded. -/
noncomputable def activeDyadicCubes {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Finset (Fin d → ℤ) :=
  by
    classical
    exact
      if h : {m : Fin d → ℤ | (E ∩ dyadicCubeSet n m).Nonempty}.Finite then
        h.toFinset
      else
        ∅

/-- Membership in `activeDyadicCubes E n` for a bounded set `E`. -/
@[simp]
theorem mem_activeDyadicCubes_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {n : ℕ} {m : Fin d → ℤ} :
    m ∈ activeDyadicCubes E n ↔ (E ∩ dyadicCubeSet n m).Nonempty := by
  classical
  have hfin := finite_activeDyadicCubes_set hE n
  simp [activeDyadicCubes, hfin]

/-- For a bounded set `E`, `activeDyadicCubes E n` is nonempty if and only if `E` is nonempty. -/
theorem activeDyadicCubes_nonempty_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (n : ℕ) :
    (activeDyadicCubes E n).Nonempty ↔ E.Nonempty := by
  constructor
  · rintro ⟨m, hm⟩
    rw [mem_activeDyadicCubes_iff hE] at hm
    exact hm.left
  · rintro ⟨x, hx⟩
    refine ⟨dyadicCoord n x, (mem_activeDyadicCubes_iff hE).mpr ?_⟩
    exact ⟨x, hx, mem_dyadicCubeSet_dyadicCoord n x⟩

/-- Every bounded set `E` is covered by its active level-`n` dyadic cubes. -/
theorem subset_biUnion_activeDyadicCubes {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (n : ℕ) :
    E ⊆ ⋃ m ∈ activeDyadicCubes E n, dyadicCubeSet n m := by
  intro x hx
  refine mem_iUnion₂.mpr ⟨dyadicCoord n x, ?_, mem_dyadicCubeSet_dyadicCoord n x⟩
  rw [mem_activeDyadicCubes_iff hE]
  exact ⟨x, hx, mem_dyadicCubeSet_dyadicCoord n x⟩

/-! ### Definition 2.1: Lower and Upper `θ`-Intermediate Dimensions -/

/-- The lower diameter threshold for `θ`-intermediate dimension covers at scale `δ`: equals
`δ^{1/θ}` for `θ > 0` and `0` at `θ = 0` (guarding against Lean's division-by-zero default
`1 / 0 = 0`). -/
noncomputable def lowerDiamBound (δ θ : ℝ) : ℝ :=
  if 0 < θ then δ ^ (1 / θ) else 0

/-- Unfolding lemma for `lowerDiamBound`. -/
theorem lowerDiamBound_def (δ θ : ℝ) :
    lowerDiamBound δ θ = if 0 < θ then δ ^ (1 / θ) else 0 := by
  rfl

/-- For `θ > 0`, `lowerDiamBound δ θ = δ ^ (1 / θ)`. -/
@[simp]
theorem lowerDiamBound_of_pos {θ : ℝ} (hθ : 0 < θ) (δ : ℝ) :
    lowerDiamBound δ θ = δ ^ (1 / θ) := by
  simp [lowerDiamBound, hθ]

/-- At `θ = 0`, `lowerDiamBound δ 0 = 0`. -/
@[simp]
theorem lowerDiamBound_zero (δ : ℝ) :
    lowerDiamBound δ 0 = 0 := by
  simp [lowerDiamBound]

/-- An indexed countable collection `U : I → Set (EuclideanSpace ℝ (Fin d))` is an admissible
`(δ, θ)`-intermediate cover of `F` if `I` is countable, `F ⊆ ⋃ i, U i`, and every `U i` is
bounded with diameter `δ^{1/θ} ≤ |U_i| ≤ δ` (Definition 2.1, lines 154–167). -/
def IsIntermediateCover {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) (θ δ : ℝ)
    {I : Type} (U : I → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Countable I ∧
    F ⊆ ⋃ i : I, U i ∧
      ∀ i : I,
        Bornology.IsBounded (U i) ∧
          lowerDiamBound δ θ ≤ Metric.diam (U i) ∧ Metric.diam (U i) ≤ δ

/-- Unfolding lemma for `IsIntermediateCover`. -/
theorem isIntermediateCover_def {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) (θ δ : ℝ)
    {I : Type} (U : I → Set (EuclideanSpace ℝ (Fin d))) :
    IsIntermediateCover F θ δ U =
      (Countable I ∧
        F ⊆ ⋃ i : I, U i ∧
          ∀ i : I,
            Bornology.IsBounded (U i) ∧
              lowerDiamBound δ θ ≤ Metric.diam (U i) ∧ Metric.diam (U i) ≤ δ) := by
  rfl

/-- Logical characterization of `IsIntermediateCover`. -/
theorem isIntermediateCover_iff {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} {θ δ : ℝ}
    {I : Type} {U : I → Set (EuclideanSpace ℝ (Fin d))} :
    IsIntermediateCover F θ δ U ↔
      Countable I ∧
        F ⊆ ⋃ i : I, U i ∧
          ∀ i : I,
            Bornology.IsBounded (U i) ∧
              lowerDiamBound δ θ ≤ Metric.diam (U i) ∧ Metric.diam (U i) ≤ δ := by
  rfl

/-- The `s`-dimensional diameter sum `∑_{i ∈ I} |U_i|^s` of a cover `U`. -/
noncomputable def coverDiamSum {d : ℕ} (s : ℝ) {I : Type}
    (U : I → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑' i : I, Metric.diam (U i) ^ s

/-- Unfolding lemma for `coverDiamSum`. -/
theorem coverDiamSum_def {d : ℕ} (s : ℝ) {I : Type}
    (U : I → Set (EuclideanSpace ℝ (Fin d))) :
    coverDiamSum s U = ∑' i : I, Metric.diam (U i) ^ s := by
  rfl

/-- For a finite index type `I`, `coverDiamSum` reduces to a `Finset.univ` sum. -/
theorem coverDiamSum_fintype {d : ℕ} (s : ℝ) {I : Type} [Fintype I]
    (U : I → Set (EuclideanSpace ℝ (Fin d))) :
    coverDiamSum s U = ∑ i : I, Metric.diam (U i) ^ s := by
  rw [coverDiamSum_def, tsum_fintype]

/-- The set of candidate exponents `s ≥ 0` in the definition of the lower `θ`-intermediate
dimension `\underline{\dim}_\theta F` (Definition 2.1, lines 156–159). -/
def lowerIntermediateDimSet {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ ε > 0, ∀ δ₀ > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
    ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
        coverDiamSum s U ≤ ε}

/-- Unfolding lemma for `lowerIntermediateDimSet`. -/
theorem lowerIntermediateDimSet_def {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    lowerIntermediateDimSet θ F =
      {s : ℝ | 0 ≤ s ∧ ∀ ε > 0, ∀ δ₀ > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
            coverDiamSum s U ≤ ε} := by
  rfl

/-- Membership characterization for `lowerIntermediateDimSet`. -/
theorem mem_lowerIntermediateDimSet_iff {d : ℕ} {θ : ℝ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {s : ℝ} :
    s ∈ lowerIntermediateDimSet θ F ↔
      0 ≤ s ∧ ∀ ε > 0, ∀ δ₀ > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
            coverDiamSum s U ≤ ε := by
  rfl

/-- **Lower `θ`-intermediate dimension `\underline{\dim}_\theta F`** of a bounded subset
`F ⊆ ℝ^d` for `0 ≤ θ ≤ 1` (Definition 2.1, lines 155–160). -/
noncomputable def lowerIntermediateDim {d : ℕ} (θ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (lowerIntermediateDimSet θ F)

/-- Unfolding lemma for `lowerIntermediateDim`. -/
theorem lowerIntermediateDim_def {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    lowerIntermediateDim θ F = sInf (lowerIntermediateDimSet θ F) := by
  rfl

/-- The set of candidate exponents `s ≥ 0` in the definition of the upper `θ`-intermediate
dimension `\overline{\dim}_\theta F` (Definition 2.1, lines 162–166). -/
def upperIntermediateDimSet {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
        coverDiamSum s U ≤ ε}

/-- Unfolding lemma for `upperIntermediateDimSet`. -/
theorem upperIntermediateDimSet_def {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    upperIntermediateDimSet θ F =
      {s : ℝ | 0 ≤ s ∧ ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
            coverDiamSum s U ≤ ε} := by
  rfl

/-- Membership characterization for `upperIntermediateDimSet`. -/
theorem mem_upperIntermediateDimSet_iff {d : ℕ} {θ : ℝ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {s : ℝ} :
    s ∈ upperIntermediateDimSet θ F ↔
      0 ≤ s ∧ ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
          IsIntermediateCover F θ δ U ∧ Summable (fun i : I ↦ Metric.diam (U i) ^ s) ∧
            coverDiamSum s U ≤ ε := by
  rfl

/-- **Upper `θ`-intermediate dimension `\overline{\dim}_\theta F`** of a bounded subset
`F ⊆ ℝ^d` for `0 ≤ θ ≤ 1` (Definition 2.1, lines 162–167). -/
noncomputable def upperIntermediateDim {d : ℕ} (θ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (upperIntermediateDimSet θ F)

/-- Unfolding lemma for `upperIntermediateDim`. -/
theorem upperIntermediateDim_def {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    upperIntermediateDim θ F = sInf (upperIntermediateDimSet θ F) := by
  rfl

/-! ### Definition 3.1: Dyadic Branching Number and Dyadic Dimension `\mathcal{D}(E)` -/

/-- The active children of a level-`n` dyadic cube `Q = dyadicCubeSet n m`: the subset of
`dyadicChildren m` whose level-`(n+1)` dyadic cubes intersect `E ∩ Q` (Section 3, line 203). -/
noncomputable def activeChildrenFinset {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (m : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  by
    classical
    exact (dyadicChildren m).filter fun m' ↦
      (dyadicCubeSet (n + 1) m' ∩ (E ∩ dyadicCubeSet n m)).Nonempty

/-- Membership in `activeChildrenFinset E n m` is equivalent to being a child of `m` whose
level-`(n+1)` dyadic cube intersects `E`. -/
theorem mem_activeChildrenFinset_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {m m' : Fin d → ℤ} :
    m' ∈ activeChildrenFinset E n m ↔
      m' ∈ dyadicChildren m ∧ (E ∩ dyadicCubeSet (n + 1) m').Nonempty := by
  classical
  simp only [activeChildrenFinset, Finset.mem_filter]
  refine and_congr_right fun hchild ↦ ?_
  rw [mem_dyadicChildren_iff] at hchild
  have hsub : dyadicCubeSet (n + 1) m' ⊆ dyadicCubeSet n m := by
    rw [dyadicCubeSet_subset_iff_dyadicAncestor_eq (Nat.le_succ n)]
    simpa using hchild
  constructor
  · rintro ⟨x, hx1, hxE, _⟩
    exact ⟨x, hxE, hx1⟩
  · rintro ⟨x, hxE, hx1⟩
    exact ⟨x, hx1, hxE, hsub hx1⟩

/-- The number `#\{Q' ∈ 𝒟_{n+1} : Q' ∩ (E ∩ Q) ≠ ∅\}` of level-`(n+1)` dyadic children of
`Q = dyadicCubeSet n m` that intersect `E ∩ Q` (Section 3, line 203). -/
noncomputable def activeChildCount {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (m : Fin d → ℤ) : ℕ :=
  (activeChildrenFinset E n m).card

/-- Unfolding lemma for `activeChildCount`. -/
theorem activeChildCount_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (m : Fin d → ℤ) :
    activeChildCount E n m = (activeChildrenFinset E n m).card := by
  rfl

/-- Every cube `Q` has at most `2^d` active children (`activeChildCount E n m ≤ 2 ^ d`). -/
theorem activeChildCount_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (m : Fin d → ℤ) :
    activeChildCount E n m ≤ 2 ^ d := by
  classical
  rw [activeChildCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (card_dyadicChildren m)

/-- For any cube `m` with `(E ∩ dyadicCubeSet n m).Nonempty`, `activeChildCount E n m ≥ 1`. -/
theorem activeChildCount_pos {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {m : Fin d → ℤ} (hm : (E ∩ dyadicCubeSet n m).Nonempty) :
    0 < activeChildCount E n m := by
  rw [activeChildCount_def, Finset.card_pos]
  obtain ⟨x, hxE, hxm⟩ := hm
  refine ⟨dyadicCoord (n + 1) x, mem_activeChildrenFinset_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_dyadicChildren_iff]
    have hanc := dyadicCoord_sub (Nat.le_add_left 1 n) x
    rw [Nat.add_sub_cancel] at hanc
    rw [mem_dyadicCubeSet_iff] at hxm
    exact hanc.symm.trans hxm
  · exact ⟨x, hxE, mem_dyadicCubeSet_dyadicCoord (n + 1) x⟩

/-- **Minimum dyadic branching number `\mathcal{N}_n(E)`** at level `n` (Definition 3.1, line 203):
the minimum of `#\{Q' ∈ 𝒟_{n+1} : Q' ∩ (E ∩ Q) ≠ ∅\}` over all active level-`n` dyadic cubes
`Q ∈ 𝒟_n` intersecting `E` (and `0` if `activeDyadicCubes E n` is empty). -/
noncomputable def dyadicMinBranching {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℕ :=
  if h : (activeDyadicCubes E n).Nonempty then
    (activeDyadicCubes E n).inf' h (activeChildCount E n)
  else
    0

/-- Unfolding lemma for `dyadicMinBranching`. -/
theorem dyadicMinBranching_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dyadicMinBranching E n =
      if h : (activeDyadicCubes E n).Nonempty then
        (activeDyadicCubes E n).inf' h (activeChildCount E n)
      else
        0 := by
  rfl

/-- For any active cube `m ∈ activeDyadicCubes E n`,
`dyadicMinBranching E n ≤ activeChildCount E n m`. -/
theorem dyadicMinBranching_le_activeChildCount {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {m : Fin d → ℤ} (hm : m ∈ activeDyadicCubes E n) :
    dyadicMinBranching E n ≤ activeChildCount E n m := by
  have hne : (activeDyadicCubes E n).Nonempty := ⟨m, hm⟩
  simp only [dyadicMinBranching, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hm

/-- For a nonempty bounded set `E`, `1 ≤ dyadicMinBranching E n` and
`dyadicMinBranching E n ≤ 2 ^ d`. -/
theorem dyadicMinBranching_pos_and_le {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) (hne : E.Nonempty) (n : ℕ) :
    0 < dyadicMinBranching E n ∧ dyadicMinBranching E n ≤ 2 ^ d := by
  have hact : (activeDyadicCubes E n).Nonempty := (activeDyadicCubes_nonempty_iff hE n).mpr hne
  simp only [dyadicMinBranching, hact, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro m hm
    exact activeChildCount_pos ((mem_activeDyadicCubes_iff hE).mp hm)
  · obtain ⟨m, hm⟩ := hact
    exact (Finset.inf'_le _ hm).trans (activeChildCount_le E n m)

/-- **Dyadic dimension `\mathcal{D}(E)`** (Definition 3.1, lines 197–202):
`\mathcal{D}(E) := \liminf_{n \to \infty} (\log \mathcal{N}_n(E) / \log 2)`. -/
noncomputable def dyadicDim {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) atTop

/-- Unfolding lemma for `dyadicDim`. -/
theorem dyadicDim_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    dyadicDim E =
      Filter.liminf (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) atTop := by
  rfl

/-! ### Frostman Measure Predicates and Question 3.1 -/

/-- A Borel probability measure `μ` on `ℝ^d` supported on `E` satisfying the classical Frostman
decay bound `μ(B(x, r)) ≤ c r^s` for all `x ∈ ℝ^d` and `r > 0` (Section 1, Eq. (1),
lines 79–84). -/
def IsClassicalFrostmanMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (s c : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    MeasureTheory.IsRadonBorelMeasure μ ∧
    μ Eᶜ = 0 ∧
    μ.support ⊆ E ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)

/-- Unfolding lemma for `IsClassicalFrostmanMeasure`. -/
theorem isClassicalFrostmanMeasure_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (s c : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsClassicalFrostmanMeasure E s c μ =
      (IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) := by
  rfl

/-- Logical characterization of `IsClassicalFrostmanMeasure`. -/
theorem isClassicalFrostmanMeasure_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {s c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsClassicalFrostmanMeasure E s c μ ↔
      IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s) := by
  rfl

/-- A Borel probability measure `μ_δ` on `ℝ^d` supported on `E` satisfying the intermediate
Frostman decay bound `μ_δ(B(x, r)) ≤ c r^s` for all `x ∈ E` and `δ^{1/θ} ≤ r ≤ δ`
(Proposition 1.1, Eq. (2), lines 96–106). -/
def IsIntermediateFrostmanMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (θ δ s c : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    MeasureTheory.IsRadonBorelMeasure μ ∧
    μ Eᶜ = 0 ∧
    μ.support ⊆ E ∧
    ∀ x ∈ E, ∀ r : ℝ, δ ^ (1 / θ) ≤ r → r ≤ δ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)

/-- Unfolding lemma for `IsIntermediateFrostmanMeasure`. -/
theorem isIntermediateFrostmanMeasure_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (θ δ s c : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsIntermediateFrostmanMeasure E θ δ s c μ =
      (IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        ∀ x ∈ E, ∀ r : ℝ, δ ^ (1 / θ) ≤ r → r ≤ δ →
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) := by
  rfl

/-- Logical characterization of `IsIntermediateFrostmanMeasure`. -/
theorem isIntermediateFrostmanMeasure_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {θ δ s c : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsIntermediateFrostmanMeasure E θ δ s c μ ↔
      IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        ∀ x ∈ E, ∀ r : ℝ, δ ^ (1 / θ) ≤ r → r ≤ δ →
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s) := by
  rfl

/-- The two-scale piecewise polynomial decay bound on `r ∈ (0, δ]` from
Eq. (3) (lines 117–122) and Eq. (4) (line 210):
- `c (δ^{1/θ})^{t-s} r^s` if `r ∈ (0, δ^{1/θ})`,
- `c r^t` if `r ∈ [δ^{1/θ}, δ]`. -/
noncomputable def twoScaleFrostmanBound (θ δ s t c r : ℝ) : ℝ :=
  if r < δ ^ (1 / θ) then
    c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s
  else
    c * r ^ t

/-- Unfolding lemma for `twoScaleFrostmanBound`. -/
theorem twoScaleFrostmanBound_def (θ δ s t c r : ℝ) :
    twoScaleFrostmanBound θ δ s t c r =
      if r < δ ^ (1 / θ) then
        c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s
      else
        c * r ^ t := by
  rfl

/-- Fine-scale evaluation of `twoScaleFrostmanBound` when `r < δ^{1/θ}`. -/
theorem twoScaleFrostmanBound_of_lt {θ δ s t c r : ℝ} (hr : r < δ ^ (1 / θ)) :
    twoScaleFrostmanBound θ δ s t c r = c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s := by
  simp only [twoScaleFrostmanBound, hr, ↓reduceIte]

/-- Coarse-scale evaluation of `twoScaleFrostmanBound` when `δ^{1/θ} ≤ r`. -/
theorem twoScaleFrostmanBound_of_le {θ δ s t c r : ℝ} (hr : δ ^ (1 / θ) ≤ r) :
    twoScaleFrostmanBound θ δ s t c r = c * r ^ t := by
  simp only [twoScaleFrostmanBound, not_lt.mpr hr, ↓reduceIte]

/-- A **`(δ, s, t)`-Frostman measure** on `E` with constant `c > 0` and parameter `θ > 0`
(Section 1, lines 115–128, and Theorem 3.2, lines 208–214):
a Radon Borel probability measure `μ_δ` supported on `E` satisfying
- `μ_δ(B(x, r)) ≤ c (δ^{1/θ})^{t-s} r^s` for all `x ∈ E` and `r ∈ (0, δ^{1/θ})`, and
- `μ_δ(B(x, r)) ≤ c r^t` for all `x ∈ E` and `r ∈ [δ^{1/θ}, δ]`. -/
def IsTwoScaleFrostmanMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (θ δ s t c : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    MeasureTheory.IsRadonBorelMeasure μ ∧
    μ Eᶜ = 0 ∧
    μ.support ⊆ E ∧
    (∀ x ∈ E, ∀ r ∈ Ioo (0 : ℝ) (δ ^ (1 / θ)),
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s)) ∧
    (∀ x ∈ E, ∀ r ∈ Icc (δ ^ (1 / θ)) δ,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ t))

/-- Unfolding lemma for `IsTwoScaleFrostmanMeasure`. -/
theorem isTwoScaleFrostmanMeasure_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (θ δ s t c : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsTwoScaleFrostmanMeasure E θ δ s t c μ =
      (IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        (∀ x ∈ E, ∀ r ∈ Ioo (0 : ℝ) (δ ^ (1 / θ)),
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s)) ∧
        (∀ x ∈ E, ∀ r ∈ Icc (δ ^ (1 / θ)) δ,
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ t))) := by
  rfl

/-- Logical characterization of `IsTwoScaleFrostmanMeasure`. -/
theorem isTwoScaleFrostmanMeasure_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {θ δ s t c : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsTwoScaleFrostmanMeasure E θ δ s t c μ ↔
      IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        (∀ x ∈ E, ∀ r ∈ Ioo (0 : ℝ) (δ ^ (1 / θ)),
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * (δ ^ (1 / θ)) ^ (t - s) * r ^ s)) ∧
        (∀ x ∈ E, ∀ r ∈ Icc (δ ^ (1 / θ)) δ,
          μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ t)) := by
  rfl

/-- Equivalence between `IsTwoScaleFrostmanMeasure` and the piecewise bound `twoScaleFrostmanBound`
over all `r ∈ (0, δ]` when `0 < δ ≤ 1` and `0 < θ ≤ 1`. -/
theorem isTwoScaleFrostmanMeasure_iff_twoScaleFrostmanBound {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {θ δ s t c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    IsTwoScaleFrostmanMeasure E θ δ s t c μ ↔
      IsProbabilityMeasure μ ∧
        MeasureTheory.IsRadonBorelMeasure μ ∧
        μ Eᶜ = 0 ∧
        μ.support ⊆ E ∧
        ∀ x ∈ E, ∀ r ∈ Ioc (0 : ℝ) δ,
          μ (Metric.ball x r) ≤ ENNReal.ofReal (twoScaleFrostmanBound θ δ s t c r) := by
  have hpow_pos : 0 < δ ^ (1 / θ) := Real.rpow_pos_of_pos hδ (1 / θ)
  have hpow_le : δ ^ (1 / θ) ≤ δ := by
    have h1 : (1 : ℝ) ≤ 1 / θ := one_le_div hθ |>.mpr hθ1
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h1).trans_eq (Real.rpow_one δ)
  rw [isTwoScaleFrostmanMeasure_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩ x hx r ⟨hr0, hrδ⟩
    by_cases hlt : r < δ ^ (1 / θ)
    · rw [twoScaleFrostmanBound_of_lt hlt]
      exact h1 x hx r ⟨hr0, hlt⟩
    · have hle : δ ^ (1 / θ) ≤ r := not_lt.mp hlt
      rw [twoScaleFrostmanBound_of_le hle]
      exact h2 x hx r ⟨hle, hrδ⟩
  · intro h
    refine ⟨fun x hx r ⟨hr0, hlt⟩ ↦ ?_, fun x hx r ⟨hle, hrδ⟩ ↦ ?_⟩
    · have hr := h x hx r ⟨hr0, hlt.le.trans hpow_le⟩
      rwa [twoScaleFrostmanBound_of_lt hlt] at hr
    · have hr := h x hx r ⟨lt_of_lt_of_le hpow_pos hle, hrδ⟩
      rwa [twoScaleFrostmanBound_of_le hle] at hr

/-- Every `(δ, s, t)`-Frostman measure on `E` is in particular an intermediate Frostman measure
on `[δ^{1/θ}, δ]` with exponent `t` and constant `c`. -/
theorem IsTwoScaleFrostmanMeasure.isIntermediateFrostmanMeasure {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {θ δ s t c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsTwoScaleFrostmanMeasure E θ δ s t c μ) :
    IsIntermediateFrostmanMeasure E θ δ t c μ := by
  rw [isTwoScaleFrostmanMeasure_iff] at h
  rw [isIntermediateFrostmanMeasure_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx r hr1 hr2 ↦ h.2.2.2.2.2 x hx r ⟨hr1, hr2⟩⟩

/-- **Question 3.1 (Lower-dimension formulation)** (Section 3, lines 404–407):
whether the existence of two-scale `(δ, s, t)`-Frostman measures holds when `\mathcal{D}(E)` is
replaced by the lower dimension `\dim_L E`. -/
def TwoScaleLowerDimQuestion (d : ℕ) : Prop :=
  ∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
    ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsCompact E → 0 < Metric.lowerDim E →
      (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < Metric.lowerDim E →
        0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E → s ≤ t →
        ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
      (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < Metric.lowerDim E →
        0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E → s ≤ t →
        ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsTwoScaleFrostmanMeasure E θ δ s t c μ)

/-- Unfolding lemma for `TwoScaleLowerDimQuestion`. -/
theorem twoScaleLowerDimQuestion_def (d : ℕ) :
    TwoScaleLowerDimQuestion d =
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsCompact E → 0 < Metric.lowerDim E →
          (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < Metric.lowerDim E →
            0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E → s ≤ t →
            ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
              ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
                IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
          (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < Metric.lowerDim E →
            0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E → s ≤ t →
            ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
              ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
                IsTwoScaleFrostmanMeasure E θ δ s t c μ)) := by
  rfl

/-- **Question 3.1 (Optimal Hausdorff-dimension formulation)** (Section 3, lines 404–407):
whether the existence of two-scale `(δ, s, t)`-Frostman measures holds in the optimal regime
`s < \dim_H E`. -/
def TwoScaleHausdorffDimQuestion (d : ℕ) : Prop :=
  ∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
    ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsCompact E → 0 < dimH E →
      (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < dimH E →
        0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E → s ≤ t →
        ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
      (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < dimH E →
        0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E → s ≤ t →
        ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
          ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
            IsTwoScaleFrostmanMeasure E θ δ s t c μ)

/-- Unfolding lemma for `TwoScaleHausdorffDimQuestion`. -/
theorem twoScaleHausdorffDimQuestion_def (d : ℕ) :
    TwoScaleHausdorffDimQuestion d =
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsCompact E → 0 < dimH E →
          (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < dimH E →
            0 < t → ENNReal.ofReal t < Metric.upperIntermediateDim θ E → s ≤ t →
            ∃ c > 0, ∀ δ₀ > 0, ∃ δ ∈ Ioo (0 : ℝ) δ₀,
              ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
                IsTwoScaleFrostmanMeasure E θ δ s t c μ) ∧
          (∀ s t : ℝ, 0 < s → ENNReal.ofReal s < dimH E →
            0 < t → ENNReal.ofReal t < Metric.lowerIntermediateDim θ E → s ≤ t →
            ∃ c > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
              ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
                IsTwoScaleFrostmanMeasure E θ δ s t c μ)) := by
  rfl

end Papers.arxiv_2511_04302
