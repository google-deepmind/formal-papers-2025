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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Positivity

/-!
# Compact Subset Families and Multiplicity Property on $[0, 1]$

This module constructs the one-dimensional set-theoretic and measure-theoretic infrastructure on
$[0, 1]$ underlying the three-dimensional compact convex family without a finite line transversal
under standard Lean axioms:

1. For $\delta \in (0, 1)$ and each scale $i \in \mathbb{N}$, a finite open cover of $[0, 1]$ by
   open intervals of length $(1 - \delta) / 2^i$, together with the countable family
   `Papers.arxiv_2509_06731.stepOneFamily` of compact subsets obtained by deleting $2^i$ cover
   intervals from $[0, 1]$, each of Lebesgue measure at least $\delta$ and containing a rational
   point of $[0, 1]$.
2. A general finite-measure multiplicity theorem
   (`Papers.arxiv_2509_06731.pos_measure_interAtLeast`) showing that for any sequence of
   measurable subsets of a finite-measure set whose measures are bounded below by $c > 0$, the
   locus of points belonging to at least $t$ members has positive measure, together with its
   specialization:
   `Papers.arxiv_2509_06731.exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily`.

## Main declarations

* `Papers.arxiv_2509_06731.stepOneCoverCard`, `Papers.arxiv_2509_06731.stepOneInterval`:
  open cover of $[0, 1]$ at scale $i$ by open intervals of length $(1 - \delta) / 2^i$.
* `Papers.arxiv_2509_06731.stepOneSet`, `Papers.arxiv_2509_06731.stepOneFamilyAt`,
  `Papers.arxiv_2509_06731.stepOneFamily`: compact subsets of $[0, 1]$ formed by deleting $2^i$
  cover intervals, and their union over $i \in \mathbb{N}$.
* `Papers.arxiv_2509_06731.ofReal_le_volume_of_mem_stepOneFamily`,
  `Papers.arxiv_2509_06731.exists_rat_mem_of_mem_stepOneFamily`: Lebesgue measure lower bound
  $\delta$ and existence of rational elements in $[0, 1]$.
* `Papers.arxiv_2509_06731.interAtLeast`, `Papers.arxiv_2509_06731.interExact`,
  `Papers.arxiv_2509_06731.pos_measure_interAtLeast`: multiplicity loci and positive measure
  of the $t$-fold intersection locus.
* `Papers.arxiv_2509_06731.exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily`:
  every infinite subfamily of `Papers.arxiv_2509_06731.stepOneFamily` contains $t$ members
  sharing a common point in $[0, 1]$.

## Source correspondence

All declarations correspond to `arXiv:2509.06731v2` (`our_result.tex`, ,
and its proof in `example.tex`):

* Step I (`example.tex`, lines 5--15): `Papers.arxiv_2509_06731.stepOneCoverCard`,
  `Papers.arxiv_2509_06731.stepOneInterval`,
  `Papers.arxiv_2509_06731.Icc_subset_iUnion_stepOneInterval`,
  `Papers.arxiv_2509_06731.stepOneSet`, `Papers.arxiv_2509_06731.stepOneFamilyAt`,
  `Papers.arxiv_2509_06731.stepOneFamily`,
  `Papers.arxiv_2509_06731.finite_stepOneFamilyAt`,
  `Papers.arxiv_2509_06731.countable_stepOneFamily`,
  `Papers.arxiv_2509_06731.isCompact_of_mem_stepOneFamily`,
  `Papers.arxiv_2509_06731.ofReal_le_volume_of_mem_stepOneFamily`, and
  `Papers.arxiv_2509_06731.exists_rat_mem_of_mem_stepOneFamily`.
* Step II (`example.tex`, lines 17--42): `Papers.arxiv_2509_06731.interAtLeast`,
  `Papers.arxiv_2509_06731.interExact`,
  `Papers.arxiv_2509_06731.pos_measure_interAtLeast`, and
  `Papers.arxiv_2509_06731.exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

open scoped ENNReal Topology

/-! ### Open-interval covers and compact subsets of $[0, 1]$ -/

/-- Number of open intervals of length $(1 - \delta) / 2^i$ used to cover $[0, 1]$ at scale $i$. -/
noncomputable def stepOneCoverCard (δ : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil (2 / ((1 - δ) / 2 ^ i)) + 2

lemma stepOneCoverCard_def (δ : ℝ) (i : ℕ) :
    stepOneCoverCard δ i = Nat.ceil (2 / ((1 - δ) / 2 ^ i)) + 2 := by
  rfl

/-- The $m$-th open interval of length $(1 - \delta) / 2^i$ in the scale-$i$ cover of $[0, 1]$,
centered at $m \cdot ((1 - \delta) / 2^{i+1})$. -/
noncomputable def stepOneInterval (δ : ℝ) (i : ℕ) (m : Fin (stepOneCoverCard δ i)) : Set ℝ :=
  Set.Ioo ((m : ℝ) * ((1 - δ) / 2 ^ i / 2) - (1 - δ) / 2 ^ i / 2)
    ((m : ℝ) * ((1 - δ) / 2 ^ i / 2) + (1 - δ) / 2 ^ i / 2)

lemma stepOneInterval_def (δ : ℝ) (i : ℕ) (m : Fin (stepOneCoverCard δ i)) :
    stepOneInterval δ i m =
      Set.Ioo ((m : ℝ) * ((1 - δ) / 2 ^ i / 2) - (1 - δ) / 2 ^ i / 2)
        ((m : ℝ) * ((1 - δ) / 2 ^ i / 2) + (1 - δ) / 2 ^ i / 2) := by
  rfl

@[simp, grind =]
lemma mem_stepOneInterval_iff {δ : ℝ} {i : ℕ} {m : Fin (stepOneCoverCard δ i)} {x : ℝ} :
    x ∈ stepOneInterval δ i m ↔
      (m : ℝ) * ((1 - δ) / 2 ^ i / 2) - (1 - δ) / 2 ^ i / 2 < x ∧
        x < (m : ℝ) * ((1 - δ) / 2 ^ i / 2) + (1 - δ) / 2 ^ i / 2 := by
  rfl

/-- Each `stepOneInterval` is an open subset of $\mathbb{R}$. -/
theorem isOpen_stepOneInterval (δ : ℝ) (i : ℕ) (m : Fin (stepOneCoverCard δ i)) :
    IsOpen (stepOneInterval δ i m) := by
  exact isOpen_Ioo

/-- For $\delta < 1$, each `stepOneInterval` at scale $i$ has Lebesgue measure
$(1 - \delta) / 2^i$. -/
theorem volume_stepOneInterval {δ : ℝ} (hδ1 : δ < 1) (i : ℕ)
    (m : Fin (stepOneCoverCard δ i)) :
    MeasureTheory.volume (stepOneInterval δ i m) = ENNReal.ofReal ((1 - δ) / 2 ^ i) := by
  have hpos : 0 < (1 - δ) / (2 : ℝ) ^ i := by
    have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
    positivity
  rw [stepOneInterval_def, Real.volume_Ioo]
  congr 1
  linarith

/-- Any two points in the same `stepOneInterval` at scale $i$ lie at distance strictly less than
$(1 - \delta) / 2^i$. -/
theorem dist_lt_of_mem_stepOneInterval {δ : ℝ} {i : ℕ} {m : Fin (stepOneCoverCard δ i)}
    {x y : ℝ} (hx : x ∈ stepOneInterval δ i m) (hy : y ∈ stepOneInterval δ i m) :
    |x - y| < (1 - δ) / 2 ^ i := by
  rw [mem_stepOneInterval_iff] at hx hy
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For $\delta < 1$, the open intervals `stepOneInterval δ i m` cover $[0, 1]$. -/
theorem Icc_subset_iUnion_stepOneInterval {δ : ℝ} (hδ1 : δ < 1) (i : ℕ) :
    Set.Icc (0 : ℝ) 1 ⊆ ⋃ m, stepOneInterval δ i m := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  set L : ℝ := (1 - δ) / 2 ^ i
  have hL : 0 < L := by
    have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
    positivity
  set step : ℝ := L / 2
  have hstep : 0 < step := by positivity
  let k₀ : ℕ := Nat.floor (x / step)
  have hxdiv_nonneg : 0 ≤ x / step := div_nonneg hx0 hstep.le
  have hk₀_le_div : (k₀ : ℝ) ≤ x / step := Nat.floor_le hxdiv_nonneg
  have hdiv_lt : x / step < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (x / step)
  have hk₀_mul_le : (k₀ : ℝ) * step ≤ x := (le_div_iff₀ hstep).mp hk₀_le_div
  have hx_lt_mul : x < ((k₀ : ℝ) + 1) * step := (div_lt_iff₀ hstep).mp hdiv_lt
  have hdiv_le_two : x / step ≤ 2 / L := by
    have h1step : 1 / step = 2 / L := one_div_div L 2
    rw [← h1step]
    exact div_le_div_of_nonneg_right hx1 hstep.le
  have hk₀_le_ceil : k₀ ≤ Nat.ceil (2 / L) := by
    exact_mod_cast hk₀_le_div.trans (hdiv_le_two.trans (Nat.le_ceil (2 / L)))
  have hk₀_lt : k₀ < stepOneCoverCard δ i := by
    rw [stepOneCoverCard_def]
    change k₀ < Nat.ceil (2 / L) + 2
    omega
  refine Set.mem_iUnion.mpr ⟨⟨k₀, hk₀_lt⟩, ?_⟩
  rw [mem_stepOneInterval_iff]
  change (k₀ : ℝ) * step - step < x ∧ x < (k₀ : ℝ) * step + step
  constructor <;> linarith

/-- The compact subset of $[0, 1]$ obtained by removing $2^i$ selected open cover intervals at
scale $i$. -/
noncomputable def stepOneSet (δ : ℝ) (i : ℕ)
    (sel : Fin (2 ^ i) → Fin (stepOneCoverCard δ i)) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin (2 ^ i), stepOneInterval δ i (sel j)

lemma stepOneSet_def (δ : ℝ) (i : ℕ) (sel : Fin (2 ^ i) → Fin (stepOneCoverCard δ i)) :
    stepOneSet δ i sel = Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin (2 ^ i), stepOneInterval δ i (sel j) := by
  rfl

@[simp, grind =]
lemma mem_stepOneSet_iff {δ : ℝ} {i : ℕ} {sel : Fin (2 ^ i) → Fin (stepOneCoverCard δ i)}
    {x : ℝ} :
    x ∈ stepOneSet δ i sel ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Fin (2 ^ i), x ∉ stepOneInterval δ i (sel j) := by
  simp [stepOneSet_def]

/-- The finite collection of compact subsets of $[0, 1]$ generated at scale $i$ by all selections
of $2^i$ cover intervals. -/
noncomputable def stepOneFamilyAt (δ : ℝ) (i : ℕ) : Set (Set ℝ) :=
  Set.range (stepOneSet δ i)

lemma stepOneFamilyAt_def (δ : ℝ) (i : ℕ) :
    stepOneFamilyAt δ i = Set.range (stepOneSet δ i) := by
  rfl

@[simp, grind =]
lemma mem_stepOneFamilyAt_iff {δ : ℝ} {i : ℕ} {K : Set ℝ} :
    K ∈ stepOneFamilyAt δ i ↔
      ∃ sel : Fin (2 ^ i) → Fin (stepOneCoverCard δ i), stepOneSet δ i sel = K := by
  rfl

/-- The countable family of compact subsets of $[0, 1]$ obtained by taking the union of
`stepOneFamilyAt δ i` over all scales $i \in \mathbb{N}$. -/
noncomputable def stepOneFamily (δ : ℝ) : Set (Set ℝ) :=
  ⋃ i : ℕ, stepOneFamilyAt δ i

lemma stepOneFamily_def (δ : ℝ) :
    stepOneFamily δ = ⋃ i : ℕ, stepOneFamilyAt δ i := by
  rfl

@[simp, grind =]
lemma mem_stepOneFamily_iff {δ : ℝ} {K : Set ℝ} :
    K ∈ stepOneFamily δ ↔ ∃ i : ℕ, K ∈ stepOneFamilyAt δ i := by
  exact Set.mem_iUnion

/-- At each fixed scale $i$, `stepOneFamilyAt δ i` is finite. -/
theorem finite_stepOneFamilyAt (δ : ℝ) (i : ℕ) : (stepOneFamilyAt δ i).Finite := by
  exact Set.finite_range (stepOneSet δ i)

/-- The union `stepOneFamily δ` over all scales $i \in \mathbb{N}$ is countable. -/
theorem countable_stepOneFamily (δ : ℝ) : (stepOneFamily δ).Countable := by
  exact Set.countable_iUnion fun i ↦ (finite_stepOneFamilyAt δ i).countable

/-- Every set in `stepOneFamily δ` is contained in $[0, 1]$. -/
theorem subset_Icc_of_mem_stepOneFamily {δ : ℝ} {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    K ⊆ Set.Icc (0 : ℝ) 1 := by
  rcases mem_stepOneFamily_iff.mp hK with ⟨i, sel, rfl⟩
  exact Set.sdiff_subset

/-- Every set in `stepOneFamily δ` is compact. -/
theorem isCompact_of_mem_stepOneFamily {δ : ℝ} {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    IsCompact K := by
  rcases mem_stepOneFamily_iff.mp hK with ⟨i, sel, rfl⟩
  exact isCompact_Icc.diff (isOpen_iUnion fun j ↦ isOpen_stepOneInterval δ i (sel j))

/-- Every set in `stepOneFamily δ` is Borel measurable. -/
theorem measurableSet_of_mem_stepOneFamily {δ : ℝ} {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    MeasurableSet K := by
  exact (isCompact_of_mem_stepOneFamily hK).isClosed.measurableSet

/-- For $0 < \delta < 1$, every member of `stepOneFamily δ` has Lebesgue measure at least
$\delta$. -/
theorem ofReal_le_volume_of_mem_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    ENNReal.ofReal δ ≤ MeasureTheory.volume K := by
  rcases mem_stepOneFamily_iff.mp hK with ⟨i, sel, rfl⟩
  let U : Set ℝ := ⋃ j : Fin (2 ^ i), stepOneInterval δ i (sel j)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ stepOneSet δ i sel ∪ U := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · exact Or.inl ⟨hx, hxU⟩
  have hvol_Icc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    simp
  have hvol_U : MeasureTheory.volume U ≤ ENNReal.ofReal (1 - δ) := by
    calc
      MeasureTheory.volume U
        ≤ ∑ j : Fin (2 ^ i), MeasureTheory.volume (stepOneInterval δ i (sel j)) :=
          MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume _
      _ = ∑ _j : Fin (2 ^ i), ENNReal.ofReal ((1 - δ) / 2 ^ i) := by
          simp_rw [volume_stepOneInterval hδ1]
      _ = (2 ^ i : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) / 2 ^ i) := by
          simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ i) * ENNReal.ofReal ((1 - δ) / 2 ^ i) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (1 - δ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (2 : ℝ) ^ i ≠ 0 := by positivity
          field_simp
  have hsum : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) = 1 := by
    rw [← ENNReal.ofReal_add hδ0.le (sub_nonneg.mpr hδ1.le)]
    ring_nf
    exact ENNReal.ofReal_one
  have hineq :
      ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) ≤
        MeasureTheory.volume (stepOneSet δ i sel) + ENNReal.ofReal (1 - δ) := by
    calc
      ENNReal.ofReal δ + ENNReal.ofReal (1 - δ)
        = MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := hsum.trans hvol_Icc.symm
      _ ≤ MeasureTheory.volume (stepOneSet δ i sel ∪ U) := MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (stepOneSet δ i sel) + MeasureTheory.volume U :=
          MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume (stepOneSet δ i sel) + ENNReal.ofReal (1 - δ) := by
          gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hineq

/-- For $0 < \delta < 1$, every member of `stepOneFamily δ` is nonempty. -/
theorem nonempty_of_mem_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : Set ℝ} (hK : K ∈ stepOneFamily δ) : K.Nonempty := by
  have hpos : 0 < MeasureTheory.volume K :=
    (ENNReal.ofReal_pos.mpr hδ0).trans_le (ofReal_le_volume_of_mem_stepOneFamily hδ0 hδ1 hK)
  exact MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'

/-- For $0 < \delta < 1$, every member of `stepOneFamily δ` contains a rational number in
$[0, 1]$. -/
theorem exists_rat_mem_of_mem_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    ∃ q : ℚ, (q : ℝ) ∈ K ∧ (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hK_orig := hK
  rcases mem_stepOneFamily_iff.mp hK with ⟨i, sel, rfl⟩
  let step : ℝ := (1 - δ) / 2 ^ i / 2
  let a : Fin (2 ^ i) → ℝ := fun j ↦ (sel j : ℝ) * step - step
  let b : Fin (2 ^ i) → ℝ := fun j ↦ (sel j : ℝ) * step + step
  let V : Set ℝ := Set.Ioo (0 : ℝ) 1 \ ⋃ j : Fin (2 ^ i), Set.Icc (a j) (b j)
  let B : Set ℝ := ({0, 1} : Set ℝ) ∪ ⋃ j : Fin (2 ^ i), ({a j, b j} : Set ℝ)
  have hV_open : IsOpen V :=
    isOpen_Ioo.sdiff (isClosed_iUnion_of_finite fun j ↦ isClosed_Icc)
  have hV_sub : V ⊆ stepOneSet δ i sel := by
    intro x hx
    rcases hx with ⟨hxIoo, hxNotIcc⟩
    rw [mem_stepOneSet_iff]
    refine ⟨Set.Ioo_subset_Icc_self hxIoo, fun j hj ↦ hxNotIcc ?_⟩
    exact Set.mem_iUnion.mpr ⟨j, Set.Ioo_subset_Icc_self hj⟩
  have hK_sub_VB : stepOneSet δ i sel ⊆ V ∪ B := by
    intro x hx
    rw [mem_stepOneSet_iff] at hx
    rcases hx with ⟨⟨hx0, hx1⟩, hxNotIoo⟩
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right
      rcases eq_or_lt_of_le hx0 with rfl | hx0'
      · exact Or.inl (by simp)
      · rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · exact Or.inl (by simp)
        · have hxIcc : x ∈ ⋃ j : Fin (2 ^ i), Set.Icc (a j) (b j) := by
            by_contra hnot
            exact hxV ⟨⟨hx0', hx1'⟩, hnot⟩
          rcases Set.mem_iUnion.mp hxIcc with ⟨j, hjIcc⟩
          have hjNotIoo : x ∉ Set.Ioo (a j) (b j) := hxNotIoo j
          rcases hjIcc with ⟨haj, hbj⟩
          rcases eq_or_lt_of_le haj with rfl | haj'
          · exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simp⟩)
          · rcases eq_or_lt_of_le hbj with rfl | hbj'
            · exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simp⟩)
            · exact False.elim (hjNotIoo ⟨haj', hbj'⟩)
  have hB_fin : B.Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).union
      (Set.finite_iUnion fun j ↦ (Set.finite_singleton (b j)).insert (a j))
  have hB_zero : MeasureTheory.volume B = 0 := hB_fin.measure_zero MeasureTheory.volume
  have hV_pos : 0 < MeasureTheory.volume V := by
    calc
      0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ0
      _ ≤ MeasureTheory.volume (stepOneSet δ i sel) :=
          ofReal_le_volume_of_mem_stepOneFamily hδ0 hδ1 hK_orig
      _ ≤ MeasureTheory.volume (V ∪ B) := MeasureTheory.measure_mono hK_sub_VB
      _ ≤ MeasureTheory.volume V + MeasureTheory.volume B := MeasureTheory.measure_union_le V B
      _ = MeasureTheory.volume V := by rw [hB_zero, add_zero]
  rcases MeasureTheory.nonempty_of_measure_ne_zero hV_pos.ne' with ⟨x, hxV⟩
  rcases Metric.isOpen_iff.mp hV_open x hxV with ⟨ε, hε, hball⟩
  rcases exists_rat_btwn (show x - ε < x + ε by linarith) with ⟨q, hq1, hq2⟩
  have hqV : (q : ℝ) ∈ V := by
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨hq1, hq2⟩
  exact ⟨q, hV_sub hqV, subset_Icc_of_mem_stepOneFamily hK_orig (hV_sub hqV)⟩

/-! ### Multiplicity partition and $(\aleph_0, t)$-intersection property -/

/-- Points in $\bigcup_n K'_n$ that belong to $K'_n$ for at least $t$ distinct indices $n$. -/
def interAtLeast {α : Type*} (K' : ℕ → Set α) (t : ℕ) : Set α :=
  {x ∈ ⋃ n, K' n | ∃ I : Finset ℕ, I.card = t ∧ ∀ n ∈ I, x ∈ K' n}

lemma interAtLeast_def {α : Type*} (K' : ℕ → Set α) (t : ℕ) :
    interAtLeast K' t = {x ∈ ⋃ n, K' n | ∃ I : Finset ℕ, I.card = t ∧ ∀ n ∈ I, x ∈ K' n} := by
  rfl

@[simp, grind =]
lemma mem_interAtLeast_iff {α : Type*} {K' : ℕ → Set α} {t : ℕ} {x : α} :
    x ∈ interAtLeast K' t ↔
      x ∈ ⋃ n, K' n ∧ ∃ I : Finset ℕ, I.card = t ∧ ∀ n ∈ I, x ∈ K' n := by
  rfl

/-- Points that belong to $K'_n$ for every $n \in I$ and to no $K'_n$ for $n \notin I$. -/
def interExact {α : Type*} (K' : ℕ → Set α) (I : Finset ℕ) : Set α :=
  (⋂ n ∈ I, K' n) \ (⋃ n ∉ I, K' n)

lemma interExact_def {α : Type*} (K' : ℕ → Set α) (I : Finset ℕ) :
    interExact K' I = (⋂ n ∈ I, K' n) \ (⋃ n ∉ I, K' n) := by
  rfl

@[simp, grind =]
lemma mem_interExact_iff {α : Type*} {K' : ℕ → Set α} {I : Finset ℕ} {x : α} :
    x ∈ interExact K' I ↔ (∀ n ∈ I, x ∈ K' n) ∧ ∀ n, n ∉ I → x ∉ K' n := by
  simp [interExact_def]

private lemma measurableSet_interExact {α : Type*} [MeasurableSpace α] {K' : ℕ → Set α}
    (hmeas : ∀ n, MeasurableSet (K' n)) (I : Finset ℕ) :
    MeasurableSet (interExact K' I) :=
  (MeasurableSet.biInter I.countable_toSet fun n _ ↦ hmeas n).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hmeas n)

private lemma measurableSet_interAtLeast {α : Type*} [MeasurableSpace α] {K' : ℕ → Set α}
    (hmeas : ∀ n, MeasurableSet (K' n)) (t : ℕ) :
    MeasurableSet (interAtLeast K' t) := by
  have heq :
      interAtLeast K' t =
        (⋃ n, K' n) ∩ ⋃ I : {I : Finset ℕ // I.card = t}, ⋂ n ∈ I.1, K' n := by
    ext x
    simp [mem_interAtLeast_iff]
  rw [heq]
  exact (MeasurableSet.iUnion hmeas).inter
    (MeasurableSet.iUnion fun I ↦ MeasurableSet.biInter I.1.countable_toSet fun n _ ↦ hmeas n)

/-- If measurable subsets $K'_n$ of a finite-measure set $U$ all have measure at least $c > 0$,
then for every $t \in \mathbb{N}$ the set of points lying in at least $t$ of the sets $K'_n$ has
strictly positive measure. -/
theorem pos_measure_interAtLeast {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {U : Set α} (hU : μ U ≠ ⊤) {K' : ℕ → Set α} (hsub : ∀ n, K' n ⊆ U)
    (hmeas : ∀ n, MeasurableSet (K' n)) {c : ℝ≥0∞} (hc0 : 0 < c) (hcle : ∀ n, c ≤ μ (K' n))
    (t : ℕ) :
    0 < μ (interAtLeast K' t) := by
  by_contra hnot
  have hSt : μ (interAtLeast K' t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  let F : ℕ → Finset (Finset ℕ) := fun m ↦
    (Finset.range m).powerset.filter (fun I ↦ 1 ≤ I.card ∧ I.card < t)
  let P : ℕ → Set α := fun m ↦ interAtLeast K' t ∪ ⋃ I ∈ F m, interExact K' I
  let W : Set α := ⋃ n, K' n
  have hF_mono : Monotone F := fun m₁ m₂ hm ↦
    Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (Finset.range_mono hm))
  have hP_mono : Monotone P := fun m₁ m₂ hm ↦
    Set.union_subset_union_right _ (Set.biUnion_mono (hF_mono hm) fun _ _ ↦ Set.Subset.rfl)
  have hP_meas : ∀ m, MeasurableSet (P m) := fun m ↦
    (measurableSet_interAtLeast hmeas t).union
      (MeasurableSet.biUnion (F m).countable_toSet fun I _ ↦ measurableSet_interExact hmeas I)
  have hP_union : (⋃ m, P m) = W := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun m ↦ Set.union_subset (fun _ hx ↦ hx.1) ?_
      refine Set.iUnion₂_subset fun I hI x hx ↦ ?_
      have hcard : 1 ≤ I.card := (Finset.mem_filter.mp hI).2.1
      rcases Finset.one_le_card.mp hcard with ⟨n₀, hn₀⟩
      exact Set.mem_iUnion.mpr ⟨n₀, (mem_interExact_iff.mp hx).1 n₀ hn₀⟩
    · intro x hxW
      by_cases hxSt : x ∈ interAtLeast K' t
      · exact Set.mem_iUnion.mpr ⟨0, Or.inl hxSt⟩
      · have hfin : {n : ℕ | x ∈ K' n}.Finite := by
          by_contra hinf
          rcases Set.Infinite.exists_subset_card_eq hinf t with ⟨I, hIsub, hIcard⟩
          exact hxSt ⟨hxW, I, hIcard, fun n hn ↦ hIsub hn⟩
        let I : Finset ℕ := hfin.toFinset
        rcases Set.mem_iUnion.mp hxW with ⟨n₀, hn₀⟩
        have hn₀I : n₀ ∈ I := hfin.mem_toFinset.mpr hn₀
        have hI_ge : 1 ≤ I.card := Finset.one_le_card.mpr ⟨n₀, hn₀I⟩
        have hI_lt : I.card < t := by
          by_contra hge
          rcases Finset.exists_subset_card_eq (not_lt.mp hge) with ⟨J, hJI, hJcard⟩
          exact hxSt ⟨hxW, J, hJcard, fun n hn ↦ hfin.mem_toFinset.mp (hJI hn)⟩
        let m : ℕ := I.sup id + 1
        have hI_range : I ⊆ Finset.range m := fun n hn ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
        have hIF : I ∈ F m :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI_range, hI_ge, hI_lt⟩
        have hxI : x ∈ interExact K' I := by
          rw [mem_interExact_iff]
          exact ⟨fun n hn ↦ hfin.mem_toFinset.mp hn,
            fun n hn hmem ↦ hn (hfin.mem_toFinset.mpr hmem)⟩
        exact Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_biUnion hIF hxI)⟩
  have hW_sub : W ⊆ U := Set.iUnion_subset hsub
  have hW_top : μ W ≠ ⊤ := ne_top_of_le_ne_top hU (MeasureTheory.measure_mono hW_sub)
  have hK0_sub : K' 0 ⊆ W := Set.subset_iUnion K' 0
  have hc_top : c ≠ ⊤ :=
    ne_top_of_le_ne_top hW_top ((hcle 0).trans (MeasureTheory.measure_mono hK0_sub))
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hc_top
  have hP_tendsto : Filter.Tendsto (fun m ↦ μ (P m)) Filter.atTop (nhds (μ W)) := by
    rw [← hP_union]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hP_mono
  have hP_sub : ∀ m, P m ⊆ W := fun m x hx ↦ by
    rw [← hP_union]
    exact Set.mem_iUnion.mpr ⟨m, hx⟩
  have hP_top : ∀ m, μ (P m) ≠ ⊤ := fun m ↦
    ne_top_of_le_ne_top hW_top (MeasureTheory.measure_mono (hP_sub m))
  have hP_real : Filter.Tendsto (fun m ↦ (μ (P m)).toReal) Filter.atTop (nhds (μ W).toReal) :=
    (ENNReal.tendsto_toReal hW_top).comp hP_tendsto
  have hev := (tendsto_order.mp hP_real).1 ((μ W).toReal - c.toReal / 2) (by linarith)
  rcases Filter.eventually_atTop.mp hev with ⟨m, hm_spec⟩
  have hm_gt : (μ W).toReal - c.toReal / 2 < (μ (P m)).toReal := hm_spec m le_rfl
  have hinter_sub : K' m ∩ P m ⊆ interAtLeast K' t := by
    rintro x ⟨hxm, hxSt | hxU⟩
    · exact hxSt
    · rcases Set.mem_iUnion₂.mp hxU with ⟨I, hIF, hxI⟩
      have hI_range : I ⊆ Finset.range m := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1
      have hm_not : m ∉ I := fun hmI ↦ Nat.lt_irrefl m (Finset.mem_range.mp (hI_range hmI))
      exact False.elim ((mem_interExact_iff.mp hxI).2 m hm_not hxm)
  have hinter_zero : μ (K' m ∩ P m) = 0 := MeasureTheory.measure_mono_null hinter_sub hSt
  have hadd_le : μ (K' m) + μ (P m) ≤ μ W := by
    calc
      μ (K' m) + μ (P m)
        = μ (K' m ∪ P m) + μ (K' m ∩ P m) :=
          (MeasureTheory.measure_union_add_inter (K' m) (hP_meas m)).symm
      _ = μ (K' m ∪ P m) := by rw [hinter_zero, add_zero]
      _ ≤ μ W :=
          MeasureTheory.measure_mono (Set.union_subset (Set.subset_iUnion K' m) (hP_sub m))
  have hKm_top : μ (K' m) ≠ ⊤ :=
    ne_top_of_le_ne_top hW_top (MeasureTheory.measure_mono (Set.subset_iUnion K' m))
  have hreal_le : (μ (K' m)).toReal + (μ (P m)).toReal ≤ (μ W).toReal := by
    rw [← ENNReal.toReal_add hKm_top (hP_top m)]
    exact ENNReal.toReal_mono hW_top hadd_le
  have hc_le_Km : c.toReal ≤ (μ (K' m)).toReal := ENNReal.toReal_mono hKm_top (hcle m)
  linarith

/-- For $0 < \delta < 1$ and any $t \in \mathbb{N}$, every infinite subfamily $\mathcal{S}$ of
`stepOneFamily δ` contains a finite subfamily $\mathcal{Q} \subseteq \mathcal{S}$ of cardinality
$t$ whose members share a common point in $[0, 1]$. -/
theorem exists_mem_Icc_ncard_eq_of_infinite_subset_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (t : ℕ) {𝒮 : Set (Set ℝ)} (h𝒮_sub : 𝒮 ⊆ stepOneFamily δ)
    (h𝒮_inf : 𝒮.Infinite) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ 𝒬 ⊆ 𝒮, 𝒬.Finite ∧ 𝒬.ncard = t ∧ ∀ K ∈ 𝒬, r ∈ K := by
  classical
  let e : ℕ ↪ 𝒮 := h𝒮_inf.natEmbedding
  let K' : ℕ → Set ℝ := fun n ↦ (e n).1
  have hK'_mem : ∀ n, K' n ∈ stepOneFamily δ := fun n ↦ h𝒮_sub (e n).2
  have hK'_inj : Function.Injective K' := fun m n hmn ↦ e.injective (Subtype.ext hmn)
  have hIcc_top : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hpos : 0 < MeasureTheory.volume (interAtLeast K' t) :=
    pos_measure_interAtLeast MeasureTheory.volume hIcc_top
      (fun n ↦ subset_Icc_of_mem_stepOneFamily (hK'_mem n))
      (fun n ↦ measurableSet_of_mem_stepOneFamily (hK'_mem n))
      (ENNReal.ofReal_pos.mpr hδ0)
      (fun n ↦ ofReal_le_volume_of_mem_stepOneFamily hδ0 hδ1 (hK'_mem n))
      t
  rcases MeasureTheory.nonempty_of_measure_ne_zero hpos.ne' with ⟨r, hr⟩
  rw [mem_interAtLeast_iff] at hr
  rcases hr with ⟨hrU, I, hIcard, hrI⟩
  rcases Set.mem_iUnion.mp hrU with ⟨n₀, hn₀⟩
  have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := subset_Icc_of_mem_stepOneFamily (hK'_mem n₀) hn₀
  let Qfin : Finset (Set ℝ) := I.image K'
  refine ⟨r, hrIcc, (Qfin : Set (Set ℝ)), ?_, Qfin.finite_toSet, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨n, _, rfl⟩
    exact (e n).2
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injective I hK'_inj, hIcard]
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨n, hn, rfl⟩
    exact hrI n hn

end Papers.arxiv_2509_06731
