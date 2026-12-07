module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Schaller, Stephen Boyd, "A Note
   on Optimal Product Pricing", arXiv:2511.06156 (v4), https://arxiv.org/abs/2511.06156.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ExpEnvelope
public import Papers.arxiv_2511_06156.Problem

/-!
# Concave Secant Upper Bound on Optimal Profit

Formalization of Section 4.4 (*Upper bound on optimal profit*) of Maximilian Schaller and
Stephen Boyd, *A Note on Optimal Product Pricing* (`arXiv:2511.06156`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2511_06156.expSecant`, `Papers.arxiv_2511_06156.exp_le_expSecant`,
  `Papers.arxiv_2511_06156.expSecant_le_of_concaveOn`: affine upper secant envelope of `Real.exp`
  on `[l, u]` (via `PaperLib.Analysis.Convex.ExpEnvelope`) and its minimality among concave
  majorizers on `[l, u]`.
- `Papers.arxiv_2511_06156.demandPlusPrice_bounds_of_box`,
  `Papers.arxiv_2511_06156.demandPlusPrice_bounds_of_box_and_demand`: box-induced and
  demand-tightened lower and upper limits `l_i ≤ (E *ᵥ π)_i + π_i ≤ u_i`.
- `Papers.arxiv_2511_06156.profitUpperSurrogate`,
  `Papers.arxiv_2511_06156.concaveOn_profitUpperSurrogate`,
  `Papers.arxiv_2511_06156.continuous_profitUpperSurrogate`,
  `Papers.arxiv_2511_06156.exists_isMaxOn_profitUpperSurrogate`,
  `Papers.arxiv_2511_06156.profit_le_profitUpperSurrogate`,
  `Papers.arxiv_2511_06156.profit_le_of_isMaxOn_profitUpperSurrogate`: concave relaxation of the
  profit objective, existence of a global maximizer over bounded polyhedral price constraints, and
  certified global profit upper bound.

## Source correspondence

- `pricing.tex`, Section 4.4 (*Upper bound on optimal profit*,
  lines 802–815).

## Source notes

- None.
-/

public section

namespace Papers.arxiv_2511_06156

open Matrix Finset

section SecantEnvelope

/-- Affine upper secant envelope of `Real.exp` over `[l, u]`, defined via the canonical
`Real.expSecant` from `PaperLib.Analysis.Convex.ExpEnvelope`. -/
noncomputable abbrev expSecant (l u z : ℝ) : ℝ :=
  Real.expSecant l u z

/-- The affine secant envelope `expSecant l u` majorizes `Real.exp` on `[l, u]`. -/
theorem exp_le_expSecant {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) :
    Real.exp z ≤ expSecant l u z := by
  rcases (hl.trans hu).eq_or_lt with hlu | hlt
  · subst hlu
    rw [le_antisymm hu hl, expSecant, Real.expSecant_self]
  · have hden : 0 < u - l := sub_pos.mpr hlt
    set t : ℝ := (z - l) / (u - l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hu l)
    have hcomb : (1 - t) * l + t * u = z := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hconv := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ u)
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hcomb] at hconv
    refine hconv.trans_eq ?_
    rw [expSecant, Real.expSecant_def]
    dsimp only [t]
    field_simp [hden.ne']
    ring

/-- `expSecant l u` is the pointwise smallest concave majorizer of `Real.exp` on `[l, u]`. -/
theorem expSecant_le_of_concaveOn {l u : ℝ} (hlu : l ≤ u) {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Icc l u) g)
    (hg_maj : ∀ z ∈ Set.Icc l u, Real.exp z ≤ g z)
    {z : ℝ} (hz : z ∈ Set.Icc l u) :
    expSecant l u z ≤ g z := by
  rcases hlu.eq_or_lt with rfl | hlt
  · have hzl : z = l := le_antisymm hz.2 hz.1
    rw [hzl]
    simpa [expSecant] using hg_maj l ⟨le_rfl, le_rfl⟩
  · have hden : 0 < u - l := sub_pos.mpr hlt
    set t : ℝ := (z - l) / (u - l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hz.2 l)
    have hcomb : (1 - t) * l + t * u = z := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hconc := hg_conc.2 ⟨le_rfl, hlu⟩ ⟨hlu, le_rfl⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hcomb] at hconc
    have hgl : Real.exp l ≤ g l := hg_maj l ⟨le_rfl, hlu⟩
    have hgu : Real.exp u ≤ g u := hg_maj u ⟨hlu, le_rfl⟩
    calc
      expSecant l u z =
          (Real.exp u - Real.exp l) / (u - l) * (z - l) + Real.exp l :=
        Real.expSecant_def l u z
      _ = (1 - t) * Real.exp l + t * Real.exp u := by
        dsimp only [t]
        field_simp [hden.ne']
        ring
      _ ≤ (1 - t) * g l + t * g u :=
        add_le_add (mul_le_mul_of_nonneg_left hgl (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hgu ht0)
      _ ≤ g z := hconc

end SecantEnvelope

section IntervalLimits

/-- Any price change `π` in `[πMin, πMax]` satisfies
`demandLowerBound (E + 1) πMin πMax i ≤ (E *ᵥ π) i + π i ≤ demandUpperBound (E + 1) πMin πMax i`. -/
theorem demandPlusPrice_bounds_of_box {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) {πMin πMax π : n → ℝ}
    (hMin : ∀ j, πMin j ≤ π j) (hMax : ∀ j, π j ≤ πMax j) (i : n) :
    demandLowerBound (E + 1) πMin πMax i ≤ (E *ᵥ π) i + π i ∧
      (E *ᵥ π) i + π i ≤ demandUpperBound (E + 1) πMin πMax i := by
  have hmul : ((E + 1) *ᵥ π) i = (E *ᵥ π) i + π i := by
    simp [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [← hmul]
  exact ⟨demandLowerBound_le_mulVec (E + 1) hMin hMax i,
    mulVec_le_demandUpperBound (E + 1) hMin hMax i⟩

/-- Combining box price limits `[πMin, πMax]` with explicit demand change bounds
`δMin ≤ E *ᵥ π ≤ δMax` yields tightened lower and upper bounds on `(E *ᵥ π) i + π i`. -/
theorem demandPlusPrice_bounds_of_box_and_demand {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) {πMin πMax π δMin δMax : n → ℝ}
    (hMin : ∀ j, πMin j ≤ π j) (hMax : ∀ j, π j ≤ πMax j)
    (hδMin : ∀ i, δMin i ≤ (E *ᵥ π) i) (hδMax : ∀ i, (E *ᵥ π) i ≤ δMax i) (i : n) :
    max (demandLowerBound (E + 1) πMin πMax i) (δMin i + πMin i) ≤ (E *ᵥ π) i + π i ∧
      (E *ᵥ π) i + π i ≤ min (demandUpperBound (E + 1) πMin πMax i) (δMax i + πMax i) := by
  obtain ⟨hBoxLo, hBoxHi⟩ := demandPlusPrice_bounds_of_box E hMin hMax i
  exact ⟨max_le hBoxLo (add_le_add (hδMin i) (hMin i)),
    le_min hBoxHi (add_le_add (hδMax i) (hMax i))⟩

end IntervalLimits

section SecantUpperBound

variable {n : Type*} [Fintype n]

/-- Concave secant relaxation upper-bounding the profit objective,
replacing `exp ((E *ᵥ π)_i + π_i)` with `expSecant (l i) (u i) ((E *ᵥ π)_i + π_i)`. -/
noncomputable def profitUpperSurrogate (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (l u π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * expSecant (l i) (u i) ((E *ᵥ π) i + π i) - κNom i * Real.exp ((E *ᵥ π) i))

/-- Definitional unfolding of `profitUpperSurrogate`. -/
theorem profitUpperSurrogate_def (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (l u π : n → ℝ) :
    profitUpperSurrogate rNom κNom E l u π =
      ∑ i, (rNom i * expSecant (l i) (u i) ((E *ᵥ π) i +
        π i) - κNom i * Real.exp ((E *ᵥ π) i)) := by
  unfold profitUpperSurrogate
  rfl

/-- When `κNom ≥ 0`, `π ↦ profitUpperSurrogate rNom κNom E l u π` is concave on `n → ℝ`. -/
theorem concaveOn_profitUpperSurrogate (rNom : n → ℝ) {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) (l u : n → ℝ) :
    ConcaveOn ℝ Set.univ (profitUpperSurrogate rNom κNom E l u) := by
  have heq : profitUpperSurrogate rNom κNom E l u =
      (fun π ↦ ∑ i, rNom i * expSecant (l i) (u i) ((E *ᵥ π) i + π i)) - costTerm κNom E := by
    ext π
    simp [profitUpperSurrogate, costTerm_def, sum_sub_distrib]
  rw [heq]
  refine ConcaveOn.sub ?_ (convexOn_costTerm hκ E)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hExy : (E *ᵥ (a • x + b • y)) i = a * (E *ᵥ x) i + b * (E *ᵥ y) i := by
    simp [mulVec_add, mulVec_smul]
  simp only [expSecant, Real.expSecant_def, hExy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hid :
      a * (rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            ((E *ᵥ x) i + x i - l i) + Real.exp (l i))) +
        b * (rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            ((E *ᵥ y) i + y i - l i) + Real.exp (l i))) =
      rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
          (a * (E *ᵥ x) i + b * (E *ᵥ y) i + (a * x i + b * y i) - l i) + Real.exp (l i)) := by
    calc
      a * (rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            ((E *ᵥ x) i + x i - l i) + Real.exp (l i))) +
        b * (rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            ((E *ᵥ y) i + y i - l i) + Real.exp (l i))) =
        rNom i * ((a + b) * (Real.exp (l i) -
            (Real.exp (u i) - Real.exp (l i)) / (u i - l i) * l i) +
          (Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            (a * ((E *ᵥ x) i + x i) + b * ((E *ᵥ y) i + y i))) := by ring
      _ = rNom i * ((Real.exp (u i) - Real.exp (l i)) / (u i - l i) *
            (a * (E *ᵥ x) i + b * (E *ᵥ y) i + (a * x i + b * y i) - l i) + Real.exp (l i)) := by
        rw [hab, one_mul]
        ring
  exact hid.le

/-- The concave secant upper surrogate `profitUpperSurrogate rNom κNom E l u` is continuous on
`n → ℝ`. -/
theorem continuous_profitUpperSurrogate (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (l u : n → ℝ) :
    Continuous (profitUpperSurrogate rNom κNom E l u) := by
  unfold profitUpperSurrogate
  simp only [expSecant, Real.expSecant_def, mulVec, dotProduct]
  fun_prop

/-- Every nonempty bounded polyhedral price constraint set admits a global maximizer of
`profitUpperSurrogate`. -/
theorem exists_isMaxOn_profitUpperSurrogate (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (l u : n → ℝ) {k m : Type*} {A : Matrix k n ℝ} {b : k → ℝ}
    {F : Matrix m n ℝ} {g : m → ℝ}
    (hne : (polyhedralPriceSet A b F g).Nonempty)
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g)) :
    ∃ πUB ∈ polyhedralPriceSet A b F g,
      IsMaxOn (profitUpperSurrogate rNom κNom E l u) (polyhedralPriceSet A b F g) πUB :=
  (isCompact_polyhedralPriceSet hb).exists_isMaxOn hne
    (continuous_profitUpperSurrogate rNom κNom E l u).continuousOn

/-- Whenever `rNom ≥ 0` and `l i ≤ (E *ᵥ π) i + π i ≤ u i` for all `i`,
`profit rNom κNom E π ≤ profitUpperSurrogate rNom κNom E l u π`. -/
theorem profit_le_profitUpperSurrogate {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ) {l u π : n → ℝ}
    (hl : ∀ i, l i ≤ (E *ᵥ π) i + π i) (hu : ∀ i, (E *ᵥ π) i + π i ≤ u i) :
    profit rNom κNom E π ≤ profitUpperSurrogate rNom κNom E l u π := by
  simp only [profit_def, profitUpperSurrogate]
  refine sum_le_sum fun i _ ↦ ?_
  refine sub_le_sub_right ?_ _
  exact mul_le_mul_of_nonneg_left (exp_le_expSecant (hl i) (hu i)) (hr i)

/-- Any global maximizer `πUB` of the concave relaxation `profitUpperSurrogate` on `S` yields
an upper bound `profit rNom κNom E π ≤ profitUpperSurrogate rNom κNom E l u πUB` for all `π ∈ S`. -/
theorem profit_le_of_isMaxOn_profitUpperSurrogate {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ) {l u : n → ℝ} {S : Set (n → ℝ)}
    (hBounds : ∀ π ∈ S, ∀ i, l i ≤ (E *ᵥ π) i + π i ∧ (E *ᵥ π) i + π i ≤ u i)
    {πUB : n → ℝ} (hMax : IsMaxOn (profitUpperSurrogate rNom κNom E l u) S πUB)
    {π : n → ℝ} (hπ : π ∈ S) :
    profit rNom κNom E π ≤ profitUpperSurrogate rNom κNom E l u πUB :=
  (profit_le_profitUpperSurrogate hr κNom E
    (fun i ↦ (hBounds π hπ i).1) (fun i ↦ (hBounds π hπ i).2)).trans (hMax hπ)

end SecantUpperBound

end Papers.arxiv_2511_06156
