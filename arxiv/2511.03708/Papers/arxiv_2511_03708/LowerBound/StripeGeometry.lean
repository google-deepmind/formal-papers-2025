module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_03708.ProblemSetup

import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Multi-Stripe Partition Geometry and Hard-Instance Covariate Law

Constructs the parameterized multi-stripe domain partition (`StripeLayout`) unifying equal-width
stripes (`equalStripeSpec`) and split-width stripes (`splitStripeSpec`), defines micro-cells
(`microCell`), centers (`microCenter`), inner balls (`microBall`), and the uniform hard-instance
covariate distribution (`hardCovariateLaw`), and proves probability normalization, topological
support, and bounded-density membership (`HasBoundedDensity`) (`arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.StripeLayout`, `Papers.arxiv_2511_03708.equalStripeSpec`,
  `Papers.arxiv_2511_03708.splitStripeSpec`
- `Papers.arxiv_2511_03708.StripeLayout.{cellWidth, numCells, microCell, microCenter,
  microBall, supportUnion, hardCovariateLaw}`
- `Papers.arxiv_2511_03708.StripeLayout.{isProbabilityMeasure_hardCovariateLaw,
  support_hardCovariateLaw}`
- `Papers.arxiv_2511_03708.{hasBoundedDensity_equalStripeSpec,
  hasBoundedDensity_splitStripeSpec}`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 5.2 and Appendix A.4: multi-stripe domain partition, inner balls `B_{m,j}`,
  covariate distribution `P_X`, and Assumption 1 (`HasBoundedDensity`) verification.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Parameterized multi-stripe geometry -/

section StripeGeometry

/-- A multi-stripe partition of `[0, 1]^d` into `M` coordinate-`0` stripes
`[left m, left m + 1 / invWidth m)` subdivided into micro-cells of side
`1 / (invWidth m * subdiv m)`. -/
structure StripeLayout (d M : ℕ) where
  hd : 1 ≤ d
  /-- Reciprocal stripe width `k_m` along coordinate `0` (`width_m = 1 / k_m`). -/
  invWidth : Fin M → ℕ
  /-- Number of coordinate-`0` subintervals `z_m` inside stripe `m`. -/
  subdiv : Fin M → ℕ
  /-- Left endpoint `a_m` of stripe `m` along coordinate `0`. -/
  left : Fin M → ℝ
  invWidth_pos : ∀ m, 1 ≤ invWidth m
  subdiv_pos : ∀ m, 1 ≤ subdiv m
  left_nonneg : ∀ m, 0 ≤ left m
  right_le_one : ∀ m, left m + ((invWidth m : ℝ))⁻¹ ≤ 1
  stripe_disjoint : ∀ m₁ m₂, m₁ ≠ m₂ →
    Disjoint (Set.Ico (left m₁) (left m₁ + ((invWidth m₁ : ℝ))⁻¹))
      (Set.Ico (left m₂) (left m₂ + ((invWidth m₂ : ℝ))⁻¹))
  sum_invWidth : ∑ m : Fin M, ((invWidth m : ℝ))⁻¹ = 1
  stripe_cover : ∀ t ∈ Set.Ico (0 : ℝ) 1,
    ∃ m : Fin M, t ∈ Set.Ico (left m) (left m + ((invWidth m : ℝ))⁻¹)

namespace StripeLayout

variable {d M : ℕ} (L : StripeLayout d M)

/-- Side length `w_m = 1 / (k_m * z_m)` of every micro-cell in stripe `m`. -/
noncomputable def cellWidth (m : Fin M) : ℝ := ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹

theorem cellWidth_def (m : Fin M) :
    L.cellWidth m = ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹ := by rfl

theorem cellWidth_pos (m : Fin M) : 0 < L.cellWidth m := by
  rw [cellWidth_def]; have := L.invWidth_pos m; have := L.subdiv_pos m; positivity

theorem cellWidth_le_one (m : Fin M) : L.cellWidth m ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.mul_pos (L.invWidth_pos m) (L.subdiv_pos m))

/-- Number of grid cuts along coordinate `c` inside stripe `m`. -/
def coordCuts (m : Fin M) (c : Fin d) : ℕ :=
  if c.val = 0 then L.subdiv m else L.invWidth m * L.subdiv m

theorem coordCuts_def (m : Fin M) (c : Fin d) :
    L.coordCuts m c = if c.val = 0 then L.subdiv m else L.invWidth m * L.subdiv m := by rfl

/-- Number of micro-cells `Z_m = ∏ c, coordCuts m c` in stripe `m`. -/
def numCells (m : Fin M) : ℕ := ∏ c : Fin d, L.coordCuts m c

theorem numCells_def (m : Fin M) : L.numCells m = ∏ c : Fin d, L.coordCuts m c := by rfl

theorem numCells_eq (m : Fin M) :
    L.numCells m = L.subdiv m * (L.invWidth m * L.subdiv m) ^ (d - 1) := by
  rw [numCells_def]
  let c0 : Fin d := ⟨0, L.hd⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun c : Fin d ↦ L.coordCuts m c) (Finset.mem_univ c0)]
  have h0 : L.coordCuts m c0 = L.subdiv m := by simp [coordCuts_def, c0]
  have hrest : ∀ c ∈ Finset.univ.erase c0, L.coordCuts m c = L.invWidth m * L.subdiv m :=
    fun c hc ↦ by simp [coordCuts_def, show c.val ≠ 0 from fun hz ↦
      (Finset.mem_erase.mp hc).1 (Fin.ext hz)]
  rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const]; simp

theorem numCells_pos (m : Fin M) : 1 ≤ L.numCells m := by
  rw [numCells_eq]
  exact Nat.mul_pos (L.subdiv_pos m) (pow_pos (Nat.mul_pos (L.invWidth_pos m) (L.subdiv_pos m)) _)

/-- Equivalence between flat micro-cell index `Fin (numCells m)` and grid multi-indices. -/
def cellMultiIdx (m : Fin M) : Fin (L.numCells m) ≃ ∀ c : Fin d, Fin (L.coordCuts m c) :=
  (finCongr (L.numCells_def m)).trans (finPiFinEquiv (n := L.coordCuts m)).symm

theorem cellMultiIdx_def (m : Fin M) :
    L.cellMultiIdx m =
      (finCongr (L.numCells_def m)).trans (finPiFinEquiv (n := L.coordCuts m)).symm := by rfl

/-- Coordinate lower endpoint `a_{m,j,c}` of micro-cell `(m, j)` along coordinate `c`. -/
noncomputable def cellCoordLeft (m : Fin M) (j : Fin (L.numCells m)) (c : Fin d) : ℝ :=
  (if c.val = 0 then L.left m else 0) + ((L.cellMultiIdx m j c).val : ℝ) * L.cellWidth m

theorem cellCoordLeft_def (m : Fin M) (j : Fin (L.numCells m)) (c : Fin d) :
    L.cellCoordLeft m j c =
      (if c.val = 0 then L.left m else 0) + ((L.cellMultiIdx m j c).val : ℝ) * L.cellWidth m := by
  rfl

/-- Micro-cell `C_{m,j}` as `∏ c, [a_{m,j,c}, a_{m,j,c} + w_m)`. -/
noncomputable def microCell (m : Fin M) (j : Fin (L.numCells m)) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun c ↦ Set.Ico (L.cellCoordLeft m j c) (L.cellCoordLeft m j c + L.cellWidth m)

theorem microCell_def (m : Fin M) (j : Fin (L.numCells m)) :
    L.microCell m j = Set.pi Set.univ fun c ↦
      Set.Ico (L.cellCoordLeft m j c) (L.cellCoordLeft m j c + L.cellWidth m) := by rfl

@[simp, grind =]
theorem mem_microCell_iff (m : Fin M) (j : Fin (L.numCells m)) (x : Fin d → ℝ) :
    x ∈ L.microCell m j ↔
      ∀ c : Fin d, L.cellCoordLeft m j c ≤ x c ∧ x c < L.cellCoordLeft m j c + L.cellWidth m :=
  ⟨fun h c ↦ h c (Set.mem_univ c), fun h c _ ↦ h c⟩

/-- Center `q_{m,j}` of micro-cell `C_{m,j}`. -/
noncomputable def microCenter (m : Fin M) (j : Fin (L.numCells m)) : Fin d → ℝ :=
  fun c ↦ L.cellCoordLeft m j c + L.cellWidth m / 2

theorem microCenter_def (m : Fin M) (j : Fin (L.numCells m)) :
    L.microCenter m j = fun c ↦ L.cellCoordLeft m j c + L.cellWidth m / 2 := by rfl

@[simp, grind =]
theorem microCenter_apply (m : Fin M) (j : Fin (L.numCells m)) (c : Fin d) :
    L.microCenter m j c = L.cellCoordLeft m j c + L.cellWidth m / 2 := by rfl

/-- Inner `ℓ_∞` ball `B_{m,j} = B_∞(q_{m,j}, w_m / 4)` inside micro-cell `C_{m,j}`. -/
noncomputable def microBall (m : Fin M) (j : Fin (L.numCells m)) : Set (Fin d → ℝ) :=
  Metric.closedBall (L.microCenter m j) (L.cellWidth m / 4)

theorem microBall_def (m : Fin M) (j : Fin (L.numCells m)) :
    L.microBall m j = Metric.closedBall (L.microCenter m j) (L.cellWidth m / 4) := by rfl

/-- Support union `⋃ m, ⋃ j, B_{m,j}` of the hard-instance covariate distribution. -/
noncomputable def supportUnion : Set (Fin d → ℝ) :=
  ⋃ m : Fin M, ⋃ j : Fin (L.numCells m), L.microBall m j

theorem supportUnion_def :
    L.supportUnion = ⋃ m : Fin M, ⋃ j : Fin (L.numCells m), L.microBall m j := by rfl

private theorem cellCoord0_bounds (m : Fin M) (j : Fin (L.numCells m)) :
    L.left m ≤ L.cellCoordLeft m j ⟨0, L.hd⟩ ∧
    L.cellCoordLeft m j ⟨0, L.hd⟩ + L.cellWidth m ≤ L.left m + ((L.invWidth m : ℝ))⁻¹ := by
  have hidx : ((L.cellMultiIdx m j ⟨0, L.hd⟩).val + 1 : ℝ) ≤ L.subdiv m := by
    exact_mod_cast (by simpa [coordCuts_def] using (L.cellMultiIdx m j ⟨0, L.hd⟩).isLt)
  have hz_pos : (0 : ℝ) < L.subdiv m := Nat.cast_pos.mpr (L.subdiv_pos m)
  have hstep : (((L.cellMultiIdx m j ⟨0, L.hd⟩).val : ℝ) + 1) * L.cellWidth m ≤
      ((L.invWidth m : ℝ))⁻¹ := by
    rw [cellWidth_def, Nat.cast_mul, mul_inv]
    calc (((L.cellMultiIdx m j ⟨0, L.hd⟩).val : ℝ) + 1) *
          (((L.invWidth m : ℝ))⁻¹ * ((L.subdiv m : ℝ))⁻¹)
        ≤ (L.subdiv m : ℝ) * (((L.invWidth m : ℝ))⁻¹ * ((L.subdiv m : ℝ))⁻¹) := by gcongr
      _ = ((L.invWidth m : ℝ))⁻¹ := by field_simp [hz_pos.ne']
  rw [cellCoordLeft_def]; simp only [↓reduceIte]; have := L.cellWidth_pos m
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (L.cellMultiIdx m j ⟨0, L.hd⟩).val], by linarith⟩

/-- Each micro-cell coordinate interval lies in `[0, 1]`. -/
theorem cellCoordLeft_bounds (m : Fin M) (j : Fin (L.numCells m)) (c : Fin d) :
    0 ≤ L.cellCoordLeft m j c ∧ L.cellCoordLeft m j c + L.cellWidth m ≤ 1 := by
  by_cases hc : c.val = 0
  · have hceq : c = ⟨0, L.hd⟩ := Fin.ext hc; subst hceq
    have h0 := L.cellCoord0_bounds m j
    exact ⟨(L.left_nonneg m).trans h0.1, h0.2.trans (L.right_le_one m)⟩
  · have hw := L.cellWidth_pos m
    have hidx : ((L.cellMultiIdx m j c).val + 1 : ℝ) ≤ (L.invWidth m * L.subdiv m : ℕ) := by
      exact_mod_cast (by simpa [coordCuts_def, hc] using (L.cellMultiIdx m j c).isLt)
    have hpos : (0 : ℝ) < (L.invWidth m * L.subdiv m : ℕ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (L.invWidth_pos m) (L.subdiv_pos m))
    rw [cellCoordLeft_def]; simp only [hc, ↓reduceIte, zero_add]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hw.le, ?_⟩; rw [cellWidth_def]
    calc ((L.cellMultiIdx m j c).val : ℝ) * ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹ +
          ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹
        = (((L.cellMultiIdx m j c).val : ℝ) + 1) *
            ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹ := by ring
      _ ≤ ((L.invWidth m * L.subdiv m : ℕ) : ℝ) *
            ((L.invWidth m * L.subdiv m : ℕ) : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- Coordinate `0` of any point in `microCell m j` lies in stripe `m`. -/
theorem microCell_coord0_mem_stripe (m : Fin M) (j : Fin (L.numCells m)) {x : Fin d → ℝ}
    (hx : x ∈ L.microCell m j) :
    x ⟨0, L.hd⟩ ∈ Set.Ico (L.left m) (L.left m + ((L.invWidth m : ℝ))⁻¹) :=
  ⟨(L.cellCoord0_bounds m j).1.trans ((L.mem_microCell_iff m j x).1 hx ⟨0, L.hd⟩).1,
    lt_of_lt_of_le ((L.mem_microCell_iff m j x).1 hx ⟨0, L.hd⟩).2 (L.cellCoord0_bounds m j).2⟩

/-- Every point of `[0, 1)^d` lies in some micro-cell `microCell m j`. -/
theorem exists_mem_microCell {x : Fin d → ℝ} (hx : ∀ c : Fin d, x c ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (m : Fin M) (j : Fin (L.numCells m)), x ∈ L.microCell m j := by
  obtain ⟨m, hm⟩ := L.stripe_cover (x ⟨0, L.hd⟩) (hx ⟨0, L.hd⟩)
  have hw := L.cellWidth_pos m
  have hz_pos : (0 : ℝ) < L.subdiv m := Nat.cast_pos.mpr (L.subdiv_pos m)
  have hidx (c : Fin d) : ∃ k : Fin (L.coordCuts m c),
      (if c.val = 0 then L.left m else 0) + (k.val : ℝ) * L.cellWidth m ≤ x c ∧
      x c < (if c.val = 0 then L.left m else 0) + ((k.val : ℝ) + 1) * L.cellWidth m := by
    by_cases hc : c.val = 0
    · have hceq : c = ⟨0, L.hd⟩ := Fin.ext hc; subst hceq
      let u : ℝ := (x ⟨0, L.hd⟩ - L.left m) / L.cellWidth m
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hm.1) hw.le
      have hu_lt : u < L.subdiv m := by
        dsimp only [u]; rw [div_lt_iff₀ hw, cellWidth_def, Nat.cast_mul, mul_inv]
        have hmul : (L.subdiv m : ℝ) * (((L.invWidth m : ℝ))⁻¹ * ((L.subdiv m : ℝ))⁻¹) =
            ((L.invWidth m : ℝ))⁻¹ := by field_simp [hz_pos.ne']
        linarith [hm.2]
      refine ⟨⟨Nat.floor u, by simpa [coordCuts_def] using (Nat.floor_lt hu0).2 hu_lt⟩,
        ?_, ?_⟩ <;> simp only [↓reduceIte]
      · linarith [(le_div_iff₀ hw).1 (Nat.floor_le hu0)]
      · linarith [(div_lt_iff₀ hw).1 (Nat.lt_floor_add_one u)]
    · let u : ℝ := x c / L.cellWidth m
      have hu0 : 0 ≤ u := div_nonneg (hx c).1 hw.le
      have hpos : (0 : ℝ) < (L.invWidth m * L.subdiv m : ℕ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (L.invWidth_pos m) (L.subdiv_pos m))
      have hu_lt : u < (L.invWidth m * L.subdiv m : ℕ) := by
        dsimp only [u]; rw [div_lt_iff₀ hw, cellWidth_def, mul_inv_cancel₀ hpos.ne']
        exact (hx c).2
      refine ⟨⟨Nat.floor u, by simpa [coordCuts_def, hc] using (Nat.floor_lt hu0).2 hu_lt⟩,
        ?_, ?_⟩ <;> simp only [hc, ↓reduceIte, zero_add]
      · exact (le_div_iff₀ hw).1 (Nat.floor_le hu0)
      · exact (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one u)
  choose idx hlo hhi using hidx
  refine ⟨m, (L.cellMultiIdx m).symm idx, (L.mem_microCell_iff _ _ _).2 fun c ↦ ?_⟩
  rw [cellCoordLeft_def, (L.cellMultiIdx m).apply_symm_apply idx]
  exact ⟨hlo c, by linarith [hhi c]⟩

/-- Every micro-cell lies in `unitCube d`. -/
theorem microCell_subset_unitCube (m : Fin M) (j : Fin (L.numCells m)) :
    L.microCell m j ⊆ unitCube d := fun x hx ↦ mem_unitCube_iff.2 fun c ↦ by
  have h1 := (L.mem_microCell_iff m j x).1 hx c; have h2 := L.cellCoordLeft_bounds m j c
  exact ⟨by linarith, by linarith⟩

/-- Every inner ball `B_{m,j}` is contained in its micro-cell `C_{m,j}`. -/
theorem microBall_subset_microCell (m : Fin M) (j : Fin (L.numCells m)) :
    L.microBall m j ⊆ L.microCell m j := fun x hx ↦ by
  rw [microBall_def, Metric.mem_closedBall, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (by linarith [L.cellWidth_pos m])] at hx
  refine (L.mem_microCell_iff m j x).2 fun c ↦ ?_
  have hc := abs_le.1 (by simpa [Real.norm_eq_abs, microCenter_apply] using hx c)
  exact ⟨by linarith [L.cellWidth_pos m], by linarith [L.cellWidth_pos m]⟩

/-- Every inner ball `B_{m,j}` lies in `unitCube d`. -/
theorem microBall_subset_unitCube (m : Fin M) (j : Fin (L.numCells m)) :
    L.microBall m j ⊆ unitCube d :=
  (L.microBall_subset_microCell m j).trans (L.microCell_subset_unitCube m j)

/-- The support union lies in `unitCube d`. -/
theorem supportUnion_subset_unitCube : L.supportUnion ⊆ unitCube d := by
  rw [supportUnion_def]; exact Set.iUnion₂_subset fun m j ↦ L.microBall_subset_unitCube m j

private theorem exists_separating_coord {m₁ m₂ : Fin M} {j₁ : Fin (L.numCells m₁)}
    {j₂ : Fin (L.numCells m₂)} (h : (⟨m₁, j₁⟩ : Σ m, Fin (L.numCells m)) ≠ ⟨m₂, j₂⟩) :
    ∃ c : Fin d,
      L.cellCoordLeft m₁ j₁ c + L.cellWidth m₁ ≤ L.cellCoordLeft m₂ j₂ c ∨
      L.cellCoordLeft m₂ j₂ c + L.cellWidth m₂ ≤ L.cellCoordLeft m₁ j₁ c := by
  by_cases hm : m₁ = m₂
  · subst hm
    have hj : j₁ ≠ j₂ := fun heq ↦ h (by subst heq; rfl)
    obtain ⟨c, hc⟩ : ∃ c, (L.cellMultiIdx m₁ j₁ c).val ≠ (L.cellMultiIdx m₁ j₂ c).val := by
      by_contra hall; push Not at hall
      exact hj ((L.cellMultiIdx m₁).injective (funext fun c ↦ Fin.ext (hall c)))
    refine ⟨c, ?_⟩
    have hw := L.cellWidth_pos m₁; rw [cellCoordLeft_def, cellCoordLeft_def]
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · exact Or.inl (by nlinarith [show ((L.cellMultiIdx m₁ j₁ c).val : ℝ) + 1 ≤
        (L.cellMultiIdx m₁ j₂ c).val by exact_mod_cast Nat.succ_le_of_lt hlt])
    · exact Or.inr (by nlinarith [show ((L.cellMultiIdx m₁ j₂ c).val : ℝ) + 1 ≤
        (L.cellMultiIdx m₁ j₁ c).val by exact_mod_cast Nat.succ_le_of_lt hgt])
  · refine ⟨⟨0, L.hd⟩, ?_⟩
    have hdisj := L.stripe_disjoint m₁ m₂ hm
    have hpos₁ : (0 : ℝ) < ((L.invWidth m₁ : ℝ))⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (L.invWidth_pos m₁))
    have hpos₂ : (0 : ℝ) < ((L.invWidth m₂ : ℝ))⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (L.invWidth_pos m₂))
    have hstripe :
        L.left m₁ + ((L.invWidth m₁ : ℝ))⁻¹ ≤ L.left m₂ ∨
        L.left m₂ + ((L.invWidth m₂ : ℝ))⁻¹ ≤ L.left m₁ := by
      by_contra hboth; push Not at hboth
      exact Set.disjoint_left.1 hdisj ⟨le_max_left _ _, max_lt (by linarith) hboth.1⟩
        ⟨le_max_right _ _, max_lt hboth.2 (by linarith)⟩
    have hb₁ := L.cellCoord0_bounds m₁ j₁; have hb₂ := L.cellCoord0_bounds m₂ j₂
    rcases hstripe with h12 | h21
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Distinct micro-cells are disjoint. -/
theorem disjoint_microCell {m₁ m₂ : Fin M} {j₁ : Fin (L.numCells m₁)} {j₂ : Fin (L.numCells m₂)}
    (h : (⟨m₁, j₁⟩ : Σ m, Fin (L.numCells m)) ≠ ⟨m₂, j₂⟩) :
    Disjoint (L.microCell m₁ j₁) (L.microCell m₂ j₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases L.exists_separating_coord h with ⟨c, h12 | h21⟩ <;>
    linarith [(L.mem_microCell_iff m₁ j₁ x).1 hx₁ c, (L.mem_microCell_iff m₂ j₂ x).1 hx₂ c]

/-- Distinct inner balls are disjoint. -/
theorem disjoint_microBall {m₁ m₂ : Fin M} {j₁ : Fin (L.numCells m₁)} {j₂ : Fin (L.numCells m₂)}
    (h : (⟨m₁, j₁⟩ : Σ m, Fin (L.numCells m)) ≠ ⟨m₂, j₂⟩) :
    Disjoint (L.microBall m₁ j₁) (L.microBall m₂ j₂) :=
  (L.disjoint_microCell h).mono (L.microBall_subset_microCell m₁ j₁)
    (L.microBall_subset_microCell m₂ j₂)

/-- Distinct open micro-cells `{x | ‖x - q_{m,j}‖ < w_m / 2}` are disjoint. -/
theorem norm_sub_microCenter_ge_of_ne {m₁ m₂ : Fin M} {j₁ : Fin (L.numCells m₁)}
    {j₂ : Fin (L.numCells m₂)} (h : (⟨m₁, j₁⟩ : Σ m, Fin (L.numCells m)) ≠ ⟨m₂, j₂⟩)
    {x : Fin d → ℝ} (hx₁ : ‖x - L.microCenter m₁ j₁‖ < L.cellWidth m₁ / 2) :
    L.cellWidth m₂ / 2 ≤ ‖x - L.microCenter m₂ j₂‖ := by
  by_contra hlt; push Not at hlt
  rcases L.exists_separating_coord h with ⟨c, h12 | h21⟩ <;>
    have h1 := abs_lt.1 (lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - L.microCenter m₁ j₁) c) hx₁) <;>
    have h2 := abs_lt.1 (lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - L.microCenter m₂ j₂) c) hlt) <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- The `ℓ_∞` distance between points in distinct micro-cells is at least the sum of their
`ℓ_∞` distances to the boundaries of their respective cells. -/
theorem boundary_dist_add_le_norm {m₁ m₂ : Fin M} {j₁ : Fin (L.numCells m₁)}
    {j₂ : Fin (L.numCells m₂)} (h : (⟨m₁, j₁⟩ : Σ m, Fin (L.numCells m)) ≠ ⟨m₂, j₂⟩)
    {x x' : Fin d → ℝ} :
    (L.cellWidth m₁ / 2 - ‖x - L.microCenter m₁ j₁‖) +
      (L.cellWidth m₂ / 2 - ‖x' - L.microCenter m₂ j₂‖) ≤ ‖x - x'‖ := by
  rcases L.exists_separating_coord h with ⟨c, hsep⟩
  have h1 := abs_le.1 (show |x c - L.microCenter m₁ j₁ c| ≤ ‖x - L.microCenter m₁ j₁‖ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - L.microCenter m₁ j₁) c)
  have h2 := abs_le.1 (show |x' c - L.microCenter m₂ j₂ c| ≤ ‖x' - L.microCenter m₂ j₂‖ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x' - L.microCenter m₂ j₂) c)
  have h3 := abs_le.1 (show |x c - x' c| ≤ ‖x - x'‖ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x') c)
  rw [microCenter_apply] at h1 h2; rcases hsep with h12 | h21 <;> linarith

/-- Lebesgue volume of `B_∞(c, r)` in `Fin d → ℝ` is `(2 r)^d` for `0 ≤ r`. -/
theorem volume_closedBall_pi (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Fin d → ℝ)) (Metric.closedBall c r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [closedBall_pi c hr, volume_pi, Measure.pi_pi]; simp_rw [Real.volume_closedBall]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

/-- Lebesgue volume of `microBall m j` is `(w_m / 2)^d`. -/
theorem volume_microBall (m : Fin M) (j : Fin (L.numCells m)) :
    (volume : Measure (Fin d → ℝ)) (L.microBall m j) =
      ENNReal.ofReal ((L.cellWidth m / 2) ^ d) := by
  rw [microBall_def, volume_closedBall_pi _ (by linarith [L.cellWidth_pos m])]; congr 1; ring

/-- Lebesgue volume of `microCell m j` is `w_m^d`. -/
theorem volume_microCell (m : Fin M) (j : Fin (L.numCells m)) :
    (volume : Measure (Fin d → ℝ)) (L.microCell m j) = ENNReal.ofReal (L.cellWidth m ^ d) := by
  rw [microCell_def, volume_pi, Measure.pi_pi]; simp_rw [Real.volume_Ico, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (L.cellWidth_pos m).le]

theorem isClosed_microBall (m : Fin M) (j : Fin (L.numCells m)) : IsClosed (L.microBall m j) :=
  Metric.isClosed_closedBall

theorem measurableSet_microBall (m : Fin M) (j : Fin (L.numCells m)) :
    MeasurableSet (L.microBall m j) := (L.isClosed_microBall m j).measurableSet

theorem measurableSet_microCell (m : Fin M) (j : Fin (L.numCells m)) :
    MeasurableSet (L.microCell m j) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem isClosed_supportUnion : IsClosed L.supportUnion :=
  isClosed_iUnion_of_finite fun m ↦ isClosed_iUnion_of_finite fun j ↦ L.isClosed_microBall m j

theorem measurableSet_supportUnion : MeasurableSet L.supportUnion :=
  L.isClosed_supportUnion.measurableSet

/-- The hard-instance covariate distribution `P_X = 2^d • volume|_{⋃_{m,j} B_{m,j}}`. -/
noncomputable def hardCovariateLaw : Measure (Fin d → ℝ) :=
  (2 : ℝ≥0∞) ^ d • (volume : Measure (Fin d → ℝ)).restrict L.supportUnion

theorem hardCovariateLaw_def :
    L.hardCovariateLaw =
      (2 : ℝ≥0∞) ^ d • (volume : Measure (Fin d → ℝ)).restrict L.supportUnion := by rfl

theorem hardCovariateLaw_microBall (m : Fin M) (j : Fin (L.numCells m)) :
    L.hardCovariateLaw (L.microBall m j) = ENNReal.ofReal (L.cellWidth m ^ d) := by
  have hsub : L.microBall m j ⊆ L.supportUnion :=
    Set.subset_iUnion_of_subset m (Set.subset_iUnion_of_subset j subset_rfl)
  rw [hardCovariateLaw_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (L.measurableSet_microBall m j),
    Set.inter_eq_self_of_subset_left hsub, L.volume_microBall m j,
    show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 2; ring

theorem hardCovariateLaw_real_microBall (m : Fin M) (j : Fin (L.numCells m)) :
    L.hardCovariateLaw.real (L.microBall m j) = L.cellWidth m ^ d := by
  rw [measureReal_def, L.hardCovariateLaw_microBall m j,
    ENNReal.toReal_ofReal (pow_nonneg (L.cellWidth_pos m).le _)]

theorem hardCovariateLaw_microCell (m : Fin M) (j : Fin (L.numCells m)) :
    L.hardCovariateLaw (L.microCell m j) = ENNReal.ofReal (L.cellWidth m ^ d) := by
  have hinter : L.microCell m j ∩ L.supportUnion = L.microBall m j := by
    ext x; refine ⟨fun ⟨hxC, hxS⟩ ↦ ?_, fun hxB ↦ ⟨L.microBall_subset_microCell m j hxB,
      Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, hxB⟩⟩⟩⟩
    rw [supportUnion_def, Set.mem_iUnion] at hxS; rcases hxS with ⟨m', hxS⟩
    rw [Set.mem_iUnion] at hxS; rcases hxS with ⟨j', hxB⟩
    by_cases heq : (⟨m, j⟩ : Σ m, Fin (L.numCells m)) = ⟨m', j'⟩
    · cases heq; exact hxB
    · exact (Set.disjoint_left.1 (L.disjoint_microCell heq) hxC
        (L.microBall_subset_microCell m' j' hxB)).elim
  have hsub : L.microBall m j ⊆ L.supportUnion :=
    Set.subset_iUnion_of_subset m (Set.subset_iUnion_of_subset j subset_rfl)
  rw [← L.hardCovariateLaw_microBall m j, hardCovariateLaw_def, smul_apply, smul_apply,
    Measure.restrict_apply (L.measurableSet_microCell m j),
    Measure.restrict_apply (L.measurableSet_microBall m j), hinter,
    Set.inter_eq_self_of_subset_left hsub]

theorem hardCovariateLaw_real_microCell (m : Fin M) (j : Fin (L.numCells m)) :
    L.hardCovariateLaw.real (L.microCell m j) = L.cellWidth m ^ d := by
  rw [measureReal_def, L.hardCovariateLaw_microCell m j,
    ENNReal.toReal_ofReal (pow_nonneg (L.cellWidth_pos m).le _)]

theorem numCells_mul_cellWidth_pow (m : Fin M) :
    (L.numCells m : ℝ) * L.cellWidth m ^ d = ((L.invWidth m : ℝ))⁻¹ := by
  rw [L.numCells_eq m, L.cellWidth_def m]
  have hk_pos : (0 : ℝ) < L.invWidth m := Nat.cast_pos.mpr (L.invWidth_pos m)
  have hz_pos : (0 : ℝ) < L.subdiv m := Nat.cast_pos.mpr (L.subdiv_pos m)
  set u : ℝ := (L.invWidth m : ℝ) * L.subdiv m
  have hu : ((L.invWidth m * L.subdiv m : ℕ) : ℝ) = u := by push_cast; rfl
  have hpow : u⁻¹ ^ d = (u ^ (d - 1))⁻¹ * u⁻¹ := by
    conv_lhs => rw [(Nat.sub_add_cancel L.hd).symm]
    rw [pow_succ, inv_pow]
  rw [hu]; push_cast; rw [hpow]; dsimp only [u]; field_simp [hk_pos.ne', hz_pos.ne']

theorem isProbabilityMeasure_hardCovariateLaw : IsProbabilityMeasure L.hardCovariateLaw := by
  refine ⟨?_⟩
  have huniv : L.hardCovariateLaw Set.univ = L.hardCovariateLaw L.supportUnion := by
    rw [hardCovariateLaw_def, smul_apply, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Measure.restrict_apply L.measurableSet_supportUnion, Set.univ_inter, Set.inter_self]
  rw [huniv, supportUnion_def, show (⋃ m : Fin M, ⋃ j : Fin (L.numCells m), L.microBall m j) =
      ⋃ p : Σ m : Fin M, Fin (L.numCells m), L.microBall p.1 p.2 by ext; simp,
    measure_iUnion (fun _ _ hne ↦ L.disjoint_microBall hne)
      (fun p ↦ L.measurableSet_microBall p.1 p.2),
    tsum_fintype, Fintype.sum_sigma]
  simp_rw [L.hardCovariateLaw_microBall]
  have hsum_enn : (∑ m : Fin M, ∑ _j : Fin (L.numCells m), ENNReal.ofReal (L.cellWidth m ^ d)) =
      ENNReal.ofReal (∑ m : Fin M, ∑ _j : Fin (L.numCells m), L.cellWidth m ^ d) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (L.cellWidth_pos m).le _)]
    exact Finset.sum_congr rfl fun m _ ↦
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg (L.cellWidth_pos m).le _)).symm
  rw [hsum_enn]
  have hsum : ∑ m : Fin M, ∑ _j : Fin (L.numCells m), L.cellWidth m ^ d = 1 :=
    (Finset.sum_congr rfl fun m _ ↦ by simp).trans
      ((Finset.sum_congr rfl fun m _ ↦ L.numCells_mul_cellWidth_pow m).trans L.sum_invWidth)
  rw [hsum, ENNReal.ofReal_one]

local instance instIsProbabilityMeasureHardCovariateLawLocal :
    IsProbabilityMeasure L.hardCovariateLaw :=
  L.isProbabilityMeasure_hardCovariateLaw

theorem hardCovariateLaw_compl_unitCube : L.hardCovariateLaw (unitCube d)ᶜ = 0 := by
  rw [hardCovariateLaw_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_unitCube d).compl,
    Set.disjoint_iff_inter_eq_empty.1
      (Set.disjoint_compl_left_iff_subset.2 L.supportUnion_subset_unitCube),
    measure_empty, mul_zero]

private theorem shifted_subball_subset {m : Fin M} {j : Fin (L.numCells m)} {x : Fin d → ℝ}
    (hxB : x ∈ L.microBall m j) {ρ : ℝ} (hρ0 : 0 < ρ) (hρw : ρ ≤ L.cellWidth m / 4) :
    let y : Fin d → ℝ := fun c ↦
      if x c ≤ L.microCenter m j c then x c + ρ / 2 else x c - ρ / 2
    Metric.closedBall y (ρ / 2) ⊆ Metric.closedBall x ρ ∩ L.microBall m j := by
  intro y z hz
  have hz_norm (c : Fin d) : |z c - y c| ≤ ρ / 2 :=
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - y) c : |z c - y c| ≤ ‖z - y‖).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  have hx_norm (c : Fin d) : |x c - L.microCenter m j c| ≤ L.cellWidth m / 4 :=
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - L.microCenter m j) c :
        |x c - L.microCenter m j c| ≤ ‖x - L.microCenter m j‖).trans
      (by simpa [microBall_def, Metric.mem_closedBall, dist_eq_norm] using hxB)
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hρ0.le]; intro c
    have hzc := abs_le.1 (hz_norm c); rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [y] at hzc; split_ifs at hzc <;> exact ⟨by linarith, by linarith⟩
  · rw [microBall_def, Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (by linarith [L.cellWidth_pos m])]; intro c
    have hzc := abs_le.1 (hz_norm c); have hxc := abs_le.1 (hx_norm c)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; dsimp only [y] at hzc
    split_ifs at hzc <;> exact ⟨by linarith, by linarith⟩

/-- Topological support of `hardCovariateLaw` equals `supportUnion`. -/
theorem support_hardCovariateLaw : L.hardCovariateLaw.support = L.supportUnion := by
  ext x; constructor
  · intro hx
    have hcompl : L.hardCovariateLaw L.supportUnionᶜ = 0 := by
      rw [hardCovariateLaw_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply L.measurableSet_supportUnion.compl]; simp
    exact Measure.support_subset_of_isClosed L.isClosed_supportUnion (ae_iff.mpr hcompl) hx
  · intro hx
    rw [Measure.mem_support_iff_forall]; intro U hU
    rcases Metric.mem_nhds_iff.1 hU with ⟨ε, hε, hballU⟩
    rw [supportUnion_def, Set.mem_iUnion] at hx; rcases hx with ⟨m, hx⟩
    rw [Set.mem_iUnion] at hx; rcases hx with ⟨j, hxB⟩
    have hw := L.cellWidth_pos m
    let ρ : ℝ := min (ε / 2) (L.cellWidth m / 4)
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    have hsub := L.shifted_subball_subset hxB hρ (min_le_right _ _)
    let y : Fin d → ℝ := fun c ↦
      if x c ≤ L.microCenter m j c then x c + ρ / 2 else x c - ρ / 2
    have hsubU : Metric.closedBall y (ρ / 2) ⊆ U := fun z hz ↦
      hballU (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 (hsub hz).1)
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))))
    have hsubS : Metric.closedBall y (ρ / 2) ⊆ L.supportUnion := fun z hz ↦ by
      rw [supportUnion_def]; exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, (hsub hz).2⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsubU)
    rw [hardCovariateLaw_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
      Set.inter_eq_self_of_subset_left hsubS, volume_closedBall_pi y (by positivity)]
    exact ENNReal.mul_pos (by positivity) (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Upper bound `P_X.real (B_∞(x, r)) ≤ 4^d * r^d` for any `x` and `0 < r`. -/
theorem hardCovariateLaw_closedBall_le (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    L.hardCovariateLaw.real (Metric.closedBall x r) ≤ (4 : ℝ) ^ d * r ^ d := by
  rw [measureReal_def, hardCovariateLaw_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  have hvol : (2 : ℝ≥0∞) ^ d * (volume : Measure (Fin d → ℝ)) (Metric.closedBall x r) =
      ENNReal.ofReal ((4 : ℝ) ^ d * r ^ d) := by
    rw [volume_closedBall_pi x hr.le, show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; congr 2; ring
  exact (ENNReal.toReal_mono (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (mul_le_mul_right (measure_mono Set.inter_subset_left) _)).trans
    (by rw [hvol, ENNReal.toReal_ofReal (by positivity)])

private theorem hardCovariateLaw_closedBall_ge_small {m₀ : Fin M} {j₀ : Fin (L.numCells m₀)}
    {x : Fin d → ℝ} (hxB : x ∈ L.microBall m₀ j₀) {r : ℝ} (hr0 : 0 < r)
    (hrle : r ≤ 2 * L.cellWidth m₀) :
    (r / 4) ^ d ≤ L.hardCovariateLaw.real (Metric.closedBall x r) := by
  let ρ : ℝ := r / 8
  have hsub := L.shifted_subball_subset hxB (ρ := ρ) (by positivity) (by dsimp only [ρ]; linarith)
  let y : Fin d → ℝ := fun c ↦
    if x c ≤ L.microCenter m₀ j₀ c then x c + ρ / 2 else x c - ρ / 2
  have hsub_inter : Metric.closedBall y (ρ / 2) ⊆ Metric.closedBall x r ∩ L.supportUnion :=
    fun z hz ↦ ⟨Metric.closedBall_subset_closedBall (by dsimp only [ρ]; linarith) (hsub hz).1, by
      rw [supportUnion_def]; exact Set.mem_iUnion.2 ⟨m₀, Set.mem_iUnion.2 ⟨j₀, (hsub hz).2⟩⟩⟩
  have hvol : (2 : ℝ≥0∞) ^ d * (volume : Measure (Fin d → ℝ)) (Metric.closedBall y (ρ / 2)) =
      ENNReal.ofReal ((r / 4) ^ d) := by
    rw [volume_closedBall_pi y (by positivity),
      show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; congr 2; dsimp only [ρ]; ring
  rw [measureReal_def]
  have hle : ENNReal.ofReal ((r / 4) ^ d) ≤ L.hardCovariateLaw (Metric.closedBall x r) := by
    rw [← hvol, hardCovariateLaw_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    exact mul_le_mul_right (measure_mono hsub_inter) _
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hle)

private theorem volume_box_le_hardCovariateLaw_closedBall {x : Fin d → ℝ} {r : ℝ}
    {a b : Fin d → ℝ} (hab : ∀ c, a c ≤ b c) (hcube : ∀ c, 0 ≤ a c ∧ b c ≤ 1)
    (hbox_ball : Set.pi Set.univ (fun c ↦ Set.Ico (a c) (b c)) ⊆ Metric.closedBall x (r / 2))
    (hwidth : ∀ (m : Fin M) (j : Fin (L.numCells m)),
      (Set.pi Set.univ (fun c ↦ Set.Ico (a c) (b c)) ∩ L.microCell m j).Nonempty →
      L.cellWidth m ≤ r / 2) :
    (∏ c : Fin d, (b c - a c)) ≤ L.hardCovariateLaw.real (Metric.closedBall x r) := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun c ↦ Set.Ico (a c) (b c)
  classical
  let hits : Finset (Σ m : Fin M, Fin (L.numCells m)) :=
    Finset.univ.filter fun p ↦ (K ∩ L.microCell p.1 p.2).Nonempty
  have hcover : K ⊆ ⋃ p ∈ hits, L.microCell p.1 p.2 := fun y hy ↦ by
    obtain ⟨m, j, hmj⟩ := L.exists_mem_microCell fun c ↦
      ⟨(hcube c).1.trans (hy c (Set.mem_univ c)).1,
        lt_of_lt_of_le (hy c (Set.mem_univ c)).2 (hcube c).2⟩
    exact Set.mem_biUnion (x := (⟨m, j⟩ : Σ m, Fin (L.numCells m)))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨y, hy, hmj⟩⟩) hmj
  have hcell_sub : ∀ p ∈ hits, L.microCell p.1 p.2 ⊆ Metric.closedBall x r := by
    intro p hp z hz
    rcases (Finset.mem_filter.1 hp).2 with ⟨y, hyK, hyC⟩
    have hyB : ‖y - x‖ ≤ r / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hbox_ball hyK
    have hzy : ‖z - y‖ ≤ L.cellWidth p.1 := by
      rw [pi_norm_le_iff_of_nonneg (L.cellWidth_pos p.1).le]; intro c
      have hzc := (L.mem_microCell_iff p.1 p.2 z).1 hz c
      have hyc := (L.mem_microCell_iff p.1 p.2 y).1 hyC c
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
      _ ≤ r := by linarith [hzy.trans (hwidth p.1 p.2 ⟨y, hyK, hyC⟩)]
  have hvolK : (volume : Measure (Fin d → ℝ)) K = ENNReal.ofReal (∏ c : Fin d, (b c - a c)) := by
    rw [volume_pi, Measure.pi_pi]; simp_rw [Real.volume_Ico]
    rw [ENNReal.ofReal_prod_of_nonneg fun c _ ↦ sub_nonneg.mpr (hab c)]
  have hpair : (hits : Set (Σ m : Fin M, Fin (L.numCells m))).PairwiseDisjoint
      (fun p ↦ L.microCell p.1 p.2) := fun _ _ _ _ hne ↦ L.disjoint_microCell hne
  have hle_enn : ENNReal.ofReal (∏ c : Fin d, (b c - a c)) ≤
      L.hardCovariateLaw (Metric.closedBall x r) := by
    rw [← hvolK]
    calc (volume : Measure (Fin d → ℝ)) K
        ≤ (volume : Measure (Fin d → ℝ)) (⋃ p ∈ hits, L.microCell p.1 p.2) := measure_mono hcover
      _ = ∑ p ∈ hits, (volume : Measure (Fin d → ℝ)) (L.microCell p.1 p.2) :=
          measure_biUnion_finset hpair fun p _ ↦ L.measurableSet_microCell p.1 p.2
      _ = ∑ p ∈ hits, L.hardCovariateLaw (L.microCell p.1 p.2) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [L.volume_microCell p.1 p.2, L.hardCovariateLaw_microCell p.1 p.2]
      _ = L.hardCovariateLaw (⋃ p ∈ hits, L.microCell p.1 p.2) :=
          (measure_biUnion_finset hpair fun p _ ↦ L.measurableSet_microCell p.1 p.2).symm
      _ ≤ L.hardCovariateLaw (Metric.closedBall x r) :=
          measure_mono (Set.iUnion₂_subset hcell_sub)
  exact (ENNReal.toReal_ofReal (Finset.prod_nonneg fun c _ ↦
    sub_nonneg.mpr (hab c))).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hle_enn)

/-- Subinterval selection inside `[u, v]` of length `s ≤ v - u` within `s` of `t ∈ [u, v]`. -/
theorem exists_subinterval_length {u v t s : ℝ} (ht : t ∈ Set.Icc u v)
    (hs0 : 0 < s) (hsl : s ≤ v - u) :
    ∃ a b : ℝ, a ≤ b ∧ u ≤ a ∧ b ≤ v ∧ b - a = s ∧
      ∀ y ∈ Set.Ico a b, |y - t| ≤ s := by
  by_cases hright : t + s ≤ v
  · exact ⟨t, t + s, by linarith, ht.1, hright, by ring, fun y hy ↦
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · exact ⟨v - s, v, by linarith, by linarith, le_rfl, by ring, fun y hy ↦
      abs_le.2 ⟨by linarith [hy.1, ht.2], by linarith [hy.2, hright]⟩⟩

/-- General bounded-density criterion via coordinate-`0` good subintervals. -/
theorem hasBoundedDensity_of_goodInterval {cLow cHigh : ℝ} (hcLow_pos : 0 < cLow)
    (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hgood : ∀ (m₀ : Fin M) (j₀ : Fin (L.numCells m₀)) (x : Fin d → ℝ),
      x ∈ L.microBall m₀ j₀ → ∀ r : ℝ, 2 * L.cellWidth m₀ < r → r ≤ 1 →
      ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ b₀ ≤ 1 ∧ r / 4 ≤ b₀ - a₀ ∧
        (∀ y ∈ Set.Ico a₀ b₀, |y - x ⟨0, L.hd⟩| ≤ r / 2) ∧
        (∀ m : Fin M,
          (Set.Ico a₀ b₀ ∩ Set.Ico (L.left m) (L.left m + ((L.invWidth m : ℝ))⁻¹)).Nonempty →
          L.cellWidth m ≤ r / 2)) :
    HasBoundedDensity L.hardCovariateLaw cLow cHigh := by
  rw [hasBoundedDensity_def]
  refine ⟨hcLow_pos, hcLow.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num) d).trans hcHigh),
    fun x hx r ⟨hr0, hr1⟩ ↦ ⟨?_, (L.hardCovariateLaw_closedBall_le x hr0).trans (by gcongr)⟩⟩
  rw [L.support_hardCovariateLaw, supportUnion_def, Set.mem_iUnion] at hx
  rcases hx with ⟨m₀, hx⟩; rw [Set.mem_iUnion] at hx; rcases hx with ⟨j₀, hxB⟩
  by_cases hsmall : r ≤ 2 * L.cellWidth m₀
  · calc cLow * r ^ d ≤ (1 / 4 : ℝ) ^ d * r ^ d := by gcongr
      _ = (r / 4) ^ d := by rw [← mul_pow]; congr 1; ring
      _ ≤ L.hardCovariateLaw.real (Metric.closedBall x r) :=
        L.hardCovariateLaw_closedBall_ge_small hxB hr0 hsmall
  · push Not at hsmall
    obtain ⟨a₀, b₀, ha0, hb1, hlen0, hdist0, hw0⟩ := hgood m₀ j₀ x hxB r hsmall hr1
    have hxCube := L.microBall_subset_unitCube m₀ j₀ hxB
    have hcoord (c : Fin d) : ∃ ac bc : ℝ, ac ≤ bc ∧ 0 ≤ ac ∧ bc ≤ 1 ∧ r / 4 ≤ bc - ac ∧
        ∀ y ∈ Set.Ico ac bc, |y - x c| ≤ r / 2 := by
      obtain ⟨ac, bc, hab, ha, hb, hlen, hdist⟩ :=
        exists_subinterval_length ((mem_unitCube_iff.1 hxCube) c) (s := r / 2)
          (by positivity) (by linarith)
      exact ⟨ac, bc, hab, ha, hb, by linarith, hdist⟩
    choose a' b' hab' ha0' hb1' hlen' hdist' using hcoord
    let a : Fin d → ℝ := fun c ↦ if c.val = 0 then a₀ else a' c
    let b : Fin d → ℝ := fun c ↦ if c.val = 0 then b₀ else b' c
    have hab (c : Fin d) : a c ≤ b c := by
      dsimp only [a, b]; split_ifs
      · linarith
      · exact hab' c
    have hcube (c : Fin d) : 0 ≤ a c ∧ b c ≤ 1 := by
      dsimp only [a, b]; split_ifs
      · exact ⟨ha0, hb1⟩
      · exact ⟨ha0' c, hb1' c⟩
    have hlen (c : Fin d) : r / 4 ≤ b c - a c := by
      dsimp only [a, b]; split_ifs
      · exact hlen0
      · exact hlen' c
    have hbox_ball : Set.pi Set.univ (fun c ↦ Set.Ico (a c) (b c)) ⊆
        Metric.closedBall x (r / 2) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]; intro c
      have hyc := hy c (Set.mem_univ c); dsimp only [a, b] at hyc
      by_cases hc : c.val = 0
      · have hceq : c = ⟨0, L.hd⟩ := Fin.ext hc; subst hceq
        simp only [↓reduceIte] at hyc; simpa [Pi.sub_apply, Real.norm_eq_abs] using hdist0 _ hyc
      · simp only [hc, ↓reduceIte] at hyc
        simpa [Pi.sub_apply, Real.norm_eq_abs] using hdist' c _ hyc
    have hvol := L.volume_box_le_hardCovariateLaw_closedBall hab hcube hbox_ball
      fun m j ⟨y, hyK, hyC⟩ ↦ hw0 m ⟨y ⟨0, L.hd⟩,
        by simpa [a, b] using hyK ⟨0, L.hd⟩ (Set.mem_univ _),
        L.microCell_coord0_mem_stripe m j hyC⟩
    calc cLow * r ^ d ≤ (1 / 4 : ℝ) ^ d * r ^ d := by gcongr
      _ = ∏ _c : Fin d, (r / 4) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]; congr 1; ring
      _ ≤ ∏ c : Fin d, (b c - a c) := by gcongr with c; exact hlen c
      _ ≤ L.hardCovariateLaw.real (Metric.closedBall x r) := hvol

end StripeLayout

attribute [scoped instance] StripeLayout.isProbabilityMeasure_hardCovariateLaw

/-- Equal-width stripe layout: coordinate `0` split into `M` equal stripes `[m / M, (m + 1) / M)`
of width `1 / M`. -/
noncomputable def equalStripeSpec (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) : StripeLayout d M where
  hd := hd
  invWidth := fun _ ↦ M
  subdiv := z
  left := fun m ↦ (m.val : ℝ) / (M : ℝ)
  invWidth_pos := fun _ ↦ hM
  subdiv_pos := hz
  left_nonneg := fun _ ↦ by positivity
  right_le_one := fun m ↦ by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hmle : (m.val : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
    rw [show (m.val : ℝ) / M + ((M : ℝ))⁻¹ = ((m.val : ℝ) + 1) / M by field_simp [hMpos.ne'],
      div_le_one hMpos]; exact hmle
  stripe_disjoint := fun m₁ m₂ hne ↦ by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    have hsep {a b : Fin M} (hab : a.val < b.val)
        (hta : t < (a.val : ℝ) / M + ((M : ℝ))⁻¹) (htb : (b.val : ℝ) / M ≤ t) : False := by
      have hle : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
      have hcmp : ((a.val : ℝ) + 1) / M ≤ (b.val : ℝ) / M := by gcongr
      rw [show (a.val : ℝ) / M + ((M : ℝ))⁻¹ = ((a.val : ℝ) + 1) / M by
        field_simp [hMpos.ne']] at hta; linarith
    rcases lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq)) with hlt | hgt
    · exact hsep hlt ht₁.2 ht₂.1
    · exact hsep hgt ht₂.2 ht₁.1
  sum_invWidth := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; simp [mul_inv_cancel₀ hMpos.ne']
  stripe_cover := fun t ht ↦ by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let k : ℕ := Nat.floor (t * M)
    refine ⟨⟨k, (Nat.floor_lt (mul_nonneg ht.1 hMpos.le)).2 (by nlinarith [ht.2])⟩,
      (div_le_iff₀ hMpos).2 (Nat.floor_le (mul_nonneg ht.1 hMpos.le)), ?_⟩
    change t < (k : ℝ) / M + ((M : ℝ))⁻¹
    rw [show (k : ℝ) / M + ((M : ℝ))⁻¹ = ((k : ℝ) + 1) / M by field_simp [hMpos.ne'],
      lt_div_iff₀ hMpos]
    exact Nat.lt_floor_add_one (t * M)

@[simp, grind =]
theorem equalStripeSpec_invWidth {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (equalStripeSpec d M hd hM z hz).invWidth m = M := by rfl

@[simp, grind =]
theorem equalStripeSpec_subdiv {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (equalStripeSpec d M hd hM z hz).subdiv m = z m := by rfl

@[simp, grind =]
theorem equalStripeSpec_left {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (equalStripeSpec d M hd hM z hz).left m = (m.val : ℝ) / (M : ℝ) := by rfl

/-- Split-width stripe layout for `2 ≤ M`: stripe `0` is `[0, 1 / 2)` (`k_0 = 2`, `z_0 = 1`,
`w_0 = 1 / 2`), and stripes `1 ≤ m < M` split `[1 / 2, 1)` into `M - 1` equal stripes of width
`1 / (2 * (M - 1))`. -/
noncomputable def splitStripeSpec (d M : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) : StripeLayout d M where
  hd := hd
  invWidth := fun m ↦ if m.val = 0 then 2 else 2 * (M - 1)
  subdiv := fun m ↦ if m.val = 0 then 1 else z m
  left := fun m ↦
    if m.val = 0 then 0 else 1 / 2 + ((m.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ)
  invWidth_pos := fun _ ↦ by split_ifs <;> omega
  subdiv_pos := fun m ↦ by
    split_ifs
    · exact le_rfl
    · exact hz m
  left_nonneg := fun _ ↦ by
    split_ifs
    · exact le_rfl
    · positivity
  right_le_one := fun m ↦ by
    by_cases hm : m.val = 0
    · simp only [hm, ↓reduceIte]; norm_num
    · simp only [hm, ↓reduceIte]
      have hpos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
      have hmle : ((m.val - 1 : ℕ) : ℝ) + 1 ≤ (M - 1 : ℕ) := by
        exact_mod_cast (show (m.val - 1) + 1 ≤ M - 1 by omega)
      have hstep : (((m.val - 1 : ℕ) : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]; push_cast; linarith
      have hrew : ((m.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) +
          ((2 * (M - 1) : ℕ) : ℝ)⁻¹ =
          (((m.val - 1 : ℕ) : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) := by field_simp [hpos.ne']
      linarith
  stripe_disjoint := fun m₁ m₂ hne ↦ by
    have hpos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    by_cases h1 : m₁.val = 0
    · have h2 : m₂.val ≠ 0 := fun hz2 ↦ hne (Fin.ext (h1.trans hz2.symm))
      simp only [h1, ↓reduceIte, zero_add] at ht₁; simp only [h2, ↓reduceIte] at ht₂
      have ht1_lt : t < 1 / 2 := by simpa using ht₁.2
      linarith [ht₂.1, show (0 : ℝ) ≤ ((m₂.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ)
        by positivity]
    · by_cases h2 : m₂.val = 0
      · simp only [h2, ↓reduceIte, zero_add] at ht₂; simp only [h1, ↓reduceIte] at ht₁
        have ht2_lt : t < 1 / 2 := by simpa using ht₂.2
        linarith [ht₁.1, show (0 : ℝ) ≤ ((m₁.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ)
          by positivity]
      · simp only [h1, h2, ↓reduceIte] at ht₁ ht₂
        have hsep {a b : ℕ} (hab : a < b)
            (hta : t < 1 / 2 + (a : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) + ((2 * (M - 1) : ℕ) : ℝ)⁻¹)
            (htb : 1 / 2 + (b : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) ≤ t) : False := by
          have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
          have hcmp : ((a : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) ≤
              (b : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) := by gcongr
          have hrew : (a : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) + ((2 * (M - 1) : ℕ) : ℝ)⁻¹ =
              ((a : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) := by field_simp [hpos.ne']
          linarith
        rcases lt_or_gt_of_ne (show m₁.val - 1 ≠ m₂.val - 1 from fun heq ↦
            hne (Fin.ext (by omega))) with hlt | hgt
        · exact hsep hlt ht₁.2 ht₂.1
        · exact hsep hgt ht₂.2 ht₁.1
  sum_invWidth := by
    let m0 : Fin M := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0)]
    have h0 : (((if m0.val = 0 then 2 else 2 * (M - 1) : ℕ) : ℝ))⁻¹ = 1 / 2 := by simp [m0]
    have hrest : ∀ m ∈ Finset.univ.erase m0,
        (((if m.val = 0 then 2 else 2 * (M - 1) : ℕ) : ℝ))⁻¹ =
          ((2 * (M - 1) : ℕ) : ℝ)⁻¹ := fun m hm ↦ by
      simp [show m.val ≠ 0 from fun hz ↦ (Finset.mem_erase.1 hm).1 (Fin.ext hz)]
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ m0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM1 : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    push_cast; field_simp [hM1.ne']; ring
  stripe_cover := fun t ht ↦ by
    have hpos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    by_cases hlt : t < 1 / 2
    · exact ⟨⟨0, by omega⟩, by simp only [↓reduceIte, zero_add]; exact ⟨ht.1, by simpa using hlt⟩⟩
    · push Not at hlt
      let u : ℝ := (t - 1 / 2) * ((2 * (M - 1) : ℕ) : ℝ)
      have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hlt) hpos.le
      have hM1 : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hu_lt : u < (M - 1 : ℕ) := by dsimp only [u]; push_cast; nlinarith [ht.2]
      let k : ℕ := Nat.floor u
      refine ⟨⟨k + 1, by have := (Nat.floor_lt hu0).2 hu_lt; omega⟩, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : (k : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) ≤ t - 1 / 2 :=
        (div_le_iff₀ hpos).2 (Nat.floor_le hu0)
      have h2 : t - 1 / 2 < ((k : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) :=
        (lt_div_iff₀ hpos).2 (Nat.lt_floor_add_one u)
      have hrew : (k : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) + ((2 * (M - 1) : ℕ) : ℝ)⁻¹ =
          ((k : ℝ) + 1) / ((2 * (M - 1) : ℕ) : ℝ) := by field_simp [hpos.ne']
      exact ⟨by linarith, by linarith⟩

@[simp, grind =]
theorem splitStripeSpec_invWidth {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (splitStripeSpec d M hd hM z hz).invWidth m = if m.val = 0 then 2 else 2 * (M - 1) := by rfl

@[simp, grind =]
theorem splitStripeSpec_subdiv {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (splitStripeSpec d M hd hM z hz).subdiv m = if m.val = 0 then 1 else z m := by rfl

@[simp, grind =]
theorem splitStripeSpec_left {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (splitStripeSpec d M hd hM z hz).left m =
      if m.val = 0 then 0 else 1 / 2 + ((m.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) := by rfl

/-- Bounded-density verification for `equalStripeSpec` (`0 < cLow ≤ (1 / 4)^d`, `4^d ≤ cHigh`). -/
theorem hasBoundedDensity_equalStripeSpec {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) {cLow cHigh : ℝ}
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh) :
    HasBoundedDensity (equalStripeSpec d M hd hM z hz).hardCovariateLaw cLow cHigh := by
  let L := equalStripeSpec d M hd hM z hz
  refine L.hasBoundedDensity_of_goodInterval hcLow_pos hcLow hcHigh fun m₀ j₀ x hxB r hr_gt
      hr1 ↦ ?_
  have hx0_stripe := L.microCell_coord0_mem_stripe m₀ j₀ (L.microBall_subset_microCell m₀ j₀ hxB)
  by_cases hstripe : r / 2 < ((M : ℝ))⁻¹
  · obtain ⟨a₀, b₀, _, ha, hb, hlen, hdist⟩ := StripeLayout.exists_subinterval_length
      ⟨hx0_stripe.1, hx0_stripe.2.le⟩ (s := r / 2) (by linarith [L.cellWidth_pos m₀])
      (by simp only [L, equalStripeSpec_invWidth]; linarith)
    refine ⟨a₀, b₀, (L.left_nonneg m₀).trans ha, hb.trans (L.right_le_one m₀),
      by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
    have hm_eq : m = m₀ := by
      by_contra hne
      exact Set.disjoint_left.1 (L.stripe_disjoint m m₀ hne) hyM
        ⟨ha.trans hyI.1, lt_of_lt_of_le hyI.2 hb⟩
    subst hm_eq; linarith
  · push Not at hstripe
    obtain ⟨a₀, b₀, _, ha, hb, hlen, hdist⟩ := StripeLayout.exists_subinterval_length
      ((mem_unitCube_iff.1 (L.microBall_subset_unitCube m₀ j₀ hxB)) ⟨0, L.hd⟩)
      (s := r / 2) (by linarith [L.cellWidth_pos m₀]) (by linarith)
    refine ⟨a₀, b₀, ha, hb, by linarith, hdist, fun m _ ↦ ?_⟩
    have hwle : L.cellWidth m ≤ ((M : ℝ))⁻¹ := by
      rw [StripeLayout.cellWidth_def, equalStripeSpec_invWidth, equalStripeSpec_subdiv,
        Nat.cast_mul, mul_inv]
      exact (mul_le_mul_of_nonneg_left
        (inv_le_one_of_one_le₀ (by exact_mod_cast hz m)) (by positivity)).trans (by rw [mul_one])
    exact hwle.trans hstripe

/-- Bounded-density verification for `splitStripeSpec` (`0 < cLow ≤ (1 / 4)^d`, `4^d ≤ cHigh`). -/
theorem hasBoundedDensity_splitStripeSpec {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) {cLow cHigh : ℝ}
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh) :
    HasBoundedDensity (splitStripeSpec d M hd hM z hz).hardCovariateLaw cLow cHigh := by
  let L := splitStripeSpec d M hd hM z hz
  refine L.hasBoundedDensity_of_goodInterval hcLow_pos hcLow hcHigh fun m₀ j₀ x hxB r hr_gt
      hr1 ↦ ?_
  have hx0_stripe := L.microCell_coord0_mem_stripe m₀ j₀ (L.microBall_subset_microCell m₀ j₀ hxB)
  by_cases hm0 : m₀.val = 0
  · exfalso
    have hw0 : L.cellWidth m₀ = 1 / 2 := by rw [StripeLayout.cellWidth_def]; simp [L, hm0]
    linarith
  · have hleft : (1 / 2 : ℝ) ≤ L.left m₀ := by
      rw [splitStripeSpec_left]; simp only [hm0, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ ((m₀.val - 1 : ℕ) : ℝ) / ((2 * (M - 1) : ℕ) : ℝ) by positivity]
    have hx0_half : x ⟨0, L.hd⟩ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨hleft.trans hx0_stripe.1,
        (mem_unitCube_iff.1 (L.microBall_subset_unitCube m₀ j₀ hxB) ⟨0, L.hd⟩).2⟩
    by_cases hstripe : r / 2 < ((2 * (M - 1) : ℕ) : ℝ)⁻¹
    · obtain ⟨a₀, b₀, _, ha, hb, hlen, hdist⟩ := StripeLayout.exists_subinterval_length
        ⟨hx0_stripe.1, hx0_stripe.2.le⟩ (s := r / 2) (by linarith [L.cellWidth_pos m₀])
        (by simp only [L, splitStripeSpec_invWidth, hm0, ↓reduceIte]; linarith)
      refine ⟨a₀, b₀, (L.left_nonneg m₀).trans ha, hb.trans (L.right_le_one m₀),
        by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
      have hm_eq : m = m₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (L.stripe_disjoint m m₀ hne) hyM
          ⟨ha.trans hyI.1, lt_of_lt_of_le hyI.2 hb⟩
      subst hm_eq; linarith
    · push Not at hstripe
      obtain ⟨a₀, b₀, _, ha, hb, hlen, hdist⟩ := StripeLayout.exists_subinterval_length
        hx0_half (s := r / 2) (by linarith [L.cellWidth_pos m₀]) (by linarith)
      refine ⟨a₀, b₀, by linarith, hb, by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
      have hm_ne : m.val ≠ 0 := fun h0 ↦ by
        have hy_lt : y < 1 / 2 := by
          have := hyM.2; rw [splitStripeSpec_left, splitStripeSpec_invWidth] at this
          simp only [h0, ↓reduceIte, zero_add] at this; simpa using this
        linarith [hyI.1]
      have hwle : L.cellWidth m ≤ ((2 * (M - 1) : ℕ) : ℝ)⁻¹ := by
        rw [StripeLayout.cellWidth_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
        simp only [hm_ne, ↓reduceIte, Nat.cast_mul, mul_inv]
        exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by exact_mod_cast hz m))
          (by positivity)).trans (by rw [mul_one])
      exact hwle.trans hstripe

end StripeGeometry

end Papers.arxiv_2511_03708
