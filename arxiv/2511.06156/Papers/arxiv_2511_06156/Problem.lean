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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.NonsmoothOptimization.DifferenceOfConvex
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Product Pricing Problem, DC Decomposition, and Separable Closed-Form Solution

Formalization of Sections 2 and 3 and shared
matrix-part demand bounds from Section 4 of Maximilian Schaller and Stephen Boyd, *A Note on
Optimal Product Pricing* (`arXiv:2511.06156`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06156.logPriceChange`, `Papers.arxiv_2511_06156.priceOfLogChange`,
  `Papers.arxiv_2511_06156.logDemandChange`, `Papers.arxiv_2511_06156.demandOfLogChange`,
  `Papers.arxiv_2511_06156.hasDerivAt_priceOfLogChange_div`,
  `Papers.arxiv_2511_06156.hasDerivAt_demandOfLogChange_div`:
  logarithmic price/demand changes, inverse parametrizations, and first-order linearizations.
- `Papers.arxiv_2511_06156.polyhedralPriceSet`,
  `Papers.arxiv_2511_06156.isConvexPolyhedron_polyhedralPriceSet`,
  `Papers.arxiv_2511_06156.boxPriceSet`: polyhedral feasible region
  `{π | A *ᵥ π = b ∧ F *ᵥ π ≤ g}`, canonical `TauCeti.IsConvexPolyhedron` and
  `Matrix.halfspacePolyhedron` identifications, box constraints, convexity, and compactness.
- `Papers.arxiv_2511_06156.profit`, `Papers.arxiv_2511_06156.revenueTerm`,
  `Papers.arxiv_2511_06156.costTerm`, `Papers.arxiv_2511_06156.contDiff_profit`,
  `Papers.arxiv_2511_06156.isDC_profit`: smooth profit objective and its difference-of-convex
  (DC) decomposition (`convexOn_revenueTerm`, `convexOn_costTerm`, `NonsmoothOptimization.IsDC`).
- `Papers.arxiv_2511_06156.clip`, `Papers.arxiv_2511_06156.singleProductProfit`,
  `Papers.arxiv_2511_06156.isMaxOn_profit_diagonal`: closed-form global maximizer in the
  separable diagonal-elasticity, box-constrained case.
- `Papers.arxiv_2511_06156.gamPriceChange`,
  `Papers.arxiv_2511_06156.gamPolicyImage`,
  `Papers.arxiv_2511_06156.gamPolicyJointSet`,
  `Papers.arxiv_2511_06156.isConvexPolyhedron_gamPolicyJointSet`,
  `Papers.arxiv_2511_06156.demand_bounds_iff_logDemandChange`,
  `Papers.arxiv_2511_06156.partialPricing_price_eq_nom`,
  `Papers.arxiv_2511_06156.affinePolicy_eq_dotProduct`,
  `Papers.arxiv_2511_06156.valueBasedPriceRatio_eq_prod_rpow`,
  `Papers.arxiv_2511_06156.costBasedPrice_eq_mul_exp`,
  `Papers.arxiv_2511_06156.costBasedMarkup_eq_exp`: practical constraints, generalized additive
  pricing policies, polyhedral policy parameter constraints, parameter elasticity, and
  affine/value-based/cost-based specializations.
- `Papers.arxiv_2511_06156.posPartMatrix`, `Papers.arxiv_2511_06156.negPartMatrix`,
  `Papers.arxiv_2511_06156.demandUpperBound`, `Papers.arxiv_2511_06156.demandLowerBound`:
  elementwise matrix positive/negative parts and box-induced demand bounds.

## Source correspondence

- `pricing.tex`, Section 2 (`\label{s-PPP}`, lines 240–465),
  Section 3 (`\label{s-constraints}`, lines 466–613), and Section 4.2/4.3 (lines 700–707, 757).

## Source notes

- In Section 2.4 (`pricing.tex`, line 463), the closed-form separable maximizer for
  `E_{ii} ≥ -1` is stated as `π_i^⋆ = π_i^{max}` under the standing assumption of
  non-positive self-elasticity `E_{ii} ≤ 0`. Here we make `-1 ≤ E_{ii} ≤ 0` explicit; see
  `Papers/arxiv_2511_06156/README.md` (`## Formalization Notes`) and
  `Papers.arxiv_2511_06156.ExamplesAndErrata` for an explicit example with `E_{ii} > 0` and
  the general endpoint characterization.
-/

@[expose] public section

namespace Papers.arxiv_2511_06156

open Matrix Finset

section Transformations

/-- Logarithmic fractional price change `π = log (p / pNom)` relative to a nominal price `pNom`. -/
noncomputable def logPriceChange (pNom p : ℝ) : ℝ :=
  Real.log (p / pNom)

/-- Price `p = pNom * exp π` corresponding to nominal price `pNom` and log price change `π`. -/
noncomputable def priceOfLogChange (pNom π : ℝ) : ℝ :=
  pNom * Real.exp π

/-- For positive nominal and actual prices, `logPriceChange pNom p = log p - log pNom`. -/
theorem logPriceChange_eq_sub {pNom p : ℝ} (hpNom : 0 < pNom) (hp : 0 < p) :
    logPriceChange pNom p = Real.log p - Real.log pNom :=
  Real.log_div hp.ne' hpNom.ne'

/-- `priceOfLogChange pNom π` is strictly positive whenever `pNom > 0`. -/
theorem priceOfLogChange_pos {pNom : ℝ} (hpNom : 0 < pNom) (π : ℝ) :
    0 < priceOfLogChange pNom π :=
  mul_pos hpNom (Real.exp_pos π)

/-- Applying `logPriceChange` to `priceOfLogChange pNom π` recovers `π` when `pNom > 0`. -/
theorem logPriceChange_priceOfLogChange {pNom : ℝ} (hpNom : 0 < pNom) (π : ℝ) :
    logPriceChange pNom (priceOfLogChange pNom π) = π := by
  simp [logPriceChange, priceOfLogChange, mul_div_cancel_left₀ _ hpNom.ne', Real.log_exp]

/-- Applying `priceOfLogChange` to `logPriceChange pNom p` recovers `p` when `pNom, p > 0`. -/
theorem priceOfLogChange_logPriceChange {pNom p : ℝ} (hpNom : 0 < pNom) (hp : 0 < p) :
    priceOfLogChange pNom (logPriceChange pNom p) = p := by
  simp only [priceOfLogChange, logPriceChange]
  rw [Real.exp_log (div_pos hp hpNom), mul_div_cancel₀ _ hpNom.ne']

/-- Logarithmic fractional demand change `δ = log (d / dNom)` relative to nominal demand `dNom`. -/
noncomputable def logDemandChange (dNom d : ℝ) : ℝ :=
  Real.log (d / dNom)

/-- For positive nominal and actual demands, `logDemandChange dNom d = log d - log dNom`. -/
theorem logDemandChange_eq_sub {dNom d : ℝ} (hdNom : 0 < dNom) (hd : 0 < d) :
    logDemandChange dNom d = Real.log d - Real.log dNom :=
  logPriceChange_eq_sub hdNom hd

/-- Demand `d = dNom * exp δ` corresponding to nominal demand `dNom` and log demand change `δ`. -/
noncomputable def demandOfLogChange (dNom δ : ℝ) : ℝ :=
  dNom * Real.exp δ

/-- `demandOfLogChange dNom δ` is strictly positive whenever `dNom > 0`. -/
theorem demandOfLogChange_pos {dNom : ℝ} (hdNom : 0 < dNom) (δ : ℝ) :
    0 < demandOfLogChange dNom δ :=
  mul_pos hdNom (Real.exp_pos δ)

/-- Applying `logDemandChange` to `demandOfLogChange dNom δ` recovers `δ` when `dNom > 0`. -/
theorem logDemandChange_demandOfLogChange {dNom : ℝ} (hdNom : 0 < dNom) (δ : ℝ) :
    logDemandChange dNom (demandOfLogChange dNom δ) = δ :=
  logPriceChange_priceOfLogChange hdNom δ

/-- Applying `demandOfLogChange` to `logDemandChange dNom d` recovers `d` when `dNom, d > 0`. -/
theorem demandOfLogChange_logDemandChange {dNom d : ℝ} (hdNom : 0 < dNom) (hd : 0 < d) :
    demandOfLogChange dNom (logDemandChange dNom d) = d :=
  priceOfLogChange_logPriceChange hdNom hd

/-- First-order linearization of `p / pNom` at `π = 0` with derivative `1`, giving
`p / pNom ≈ 1 + π`. -/
theorem hasDerivAt_priceOfLogChange_div {pNom : ℝ} (hpNom : pNom ≠ 0) :
    HasDerivAt (fun π ↦ priceOfLogChange pNom π / pNom) 1 0 := by
  have hfun : (fun π ↦ priceOfLogChange pNom π / pNom) = Real.exp := by
    ext π
    simp [priceOfLogChange, mul_div_cancel_left₀ _ hpNom]
  rw [hfun]
  simpa using Real.hasDerivAt_exp 0

/-- First-order linearization of `d / dNom` at `δ = 0` with derivative `1`, giving
`d / dNom ≈ 1 + δ`. -/
theorem hasDerivAt_demandOfLogChange_div {dNom : ℝ} (hdNom : dNom ≠ 0) :
    HasDerivAt (fun δ ↦ demandOfLogChange dNom δ / dNom) 1 0 :=
  hasDerivAt_priceOfLogChange_div hdNom

end Transformations

section BoxPriceSet

/-- Box constraint set `{π | ∀ i, πMin i ≤ π i ∧ π i ≤ πMax i}` on logarithmic price changes. -/
def boxPriceSet {n : Type*} (πMin πMax : n → ℝ) : Set (n → ℝ) :=
  {π | ∀ i, πMin i ≤ π i ∧ π i ≤ πMax i}

/-- Membership characterization for `boxPriceSet`. -/
@[simp]
theorem mem_boxPriceSet_iff {n : Type*} {πMin πMax π : n → ℝ} :
    π ∈ boxPriceSet πMin πMax ↔ ∀ i, πMin i ≤ π i ∧ π i ≤ πMax i :=
  Iff.rfl

/-- The box price constraint set coincides with the order interval `Set.Icc πMin πMax`. -/
theorem boxPriceSet_eq_Icc {n : Type*} (πMin πMax : n → ℝ) :
    boxPriceSet πMin πMax = Set.Icc πMin πMax := by
  ext π
  simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- Every box price constraint set is compact. -/
theorem isCompact_boxPriceSet {n : Type*} (πMin πMax : n → ℝ) :
    IsCompact (boxPriceSet πMin πMax) := by
  rw [boxPriceSet_eq_Icc]
  have hPi : Set.Icc πMin πMax = Set.pi Set.univ fun i ↦ Set.Icc (πMin i) (πMax i) := by
    ext π
    simp [Set.mem_Icc, Pi.le_def]
  rw [hPi]
  exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- Every box price constraint set is bounded. -/
theorem isBounded_boxPriceSet {n : Type*} [Finite n] (πMin πMax : n → ℝ) :
    Bornology.IsBounded (boxPriceSet πMin πMax) := by
  have := Fintype.ofFinite n
  exact (isCompact_boxPriceSet πMin πMax).isBounded

end BoxPriceSet

section Polyhedron

variable {n k l : Type*} [Fintype n]

/-- Polyhedral set of allowable logarithmic price changes `{π | A *ᵥ π = b ∧ F *ᵥ π ≤ g}`. -/
def polyhedralPriceSet (A : Matrix k n ℝ) (b : k → ℝ) (F : Matrix l n ℝ) (g : l → ℝ) :
    Set (n → ℝ) :=
  {π | A *ᵥ π = b ∧ F *ᵥ π ≤ g}

/-- Membership characterization for `polyhedralPriceSet`. -/
@[simp]
theorem mem_polyhedralPriceSet_iff {A : Matrix k n ℝ} {b : k → ℝ}
    {F : Matrix l n ℝ} {g : l → ℝ} {π : n → ℝ} :
    π ∈ polyhedralPriceSet A b F g ↔ A *ᵥ π = b ∧ F *ᵥ π ≤ g :=
  Iff.rfl

/-- The polyhedral price constraint set equals the intersection of three halfspace polyhedra. -/
theorem polyhedralPriceSet_eq_inter_halfspacePolyhedron (A : Matrix k n ℝ) (b : k → ℝ)
    (F : Matrix l n ℝ) (g : l → ℝ) :
    polyhedralPriceSet A b F g =
      F.halfspacePolyhedron g ∩ A.halfspacePolyhedron b ∩ (-A).halfspacePolyhedron (-b) := by
  ext π
  simp only [mem_polyhedralPriceSet_iff, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
    Matrix.neg_mulVec, neg_le_neg_iff]
  exact ⟨fun ⟨hEq, hLe⟩ ↦ ⟨⟨hLe, hEq.le⟩, hEq.ge⟩,
    fun ⟨⟨hLe, hLe1⟩, hGe1⟩ ↦ ⟨le_antisymm hLe1 hGe1, hLe⟩⟩

/-- Every polyhedral price constraint set is convex over `ℝ`. -/
theorem convex_polyhedralPriceSet (A : Matrix k n ℝ) (b : k → ℝ)
    (F : Matrix l n ℝ) (g : l → ℝ) :
    Convex ℝ (polyhedralPriceSet A b F g) := by
  rw [polyhedralPriceSet_eq_inter_halfspacePolyhedron]
  exact ((Matrix.convex_halfspacePolyhedron F g).inter
    (Matrix.convex_halfspacePolyhedron A b)).inter
    (Matrix.convex_halfspacePolyhedron (-A) (-b))

/-- Every polyhedral price constraint set is closed in the product topology on `n → ℝ`. -/
theorem isClosed_polyhedralPriceSet (A : Matrix k n ℝ) (b : k → ℝ)
    (F : Matrix l n ℝ) (g : l → ℝ) :
    IsClosed (polyhedralPriceSet A b F g) := by
  rw [polyhedralPriceSet_eq_inter_halfspacePolyhedron]
  exact ((Matrix.isClosed_halfspacePolyhedron F g).inter
    (Matrix.isClosed_halfspacePolyhedron A b)).inter
    (Matrix.isClosed_halfspacePolyhedron (-A) (-b))

/-- A bounded polyhedral price constraint set is compact. -/
theorem isCompact_polyhedralPriceSet {A : Matrix k n ℝ} {b : k → ℝ}
    {F : Matrix l n ℝ} {g : l → ℝ} (hb : Bornology.IsBounded (polyhedralPriceSet A b F g)) :
    IsCompact (polyhedralPriceSet A b F g) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedralPriceSet A b F g) hb

private theorem isConvexPolyhedron_halfspacePolyhedron {m : Type*} [Finite m]
    (M : Matrix m n ℝ) (c : m → ℝ) :
    TauCeti.IsConvexPolyhedron (M.halfspacePolyhedron c) := by
  let f : m → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.toContinuousAffineMap
      { toLinearMap := (LinearMap.proj i).comp M.mulVecLin
        cont := by
          change Continuous fun x : n → ℝ ↦ (M *ᵥ x) i
          simp only [mulVec, dotProduct]
          fun_prop } -
      ContinuousAffineMap.const ℝ (n → ℝ) (c i)
  have hEq : M.halfspacePolyhedron c = {x : n → ℝ | ∀ i : m, f i x ≤ 0} := by
    ext x
    simp [f, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall f

/-- Every finitely constrained polyhedral price set is a convex polyhedron in the canonical
`TauCeti.IsConvexPolyhedron` sense. -/
theorem isConvexPolyhedron_polyhedralPriceSet [Finite k] [Finite l]
    (A : Matrix k n ℝ) (b : k → ℝ) (F : Matrix l n ℝ) (g : l → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedralPriceSet A b F g) := by
  rw [polyhedralPriceSet_eq_inter_halfspacePolyhedron]
  exact ((isConvexPolyhedron_halfspacePolyhedron F g).inter
    (isConvexPolyhedron_halfspacePolyhedron A b)).inter
    (isConvexPolyhedron_halfspacePolyhedron (-A) (-b))

/-- Box price constraints are a special case of `polyhedralPriceSet`. -/
theorem boxPriceSet_eq_polyhedralPriceSet [DecidableEq n] (πMin πMax : n → ℝ) :
    boxPriceSet πMin πMax =
      polyhedralPriceSet (0 : Matrix Empty n ℝ) (0 : Empty → ℝ)
        (Matrix.of (Sum.elim (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)))
        (Sum.elim πMax (-πMin)) := by
  ext π
  have h1 (i : n) :
      (Matrix.of (Sum.elim (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)) *ᵥ π) (Sum.inl i) = π i := by
    change ((1 : Matrix n n ℝ) *ᵥ π) i = π i
    rw [Matrix.one_mulVec]
  have h2 (i : n) :
      (Matrix.of (Sum.elim (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)) *ᵥ π) (Sum.inr i) = -π i := by
    change ((-1 : Matrix n n ℝ) *ᵥ π) i = -π i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  simp only [mem_boxPriceSet_iff, mem_polyhedralPriceSet_iff]
  constructor
  · intro h
    refine ⟨by ext e; exact e.elim, ?_⟩
    rintro (i | i)
    · simpa [h1 i] using (h i).2
    · simpa [h2 i] using neg_le_neg (h i).1
  · rintro ⟨_, hF⟩ i
    have hHi := hF (Sum.inl i)
    have hLo := hF (Sum.inr i)
    simp only [h1 i, h2 i, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff] at hHi hLo
    exact ⟨hLo, hHi⟩

end Polyhedron

section ProfitAndDC

variable {n : Type*} [Fintype n]

/-- Convex revenue component `∑ i, rNom_i * exp ((E *ᵥ π)_i + π_i)` of the PPP objective. -/
noncomputable def revenueTerm (rNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) : ℝ :=
  ∑ i, rNom i * Real.exp ((E *ᵥ π) i + π i)

/-- Unfolding lemma for `revenueTerm`. -/
theorem revenueTerm_def (rNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) :
    revenueTerm rNom E π = ∑ i, rNom i * Real.exp ((E *ᵥ π) i + π i) :=
  rfl

/-- Convex cost component `∑ i, κNom_i * exp ((E *ᵥ π)_i)` of the PPP objective. -/
noncomputable def costTerm (κNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) : ℝ :=
  ∑ i, κNom i * Real.exp ((E *ᵥ π) i)

/-- Unfolding lemma for `costTerm`. -/
theorem costTerm_def (κNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) :
    costTerm κNom E π = ∑ i, κNom i * Real.exp ((E *ᵥ π) i) :=
  rfl

/-- Total profit `P(π) = ∑ i, (rNom_i * exp ((E *ᵥ π)_i + π_i) - κNom_i * exp ((E *ᵥ π)_i))`. -/
noncomputable def profit (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * Real.exp ((E *ᵥ π) i + π i) - κNom i * Real.exp ((E *ᵥ π) i))

/-- Unfolding lemma for `profit`. -/
theorem profit_def (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) :
    profit rNom κNom E π =
      ∑ i, (rNom i * Real.exp ((E *ᵥ π) i + π i) - κNom i * Real.exp ((E *ᵥ π) i)) :=
  rfl

/-- Difference-of-convex decomposition `profit = revenueTerm - costTerm`. -/
theorem profit_eq_sub (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (π : n → ℝ) :
    profit rNom κNom E π = revenueTerm rNom E π - costTerm κNom E π := by
  simp [profit, revenueTerm, costTerm, sum_sub_distrib]

/-- Equivalence between physical profit `∑ i, d_i * (p_i - c_i)` and the log-coordinate profit
objective with `rNom_i = pNom_i * dNom_i` and `κNom_i = dNom_i * c_i`. -/
theorem sum_demand_mul_price_sub_cost_eq_profit (pNom dNom c : n → ℝ)
    (E : Matrix n n ℝ) (π : n → ℝ) :
    ∑ i, demandOfLogChange (dNom i) ((E *ᵥ π) i) * (priceOfLogChange (pNom i) (π i) - c i) =
      profit (fun i ↦ pNom i * dNom i) (fun i ↦ dNom i * c i) E π := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [demandOfLogChange, priceOfLogChange, Real.exp_add]
  ring

/-- The profit objective `profit rNom κNom E` is continuous on `n → ℝ`. -/
theorem continuous_profit (rNom κNom : n → ℝ) (E : Matrix n n ℝ) :
    Continuous (profit rNom κNom E) := by
  unfold profit mulVec dotProduct
  fun_prop

/-- The profit objective `profit rNom κNom E` is smooth (in fact analytic, hence twice
differentiable) on `n → ℝ`. -/
theorem contDiff_profit (rNom κNom : n → ℝ) (E : Matrix n n ℝ) :
    ContDiff ℝ ⊤ (profit rNom κNom E) := by
  unfold profit mulVec dotProduct
  fun_prop

private theorem convexOn_univ_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When `rNom ≥ 0`, `revenueTerm rNom E` is convex on `n → ℝ`. -/
theorem convexOn_revenueTerm {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (E : Matrix n n ℝ) :
    ConvexOn ℝ Set.univ (revenueTerm rNom E) := by
  refine convexOn_univ_finset_sum univ fun i _ ↦ ?_
  let L : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun π ↦ (E *ᵥ π) i + π i
      map_add' := fun x y ↦ by simp [mulVec_add, add_add_add_comm]
      map_smul' := fun c x ↦ by simp [mulVec_smul, mul_add] }
  exact (convexOn_exp.comp_linearMap L).smul (hr i)

/-- When `κNom ≥ 0`, `costTerm κNom E` is convex on `n → ℝ`. -/
theorem convexOn_costTerm {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i) (E : Matrix n n ℝ) :
    ConvexOn ℝ Set.univ (costTerm κNom E) := by
  refine convexOn_univ_finset_sum univ fun i _ ↦ ?_
  let L : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun π ↦ (E *ᵥ π) i
      map_add' := fun x y ↦ by simp [mulVec_add]
      map_smul' := fun c x ↦ by simp [mulVec_smul] }
  exact (convexOn_exp.comp_linearMap L).smul (hκ i)

/-- When `rNom ≥ 0` and `κNom ≥ 0`, the profit objective is a difference-of-convex (DC) function
in the canonical `NonsmoothOptimization.IsDC` sense. -/
theorem isDC_profit {rNom κNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) :
    NonsmoothOptimization.IsDC (profit rNom κNom E) := by
  rw [NonsmoothOptimization.isDC_iff]
  refine ⟨continuous_profit rNom κNom E, revenueTerm rNom E, costTerm κNom E,
    convexOn_revenueTerm hr E, convexOn_costTerm hκ E, ?_⟩
  ext π
  exact profit_eq_sub rNom κNom E π

/-- Every nonempty bounded polyhedral price constraint set admits a global maximizer of profit. -/
theorem exists_isMaxOn_profit (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hne : (polyhedralPriceSet A b F g).Nonempty)
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g)) :
    ∃ πStar ∈ polyhedralPriceSet A b F g,
      IsMaxOn (profit rNom κNom E) (polyhedralPriceSet A b F g) πStar :=
  (isCompact_polyhedralPriceSet hb).exists_isMaxOn hne (continuous_profit rNom κNom E).continuousOn

end ProfitAndDC

section SeparableSolution

/-- Interval projection `clip x l u = max l (min x u)` onto `[l, u]`. -/
def clip (x l u : ℝ) : ℝ :=
  max l (min x u)

/-- When `l ≤ u`, `clip x l u` belongs to `Set.Icc l u`. -/
theorem clip_mem_Icc {l u : ℝ} (hlu : l ≤ u) (x : ℝ) : clip x l u ∈ Set.Icc l u :=
  ⟨le_max_left _ _, max_le hlu (min_le_right _ _)⟩

/-- When `l ≤ u` and `x < l`, `clip x l u = l`. -/
theorem clip_eq_of_lt {x l u : ℝ} (hlu : l ≤ u) (hx : x < l) : clip x l u = l := by
  simp [clip, min_eq_left (hx.le.trans hlu), max_eq_left hx.le]

/-- When `x ∈ Set.Icc l u`, `clip x l u = x`. -/
theorem clip_eq_of_mem {x l u : ℝ} (hx : x ∈ Set.Icc l u) : clip x l u = x := by
  simp [clip, min_eq_left hx.2, max_eq_right hx.1]

/-- When `l ≤ u` and `u < x`, `clip x l u = u`. -/
theorem clip_eq_of_gt {x l u : ℝ} (hlu : l ≤ u) (hx : u < x) : clip x l u = u := by
  simp [clip, min_eq_right hx.le, max_eq_right hlu]

/-- Single-product profit `r * exp ((e + 1) * x) - κ * exp (e * x)` as a function of log price
change `x`. -/
noncomputable def singleProductProfit (r κ e x : ℝ) : ℝ :=
  r * Real.exp ((e + 1) * x) - κ * Real.exp (e * x)

/-- Unfolding lemma for `singleProductProfit`. -/
theorem singleProductProfit_def (r κ e x : ℝ) :
    singleProductProfit r κ e x = r * Real.exp ((e + 1) * x) - κ * Real.exp (e * x) :=
  rfl

private theorem hasDerivAt_singleProductProfit (r κ e x : ℝ) :
    HasDerivAt (singleProductProfit r κ e)
      (Real.exp (e * x) * (r * (e + 1) * Real.exp x - κ * e)) x := by
  unfold singleProductProfit
  have h1 : HasDerivAt (fun t ↦ r * Real.exp ((e + 1) * t))
      (r * (Real.exp ((e + 1) * x) * ((e + 1) * 1))) x :=
    ((Real.hasDerivAt_exp ((e + 1) * x)).comp x
      ((hasDerivAt_id x).const_mul (e + 1))).const_mul r
  have h2 : HasDerivAt (fun t ↦ κ * Real.exp (e * t))
      (κ * (Real.exp (e * x) * (e * 1))) x :=
    ((Real.hasDerivAt_exp (e * x)).comp x
      ((hasDerivAt_id x).const_mul e)).const_mul κ
  convert h1.sub h2 using 1
  have hexp : Real.exp ((e + 1) * x) = Real.exp (e * x) * Real.exp x := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

/-- When `e < -1` and `r, κ > 0`, the single-product profit is globally maximized on `[l, u]`
at `clip (log ((κ / r) * (e / (e + 1)))) l u`. -/
theorem isMaxOn_singleProductProfit_of_lt_neg_one {r κ e l u : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (he : e < -1) (hlu : l ≤ u) :
    IsMaxOn (singleProductProfit r κ e) (Set.Icc l u)
      (clip (Real.log ((κ / r) * (e / (e + 1)))) l u) := by
  have he1 : e + 1 < 0 := by linarith
  have he0 : e < 0 := by linarith
  have hratio_pos : 0 < (κ / r) * (e / (e + 1)) :=
    mul_pos (div_pos hκ hr) (div_pos_of_neg_of_neg he0 he1)
  set x0 : ℝ := Real.log ((κ / r) * (e / (e + 1)))
  have hexp_x0 : Real.exp x0 = (κ / r) * (e / (e + 1)) := Real.exp_log hratio_pos
  have hdiff : ∀ x, DifferentiableAt ℝ (singleProductProfit r κ e) x :=
    fun x ↦ (hasDerivAt_singleProductProfit r κ e x).differentiableAt
  have hcancel : r * (e + 1) * ((κ / r) * (e / (e + 1))) = κ * e := by
    calc
      r * (e + 1) * ((κ / r) * (e / (e + 1))) =
          (r * (κ / r)) * ((e + 1) * (e / (e + 1))) := by ring
      _ = κ * e := by rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ he1.ne]
  have hmono : MonotoneOn (singleProductProfit r κ e) (Set.Iic x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic x0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_singleProductProfit r κ e x).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hx' : x ≤ x0 := le_of_lt (by simpa [interior_Iic] using hx)
    have hexp_le : Real.exp x ≤ (κ / r) * (e / (e + 1)) :=
      (Real.exp_le_exp.mpr hx').trans_eq hexp_x0
    have hmul : r * (e + 1) * ((κ / r) * (e / (e + 1))) ≤ r * (e + 1) * Real.exp x :=
      mul_le_mul_of_nonpos_left hexp_le (mul_nonpos_of_nonneg_of_nonpos hr.le he1.le)
    linarith
  have hanti : AntitoneOn (singleProductProfit r κ e) (Set.Ici x0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_singleProductProfit r κ e x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hx' : x0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hexp_ge : (κ / r) * (e / (e + 1)) ≤ Real.exp x :=
      hexp_x0.symm.trans_le (Real.exp_le_exp.mpr hx')
    have hmul : r * (e + 1) * Real.exp x ≤ r * (e + 1) * ((κ / r) * (e / (e + 1))) :=
      mul_le_mul_of_nonpos_left hexp_ge (mul_nonpos_of_nonneg_of_nonpos hr.le he1.le)
    linarith
  intro x hx
  by_cases hlt : x0 < l
  · rw [clip_eq_of_lt hlu hlt]
    exact hanti (Set.mem_Ici.mpr hlt.le) (Set.mem_Ici.mpr (hlt.le.trans hx.1)) hx.1
  · by_cases hgt : u < x0
    · rw [clip_eq_of_gt hlu hgt]
      exact hmono (Set.mem_Iic.mpr (hx.2.trans hgt.le)) (Set.mem_Iic.mpr hgt.le) hx.2
    · have hx0_mem : x0 ∈ Set.Icc l u := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      rw [clip_eq_of_mem hx0_mem]
      rcases le_total x x0 with hle | hge
      · exact hmono (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hle
      · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge

/-- When `-1 ≤ e ≤ 0` and `r, κ > 0`, the single-product profit is monotonically increasing and
globally maximized on `[l, u]` at the upper bound `u`. -/
theorem isMaxOn_singleProductProfit_of_neg_one_le_le_zero {r κ e l u : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (he1 : -1 ≤ e) (he0 : e ≤ 0) :
    IsMaxOn (singleProductProfit r κ e) (Set.Icc l u) u := by
  have hmono : Monotone (singleProductProfit r κ e) := by
    refine monotone_of_deriv_nonneg
      (fun x ↦ (hasDerivAt_singleProductProfit r κ e x).differentiableAt) ?_
    intro x
    rw [(hasDerivAt_singleProductProfit r κ e x).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h1 : 0 ≤ r * (e + 1) * Real.exp x :=
      mul_nonneg (mul_nonneg hr.le (by linarith)) (Real.exp_pos _).le
    have h2 : κ * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le he0
    linarith
  intro x hx
  exact hmono hx.2

/-- Closed-form global solution of the PPP when `E = diagonal e` is diagonal, self-elasticities
satisfy `e i ≤ 0`, and constraints are box limits `πMin i ≤ π i ≤ πMax i`. -/
theorem isMaxOn_profit_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {rNom κNom e πMin πMax : n → ℝ}
    (hr : ∀ i, 0 < rNom i) (hκ : ∀ i, 0 < κNom i) (he : ∀ i, e i ≤ 0)
    (hlu : ∀ i, πMin i ≤ πMax i) :
    let πStar : n → ℝ := fun i ↦
      if e i < -1 then clip (Real.log ((κNom i / rNom i) * (e i / (e i + 1)))) (πMin i) (πMax i)
      else πMax i
    πStar ∈ {π | ∀ i, πMin i ≤ π i ∧ π i ≤ πMax i} ∧
      IsMaxOn (profit rNom κNom (Matrix.diagonal e))
        {π | ∀ i, πMin i ≤ π i ∧ π i ≤ πMax i} πStar := by
  intro πStar
  refine ⟨fun i ↦ ?_, fun π hπ ↦ ?_⟩
  · dsimp only [πStar]
    split_ifs with hlt
    · exact clip_mem_Icc (hlu i) _
    · exact ⟨hlu i, le_rfl⟩
  · simp only [profit, Matrix.mulVec_diagonal]
    refine sum_le_sum fun i _ ↦ ?_
    have hterm (x : ℝ) : rNom i * Real.exp (e i * x + x) - κNom i * Real.exp (e i * x) =
        singleProductProfit (rNom i) (κNom i) (e i) x := by
      simp only [singleProductProfit]
      ring_nf
    rw [hterm (π i), hterm (πStar i)]
    dsimp only [πStar]
    split_ifs with hlt
    · exact isMaxOn_singleProductProfit_of_lt_neg_one (hr i) (hκ i) hlt (hlu i)
        ⟨(hπ i).1, (hπ i).2⟩
    · exact isMaxOn_singleProductProfit_of_neg_one_le_le_zero (hr i) (hκ i)
        (not_lt.mp hlt) (he i) ⟨(hπ i).1, (hπ i).2⟩

end SeparableSolution

section PracticalConstraints

variable {n m : Type*}

/-- Price limits `pMin i ≤ p i ≤ pMax i` are equivalent to logarithmic price bounds
`log (pMin i / pNom i) ≤ π i ≤ log (pMax i / pNom i)`. -/
theorem price_bounds_iff_logPriceChange {pNom pMin pMax : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i) (hpMin : ∀ i, 0 < pMin i) (hpMax : ∀ i, 0 < pMax i)
    (π : n → ℝ) :
    (∀ i, pMin i ≤ priceOfLogChange (pNom i) (π i) ∧
        priceOfLogChange (pNom i) (π i) ≤ pMax i) ↔
      (∀ i, logPriceChange (pNom i) (pMin i) ≤ π i ∧
        π i ≤ logPriceChange (pNom i) (pMax i)) := by
  refine forall_congr' fun i ↦ ?_
  have h1 : pMin i ≤ priceOfLogChange (pNom i) (π i) ↔
      logPriceChange (pNom i) (pMin i) ≤ π i := by
    rw [← Real.log_le_log_iff (hpMin i) (priceOfLogChange_pos (hpNom i) (π i)),
      logPriceChange_eq_sub (hpNom i) (hpMin i)]
    simp only [priceOfLogChange]
    rw [Real.log_mul (hpNom i).ne' (Real.exp_pos _).ne', Real.log_exp]
    constructor <;> intro h <;> linarith
  have h2 : priceOfLogChange (pNom i) (π i) ≤ pMax i ↔
      π i ≤ logPriceChange (pNom i) (pMax i) := by
    rw [← Real.log_le_log_iff (priceOfLogChange_pos (hpNom i) (π i)) (hpMax i),
      logPriceChange_eq_sub (hpNom i) (hpMax i)]
    simp only [priceOfLogChange]
    rw [Real.log_mul (hpNom i).ne' (Real.exp_pos _).ne', Real.log_exp]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Inter-price ratio inequality `α * p_j ≤ p_i` is equivalent to the linear constraint
`log α + log (pNom_j / pNom_i) ≤ π_i - π_j`. -/
theorem interPriceRatio_iff {pNom_i pNom_j α π_i π_j : ℝ}
    (hpi : 0 < pNom_i) (hpj : 0 < pNom_j) (hα : 0 < α) :
    α * priceOfLogChange pNom_j π_j ≤ priceOfLogChange pNom_i π_i ↔
      Real.log α + Real.log (pNom_j / pNom_i) ≤ π_i - π_j := by
  have hL : 0 < α * priceOfLogChange pNom_j π_j := mul_pos hα (priceOfLogChange_pos hpj π_j)
  have hR : 0 < priceOfLogChange pNom_i π_i := priceOfLogChange_pos hpi π_i
  rw [← Real.log_le_log_iff hL hR]
  simp only [priceOfLogChange]
  rw [Real.log_mul hα.ne' (mul_pos hpj (Real.exp_pos π_j)).ne',
    Real.log_mul hpj.ne' (Real.exp_pos π_j).ne',
    Real.log_mul hpi.ne' (Real.exp_pos π_i).ne',
    Real.log_exp, Real.log_exp, Real.log_div hpj.ne' hpi.ne']
  constructor <;> intro h <;> linarith

/-- Design matrix `C_{ij} = φ_j(a_{ij})` for a generalized additive pricing policy. -/
def gamDesignMatrix {α : Type*} (a : n → m → α) (φ : m → α → ℝ) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ φ j (a i j)

/-- Generalized additive pricing policy `π = C *ᵥ θ`. -/
def gamPriceChange [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ) (θ : m → ℝ) :
    n → ℝ :=
  gamDesignMatrix a φ *ᵥ θ

/-- Parameter elasticity identity: under `π = C *ᵥ θ`, demand change is `δ = (E * C) *ᵥ θ`. -/
theorem delta_gamPriceChange [Fintype n] [Fintype m] {α : Type*}
    (E : Matrix n n ℝ) (a : n → m → α) (φ : m → α → ℝ) (θ : m → ℝ) :
    E *ᵥ gamPriceChange a φ θ = (E * gamDesignMatrix a φ) *ᵥ θ := by
  simp [gamPriceChange, Matrix.mulVec_mulVec]

/-- Value-based pricing policy (`φ_j(u) = log u`): relative price ratio equals the Cobb–Douglas
product `∏ j, a_{ij} ^ θ_j`. -/
theorem valueBasedPriceRatio_eq_prod_rpow [Fintype m] {a : n → m → ℝ} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i) (ha : ∀ i j, 0 < a i j) (θ : m → ℝ) (i : n) :
    priceOfLogChange (pNom i) (gamPriceChange a (fun _ u ↦ Real.log u) θ i) / pNom i =
      ∏ j, (a i j) ^ (θ j) := by
  simp only [priceOfLogChange, mul_div_cancel_left₀ _ (hpNom i).ne', gamPriceChange,
    gamDesignMatrix, mulVec, Matrix.of_apply, dotProduct, Real.exp_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_def_of_pos (ha i j), mul_comm]

/-- Cost-based pricing policy (`m = Fin 2`, `a_{i0} = pNom_i / c_i`, `φ_0(u) = -log u`, `θ_0 = 1`,
`φ_1(u) = 1`): price equals `c_i * exp (θ_1)` so markup ratio `p_i / c_i` is `exp (θ_1)`. -/
theorem costBasedPrice_eq_mul_exp {pNom c : n → ℝ} (hpNom : ∀ i, 0 < pNom i)
    (hc : ∀ i, 0 < c i) (θ1 : ℝ) (i : n) :
    let a : n → Fin 2 → ℝ := fun k j ↦ if j = 0 then pNom k / c k else 1
    let φ : Fin 2 → ℝ → ℝ := fun j u ↦ if j = 0 then -Real.log u else 1
    let θ : Fin 2 → ℝ := ![1, θ1]
    priceOfLogChange (pNom i) (gamPriceChange a φ θ i) = c i * Real.exp θ1 := by
  intro a φ θ
  simp only [priceOfLogChange, gamPriceChange, gamDesignMatrix, mulVec, Matrix.of_apply,
    dotProduct, Fin.sum_univ_two, a, φ, θ, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, one_ne_zero]
  rw [neg_add_eq_sub, Real.exp_sub, Real.exp_log (div_pos (hpNom i) (hc i))]
  field_simp [(hpNom i).ne', (hc i).ne']

/-- Demand limits `dMin i ≤ d i ≤ dMax i` are equivalent to logarithmic demand bounds
`log (dMin i / dNom i) ≤ (E *ᵥ π) i ≤ log (dMax i / dNom i)`. -/
theorem demand_bounds_iff_logDemandChange [Fintype n] {dNom dMin dMax : n → ℝ}
    (hdNom : ∀ i, 0 < dNom i) (hdMin : ∀ i, 0 < dMin i) (hdMax : ∀ i, 0 < dMax i)
    (E : Matrix n n ℝ) (π : n → ℝ) :
    (∀ i, dMin i ≤ demandOfLogChange (dNom i) ((E *ᵥ π) i) ∧
        demandOfLogChange (dNom i) ((E *ᵥ π) i) ≤ dMax i) ↔
      (∀ i, logDemandChange (dNom i) (dMin i) ≤ (E *ᵥ π) i ∧
        (E *ᵥ π) i ≤ logDemandChange (dNom i) (dMax i)) :=
  price_bounds_iff_logPriceChange hdNom hdMin hdMax (E *ᵥ π)

/-- Partial pricing: fixing `π i = 0` keeps product `i` at its nominal price `pNom i`. -/
theorem partialPricing_price_eq_nom {pNom π : n → ℝ} {i : n} (hπ : π i = 0) :
    priceOfLogChange (pNom i) (π i) = pNom i := by
  simp [priceOfLogChange, hπ]

/-- Affine pricing policy (`φ_j(u) = u`): `π_i = a_i ⬝ᵥ θ`. -/
theorem affinePolicy_eq_dotProduct [Fintype m] (a : n → m → ℝ) (θ : m → ℝ) (i : n) :
    gamPriceChange a (fun _ u ↦ u) θ i = dotProduct (a i) θ :=
  rfl

/-- Under the cost-based pricing policy, the resulting markup factor `p_i / c_i` equals `exp θ1`. -/
theorem costBasedMarkup_eq_exp {pNom c : n → ℝ} (hpNom : ∀ i, 0 < pNom i)
    (hc : ∀ i, 0 < c i) (θ1 : ℝ) (i : n) :
    let a : n → Fin 2 → ℝ := fun k j ↦ if j = 0 then pNom k / c k else 1
    let φ : Fin 2 → ℝ → ℝ := fun j u ↦ if j = 0 then -Real.log u else 1
    let θ : Fin 2 → ℝ := ![1, θ1]
    priceOfLogChange (pNom i) (gamPriceChange a φ θ i) / c i = Real.exp θ1 := by
  intro a φ θ
  rw [costBasedPrice_eq_mul_exp hpNom hc θ1 i, mul_div_cancel_left₀ _ (hc i).ne']

/-- Image `{gamPriceChange a φ θ | θ ∈ Θ}` of an allowable policy parameter set `Θ`. -/
def gamPolicyImage [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ)
    (Θ : Set (m → ℝ)) : Set (n → ℝ) :=
  (fun θ ↦ gamPriceChange a φ θ) '' Θ

/-- Membership characterization for `gamPolicyImage`. -/
@[simp]
theorem mem_gamPolicyImage_iff [Fintype m] {α : Type*} {a : n → m → α} {φ : m → α → ℝ}
    {Θ : Set (m → ℝ)} {π : n → ℝ} :
    π ∈ gamPolicyImage a φ Θ ↔ ∃ θ ∈ Θ, gamPriceChange a φ θ = π :=
  Iff.rfl

/-- The image of a convex policy parameter set `Θ` under a GAM pricing policy is convex. -/
theorem convex_gamPolicyImage [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ)
    {Θ : Set (m → ℝ)} (hΘ : Convex ℝ Θ) : Convex ℝ (gamPolicyImage a φ Θ) := by
  let L : (m → ℝ) →ₗ[ℝ] (n → ℝ) := (gamDesignMatrix a φ).mulVecLin
  change Convex ℝ (L '' Θ)
  exact hΘ.linear_image L

/-- The image of a compact policy parameter set `Θ` under a GAM pricing policy is compact. -/
theorem isCompact_gamPolicyImage [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ)
    {Θ : Set (m → ℝ)} (hΘ : IsCompact Θ) : IsCompact (gamPolicyImage a φ Θ) := by
  refine hΘ.image ?_
  refine continuous_pi fun i ↦ ?_
  change Continuous fun θ : m → ℝ ↦ ∑ j : m, gamDesignMatrix a φ i j * θ j
  fun_prop

/-- Joint feasible set `{(π, θ) | π = C *ᵥ θ ∧ θ ∈ Θ}` for the PPP with a GAM pricing
policy. -/
def gamPolicyJointSet [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ)
    (Θ : Set (m → ℝ)) : Set ((n → ℝ) × (m → ℝ)) :=
  {p | p.1 = gamPriceChange a φ p.2 ∧ p.2 ∈ Θ}

/-- Membership characterization for `gamPolicyJointSet`. -/
@[simp]
theorem mem_gamPolicyJointSet_iff [Fintype m] {α : Type*} {a : n → m → α} {φ : m → α → ℝ}
    {Θ : Set (m → ℝ)} {p : (n → ℝ) × (m → ℝ)} :
    p ∈ gamPolicyJointSet a φ Θ ↔ p.1 = gamPriceChange a φ p.2 ∧ p.2 ∈ Θ :=
  Iff.rfl

/-- The joint policy feasible set `{(π, θ) | π = C *ᵥ θ ∧ θ ∈ Θ}` is convex whenever `Θ` is
convex. -/
theorem convex_gamPolicyJointSet [Fintype m] {α : Type*} (a : n → m → α) (φ : m → α → ℝ)
    {Θ : Set (m → ℝ)} (hΘ : Convex ℝ Θ) : Convex ℝ (gamPolicyJointSet a φ Θ) := by
  let L : (m → ℝ) →ₗ[ℝ] ((n → ℝ) × (m → ℝ)) :=
    LinearMap.prod (gamDesignMatrix a φ).mulVecLin LinearMap.id
  have hEq : gamPolicyJointSet a φ Θ = L '' Θ := by
    ext p
    simp only [mem_gamPolicyJointSet_iff, Set.mem_image, L, LinearMap.prod_apply]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨p.2, hp2, Prod.ext hp1.symm rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨rfl, hθ⟩
  rw [hEq]
  exact hΘ.linear_image L

/-- When `Θ` is a finitely constrained polyhedral set `polyhedralPriceSet Aθ bθ Fθ gθ`, the
joint policy feasible set `{(π, θ) | π = C *ᵥ θ ∧ θ ∈ Θ}` is a convex polyhedron in the
canonical `TauCeti.IsConvexPolyhedron` sense. -/
theorem isConvexPolyhedron_gamPolicyJointSet [Finite n] [Fintype m]
    {k l α : Type*} [Finite k] [Finite l]
    (a : n → m → α) (φ : m → α → ℝ)
    (Aθ : Matrix k m ℝ) (bθ : k → ℝ) (Fθ : Matrix l m ℝ) (gθ : l → ℝ) :
    TauCeti.IsConvexPolyhedron
      (gamPolicyJointSet a φ (polyhedralPriceSet Aθ bθ Fθ gθ)) := by
  let posConstraint : n → (((n → ℝ) × (m → ℝ)) →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.toContinuousAffineMap
      { toLinearMap := (LinearMap.proj i).comp
          ((LinearMap.fst ℝ (n → ℝ) (m → ℝ)) -
            ((gamDesignMatrix a φ).mulVecLin.comp (LinearMap.snd ℝ (n → ℝ) (m → ℝ))))
        cont := by
          change Continuous fun p : (n → ℝ) × (m → ℝ) ↦
            p.1 i - ∑ j : m, gamDesignMatrix a φ i j * p.2 j
          fun_prop }
  let negConstraint : n → (((n → ℝ) × (m → ℝ)) →ᴬ[ℝ] ℝ) := fun i ↦ -posConstraint i
  let sndAff : ((n → ℝ) × (m → ℝ)) →ᴬ[ℝ] (m → ℝ) :=
    (ContinuousLinearMap.snd ℝ (n → ℝ) (m → ℝ)).toContinuousAffineMap
  have hpos (i : n) (p : (n → ℝ) × (m → ℝ)) :
      posConstraint i p = p.1 i - (gamDesignMatrix a φ *ᵥ p.2) i :=
    rfl
  have hneg (i : n) (p : (n → ℝ) × (m → ℝ)) :
      negConstraint i p = (gamDesignMatrix a φ *ᵥ p.2) i - p.1 i := by
    change -(posConstraint i p) = _
    rw [hpos, neg_sub]
  have hsnd (p : (n → ℝ) × (m → ℝ)) : sndAff p = p.2 := rfl
  have hEq : gamPolicyJointSet a φ (polyhedralPriceSet Aθ bθ Fθ gθ) =
      ({p : (n → ℝ) × (m → ℝ) | ∀ i : n, posConstraint i p ≤ 0} ∩
        {p : (n → ℝ) × (m → ℝ) | ∀ i : n, negConstraint i p ≤ 0}) ∩
        (sndAff ⁻¹' polyhedralPriceSet Aθ bθ Fθ gθ) := by
    ext p
    simp only [mem_gamPolicyJointSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      hpos, hneg, hsnd, sub_nonpos, gamPriceChange]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨fun i ↦ by rw [hp1], fun i ↦ by rw [hp1]⟩, hp2⟩
    · rintro ⟨⟨hLe, hGe⟩, hp2⟩
      exact ⟨funext fun i ↦ le_antisymm (hLe i) (hGe i), hp2⟩
  rw [hEq]
  exact ((TauCeti.isConvexPolyhedron_setOf_forall posConstraint).inter
    (TauCeti.isConvexPolyhedron_setOf_forall negConstraint)).inter
    ((isConvexPolyhedron_polyhedralPriceSet Aθ bθ Fθ gθ).preimage sndAff)

end PracticalConstraints

section MatrixPartBounds

/-- Elementwise positive part `(E)_+` of a real matrix `E`. -/
def posPartMatrix {m n : Type*} (E : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (E i j) 0

/-- Elementwise negative part `(E)_-` of a real matrix `E`. -/
def negPartMatrix {m n : Type*} (E : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (-E i j) 0

/-- Decomposition `E = (E)_+ - (E)_-`. -/
theorem posPartMatrix_sub_negPartMatrix {m n : Type*} (E : Matrix m n ℝ) :
    posPartMatrix E - negPartMatrix E = E := by
  ext i j
  simp only [Matrix.sub_apply, posPartMatrix, negPartMatrix, Matrix.of_apply]
  rcases le_total 0 (E i j) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Box-induced demand upper bound `δ^max = (E)_+ *ᵥ π^max - (E)_- *ᵥ π^min`. -/
def demandUpperBound {n : Type*} [Fintype n] (E : Matrix n n ℝ) (πMin πMax : n → ℝ) : n → ℝ :=
  posPartMatrix E *ᵥ πMax - negPartMatrix E *ᵥ πMin

/-- Any price change `π` in `[πMin, πMax]` satisfies `E *ᵥ π ≤ demandUpperBound E πMin πMax`. -/
theorem mulVec_le_demandUpperBound {n : Type*} [Fintype n] (E : Matrix n n ℝ)
    {πMin πMax π : n → ℝ} (hMin : ∀ j, πMin j ≤ π j) (hMax : ∀ j, π j ≤ πMax j) (i : n) :
    (E *ᵥ π) i ≤ demandUpperBound E πMin πMax i := by
  simp only [demandUpperBound, Pi.sub_apply, mulVec, dotProduct, posPartMatrix, negPartMatrix,
    Matrix.of_apply, ← sum_sub_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rcases le_total 0 (E i j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hMax j) h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_mul, zero_sub]
    have hneg := mul_le_mul_of_nonneg_left (hMin j) (neg_nonneg.mpr h)
    linarith

/-- Box-induced demand lower bound `δ^min = (E)_+ *ᵥ π^min - (E)_- *ᵥ π^max`. -/
def demandLowerBound {n : Type*} [Fintype n] (E : Matrix n n ℝ) (πMin πMax : n → ℝ) : n → ℝ :=
  posPartMatrix E *ᵥ πMin - negPartMatrix E *ᵥ πMax

/-- Any price change `π` in `[πMin, πMax]` satisfies `demandLowerBound E πMin πMax ≤ E *ᵥ π`. -/
theorem demandLowerBound_le_mulVec {n : Type*} [Fintype n] (E : Matrix n n ℝ)
    {πMin πMax π : n → ℝ} (hMin : ∀ j, πMin j ≤ π j) (hMax : ∀ j, π j ≤ πMax j) (i : n) :
    demandLowerBound E πMin πMax i ≤ (E *ᵥ π) i := by
  simp only [demandLowerBound, Pi.sub_apply, mulVec, dotProduct, posPartMatrix, negPartMatrix,
    Matrix.of_apply, ← sum_sub_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rcases le_total 0 (E i j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hMin j) h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_mul, zero_sub]
    have hneg := mul_le_mul_of_nonneg_left (hMax j) (neg_nonneg.mpr h)
    linarith

/-- Combining box-induced and explicit demand upper bounds gives the pointwise minimum bound. -/
theorem mulVec_le_min_demandUpperBound {n : Type*} [Fintype n] (E : Matrix n n ℝ)
    {πMin πMax π δExpMax : n → ℝ} (hMin : ∀ j, πMin j ≤ π j) (hMax : ∀ j, π j ≤ πMax j)
    (hExp : ∀ i, (E *ᵥ π) i ≤ δExpMax i) (i : n) :
    (E *ᵥ π) i ≤ min (demandUpperBound E πMin πMax i) (δExpMax i) :=
  le_min (mulVec_le_demandUpperBound E hMin hMax i) (hExp i)

end MatrixPartBounds

end Papers.arxiv_2511_06156
