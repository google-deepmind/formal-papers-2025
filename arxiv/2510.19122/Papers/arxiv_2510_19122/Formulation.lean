module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration

/-!
# Recommend-to-Match Stochastic Formulation, SAA, and L-Shaped Cuts

Core problem formulation for the one-shot two-stage recommend-to-match problem (`[SP]`) of Liu,
Liu, and Qi (`arXiv:2510.19122v3`), together with the sample-average approximation (`[SP-SAA]`),
L-shaped dual extreme-point optimality cuts, and the nearby-priority benchmark (`[NPP]`).

## Main declarations

- `IsFeasibleRec`, `IsFeasibleFrac`, `activeSupSet`: binary and fractional recommend-to-match
  feasible sets and active supplier subsets.
- `subsetMaxUtil`, `demandMaxUtil`, `valE`, `objE`, `IsOptimalSP`: stochastic recourse utility,
  expected demand utility, total expected objective `Obj^E`, and optimality for `[SP]`.
- `valE_eq_peel`, `valE_eq_sum_powerset`, `valE_eq_sum_sorted_rank`: exact Bernoulli expectation
  peeling, subset expansion, and descending-utility rank-probability formulas under supplier
  independence.
- `IsFeasibleSPSAA`, `objSPSAA`, `IsOptimalSPSAA`, `lshaped_dual_cut_optimal`: `[SP-SAA]` and
  Section EC.2.2 L-shaped dual extreme-point optimality cuts.
- `objNPP`, `IsOptimalNPP`: nearby-priority policy (`[NPP]`).

## Source correspondence

- Section 3.1 (`(1a)`–`(1d)`, `(3a)`–`(3d)`): `[SP]`, `[SP-SAA]`, `γ = |A^S| / |A^D|`.
- Section EC.2.2: L-shaped dual extreme-point optimality cuts.
- Section EC.2.3 (`(EC.2.1)`): `[NPP]` formulation.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2510_19122

/-! ### Feasible recommendation sets and active supplier subsets -/

section Feasibility

variable {D S : Type*}

/-- Binary recommend-to-match feasibility (`[SP]`, constraints (1b)–(1d)):
`x i j ∈ {0, 1}`, each demand `i` gets at most `θ` supplies, and each supply `j` gets at most
one demand. -/
def IsFeasibleRec [Fintype D] [Fintype S] (θ : ℕ) (x : D → S → ℝ) : Prop :=
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧
    (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
    (∀ j, ∑ i : D, x i j ≤ 1)

lemma isFeasibleRec_def [Fintype D] [Fintype S] (θ : ℕ) (x : D → S → ℝ) :
    IsFeasibleRec θ x =
      ((∀ i j, x i j = 0 ∨ x i j = 1) ∧
        (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
        (∀ j, ∑ i : D, x i j ≤ 1)) := rfl

@[simp]
lemma isFeasibleRec_iff [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ} :
    IsFeasibleRec θ x ↔
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧
        (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
        (∀ j, ∑ i : D, x i j ≤ 1) := .rfl

/-- Fractional recommend-to-match polytope `P_θ`: `0 ≤ x i j ≤ 1`, `∑ j, x i j ≤ θ`, and
`∑ i, x i j ≤ 1`. -/
def IsFeasibleFrac [Fintype D] [Fintype S] (θ : ℕ) (x : D → S → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
    (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
    (∀ j, ∑ i : D, x i j ≤ 1)

lemma isFeasibleFrac_def [Fintype D] [Fintype S] (θ : ℕ) (x : D → S → ℝ) :
    IsFeasibleFrac θ x =
      ((∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
        (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
        (∀ j, ∑ i : D, x i j ≤ 1)) := rfl

@[simp]
lemma isFeasibleFrac_iff [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ} :
    IsFeasibleFrac θ x ↔
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
        (∀ i, ∑ j : S, x i j ≤ (θ : ℝ)) ∧
        (∀ j, ∑ i : D, x i j ≤ 1) := .rfl

/-- Every binary feasible recommendation `x` belongs to the fractional polytope `P_θ`. -/
theorem IsFeasibleRec.to_isFeasibleFrac [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) : IsFeasibleFrac θ x := by
  refine ⟨fun i j ↦ ?_, hx.2.1, hx.2.2⟩
  rcases hx.1 i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Zero recommendation matrix is always binary feasible. -/
theorem isFeasibleRec_zero [Fintype D] [Fintype S] (θ : ℕ) :
    IsFeasibleRec θ (0 : D → S → ℝ) :=
  ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Every coordinate of a binary feasible recommendation matrix is nonnegative. -/
theorem IsFeasibleRec.nonneg [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (i : D) (j : S) : 0 ≤ x i j :=
  (hx.to_isFeasibleFrac.1 i j).1

/-- Every coordinate of a binary feasible recommendation matrix is at most one. -/
theorem IsFeasibleRec.le_one [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (i : D) (j : S) : x i j ≤ 1 :=
  (hx.to_isFeasibleFrac.1 i j).2

/-- Supply-to-demand ratio `γ = |A^S| / |A^D|`. -/
noncomputable def supplyDemandRatio (D S : Type*) [Fintype D] [Fintype S] : ℝ :=
  (Fintype.card S : ℝ) / (Fintype.card D : ℝ)

lemma supplyDemandRatio_def (D S : Type*) [Fintype D] [Fintype S] :
    supplyDemandRatio D S = (Fintype.card S : ℝ) / (Fintype.card D : ℝ) := rfl

/-- Boolean encoding of binary feasible recommendation matrices for finite maximization. -/
def boolToRealMat (b : D → S → Bool) : D → S → ℝ :=
  fun i j ↦ if b i j then 1 else 0

lemma boolToRealMat_def (b : D → S → Bool) :
    boolToRealMat b = fun i j ↦ if b i j then 1 else 0 := rfl

@[simp]
lemma boolToRealMat_apply (b : D → S → Bool) (i : D) (j : S) :
    boolToRealMat b i j = if b i j then 1 else 0 := rfl

/-- Boolean matrix corresponding to a binary vector `x : D → S → ℝ`. -/
noncomputable def realToBoolMat (x : D → S → ℝ) : D → S → Bool := by
  classical
  exact fun i j ↦ decide (x i j = 1)

theorem boolToRealMat_realToBoolMat {x : D → S → ℝ} (hx : ∀ i j, x i j = 0 ∨ x i j = 1) :
    boolToRealMat (realToBoolMat x) = x := by
  classical
  ext i j
  rcases hx i j with h0 | h1
  · simp [boolToRealMat, realToBoolMat, h0]
  · simp [boolToRealMat, realToBoolMat, h1]

/-- Finite set of suppliers recommended to demand `i` under binary `x`. -/
noncomputable def activeSupSet [Fintype S] (x : D → S → ℝ) (i : D) : Finset S := by
  classical
  exact Finset.univ.filter (fun j ↦ x i j = 1)

lemma activeSupSet_def [Fintype S] (x : D → S → ℝ) (i : D) :
    activeSupSet x i =
      @Finset.filter S (fun j ↦ x i j = 1) (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
lemma mem_activeSupSet_iff [Fintype S] {x : D → S → ℝ} {i : D} {j : S} :
    j ∈ activeSupSet x i ↔ x i j = 1 := by
  classical
  simp [activeSupSet]

theorem sum_eq_card_activeSupSet [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (i : D) :
    ∑ j : S, x i j = ((activeSupSet x i).card : ℝ) := by
  classical
  have hsum : ∑ j : S, x i j = ∑ j : S, if x i j = 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hx.1 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum, Finset.sum_boole]
  congr 1

theorem card_activeSupSet_le [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (i : D) :
    (activeSupSet x i).card ≤ θ := by
  have hle : ((activeSupSet x i).card : ℝ) ≤ (θ : ℝ) := by
    rw [← sum_eq_card_activeSupSet hx i]
    exact hx.2.1 i
  exact_mod_cast hle

theorem activeSupSet_disjoint [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) {i₁ i₂ : D} (hne : i₁ ≠ i₂) :
    Disjoint (activeSupSet x i₁) (activeSupSet x i₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 : x i₁ j = 1 := mem_activeSupSet_iff.mp hj₁
  have h2 : x i₂ j = 1 := mem_activeSupSet_iff.mp hj₂
  have hcol : ∑ i : D, x i j ≤ 1 := hx.2.2 j
  have hge : x i₁ j + x i₂ j ≤ ∑ i : D, x i j := by
    classical
    have hsub : ({i₁, i₂} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 : ∑ i ∈ ({i₁, i₂} : Finset D), x i j = x i₁ j + x i₂ j := by
      rw [Finset.sum_pair hne]
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hx.nonneg i j
  linarith

/-- Total number of active recommendations across all demands is at most `|S|`. -/
theorem sum_card_activeSupSet_le [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) :
    ∑ i : D, (activeSupSet x i).card ≤ Fintype.card S := by
  have hsum : (∑ i : D, ((activeSupSet x i).card : ℝ)) ≤ (Fintype.card S : ℝ) := by
    calc
      ∑ i : D, ((activeSupSet x i).card : ℝ) = ∑ i : D, ∑ j : S, x i j := by
        refine Finset.sum_congr rfl fun i _ ↦ (sum_eq_card_activeSupSet hx i).symm
      _ = ∑ j : S, ∑ i : D, x i j := Finset.sum_comm
      _ ≤ ∑ _j : S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hx.2.2 j
      _ = (Fintype.card S : ℝ) := by simp
  exact_mod_cast hsum

/-- Any real-valued objective attains its maximum over the finite binary feasible set. -/
theorem exists_max_on_isFeasibleRec [Fintype D] [Fintype S] (θ : ℕ)
    (obj : (D → S → ℝ) → ℝ) :
    ∃ x : D → S → ℝ, IsFeasibleRec θ x ∧
      ∀ x', IsFeasibleRec θ x' → obj x' ≤ obj x := by
  classical
  let F : Finset (D → S → Bool) :=
    Finset.univ.filter (fun b ↦ IsFeasibleRec θ (boolToRealMat b))
  have hFne : F.Nonempty := by
    refine ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [boolToRealMat]
  obtain ⟨bstar, hbstar, hmax⟩ :=
    Finset.exists_max_image F (fun b ↦ obj (boolToRealMat b)) hFne
  refine ⟨boolToRealMat bstar, (Finset.mem_filter.mp hbstar).2, fun x' hx' ↦ ?_⟩
  let b' := realToBoolMat x'
  have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1
  have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
  simpa [hb'_eq] using hmax b' hb'_mem

end Feasibility

/-! ### Stochastic program [SP] and exact Bernoulli expectation formulas -/

section SubsetMaxUtil

variable {D S Ω : Type*}

/-- Maximum realized utility over a finite supplier subset `T : Finset S`, defaulting to `0`
when `T` is empty or all utilities are nonpositive. -/
noncomputable def subsetMaxUtil (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (T : Finset S)
    (i : D) (ω : Ω) : ℝ :=
  T.fold max 0 (fun j ↦ u i j * ξ i j ω)

lemma subsetMaxUtil_def (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (T : Finset S)
    (i : D) (ω : Ω) :
    subsetMaxUtil u ξ T i ω = T.fold max 0 (fun j ↦ u i j * ξ i j ω) := rfl

@[simp]
lemma subsetMaxUtil_empty (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (i : D) (ω : Ω) :
    subsetMaxUtil u ξ ∅ i ω = 0 := by
  simp [subsetMaxUtil]

private lemma fold_max_nonneg {α : Type*} (T : Finset α) (f : α → ℝ) :
    0 ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max_of_mem {α : Type*} (T : Finset α) (f : α → ℝ) {a : α} (ha : a ∈ T) :
    f a ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih has)

private lemma fold_max_le_iff {α : Type*} (T : Finset α) (f : α → ℝ) (c : ℝ) :
    T.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ a ∈ T, f a ≤ c := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    constructor
    · rintro ⟨hfa, hc0, hs⟩
      refine ⟨hc0, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hfa
      · exact hs b hbs
    · rintro ⟨hc0, hball⟩
      exact ⟨hball a (Finset.mem_insert_self a s), hc0,
        fun b hb ↦ hball b (Finset.mem_insert_of_mem hb)⟩

private lemma fold_max_eq_max_insert {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (a : α) :
    (insert a T).fold max 0 f = max (f a) (T.fold max 0 f) := by
  by_cases ha : a ∈ T
  · rw [Finset.insert_eq_of_mem ha]
    exact (max_eq_right (le_fold_max_of_mem T f ha)).symm
  · exact Finset.fold_insert ha

theorem subsetMaxUtil_nonneg (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (T : Finset S)
    (i : D) (ω : Ω) : 0 ≤ subsetMaxUtil u ξ T i ω := by
  rw [subsetMaxUtil_def]
  exact fold_max_nonneg T _

theorem le_subsetMaxUtil_of_mem (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) {T : Finset S}
    {j : S} (hj : j ∈ T) (i : D) (ω : Ω) :
    u i j * ξ i j ω ≤ subsetMaxUtil u ξ T i ω := by
  rw [subsetMaxUtil_def]
  exact le_fold_max_of_mem T (fun k ↦ u i k * ξ i k ω) hj

theorem subsetMaxUtil_le_iff (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (T : Finset S)
    (i : D) (ω : Ω) (c : ℝ) :
    subsetMaxUtil u ξ T i ω ≤ c ↔ 0 ≤ c ∧ ∀ j ∈ T, u i j * ξ i j ω ≤ c := by
  rw [subsetMaxUtil_def]
  exact fold_max_le_iff T _ c

theorem subsetMaxUtil_insert [DecidableEq S] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (T : Finset S) (j : S) (i : D) (ω : Ω) :
    subsetMaxUtil u ξ (insert j T) i ω =
      max (u i j * ξ i j ω) (subsetMaxUtil u ξ T i ω) := by
  simp_rw [subsetMaxUtil_def]
  exact fold_max_eq_max_insert T _ j

theorem subsetMaxUtil_mono (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) {T₁ T₂ : Finset S}
    (hT : T₁ ⊆ T₂) (i : D) (ω : Ω) :
    subsetMaxUtil u ξ T₁ i ω ≤ subsetMaxUtil u ξ T₂ i ω := by
  rw [subsetMaxUtil_le_iff]
  exact ⟨subsetMaxUtil_nonneg u ξ T₂ i ω, fun j hj ↦ le_subsetMaxUtil_of_mem u ξ (hT hj) i ω⟩

end SubsetMaxUtil

section DemandMaxUtil

variable {D S Ω : Type*} [Fintype S]

/-- Realized recourse utility for demand `i` under binary recommendation `x`, matching
`max_{j ∈ A^S} u_{ij} \tilde{ξ}_{ij} x_{ij}` in `[SP]` (1a). -/
noncomputable def demandMaxUtil (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (x : D → S → ℝ)
    (i : D) (ω : Ω) : ℝ :=
  subsetMaxUtil u ξ (activeSupSet x i) i ω

lemma demandMaxUtil_def (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (x : D → S → ℝ)
    (i : D) (ω : Ω) :
    demandMaxUtil u ξ x i ω = subsetMaxUtil u ξ (activeSupSet x i) i ω := rfl

/-- When `x` is binary (`x i j ∈ {0, 1}`), `demandMaxUtil` equals
`Finset.univ.fold max 0 (fun j ↦ u i j * ξ i j ω * x i j)`. -/
theorem demandMaxUtil_eq_fold_univ {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {x : D → S → ℝ}
    {i : D} {ω : Ω} (hx : ∀ j, x i j = 0 ∨ x i j = 1) :
    demandMaxUtil u ξ x i ω = Finset.univ.fold max 0 (fun j ↦ u i j * ξ i j ω * x i j) := by
  refine le_antisymm ?_ ?_
  · rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
    refine ⟨fold_max_nonneg Finset.univ _, fun j hj ↦ ?_⟩
    have hxj : x i j = 1 := mem_activeSupSet_iff.mp hj
    have hle := le_fold_max_of_mem Finset.univ (fun k ↦ u i k * ξ i k ω * x i k)
      (Finset.mem_univ j)
    simpa [hxj] using hle
  · rw [fold_max_le_iff]
    refine ⟨subsetMaxUtil_nonneg u ξ _ i ω, fun j _ ↦ ?_⟩
    rcases hx j with h0 | h1
    · simp only [h0, mul_zero]
      exact subsetMaxUtil_nonneg u ξ _ i ω
    · have hj : j ∈ activeSupSet x i := mem_activeSupSet_iff.mpr h1
      rw [demandMaxUtil_def, h1, mul_one]
      exact le_subsetMaxUtil_of_mem u ξ hj i ω

end DemandMaxUtil

section SubsetValE

variable {D S Ω : Type*} [MeasurableSpace Ω]

/-- Expected utility contributed by demand `i` over subset `T ⊆ S`. -/
noncomputable def subsetValE (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (T : Finset S) (i : D) : ℝ :=
  ∫ ω, subsetMaxUtil u ξ T i ω ∂μ

lemma subsetValE_def (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (T : Finset S) (i : D) :
    subsetValE u ξ μ T i = ∫ ω, subsetMaxUtil u ξ T i ω ∂μ := rfl

end SubsetValE

section ValE

variable {D S Ω : Type*} [Fintype S] [MeasurableSpace Ω]

/-- Expected utility `V_i^E(x)` for demand `i` under recommendation `x`. -/
noncomputable def valE (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (i : D) : ℝ :=
  ∫ ω, demandMaxUtil u ξ x i ω ∂μ

lemma valE_def (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (i : D) :
    valE u ξ μ x i = ∫ ω, demandMaxUtil u ξ x i ω ∂μ := rfl

lemma valE_eq_subsetValE (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (i : D) :
    valE u ξ μ x i = subsetValE u ξ μ (activeSupSet x i) i := rfl

end ValE

section StochasticProgram

variable {D S Ω : Type*} [Fintype D] [Fintype S] [MeasurableSpace Ω]

/-- Total expected objective `Obj^E(x) = ∑_{i ∈ A^D} V_i^E(x)` of `[SP]`. -/
noncomputable def objE (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) : ℝ :=
  ∑ i : D, valE u ξ μ x i

lemma objE_def (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ) :
    objE u ξ μ x = ∑ i : D, valE u ξ μ x i := rfl

/-- Optimality predicate for model `[SP]`. -/
def IsOptimalSP (θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objE u ξ μ x' ≤ objE u ξ μ x

lemma isOptimalSP_def (θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) :
    IsOptimalSP θ u ξ μ x =
      (IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objE u ξ μ x' ≤ objE u ξ μ x) := rfl

@[simp]
lemma isOptimalSP_iff (θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) :
    IsOptimalSP θ u ξ μ x ↔
      IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objE u ξ μ x' ≤ objE u ξ μ x := .rfl

/-- Model `[SP]` always admits an optimal recommendation matrix. -/
theorem exists_isOptimalSP (θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) :
    ∃ x : D → S → ℝ, IsOptimalSP θ u ξ μ x :=
  exists_max_on_isFeasibleRec θ (objE u ξ μ)

end StochasticProgram

/-! ### Measurability, integrability, and Bernoulli peeling under independence -/

section BernoulliExpectation

variable {D S Ω : Type*} [MeasurableSpace Ω]

lemma ae_zero_or_one_of_hasLaw_bernoulli {μ : Measure Ω} {X : Ω → ℝ} {q : I}
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1 := by
  have hmeas : MeasurableSet (({(0 : ℝ), 1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)).compl
  have h0 : Ber((1 : ℝ), 0, q) (({(0 : ℝ), 1} : Set ℝ)ᶜ) = 0 := by
    rw [bernoulliMeasure_apply q hmeas]
    simp
  have hp : μ (X ⁻¹' (({(0 : ℝ), 1} : Set ℝ)ᶜ)) = 0 := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas] at h0
    exact h0
  rw [ae_iff]
  convert hp using 2
  ext ω
  simp [not_or]

lemma aemeasurable_subsetMaxUtil {μ : Measure Ω} (u : D → S → ℝ) {ξ : D → S → Ω → ℝ}
    {i : D} (hmeas : ∀ j, AEMeasurable (ξ i j) μ) (T : Finset S) :
    AEMeasurable (fun ω ↦ subsetMaxUtil u ξ T i ω) μ := by
  classical
  induction T using Finset.induction with
  | empty => simp [subsetMaxUtil_empty]
  | insert a s ha ih =>
    simp_rw [subsetMaxUtil_insert]
    exact (aemeasurable_const.mul (hmeas a)).max ih

lemma integrable_subsetMaxUtil {μ : Measure Ω} [IsFiniteMeasure μ] {u : D → S → ℝ}
    {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) (T : Finset S) :
    Integrable (fun ω ↦ subsetMaxUtil u ξ T i ω) μ := by
  have hm := aemeasurable_subsetMaxUtil u (fun j ↦ (hLaw j).aemeasurable) T
  let B : ℝ := ∑ j ∈ T, |u i j|
  have hbound : ∀ᵐ ω ∂μ, ‖subsetMaxUtil u ξ T i ω‖ ≤ B := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
    filter_upwards [hall] with ω hω
    have hnonneg : 0 ≤ subsetMaxUtil u ξ T i ω := subsetMaxUtil_nonneg u ξ T i ω
    rw [Real.norm_of_nonneg hnonneg, subsetMaxUtil_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun j hj ↦ ?_⟩
    have hj_abs : u i j * ξ i j ω ≤ |u i j| := by
      rcases hω j hj with h0 | h1
      · simp [h0]
      · simp [h1, le_abs_self]
    exact hj_abs.trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (u i k)) hj)
  exact Integrable.of_bound hm.aestronglyMeasurable B hbound

lemma integrable_bernoulli_var {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {q : I}
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    Integrable X μ := by
  refine Integrable.of_bound hX.aemeasurable.aestronglyMeasurable 1 ?_
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hX] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Peeling identity for expected recourse utility**: if `ξ i j` are mutually independent
Bernoulli(`p i j`) variables across `S` and `j₀ ∈ T` attains the maximum utility in `T`, then
`subsetValE u ξ μ T i = p i j₀ * u i j₀ + (1 - p i j₀) * subsetValE u ξ μ (T.erase j₀) i`. -/
theorem subsetValE_eq_peel [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {i : D}
    (hu : ∀ j, 0 ≤ u i j)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {T : Finset S} {j₀ : S} (hj₀ : j₀ ∈ T) (hmax : ∀ j ∈ T, u i j ≤ u i j₀) :
    subsetValE u ξ μ T i =
      (p i j₀ : ℝ) * u i j₀ +
        (1 - (p i j₀ : ℝ)) * subsetValE u ξ μ (T.erase j₀) i := by
  let T' := T.erase j₀
  have hT_eq : T = insert j₀ T' := (Finset.insert_erase hj₀).symm
  have hae_peel : ∀ᵐ ω ∂μ,
      subsetMaxUtil u ξ T i ω =
        ξ i j₀ ω * u i j₀ + (1 - ξ i j₀ ω) * subsetMaxUtil u ξ T' i ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
    filter_upwards [hall] with ω hω
    rw [hT_eq, subsetMaxUtil_insert]
    rcases hω j₀ hj₀ with h0 | h1
    · simp only [h0, mul_zero, zero_mul, sub_zero, one_mul, zero_add]
      exact max_eq_right (subsetMaxUtil_nonneg u ξ T' i ω)
    · simp only [h1, mul_one, one_mul, sub_self, zero_mul, add_zero]
      refine max_eq_left ?_
      rw [subsetMaxUtil_le_iff]
      refine ⟨hu j₀, fun j hj ↦ ?_⟩
      have hjT : j ∈ T := Finset.erase_subset j₀ T hj
      rcases hω j hjT with h0 | h1j
      · simp [h0, hu j₀]
      · simpa [h1j] using hmax j hjT
  rw [subsetValE_def, integral_congr_ae hae_peel]
  have hInt1 : Integrable (fun ω ↦ ξ i j₀ ω * u i j₀) μ :=
    (integrable_bernoulli_var (hLaw j₀)).mul_const (u i j₀)
  let g : (T' → ℝ) → ℝ := fun v ↦ T'.attach.fold max 0 (fun j ↦ u i j.1 * v j)
  have hg_eq (ω : Ω) : subsetMaxUtil u ξ T' i ω = g (fun j : T' ↦ ξ i j.1 ω) := by
    refine le_antisymm ?_ ?_
    · rw [subsetMaxUtil_le_iff]
      exact ⟨fold_max_nonneg T'.attach _, fun j hj ↦
        le_fold_max_of_mem T'.attach (fun k : T' ↦ u i k.1 * ξ i k.1 ω)
          (Finset.mem_attach T' ⟨j, hj⟩)⟩
    · rw [fold_max_le_iff]
      exact ⟨subsetMaxUtil_nonneg u ξ T' i ω, fun k _ ↦ le_subsetMaxUtil_of_mem u ξ k.2 i ω⟩
  have hg_meas : Measurable g := by
    simp only [g]
    induction T'.attach using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_const.mul (measurable_pi_apply a)).max ih
  have hdisj : Disjoint ({j₀} : Finset S) T' :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j₀ T)
  have hind_pair := hIndep.indepFun_finset₀ ({j₀} : Finset S) T' hdisj
    (fun j ↦ (hLaw j).aemeasurable)
  let h₁ : (({j₀} : Finset S) → ℝ) → ℝ := fun v ↦ 1 - v ⟨j₀, Finset.mem_singleton_self j₀⟩
  have hh₁_meas : Measurable h₁ := measurable_const.sub (measurable_pi_apply _)
  have hind_prod :
      (fun ω ↦ 1 - ξ i j₀ ω) ⟂ᵢ[μ] (fun ω ↦ subsetMaxUtil u ξ T' i ω) := by
    have hcomp := hind_pair.comp hh₁_meas hg_meas
    rw [show (fun ω ↦ subsetMaxUtil u ξ T' i ω) = g ∘ (fun ω (j : T') ↦ ξ i j.1 ω) from
      funext hg_eq]
    exact hcomp
  have hX_meas : AEStronglyMeasurable (fun ω ↦ 1 - ξ i j₀ ω) μ :=
    (aemeasurable_const.sub (hLaw j₀).aemeasurable).aestronglyMeasurable
  have hY_meas : AEStronglyMeasurable (fun ω ↦ subsetMaxUtil u ξ T' i ω) μ :=
    (aemeasurable_subsetMaxUtil u (fun j ↦ (hLaw j).aemeasurable) T').aestronglyMeasurable
  have hInt_sub : Integrable (fun ω ↦ 1 - ξ i j₀ ω) μ :=
    (integrable_const (1 : ℝ)).sub (integrable_bernoulli_var (hLaw j₀))
  have hInt_T' : Integrable (fun ω ↦ subsetMaxUtil u ξ T' i ω) μ :=
    integrable_subsetMaxUtil hLaw T'
  have hInt2 : Integrable (fun ω ↦ (1 - ξ i j₀ ω) * subsetMaxUtil u ξ T' i ω) μ :=
    hind_prod.integrable_mul hInt_sub hInt_T'
  have hmul :
      ∫ ω, (1 - ξ i j₀ ω) * subsetMaxUtil u ξ T' i ω ∂μ =
        (∫ ω, (1 - ξ i j₀ ω) ∂μ) * ∫ ω, subsetMaxUtil u ξ T' i ω ∂μ := by
    simpa [Pi.mul_apply] using hind_prod.integral_mul_eq_mul_integral hX_meas hY_meas
  rw [integral_add hInt1 hInt2, integral_mul_const,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw j₀), hmul]
  have hmean_sub : ∫ ω, (1 - ξ i j₀ ω) ∂μ = 1 - (p i j₀ : ℝ) := by
    rw [integral_sub (integrable_const 1) (integrable_bernoulli_var (hLaw j₀)),
      integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one,
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw j₀)]
  rw [hmean_sub]
  rfl

/-- Exact subset expansion of `subsetValE` when supplier acceptances are independent:
`subsetValE u ξ μ T i =`
`∑ A ∈ T.powerset, (∏ j ∈ A, p i j) * (∏ j ∈ T \ A, (1 - p i j)) * max_{j ∈ A} u i j`. -/
theorem subsetValE_eq_sum_powerset [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {i : D}
    (hu : ∀ j, 0 ≤ u i j)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    (T : Finset S) :
    subsetValE u ξ μ T i =
      ∑ A ∈ T.powerset,
        ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T \ A, (1 - (p i j : ℝ)))) *
          (if hA : A.Nonempty then A.sup' hA (u i) else 0) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := T.exists_max_image (u i) hT
      have hpeel := subsetValE_eq_peel hu hLaw hIndep hj₀ hmax
      let T' := T.erase j₀
      have hT'_ssub : T' ⊂ T := Finset.erase_ssubset hj₀
      rw [hpeel, ih T' hT'_ssub]
      have hpow : T.powerset =
          T'.powerset ∪ (T'.powerset.image (insert j₀)) := by
        have hT_eq : T = insert j₀ T' := (Finset.insert_erase hj₀).symm
        rw [hT_eq, Finset.powerset_insert]
      have hdisj : Disjoint T'.powerset (T'.powerset.image (insert j₀)) := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_image] at hA2
        obtain ⟨B, -, rfl⟩ := hA2
        have hj₀A : j₀ ∈ insert j₀ B := Finset.mem_insert_self j₀ B
        exact Finset.notMem_erase j₀ T (Finset.mem_powerset.mp hA1 hj₀A)
      rw [hpow, Finset.sum_union hdisj]
      have hnotMem_sum :
          ∑ A ∈ T'.powerset,
            ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T \ A, (1 - (p i j : ℝ)))) *
              (if hA : A.Nonempty then A.sup' hA (u i) else 0) =
          (1 - (p i j₀ : ℝ)) *
            ∑ A ∈ T'.powerset,
              ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T' \ A, (1 - (p i j : ℝ)))) *
                (if hA : A.Nonempty then A.sup' hA (u i) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hj₀_notA : j₀ ∉ A := fun h ↦
          Finset.notMem_erase j₀ T (Finset.mem_powerset.mp hA h)
        have hdiff : T \ A = insert j₀ (T' \ A) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, T', Finset.mem_erase]
          constructor
          · rintro ⟨hjT, hjA⟩
            by_cases hjj₀ : j = j₀
            · exact Or.inl hjj₀
            · exact Or.inr ⟨⟨hjj₀, hjT⟩, hjA⟩
          · rintro (rfl | ⟨⟨_, hjT⟩, hjA⟩)
            · exact ⟨hj₀, hj₀_notA⟩
            · exact ⟨hjT, hjA⟩
        have hj₀_notDiff : j₀ ∉ T' \ A := fun h ↦
          Finset.notMem_erase j₀ T (Finset.mem_sdiff.mp h).1
        rw [hdiff, Finset.prod_insert hj₀_notDiff]
        ring
      have hinj : Set.InjOn (insert j₀) (T'.powerset : Set (Finset S)) := by
        intro A₁ hA₁ A₂ hA₂ heq
        have h1 : j₀ ∉ A₁ := fun h ↦ Finset.notMem_erase j₀ T (Finset.mem_powerset.mp hA₁ h)
        have h2 : j₀ ∉ A₂ := fun h ↦ Finset.notMem_erase j₀ T (Finset.mem_powerset.mp hA₂ h)
        have hA₁' := congrArg (fun s ↦ Finset.erase s j₀) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using hA₁'
      have hmem_sum :
          ∑ A ∈ T'.powerset.image (insert j₀),
            ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T \ A, (1 - (p i j : ℝ)))) *
              (if hA : A.Nonempty then A.sup' hA (u i) else 0) =
          (p i j₀ : ℝ) * u i j₀ := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ A ∈ T'.powerset,
            ((∏ j ∈ insert j₀ A, (p i j : ℝ)) *
              (∏ j ∈ T \ insert j₀ A, (1 - (p i j : ℝ)))) *
                (if hA : (insert j₀ A).Nonempty then (insert j₀ A).sup' hA (u i) else 0) =
            (p i j₀ : ℝ) * u i j₀ *
              ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T' \ A, (1 - (p i j : ℝ)))) := by
          intro A hA
          have hj₀_notA : j₀ ∉ A := fun h ↦
            Finset.notMem_erase j₀ T (Finset.mem_powerset.mp hA h)
          have hdiff : T \ insert j₀ A = T' \ A := by
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_insert, T', Finset.mem_erase]
            tauto
          have hne : (insert j₀ A).Nonempty := Finset.insert_nonempty j₀ A
          have hsup : (insert j₀ A).sup' hne (u i) = u i j₀ := by
            refine le_antisymm ?_ (Finset.le_sup' (u i) (Finset.mem_insert_self j₀ A))
            refine Finset.sup'_le hne (u i) fun j hj ↦ ?_
            rcases Finset.mem_insert.mp hj with rfl | hjA
            · exact le_rfl
            · exact hmax j (Finset.erase_subset j₀ T (Finset.mem_powerset.mp hA hjA))
          have hite :
              (if hA : (insert j₀ A).Nonempty then (insert j₀ A).sup' hA (u i) else 0) =
                u i j₀ := by
            simp [hne, hsup]
          rw [Finset.prod_insert hj₀_notA, hdiff, hite]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hprob :
            ∑ A ∈ T'.powerset,
              ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T' \ A, (1 - (p i j : ℝ)))) = 1 := by
          calc
            ∑ A ∈ T'.powerset,
                ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T' \ A, (1 - (p i j : ℝ)))) =
                ∏ j ∈ T', ((p i j : ℝ) + (1 - (p i j : ℝ))) :=
              (Finset.prod_add (fun j ↦ (p i j : ℝ)) (fun j ↦ 1 - (p i j : ℝ)) T').symm
            _ = 1 := by simp
        rw [hprob, mul_one]
      rw [hnotMem_sum, hmem_sum, add_comm]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hT
      simp [subsetValE_def]

/-- Exact descending-utility rank-probability formula for `subsetValE u ξ μ T i` when
`ord : Fin k ≃ T` sorts `u i` in descending order (`Antitone (fun r ↦ u i (ord r).1)`). -/
theorem subsetValE_eq_sum_sorted_rank {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {i : D}
    (hu : ∀ j, 0 ≤ u i j)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    (T : Finset S) {k : ℕ} (ord : Fin k ≃ T)
    (hanti : Antitone (fun r : Fin k ↦ u i (ord r).1)) :
    subsetValE u ξ μ T i =
      ∑ r : Fin k,
        ((p i (ord r).1 : ℝ) * ∏ s ∈ Finset.Iio r, (1 - (p i (ord s).1 : ℝ))) *
          u i (ord r).1 := by
  classical
  induction k generalizing T with
  | zero =>
    have hT : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact Fin.elim0 (ord.symm ⟨j, hj⟩)
    subst hT
    simp [subsetValE_def]
  | succ m ih =>
    let j₀ : S := (ord 0).1
    have hj₀ : j₀ ∈ T := (ord 0).2
    have hmax : ∀ j ∈ T, u i j ≤ u i j₀ := fun j hj ↦ by
      have hle : (0 : Fin (m + 1)) ≤ ord.symm ⟨j, hj⟩ := Fin.zero_le _
      simpa [j₀] using hanti hle
    rw [subsetValE_eq_peel hu hLaw hIndep hj₀ hmax]
    let f_to : Fin m → T.erase j₀ := fun r ↦
      ⟨(ord r.succ).1, Finset.mem_erase.mpr
        ⟨fun heq ↦ Fin.succ_ne_zero r (ord.injective (Subtype.ext heq)), (ord r.succ).2⟩⟩
    have hf_bij : Function.Bijective f_to := by
      constructor
      · intro r₁ r₂ h
        have hval : (ord r₁.succ).1 = (ord r₂.succ).1 :=
          congrArg (Subtype.val : ↥(T.erase j₀) → S) h
        exact Fin.succ_injective m (ord.injective (Subtype.ext hval))
      · rintro ⟨j, hj⟩
        obtain ⟨hj_ne, hjT⟩ := Finset.mem_erase.mp hj
        let r_all := ord.symm ⟨j, hjT⟩
        have hr0 : r_all ≠ 0 := by
          intro h0
          apply hj_ne
          have := congrArg (fun x ↦ (ord x).1) h0
          simpa [r_all, j₀] using this
        obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero hr0
        exact ⟨r, Subtype.ext (by simp [f_to, ← hr, r_all])⟩
    let ord' : Fin m ≃ T.erase j₀ := Equiv.ofBijective f_to hf_bij
    have hanti' : Antitone (fun r : Fin m ↦ u i (ord' r).1) := fun r₁ r₂ hr ↦
      hanti (Fin.succ_le_succ_iff.mpr hr)
    rw [ih (T.erase j₀) ord' hanti', Fin.sum_univ_succ]
    have hIio0 : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext k
      simp
    have hfirst :
        (p i j₀ : ℝ) * u i j₀ =
          ((p i (ord 0).1 : ℝ) * ∏ s ∈ Finset.Iio (0 : Fin (m + 1)),
            (1 - (p i (ord s).1 : ℝ))) * u i (ord 0).1 := by
      rw [hIio0, Finset.prod_empty, mul_one]
    have hrest :
        (1 - (p i j₀ : ℝ)) *
          ∑ r : Fin m,
            ((p i (ord' r).1 : ℝ) * ∏ s ∈ Finset.Iio r, (1 - (p i (ord' s).1 : ℝ))) *
              u i (ord' r).1 =
        ∑ r : Fin m,
          ((p i (ord r.succ).1 : ℝ) * ∏ s ∈ Finset.Iio r.succ,
            (1 - (p i (ord s).1 : ℝ))) * u i (ord r.succ).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hIio :
          Finset.Iio r.succ = insert 0 ((Finset.Iio r).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
        ext k
        cases k using Fin.cases with
        | zero => simp
        | succ k' => simp [Fin.succ_lt_succ_iff]
      have h0_not :
          (0 : Fin (m + 1)) ∉ (Finset.Iio r).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
        simp
      rw [hIio, Finset.prod_insert h0_not, Finset.prod_map]
      have hord' : ∀ k : Fin m, (ord' k).1 = (ord k.succ).1 := fun _ ↦ rfl
      simp_rw [hord']
      simp only [Function.Embedding.coeFn_mk, j₀]
      ring
    rw [hfirst, hrest]

/-- Homogeneous independent rank-probability formula for `valE`:
if `p i j = p₀` for all `j` and `ord : Fin k ≃ activeSupSet x i` sorts `u i` descendingly, then
`valE u ξ μ x i = ∑ r : Fin k, (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1 * u i (ord r).1`. -/
theorem valE_eq_sum_rank_homo [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p₀ : unitInterval} {i : D}
    (hu : ∀ j, 0 ≤ u i j)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    (x : D → S → ℝ) {k : ℕ} (ord : Fin k ≃ activeSupSet x i)
    (hanti : Antitone (fun r : Fin k ↦ u i (ord r).1)) :
    valE u ξ μ x i =
      ∑ r : Fin k, ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ (r : ℕ)) * u i (ord r).1 := by
  classical
  rw [valE_eq_subsetValE,
    subsetValE_eq_sum_sorted_rank (p := fun _ _ ↦ p₀) hu hLaw hIndep (activeSupSet x i) ord hanti]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hprod : ∏ _s ∈ Finset.Iio r, (1 - (p₀ : ℝ)) = (1 - (p₀ : ℝ)) ^ (r : ℕ) := by
    rw [Finset.prod_const, Fin.card_Iio]
  rw [hprod]

end BernoulliExpectation

/-! ### Sample Average Approximation [SP-SAA], L-shaped cuts, and [NPP] -/

section SAAAndNPP

variable {D S Scen : Type*}

/-- Feasibility for the Sample Average Approximation `[SP-SAA]` (eqs. (3b)–(3d)):
`x` is binary feasible, `ω s i j ∈ {0, 1}`, `∑ j, ω s i j ≤ 1`, and `ω s i j ≤ ξ s i j * x i j`. -/
def IsFeasibleSPSAA [Fintype D] [Fintype S] (θ : ℕ) (ξ : Scen → D → S → ℝ)
    (x : D → S → ℝ) (ω : Scen → D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧
    (∀ s i j, ω s i j = 0 ∨ ω s i j = 1) ∧
    (∀ s i, ∑ j : S, ω s i j ≤ 1) ∧
    (∀ s i j, ω s i j ≤ ξ s i j * x i j)

lemma isFeasibleSPSAA_def [Fintype D] [Fintype S] (θ : ℕ) (ξ : Scen → D → S → ℝ)
    (x : D → S → ℝ) (ω : Scen → D → S → ℝ) :
    IsFeasibleSPSAA θ ξ x ω =
      (IsFeasibleRec θ x ∧
        (∀ s i j, ω s i j = 0 ∨ ω s i j = 1) ∧
        (∀ s i, ∑ j : S, ω s i j ≤ 1) ∧
        (∀ s i j, ω s i j ≤ ξ s i j * x i j)) := rfl

@[simp]
lemma isFeasibleSPSAA_iff [Fintype D] [Fintype S] {θ : ℕ} {ξ : Scen → D → S → ℝ}
    {x : D → S → ℝ} {ω : Scen → D → S → ℝ} :
    IsFeasibleSPSAA θ ξ x ω ↔
      IsFeasibleRec θ x ∧
        (∀ s i j, ω s i j = 0 ∨ ω s i j = 1) ∧
        (∀ s i, ∑ j : S, ω s i j ≤ 1) ∧
        (∀ s i j, ω s i j ≤ ξ s i j * x i j) := .rfl

/-- Objective of `[SP-SAA]` (eq. (3a)): `(1 / |S_scen|) ∑_{s,i,j} u_{ij} ω_{ij}^s`. -/
noncomputable def objSPSAA [Fintype Scen] [Fintype D] [Fintype S] (u : D → S → ℝ)
    (ω : Scen → D → S → ℝ) : ℝ :=
  (1 / (Fintype.card Scen : ℝ)) * ∑ s : Scen, ∑ i : D, ∑ j : S, u i j * ω s i j

lemma objSPSAA_def [Fintype Scen] [Fintype D] [Fintype S] (u : D → S → ℝ)
    (ω : Scen → D → S → ℝ) :
    objSPSAA u ω =
      (1 / (Fintype.card Scen : ℝ)) * ∑ s : Scen, ∑ i : D, ∑ j : S, u i j * ω s i j := rfl

/-- Optimality predicate for `[SP-SAA]`. -/
def IsOptimalSPSAA [Fintype Scen] [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ)
    (ξ : Scen → D → S → ℝ) (x : D → S → ℝ) (ω : Scen → D → S → ℝ) : Prop :=
  IsFeasibleSPSAA θ ξ x ω ∧
    ∀ x' ω', IsFeasibleSPSAA θ ξ x' ω' → objSPSAA u ω' ≤ objSPSAA u ω

lemma isOptimalSPSAA_def [Fintype Scen] [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ)
    (ξ : Scen → D → S → ℝ) (x : D → S → ℝ) (ω : Scen → D → S → ℝ) :
    IsOptimalSPSAA θ u ξ x ω =
      (IsFeasibleSPSAA θ ξ x ω ∧
        ∀ x' ω', IsFeasibleSPSAA θ ξ x' ω' → objSPSAA u ω' ≤ objSPSAA u ω) := rfl

@[simp]
lemma isOptimalSPSAA_iff [Fintype Scen] [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {ξ : Scen → D → S → ℝ} {x : D → S → ℝ} {ω : Scen → D → S → ℝ} :
    IsOptimalSPSAA θ u ξ x ω ↔
      IsFeasibleSPSAA θ ξ x ω ∧
        ∀ x' ω', IsFeasibleSPSAA θ ξ x' ω' → objSPSAA u ω' ≤ objSPSAA u ω := .rfl

/-- L-shaped dual extreme-point optimality cut (Section EC.2.2): for a fixed nonnegative master
solution `xbar` and nonnegative scenario `ξs` with nonnegative utilities `u`, define
`α_i = max ({0} ∪ {u_{ij} | ξ_{ij}^s x̄_{ij} > 0})` and `β_{ij} = max 0 (u_{ij} - α_i)`.
Then:
1. `(α, β)` is dual-feasible (`α ≥ 0`, `β ≥ 0`, `u ≤ α + β`);
2. For any `x` and subproblem-feasible `ωs` (`0 ≤ ωs`, `∑_j ωs i j ≤ 1`, `ωs i j ≤ ξs i j * x i j`),
   the L-shaped optimality cut `∑_{i,j} u_{ij} ω_{ij}^s ≤ ∑_i α_i + ∑_{i,j} ξ_{ij}^s β_{ij} x_{ij}`
   holds;
3. At `x = xbar`, the cut RHS simplifies to `∑_i α_i` (`∑_{i,j} ξs_{ij} β_{ij} xbar_{ij} = 0`);
4. Whenever active availabilities satisfy `0 < ξs i j * xbar i j → 1 ≤ ξs i j * xbar i j` (in
   particular when `ξs` and `xbar` are binary), there exists a binary subproblem-feasible `ωs`
   for `xbar` attaining exact equality `∑_{i,j} u_{ij} ωs_{ij} = ∑_i α_i`. -/
theorem lshaped_dual_cut_optimal [Fintype D] [Fintype S] (u : D → S → ℝ)
    (ξs xbar : D → S → ℝ) (hx : ∀ i j, 0 ≤ xbar i j) (hξ : ∀ i j, 0 ≤ ξs i j)
    (hu : ∀ i j, 0 ≤ u i j) :
    let α : D → ℝ := fun i ↦
      Finset.univ.fold max 0 (fun j ↦ if 0 < ξs i j * xbar i j then u i j else 0)
    let β : D → S → ℝ := fun i j ↦ max 0 (u i j - α i)
    (∀ i j, 0 ≤ α i ∧ 0 ≤ β i j ∧ u i j ≤ α i + β i j) ∧
      (∀ (x ωs : D → S → ℝ), (∀ i j, 0 ≤ ωs i j) → (∀ i, ∑ j : S, ωs i j ≤ 1) →
        (∀ i j, ωs i j ≤ ξs i j * x i j) →
        ∑ i : D, ∑ j : S, u i j * ωs i j ≤
          ∑ i : D, α i + ∑ i : D, ∑ j : S, ξs i j * β i j * x i j) ∧
      (∑ i : D, α i + ∑ i : D, ∑ j : S, ξs i j * β i j * xbar i j = ∑ i : D, α i) ∧
      ((∀ i j, 0 < ξs i j * xbar i j → 1 ≤ ξs i j * xbar i j) →
        ∃ ωs : D → S → ℝ,
          (∀ i j, ωs i j = 0 ∨ ωs i j = 1) ∧
          (∀ i, ∑ j : S, ωs i j ≤ 1) ∧
          (∀ i j, ωs i j ≤ ξs i j * xbar i j) ∧
          ∑ i : D, ∑ j : S, u i j * ωs i j = ∑ i : D, α i) := by
  classical
  intro α β
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ fold_max_nonneg Finset.univ _
  have hβ_nonneg : ∀ i j, 0 ≤ β i j := fun i j ↦ le_max_left 0 _
  have hdual : ∀ i j, u i j ≤ α i + β i j := fun i j ↦ by
    have h := le_max_right 0 (u i j - α i)
    linarith
  have hcut : ∀ (x ωs : D → S → ℝ), (∀ i j, 0 ≤ ωs i j) → (∀ i, ∑ j : S, ωs i j ≤ 1) →
      (∀ i j, ωs i j ≤ ξs i j * x i j) →
      ∑ i : D, ∑ j : S, u i j * ωs i j ≤
        ∑ i : D, α i + ∑ i : D, ∑ j : S, ξs i j * β i j * x i j := by
    intro x ωs hω0 hω_row hω_cap
    have hrow : ∀ i : D,
        ∑ j : S, u i j * ωs i j ≤ α i + ∑ j : S, ξs i j * β i j * x i j := fun i ↦ by
      calc
        ∑ j : S, u i j * ωs i j ≤ ∑ j : S, (α i + β i j) * ωs i j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hdual i j) (hω0 i j)
        _ = α i * ∑ j : S, ωs i j + ∑ j : S, β i j * ωs i j := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ α i * 1 + ∑ j : S, β i j * (ξs i j * x i j) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hω_row i) (hα_nonneg i))
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hω_cap i j) (hβ_nonneg i j))
        _ = α i + ∑ j : S, ξs i j * β i j * x i j := by
          rw [mul_one]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      ∑ i : D, ∑ j : S, u i j * ωs i j ≤
          ∑ i : D, (α i + ∑ j : S, ξs i j * β i j * x i j) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ∑ i : D, α i + ∑ i : D, ∑ j : S, ξs i j * β i j * x i j :=
        Finset.sum_add_distrib
  have hcomp_slack : ∀ i j, ξs i j * β i j * xbar i j = 0 := by
    intro i j
    have hprod_nn : 0 ≤ ξs i j * xbar i j := mul_nonneg (hξ i j) (hx i j)
    rcases eq_or_lt_of_le hprod_nn with h0 | hpos
    · calc
        ξs i j * β i j * xbar i j = (ξs i j * xbar i j) * β i j := by ring
        _ = 0 := by rw [← h0, zero_mul]
    · have hle : u i j ≤ α i := by
        have hmem := le_fold_max_of_mem Finset.univ
          (fun k ↦ if 0 < ξs i k * xbar i k then u i k else 0) (Finset.mem_univ j)
        simpa [hpos] using hmem
      have hβ0 : β i j = 0 := max_eq_left (sub_nonpos.mpr hle)
      simp [hβ0]
  have hrhs_at_xbar :
      ∑ i : D, α i + ∑ i : D, ∑ j : S, ξs i j * β i j * xbar i j = ∑ i : D, α i := by
    simp [hcomp_slack]
  refine ⟨fun i j ↦ ⟨hα_nonneg i, hβ_nonneg i j, hdual i j⟩, hcut, hrhs_at_xbar, ?_⟩
  intro hunit
  have hrow_ex : ∀ i : D, ∃ ωi : S → ℝ,
      (∀ j, ωi j = 0 ∨ ωi j = 1) ∧
      (∑ j : S, ωi j ≤ 1) ∧
      (∀ j, ωi j ≤ ξs i j * xbar i j) ∧
      (∑ j : S, u i j * ωi j = α i) := by
    intro i
    let A : Finset S := Finset.univ.filter (fun j ↦ 0 < ξs i j * xbar i j)
    by_cases hA : A.Nonempty
    · obtain ⟨jstar, hjstar, hjmax⟩ := A.exists_max_image (u i) hA
      have hjstar_pos : 0 < ξs i jstar * xbar i jstar := (Finset.mem_filter.mp hjstar).2
      have hα_eq : α i = u i jstar := by
        refine le_antisymm ?_ ?_
        · rw [fold_max_le_iff]
          refine ⟨hu i jstar, fun j _ ↦ ?_⟩
          by_cases hj : 0 < ξs i j * xbar i j
          · simp only [hj, ite_true]
            exact hjmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          · simp only [hj, ite_false]
            exact hu i jstar
        · have hmem := le_fold_max_of_mem Finset.univ
            (fun k ↦ if 0 < ξs i k * xbar i k then u i k else 0) (Finset.mem_univ jstar)
          simpa [hjstar_pos] using hmem
      refine ⟨fun j ↦ if j = jstar then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs <;> simp
      · simp
      · intro j
        dsimp only
        split_ifs with hjj
        · rw [hjj]
          exact hunit i jstar hjstar_pos
        · exact mul_nonneg (hξ i j) (hx i j)
      · simp [hα_eq]
    · have hα0 : α i = 0 := by
        refine le_antisymm ?_ (hα_nonneg i)
        rw [fold_max_le_iff]
        refine ⟨le_rfl, fun j _ ↦ ?_⟩
        have hnot : ¬ 0 < ξs i j * xbar i j := fun hpos ↦
          hA ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩
        simp [hnot]
      refine ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by simp,
        fun j ↦ mul_nonneg (hξ i j) (hx i j), by simp [hα0]⟩
  choose ωs hω_bin hω_row hω_cap hω_val using hrow_ex
  refine ⟨ωs, hω_bin, hω_row, hω_cap, ?_⟩
  simp_rw [hω_val]

/-- Objective of the nearby-priority policy `[NPP]` (Section EC.2.3, `(EC.2.1)`):
`∑_{i, j} (M^D - d_{ij}) x_{ij}`. -/
def objNPP [Fintype D] [Fintype S] (MD : ℝ) (d x : D → S → ℝ) : ℝ :=
  ∑ i : D, ∑ j : S, (MD - d i j) * x i j

lemma objNPP_def [Fintype D] [Fintype S] (MD : ℝ) (d x : D → S → ℝ) :
    objNPP MD d x = ∑ i : D, ∑ j : S, (MD - d i j) * x i j := rfl

/-- Optimality predicate for `[NPP]`. -/
def IsOptimalNPP [Fintype D] [Fintype S] (θ : ℕ) (MD : ℝ) (d x : D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objNPP MD d x' ≤ objNPP MD d x

lemma isOptimalNPP_def [Fintype D] [Fintype S] (θ : ℕ) (MD : ℝ) (d x : D → S → ℝ) :
    IsOptimalNPP θ MD d x =
      (IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objNPP MD d x' ≤ objNPP MD d x) := rfl

@[simp]
lemma isOptimalNPP_iff [Fintype D] [Fintype S] {θ : ℕ} {MD : ℝ} {d x : D → S → ℝ} :
    IsOptimalNPP θ MD d x ↔
      IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objNPP MD d x' ≤ objNPP MD d x := .rfl

end SAAAndNPP

end Papers.arxiv_2510_19122
