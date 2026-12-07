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

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExactFormulations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section EC.1.2 `[R-SP2]` Projection Analysis, Counterexamples, and Repaired Proofs

Formal analysis of the intermediate `[R-SP2]` formulation in Section EC.1.2 ("Proof of
Corollary 1", equations `(EC.1.3a)`–`(EC.1.3i)`) of Liu, Liu, and Qi (`arXiv:2510.19122v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the projection paragraph concluding Section EC.1.2, it is asserted that any feasible `y` of
`[R-SP-LP]` extends to `[R-SP2]` via `z i j r = ∑ k ≤ r, y i j k`,
`t i r = min (∑ j r', y i j r') (r + 1)`, and `v i r = 1(r + 1 ≤ ∑ j r', y i j r')`, so that
`[R-SP-LP]` and `[R-SP2]` share the same projection onto `y`-space and the same set of optimal
`y` solutions. We formalize:
1. Counterexamples showing both the feasible-set projection (`rsp2CounterexampleY`, with explicit
   violations of `(2f)` and `(EC.1.3h)` by the canonical lift) and the optimal-`y` claim at
   `p₀ = 1` (`rsp2OptimalCounterexampleY`) fail without left-alignment.
2. Exact projection characterization (`IsLeftAlignedRSPLP`): binary `[R-SP-LP]` solutions extend to
   `[R-SP2]` iff left-aligned, and optimal binary `[R-SP-LP]` solutions are automatically
   left-aligned when `0 < p₀ < 1` and `∀ i j, 0 < u i j`.
3. Intact Corollary 1 (`isOptimalSP_iff_exists_isOptimalRSP2` and objective equality with
   `[R-SP-LP]`).
-/

@[expose] public section

namespace Papers.arxiv_2510_19122

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory

/-! ### Formulation of `[R-SP2]` (Section EC.1.2, equations `(EC.1.3a)`–`(EC.1.3i)`) -/

section RSP2Formulation

variable {D S : Type*}

/-- Feasibility predicate for the intermediate MILP `[R-SP2]` in Section EC.1.2 (equations
`(EC.1.3b)`–`(EC.1.3i)`, together with `(2c)`, `(2d)`, `(2f)`, and `(EC.1.2a)`–`(EC.1.2b)`). -/
def IsFeasibleRSP2 [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (y z : D → S → Fin θ → ℝ) (t v : D → Fin θ → ℝ) : Prop :=
  (∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
    (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
    (∀ i r, ∑ j : S, z i j r = t i r) ∧
    (∀ i j (r : Fin θ), ∀ hr : 1 ≤ r.1, z i j r - z i j ⟨r.1 - 1, by omega⟩ = y i j r) ∧
    (∀ i j (h0 : 0 < θ), z i j ⟨0, h0⟩ = y i j ⟨0, h0⟩) ∧
    (∀ j, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
    (∀ i r, ∑ j : S, y i j r ≤ 1) ∧
    (∀ i, ∑ j : S, ∑ r : Fin θ, y i j r ≤ (θ : ℝ)) ∧
    (∀ i j r, z i j r ≤ ∑ r' : Fin θ, y i j r') ∧
    (∀ i r, (∑ j : S, ∑ r' : Fin θ, y i j r') - (θ : ℝ) * v i r ≤ t i r) ∧
    (∀ i j r, u i j * y i j r ≤ u i j + M1 i * (1 - z i j r)) ∧
    (∀ i j r, u i j * y i j r ≤ M1 i * v i r) ∧
    (∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
    (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
    (∀ i r, v i r = 0 ∨ v i r = 1) ∧
    (∀ i r, ∃ k : ℕ, t i r = k)

lemma isFeasibleRSP2_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (y z : D → S → Fin θ → ℝ) (t v : D → Fin θ → ℝ) :
    IsFeasibleRSP2 θ u M1 y z t v =
      ((∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
        (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
        (∀ i r, ∑ j : S, z i j r = t i r) ∧
        (∀ i j (r : Fin θ), ∀ hr : 1 ≤ r.1, z i j r - z i j ⟨r.1 - 1, by omega⟩ = y i j r) ∧
        (∀ i j (h0 : 0 < θ), z i j ⟨0, h0⟩ = y i j ⟨0, h0⟩) ∧
        (∀ j, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i r, ∑ j : S, y i j r ≤ 1) ∧
        (∀ i, ∑ j : S, ∑ r : Fin θ, y i j r ≤ (θ : ℝ)) ∧
        (∀ i j r, z i j r ≤ ∑ r' : Fin θ, y i j r') ∧
        (∀ i r, (∑ j : S, ∑ r' : Fin θ, y i j r') - (θ : ℝ) * v i r ≤ t i r) ∧
        (∀ i j r, u i j * y i j r ≤ u i j + M1 i * (1 - z i j r)) ∧
        (∀ i j r, u i j * y i j r ≤ M1 i * v i r) ∧
        (∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
        (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
        (∀ i r, v i r = 0 ∨ v i r = 1) ∧
        (∀ i r, ∃ k : ℕ, t i r = k)) := rfl

@[simp]
lemma isFeasibleRSP2_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {M1 : D → ℝ}
    {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ} :
    IsFeasibleRSP2 θ u M1 y z t v ↔
      (∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
        (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
        (∀ i r, ∑ j : S, z i j r = t i r) ∧
        (∀ i j (r : Fin θ), ∀ hr : 1 ≤ r.1, z i j r - z i j ⟨r.1 - 1, by omega⟩ = y i j r) ∧
        (∀ i j (h0 : 0 < θ), z i j ⟨0, h0⟩ = y i j ⟨0, h0⟩) ∧
        (∀ j, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i r, ∑ j : S, y i j r ≤ 1) ∧
        (∀ i, ∑ j : S, ∑ r : Fin θ, y i j r ≤ (θ : ℝ)) ∧
        (∀ i j r, z i j r ≤ ∑ r' : Fin θ, y i j r') ∧
        (∀ i r, (∑ j : S, ∑ r' : Fin θ, y i j r') - (θ : ℝ) * v i r ≤ t i r) ∧
        (∀ i j r, u i j * y i j r ≤ u i j + M1 i * (1 - z i j r)) ∧
        (∀ i j r, u i j * y i j r ≤ M1 i * v i r) ∧
        (∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
        (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
        (∀ i r, v i r = 0 ∨ v i r = 1) ∧
        (∀ i r, ∃ k : ℕ, t i r = k) := .rfl

/-- Objective function of `[R-SP2]` (Section EC.1.2, equation `(EC.1.3a)`). -/
def objRSP2 [Fintype D] [Fintype S] {θ : ℕ} (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) : ℝ :=
  ∑ i : D, ∑ j : S, ∑ r : Fin θ, rankProb p₀ r.1 * u i j * y i j r

lemma objRSP2_def [Fintype D] [Fintype S] {θ : ℕ} (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) :
    objRSP2 u p₀ y = ∑ i : D, ∑ j : S, ∑ r : Fin θ, rankProb p₀ r.1 * u i j * y i j r := rfl

@[simp]
lemma objRSP2_eq_objRSPLP [Fintype D] [Fintype S] {θ : ℕ} (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) :
    objRSP2 u p₀ y = objRSPLP u p₀ y := rfl

/-- Optimality predicate for `[R-SP2]`. -/
def IsOptimalRSP2 [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : ℝ) (y z : D → S → Fin θ → ℝ) (t v : D → Fin θ → ℝ) : Prop :=
  IsFeasibleRSP2 θ u M1 y z t v ∧
    ∀ y' z' t' v', IsFeasibleRSP2 θ u M1 y' z' t' v' → objRSP2 u p₀ y' ≤ objRSP2 u p₀ y

lemma isOptimalRSP2_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : ℝ) (y z : D → S → Fin θ → ℝ) (t v : D → Fin θ → ℝ) :
    IsOptimalRSP2 θ u M1 p₀ y z t v =
      (IsFeasibleRSP2 θ u M1 y z t v ∧
        ∀ y' z' t' v', IsFeasibleRSP2 θ u M1 y' z' t' v' →
          objRSP2 u p₀ y' ≤ objRSP2 u p₀ y) := rfl

@[simp]
lemma isOptimalRSP2_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {M1 : D → ℝ}
    {p₀ : ℝ} {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ} :
    IsOptimalRSP2 θ u M1 p₀ y z t v ↔
      IsFeasibleRSP2 θ u M1 y z t v ∧
        ∀ y' z' t' v', IsFeasibleRSP2 θ u M1 y' z' t' v' →
          objRSP2 u p₀ y' ≤ objRSP2 u p₀ y := .rfl

/-- Every `[R-SP2]`-feasible tuple projects to a binary `[R-SP-LP]`-feasible assignment. -/
theorem IsFeasibleRSP2.to_isFeasibleRSPLPInt [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {M1 : D → ℝ} {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ}
    (h : IsFeasibleRSP2 θ u M1 y z t v) :
    IsFeasibleRSPLPInt θ y :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Every `[R-SP2]`-feasible tuple projects to an `[R-SP-LP]`-feasible assignment. -/
theorem IsFeasibleRSP2.to_isFeasibleRSPLP [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {M1 : D → ℝ} {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ}
    (h : IsFeasibleRSP2 θ u M1 y z t v) :
    IsFeasibleRSPLP θ y :=
  h.to_isFeasibleRSPLPInt.to_isFeasibleRSPLP

/-- Canonical cumulative variable `z̄ i j r = ∑ k ≤ r, y i j k` from Section EC.1.2. -/
def canonicalLiftZ {θ : ℕ} (y : D → S → Fin θ → ℝ) : D → S → Fin θ → ℝ :=
  fun i j r ↦ ∑ k ∈ Finset.Iic r, y i j k

lemma canonicalLiftZ_def {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    canonicalLiftZ y = fun i j r ↦ ∑ k ∈ Finset.Iic r, y i j k := rfl

@[simp]
lemma canonicalLiftZ_apply {θ : ℕ} (y : D → S → Fin θ → ℝ) (i : D) (j : S) (r : Fin θ) :
    canonicalLiftZ y i j r = ∑ k ∈ Finset.Iic r, y i j k := rfl

/-- Canonical count variable `t̄ i r = min (∑ j r', y i j r') (r + 1)` from Section EC.1.2. -/
noncomputable def canonicalLiftT [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    D → Fin θ → ℝ :=
  fun i r ↦ min (∑ j : S, ∑ r' : Fin θ, y i j r') (r.1 + 1 : ℝ)

lemma canonicalLiftT_def [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    canonicalLiftT y = fun i r ↦ min (∑ j : S, ∑ r' : Fin θ, y i j r') (r.1 + 1 : ℝ) := rfl

@[simp]
lemma canonicalLiftT_apply [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) (i : D) (r : Fin θ) :
    canonicalLiftT y i r = min (∑ j : S, ∑ r' : Fin θ, y i j r') (r.1 + 1 : ℝ) := rfl

/-- Canonical indicator `v̄ i r = 1(r + 1 ≤ ∑ j r', y i j r')` from Section EC.1.2. -/
noncomputable def canonicalLiftV [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    D → Fin θ → ℝ := by
  classical
  exact fun i r ↦ if (r.1 + 1 : ℝ) ≤ ∑ j : S, ∑ r' : Fin θ, y i j r' then 1 else 0

lemma canonicalLiftV_def [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    canonicalLiftV y =
      fun i r ↦ @ite ℝ ((r.1 + 1 : ℝ) ≤ ∑ j : S, ∑ r' : Fin θ, y i j r')
        (Classical.propDecidable _) 1 0 := rfl

lemma canonicalLiftV_of_le [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ} {i : D} {r : Fin θ}
    (h : (r.1 + 1 : ℝ) ≤ ∑ j : S, ∑ r' : Fin θ, y i j r') :
    canonicalLiftV y i r = 1 := by
  dsimp only [canonicalLiftV]
  split_ifs
  rfl

lemma canonicalLiftV_of_lt [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ} {i : D} {r : Fin θ}
    (h : ∑ j : S, ∑ r' : Fin θ, y i j r' < (r.1 + 1 : ℝ)) :
    canonicalLiftV y i r = 0 := by
  dsimp only [canonicalLiftV]
  split_ifs with hle
  · exfalso; linarith
  · rfl

end RSP2Formulation

/-! ### Counterexamples to the `[R-SP2]` projection claim (Section EC.1.2) -/

section Counterexamples

/-- Binary `[R-SP-LP]`-feasible assignment placing a single supply at rank `1` (`r = 2` in
1-based indexing) while leaving rank `0` (`r = 1`) empty. -/
def rsp2CounterexampleY : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ j r ↦ if j = 0 ∧ r = 1 then 1 else 0

lemma rsp2CounterexampleY_def :
    rsp2CounterexampleY = fun _ j r ↦ if j = 0 ∧ r = 1 then 1 else 0 := rfl

@[simp]
lemma rsp2CounterexampleY_apply (i : Fin 1) (j r : Fin 2) :
    rsp2CounterexampleY i j r = if j = 0 ∧ r = 1 then 1 else 0 := rfl

/-- `rsp2CounterexampleY` is binary feasible for `[R-SP-LP]`. -/
theorem rsp2CounterexampleY_isFeasibleRSPLPInt : IsFeasibleRSPLPInt 2 rsp2CounterexampleY := by
  refine ⟨fun _ j r ↦ ?_, ?_, ?_⟩
  · dsimp only [rsp2CounterexampleY]; split_ifs <;> simp
  · rw [Fin.forall_fin_two]
    constructor <;> · simp
  · rw [Fin.forall_fin_one, Fin.forall_fin_two]
    constructor <;> · simp

/-- `rsp2CounterexampleY` is feasible for `[R-SP-LP]`. -/
theorem rsp2CounterexampleY_isFeasibleRSPLP : IsFeasibleRSPLP 2 rsp2CounterexampleY :=
  rsp2CounterexampleY_isFeasibleRSPLPInt.to_isFeasibleRSPLP

/-- `rsp2CounterexampleY` admits no feasible `[R-SP2]` extension `(z, t, v)` for any `u, M1`. -/
theorem not_exists_isFeasibleRSP2_rsp2CounterexampleY
    (u : Fin 1 → Fin 2 → ℝ) (M1 : Fin 1 → ℝ) :
    ¬ ∃ z t v, IsFeasibleRSP2 2 u M1 rsp2CounterexampleY z t v := by
  rintro ⟨z, t, v, hfeas⟩
  rcases isFeasibleRSP2_iff.mp hfeas with
    ⟨-, hr5, hr7, -, hlin2, -, -, -, -, h1258, -, -, -, -, hv_bin, -⟩
  have hz0 : z 0 0 0 = 0 := by simpa [rsp2CounterexampleY] using hlin2 0 0 (by omega)
  have hz1 : z 0 1 0 = 0 := by simpa [rsp2CounterexampleY] using hlin2 0 1 (by omega)
  have ht0 : t 0 0 = 0 := by
    have hsum := hr7 0 0
    rw [Fin.sum_univ_two, hz0, hz1, add_zero] at hsum
    exact hsum.symm
  have hsumy : ∑ j : Fin 2, ∑ r' : Fin 2, rsp2CounterexampleY 0 j r' = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [rsp2CounterexampleY]
  have h1258_0 := h1258 0 0
  rw [hsumy, ht0] at h1258_0
  have hr5_0 := hr5 0 0
  rw [ht0] at hr5_0
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat] at hr5_0 h1258_0
  rcases hv_bin 0 0 with hv0 | hv1 <;> linarith

/-- Explicit check on `rsp2CounterexampleY` with `u ≡ 1` and `M1 ≡ 1` that the proposed lift
from Section EC.1.2 violates both `(2f)` at `r = 0` and `(EC.1.3h)` at `r = 1`. -/
theorem canonicalLift_violates_rsp2 :
    let u : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let M1 : Fin 1 → ℝ := fun _ ↦ 1
    let zbar := canonicalLiftZ rsp2CounterexampleY
    let tbar := canonicalLiftT rsp2CounterexampleY
    let vbar := canonicalLiftV rsp2CounterexampleY
    (∑ j : Fin 2, zbar 0 j 0 ≠ tbar 0 0) ∧
      ¬ (u 0 0 * rsp2CounterexampleY 0 0 1 ≤ M1 0 * vbar 0 1) ∧
      ¬ IsFeasibleRSP2 2 u M1 rsp2CounterexampleY zbar tbar vbar := by
  intro u M1 zbar tbar vbar
  have hsumy : ∑ j : Fin 2, ∑ r' : Fin 2, rsp2CounterexampleY 0 j r' = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [rsp2CounterexampleY]
  have hzsum0 : ∑ j : Fin 2, zbar 0 j 0 = 0 := by simp [zbar, Fin.sum_univ_two]
  have ht0 : tbar 0 0 = 1 := by dsimp only [tbar]; rw [canonicalLiftT_apply, hsumy]; norm_num
  have hv1 : vbar 0 1 = 0 := canonicalLiftV_of_lt (by rw [hsumy]; norm_num)
  refine ⟨by rw [hzsum0, ht0]; norm_num, ?_, ?_⟩
  · simp [u, M1, hv1]
  · intro hfeas
    exact not_exists_isFeasibleRSP2_rsp2CounterexampleY u M1 ⟨zbar, tbar, vbar, hfeas⟩

/-- Optimal-`y` set counterexample (`θ = 3`, `p₀ = 1`): assigns `(0, 0, 0) ↦ 1` and `(0, 1, 2) ↦ 1`,
leaving rank `1` empty. -/
def rsp2OptimalCounterexampleY : Fin 1 → Fin 2 → Fin 3 → ℝ :=
  fun _ j r ↦ if (j = 0 ∧ r = 0) ∨ (j = 1 ∧ r = 2) then 1 else 0

lemma rsp2OptimalCounterexampleY_def :
    rsp2OptimalCounterexampleY =
      fun _ j r ↦ if (j = 0 ∧ r = 0) ∨ (j = 1 ∧ r = 2) then 1 else 0 := rfl

@[simp]
lemma rsp2OptimalCounterexampleY_apply (i : Fin 1) (j : Fin 2) (r : Fin 3) :
    rsp2OptimalCounterexampleY i j r = if (j = 0 ∧ r = 0) ∨ (j = 1 ∧ r = 2) then 1 else 0 := rfl

/-- `rsp2OptimalCounterexampleY` is binary feasible for `[R-SP-LP]`. -/
theorem rsp2OptimalCounterexampleY_isFeasibleRSPLPInt :
    IsFeasibleRSPLPInt 3 rsp2OptimalCounterexampleY := by
  refine ⟨fun _ j r ↦ ?_, ?_, ?_⟩
  · dsimp only [rsp2OptimalCounterexampleY]; split_ifs <;> simp
  · rw [Fin.forall_fin_two]
    constructor <;> · simp
  · rw [Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩ <;> simp

/-- `rsp2OptimalCounterexampleY` admits no feasible `[R-SP2]` extension for any `u, M1`. -/
theorem not_exists_isFeasibleRSP2_rsp2OptimalCounterexampleY
    (u : Fin 1 → Fin 2 → ℝ) (M1 : Fin 1 → ℝ) :
    ¬ ∃ z t v, IsFeasibleRSP2 3 u M1 rsp2OptimalCounterexampleY z t v := by
  rintro ⟨z, t, v, hfeas⟩
  rcases isFeasibleRSP2_iff.mp hfeas with
    ⟨-, hr5, hr7, hlin1, hlin2, -, -, -, -, h1258, -, -, -, -, hv_bin, -⟩
  have hz00 : z 0 0 0 = 1 := by simpa [rsp2OptimalCounterexampleY] using hlin2 0 0 (by omega)
  have hz10 : z 0 1 0 = 0 := by simpa [rsp2OptimalCounterexampleY] using hlin2 0 1 (by omega)
  have hpred : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
  have hz01 : z 0 0 1 = 1 := by
    have h := hlin1 0 0 1 (by omega)
    rw [hpred, hz00] at h
    have hy0 : rsp2OptimalCounterexampleY 0 0 1 = 0 := by simp
    linarith
  have hz11 : z 0 1 1 = 0 := by
    have h := hlin1 0 1 1 (by omega)
    rw [hpred, hz10] at h
    have hy0 : rsp2OptimalCounterexampleY 0 1 1 = 0 := by simp
    linarith
  have ht1 : t 0 1 = 1 := by
    have hsum := hr7 0 1
    rw [Fin.sum_univ_two, hz01, hz11, add_zero] at hsum
    exact hsum.symm
  have hsumy : ∑ j : Fin 2, ∑ r' : Fin 3, rsp2OptimalCounterexampleY 0 j r' = 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [rsp2OptimalCounterexampleY]
  have h1258_1 := h1258 0 1
  rw [hsumy, ht1] at h1258_1
  have hr5_1 := hr5 0 1
  rw [ht1] at hr5_1
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hr5_1 h1258_1
  rcases hv_bin 0 1 with hv0 | hv1 <;> linarith

/-- At `p₀ = 1` and `u ≡ 1`, `rsp2OptimalCounterexampleY` is optimal for both `[R-SP-LP]` and its
binary restriction, yet admits no feasible `[R-SP2]` extension. -/
theorem rsp2OptimalCounterexampleY_isOptimalRSPLP :
    let u : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let M1 : Fin 1 → ℝ := fun _ ↦ 1
    IsOptimalRSPLP 3 u 1 rsp2OptimalCounterexampleY ∧
      IsOptimalRSPLPInt 3 u 1 rsp2OptimalCounterexampleY ∧
      ∀ z t v, ¬ IsFeasibleRSP2 3 u M1 rsp2OptimalCounterexampleY z t v := by
  intro u M1
  have hobj_val : objRSPLP u 1 rsp2OptimalCounterexampleY = 1 := by
    simp [objRSPLP_def, u, Fin.sum_univ_three]
  have hobj_le : ∀ y', IsFeasibleRSPLP 3 y' → objRSPLP u 1 y' ≤ 1 := fun y' hy' ↦ by
    have hsum : objRSPLP u 1 y' = ∑ j : Fin 2, y' 0 j 0 := by
      simp [objRSPLP_def, u, Fin.sum_univ_three]
    rw [hsum]
    exact hy'.2.2 0 0
  exact ⟨⟨rsp2OptimalCounterexampleY_isFeasibleRSPLPInt.to_isFeasibleRSPLP,
      fun y' hy' ↦ (hobj_le y' hy').trans hobj_val.ge⟩,
    ⟨rsp2OptimalCounterexampleY_isFeasibleRSPLPInt,
      fun y' hy' ↦ (hobj_le y' hy'.to_isFeasibleRSPLP).trans hobj_val.ge⟩,
    fun z t v hfeas ↦ not_exists_isFeasibleRSP2_rsp2OptimalCounterexampleY u M1 ⟨z, t, v, hfeas⟩⟩

end Counterexamples

/-! ### Left-aligned rank assignments and repaired `[R-SP2]` projection theorems -/

section RepairedProjection

variable {D S Ω : Type*}

/-- Left-alignment condition for `[R-SP-LP]` rank assignments: for every demand `i`, the rank
occupancy `r ↦ ∑ j, y i j r` is nonincreasing in `r` (no empty rank precedes an occupied rank). -/
def IsLeftAlignedRSPLP [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) : Prop :=
  ∀ i (r₁ r₂ : Fin θ), r₁ ≤ r₂ → ∑ j : S, y i j r₂ ≤ ∑ j : S, y i j r₁

lemma isLeftAlignedRSPLP_def [Fintype S] {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    IsLeftAlignedRSPLP y =
      ∀ i (r₁ r₂ : Fin θ), r₁ ≤ r₂ → ∑ j : S, y i j r₂ ≤ ∑ j : S, y i j r₁ := rfl

@[simp]
lemma isLeftAlignedRSPLP_iff [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ} :
    IsLeftAlignedRSPLP y ↔
      ∀ i (r₁ r₂ : Fin θ), r₁ ≤ r₂ → ∑ j : S, y i j r₂ ≤ ∑ j : S, y i j r₁ := .rfl

/-- For a binary `[R-SP-LP]` assignment, each demand-rank row sum is `0` or `1`. -/
private lemma row_sum_eq_zero_or_one [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLPInt θ y) (i : D) (r : Fin θ) :
    ∑ j : S, y i j r = 0 ∨ ∑ j : S, y i j r = 1 := by
  classical
  let A : Finset S := Finset.univ.filter (fun j : S ↦ y i j r = 1)
  have hsum : ∑ j : S, y i j r = (A.card : ℝ) := by
    have hite : ∑ j : S, y i j r = ∑ j : S, if y i j r = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rcases hy.1 i j r with h | h <;> simp [h]
    rw [hite, Finset.sum_boole]
  have hle : A.card ≤ 1 := by exact_mod_cast (hsum ▸ hy.2.2 i r : (A.card : ℝ) ≤ 1)
  rw [hsum]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- Total row sum equals the cardinality of active ranks for binary `[R-SP-LP]` assignments. -/
private lemma sum_row_eq_card_filter [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLPInt θ y) (i : D) :
    ∑ r : Fin θ, ∑ j : S, y i j r =
      ((@Finset.card (Fin θ) (@Finset.filter (Fin θ) (fun r ↦ ∑ j : S, y i j r = 1)
        (Classical.decPred _) Finset.univ)) : ℝ) := by
  classical
  let T : Finset (Fin θ) := Finset.univ.filter (fun r ↦ ∑ j : S, y i j r = 1)
  have hite : ∑ r : Fin θ, ∑ j : S, y i j r = ∑ r : Fin θ, if r ∈ T then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      rcases row_sum_eq_zero_or_one hy i r with h0 | h1
      · have hn : r ∉ T := by simp [T, h0]
        simp [h0, hn]
      · have hm : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩
        simp [h1, hm]
  rw [hite, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Under binary `[R-SP-LP]` feasibility and left-alignment, `∑ j, y i j r = 1` iff `r.1 < K i`,
where `K i` is the number of occupied ranks for demand `i`. -/
private lemma row_sum_eq_one_iff_lt [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLPInt θ y) (hleft : IsLeftAlignedRSPLP y) (i : D) :
    let K : ℕ :=
      @Finset.card (Fin θ) (@Finset.filter (Fin θ) (fun r ↦ ∑ j : S, y i j r = 1)
        (Classical.decPred _) Finset.univ)
    (∑ j : S, ∑ r' : Fin θ, y i j r' = (K : ℝ)) ∧
      (∀ r : Fin θ, (∑ j : S, y i j r = 1 ↔ r.1 < K) ∧ (∑ j : S, y i j r = 0 ↔ K ≤ r.1)) := by
  classical
  intro K
  let T : Finset (Fin θ) := Finset.univ.filter (fun r ↦ ∑ j : S, y i j r = 1)
  have hsumK : ∑ j : S, ∑ r' : Fin θ, y i j r' = (K : ℝ) := by
    rw [Finset.sum_comm]
    exact sum_row_eq_card_filter hy i
  refine ⟨hsumK, fun r ↦ ?_⟩
  have hmem_iff : r ∈ T ↔ r.1 < K := by
    constructor
    · intro hr
      have hsub : Finset.Iic r ⊆ T := fun s hs ↦ by
        have hle : ∑ j : S, y i j r ≤ ∑ j : S, y i j s := hleft i s r (Finset.mem_Iic.mp hs)
        rcases row_sum_eq_zero_or_one hy i s with h0 | h1
        · linarith [(Finset.mem_filter.mp hr).2]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩
      have hcard : r.1 + 1 ≤ K := by simpa [Fin.card_Iic] using Finset.card_le_card hsub
      omega
    · intro hrK
      by_contra hr_not
      have hr0 : ∑ j : S, y i j r = 0 :=
        (row_sum_eq_zero_or_one hy i r).resolve_right fun h1 ↦
          hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
      have hsub : T ⊆ Finset.Iio r := fun s hs ↦ by
        rw [Finset.mem_Iio]
        by_contra hrs
        have hle : ∑ j : S, y i j s ≤ ∑ j : S, y i j r := hleft i r s (Fin.not_lt.mp hrs)
        linarith [(Finset.mem_filter.mp hs).2]
      have hcard : K ≤ r.1 := by simpa [Fin.card_Iio] using Finset.card_le_card hsub
      omega
  have h1_iff : ∑ j : S, y i j r = 1 ↔ r.1 < K := by rw [← hmem_iff]; simp [T]
  refine ⟨h1_iff, ⟨fun h0 ↦ ?_, fun hK ↦ (row_sum_eq_zero_or_one hy i r).resolve_right fun h1 ↦
      (Nat.not_le_of_gt (h1_iff.mp h1)) hK⟩⟩
  by_contra hlt
  linarith [h1_iff.mpr (Nat.lt_of_not_ge hlt)]

/-- Constraints `(EC.1.2a)` and `(EC.1.2b)` uniquely force `z = canonicalLiftZ y`. -/
private lemma eq_canonicalLiftZ_of_isFeasibleRSP2 [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ}
    (h : IsFeasibleRSP2 θ u M1 y z t v) :
    z = canonicalLiftZ y := by
  rcases isFeasibleRSP2_iff.mp h with ⟨-, -, -, hlin1, hlin2, -⟩
  ext i j r
  rcases r with ⟨n, hn⟩
  induction n with
  | zero =>
    have hIic : Finset.Iic (⟨0, hn⟩ : Fin θ) = {⟨0, hn⟩} := by
      ext k; simp [Fin.le_def, Fin.ext_iff]
    rw [canonicalLiftZ_apply, hIic, Finset.sum_singleton]
    exact hlin2 i j hn
  | succ m ih =>
    have hm : m < θ := Nat.lt_of_succ_lt hn
    have hdiff := hlin1 i j ⟨m + 1, hn⟩ (Nat.succ_pos m)
    have hpred : (⟨m + 1 - 1, by omega⟩ : Fin θ) = ⟨m, hm⟩ := by ext; simp
    rw [hpred] at hdiff
    have hIic :
        Finset.Iic (⟨m + 1, hn⟩ : Fin θ) = insert ⟨m + 1, hn⟩ (Finset.Iic ⟨m, hm⟩) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
    have hnot : (⟨m + 1, hn⟩ : Fin θ) ∉ Finset.Iic (⟨m, hm⟩ : Fin θ) := by simp [Fin.le_def]
    rw [canonicalLiftZ_apply, hIic, Finset.sum_insert hnot, ← canonicalLiftZ_apply, ← ih hm]
    linarith

/-- Every `[R-SP2]`-feasible rank assignment `y` is automatically left-aligned. -/
theorem IsFeasibleRSP2.to_isLeftAlignedRSPLP [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} {y z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ}
    (h : IsFeasibleRSP2 θ u M1 y z t v) :
    IsLeftAlignedRSPLP y := by
  have hz : z = canonicalLiftZ y := eq_canonicalLiftZ_of_isFeasibleRSP2 h
  have hy_int : IsFeasibleRSPLPInt θ y := h.to_isFeasibleRSPLPInt
  rcases isFeasibleRSP2_iff.mp h with ⟨-, hr5, hr7, -, -, -, -, -, -, h1258, -, -, -, -, hv_bin, -⟩
  intro i r₁ r₂ hle
  have hrow_nn : ∀ r : Fin θ, 0 ≤ ∑ j : S, y i j r := fun r ↦
    Finset.sum_nonneg fun j _ ↦ hy_int.to_isFeasibleRSPLP.nonneg i j r
  classical
  let T : Finset (Fin θ) := Finset.univ.filter (fun r ↦ ∑ j : S, y i j r = 1)
  let K : ℝ := (T.card : ℝ)
  have hK_eq : ∑ r : Fin θ, ∑ j : S, y i j r = K := sum_row_eq_card_filter hy_int i
  have hK_le : T.card ≤ θ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin θ)
  by_cases hk0 : T.card = 0
  · have hK0 : ∑ r : Fin θ, ∑ j : S, y i j r = 0 := by rw [hK_eq]; simp [K, hk0]
    have hz_row : ∀ r : Fin θ, ∑ j : S, y i j r = 0 := fun r ↦ le_antisymm
      ((Finset.single_le_sum (fun r' _ ↦ hrow_nn r') (Finset.mem_univ r)).trans_eq hK0)
      (hrow_nn r)
    rw [hz_row r₂, hz_row r₁]
  · let r₀ : Fin θ := ⟨T.card - 1, by omega⟩
    have hr₀_val : (r₀.1 + 1 : ℝ) = K := by dsimp [r₀, K]; norm_cast; omega
    have ht_eq : t i r₀ = ∑ r ∈ Finset.Iic r₀, ∑ j : S, y i j r := by
      rw [← hr7 i r₀, hz]; simp_rw [canonicalLiftZ_apply]; exact Finset.sum_comm
    have ht_le : t i r₀ ≤ K := by
      rw [ht_eq, ← hK_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ hrow_nn r
    have ht_ge : K ≤ t i r₀ := by
      rcases hv_bin i r₀ with hv0 | hv1
      · have h1 := h1258 i r₀; rw [Finset.sum_comm, hK_eq, hv0] at h1; linarith
      · have h1 := hr5 i r₀; rw [hv1, hr₀_val] at h1; linarith
    have hsum_Iic : ∑ r ∈ Finset.Iic r₀, ∑ j : S, y i j r = K :=
      ht_eq.symm.trans (le_antisymm ht_le ht_ge)
    have hafter : ∀ r : Fin θ, r₀ < r → ∑ j : S, y i j r = 0 := fun r hr ↦ by
      have hsplit : ∑ r' : Fin θ, ∑ j : S, y i j r' =
          ∑ r' ∈ Finset.Iic r₀, ∑ j : S, y i j r' +
            ∑ r' ∈ Finset.univ \ Finset.Iic r₀, ∑ j : S, y i j r' := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; exact (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
      have hrest0 : ∑ r' ∈ Finset.univ \ Finset.Iic r₀, ∑ j : S, y i j r' = 0 := by linarith
      have hr_mem : r ∈ Finset.univ \ Finset.Iic r₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [Finset.mem_Iic, not_le.mpr hr]⟩
      exact le_antisymm ((Finset.single_le_sum (fun r' _ ↦ hrow_nn r') hr_mem).trans_eq hrest0)
        (hrow_nn r)
    have hbefore : ∀ r : Fin θ, r ≤ r₀ → ∑ j : S, y i j r = 1 := fun r hr ↦ by
      by_contra hne
      have h0 : ∑ j : S, y i j r = 0 := (row_sum_eq_zero_or_one hy_int i r).resolve_right hne
      have hsplit : ∑ r' ∈ Finset.Iic r₀, ∑ j : S, y i j r' =
          ∑ r' ∈ (Finset.Iic r₀).erase r, ∑ j : S, y i j r' := by
        have hadd := Finset.add_sum_erase (Finset.Iic r₀) (fun r' ↦ ∑ j : S, y i j r')
          (Finset.mem_Iic.mpr hr)
        linarith [hadd]
      have hle_sum : ∑ r' ∈ Finset.Iic r₀, ∑ j : S, y i j r' ≤
          (((Finset.Iic r₀).erase r).card : ℝ) := by
        rw [hsplit]
        exact (Finset.sum_le_sum fun r' _ ↦ hy_int.2.2 i r').trans_eq (by simp)
      have hcard_lt : (((Finset.Iic r₀).erase r).card : ℝ) < K := by
        rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr hr), Fin.card_Iic, ← hr₀_val]
        norm_cast; omega
      linarith
    rcases le_or_gt r₂ r₀ with hr2 | hr2
    · rw [hbefore r₁ (hle.trans hr2), hbefore r₂ hr2]
    · rw [hafter r₂ hr2]; exact hrow_nn r₁

/-- Constructive repaired lift theorem: if `y` is binary `[R-SP-LP]`-feasible and left-aligned,
and `0 ≤ u i j ≤ M1 i`, then the exact canonical lift `(z̄, t̄, v̄)` from Section EC.1.2 is
feasible in `[R-SP2]` and preserves the objective (`objRSP2 = objRSPLP`). -/
theorem canonicalLift_isFeasibleRSP2_of_isLeftAligned [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLPInt θ y) (hleft : IsLeftAlignedRSPLP y)
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i) (p₀ : ℝ) :
    IsFeasibleRSP2 θ u M1 y (canonicalLiftZ y) (canonicalLiftT y) (canonicalLiftV y) ∧
      objRSP2 u p₀ y = objRSPLP u p₀ y := by
  classical
  let K (i : D) : ℕ :=
    @Finset.card (Fin θ) (@Finset.filter (Fin θ) (fun r ↦ ∑ j : S, y i j r = 1)
      (Classical.decPred _) Finset.univ)
  have hK_le : ∀ i, K i ≤ θ := fun i ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin θ)
  have hsumK : ∀ i, ∑ j : S, ∑ r' : Fin θ, y i j r' = (K i : ℝ) :=
    fun i ↦ (row_sum_eq_one_iff_lt hy hleft i).1
  have hrow1 : ∀ i (r : Fin θ), ∑ j : S, y i j r = 1 ↔ r.1 < K i :=
    fun i r ↦ ((row_sum_eq_one_iff_lt hy hleft i).2 r).1
  have hrow0 : ∀ i (r : Fin θ), ∑ j : S, y i j r = 0 ↔ K i ≤ r.1 :=
    fun i r ↦ ((row_sum_eq_one_iff_lt hy hleft i).2 r).2
  have ht_eq_min : ∀ i (r : Fin θ),
      canonicalLiftT y i r = ((min (K i) (r.1 + 1) : ℕ) : ℝ) := fun i r ↦ by
    rw [canonicalLiftT_apply, hsumK i]
    rcases le_total (K i) (r.1 + 1) with hkr | hrk
    · rw [min_eq_left hkr, min_eq_left (by exact_mod_cast hkr)]
    · rw [min_eq_right hrk, min_eq_right (by exact_mod_cast hrk)]; push_cast; rfl
  have hz_bin : ∀ i j r, canonicalLiftZ y i j r = 0 ∨ canonicalLiftZ y i j r = 1 :=
    fun i j r ↦ by
      let A : Finset (Fin θ) := (Finset.Iic r).filter (fun k ↦ y i j k = 1)
      have hsum : canonicalLiftZ y i j r = (A.card : ℝ) := by
        have hite :
            ∑ k ∈ Finset.Iic r, y i j k = ∑ k ∈ Finset.Iic r, if y i j k = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by rcases hy.1 i j k with h | h <;> simp [h]
        rw [canonicalLiftZ_apply, hite, Finset.sum_boole]
      have hle1 : (A.card : ℝ) ≤ 1 := by
        rw [← hsum, canonicalLiftZ_apply]
        have h1 : ∑ k ∈ Finset.Iic r, y i j k ≤ ∑ r' : Fin θ, y i j r' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun k _ _ ↦ hy.to_isFeasibleRSPLP.nonneg i j k
        have h2 : ∑ r' : Fin θ, y i j r' ≤ ∑ i' : D, ∑ r' : Fin θ, y i' j r' :=
          Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg
            fun r' _ ↦ hy.to_isFeasibleRSPLP.nonneg i' j r') (Finset.mem_univ i)
        exact h1.trans (h2.trans (hy.2.1 j))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hle1 : A.card ≤ 1) with
        h0 | h1
      · left; rw [hsum, h0]; norm_num
      · right; rw [hsum, h1]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hy.2.1, hy.2.2, hy.to_isFeasibleRSPLP.sum_demand_le, ?_, ?_,
      ?_, ?_, hy.1, hz_bin, ?_, ?_⟩, rfl⟩
  · intro i r; rw [ht_eq_min i r]; exact_mod_cast min_le_right (K i) (r.1 + 1)
  · intro i r; rw [ht_eq_min i r]
    by_cases hr : r.1 + 1 ≤ K i
    · rw [canonicalLiftV_of_le (by rw [hsumK i]; exact_mod_cast hr), min_eq_right hr]
      push_cast; linarith
    · have hk_lt : K i < r.1 + 1 := Nat.lt_of_not_ge hr
      rw [canonicalLiftV_of_lt (by rw [hsumK i]; exact_mod_cast hk_lt), min_eq_left hk_lt.le]
      have hrθ : (r.1 + 1 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast r.2
      linarith [Nat.cast_nonneg (α := ℝ) (K i)]
  · intro i r; rw [ht_eq_min i r]
    have hcomm : ∑ j : S, canonicalLiftZ y i j r = ∑ k ∈ Finset.Iic r, ∑ j : S, y i j k := by
      simp_rw [canonicalLiftZ_apply]; exact Finset.sum_comm
    rw [hcomm]
    let B : Finset (Fin θ) := (Finset.Iic r).filter (fun k ↦ k.1 < K i)
    have hsumB : ∑ k ∈ Finset.Iic r, ∑ j : S, y i j k = (B.card : ℝ) := by
      have hite : ∑ k ∈ Finset.Iic r, ∑ j : S, y i j k =
          ∑ k ∈ Finset.Iic r, if k.1 < K i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k.1 < K i
          · simp [hk, (hrow1 i k).mpr hk]
          · simp [hk, (hrow0 i k).mpr (Nat.le_of_not_lt hk)]
      rw [hite, Finset.sum_boole]
    have hB_card : B.card = min (K i) (r.1 + 1) := by
      have hcard_eq : B.card = Fintype.card (Fin (min (K i) (r.1 + 1))) :=
        Finset.card_bij (fun k hk ↦ ⟨k.1, lt_min (Finset.mem_filter.mp hk).2
            (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1)))⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun s _ ↦ ⟨⟨s.1, lt_of_lt_of_le (lt_of_lt_of_le s.2 (min_le_left _ _)) (hK_le i)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
              (Nat.lt_succ_iff.mp (lt_of_lt_of_le s.2 (min_le_right _ _))),
              lt_of_lt_of_le s.2 (min_le_left _ _)⟩, rfl⟩)
      simpa using hcard_eq
    rw [hsumB, hB_card]
  · intro i j r hr
    have hIic : Finset.Iic r = insert r (Finset.Iic ⟨r.1 - 1, by omega⟩) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
    have hnot : r ∉ Finset.Iic (⟨r.1 - 1, by omega⟩ : Fin θ) := by
      simp [Finset.mem_Iic, Fin.le_def]; omega
    simp only [canonicalLiftZ_apply]; rw [hIic, Finset.sum_insert hnot]; ring
  · intro i j h0
    have hIic : Finset.Iic (⟨0, h0⟩ : Fin θ) = {⟨0, h0⟩} := by
      ext k; simp [Fin.le_def, Fin.ext_iff]
    simp only [canonicalLiftZ_apply]; rw [hIic, Finset.sum_singleton]
  · intro i j r; rw [canonicalLiftZ_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ hy.to_isFeasibleRSPLP.nonneg i j k
  · intro i r; rw [ht_eq_min i r, hsumK i]
    by_cases hr : r.1 + 1 ≤ K i
    · rw [canonicalLiftV_of_le (by rw [hsumK i]; exact_mod_cast hr), min_eq_right hr]
      have hkθ : (K i : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hK_le i
      linarith [Nat.cast_nonneg (α := ℝ) (r.1 + 1)]
    · have hk_lt : K i < r.1 + 1 := Nat.lt_of_not_ge hr
      rw [canonicalLiftV_of_lt (by rw [hsumK i]; exact_mod_cast hk_lt), min_eq_left hk_lt.le]
      linarith
  · intro i j r
    rcases hy.1 i j r with hy0 | hy1
    · have hz_le1 : canonicalLiftZ y i j r ≤ 1 := by
        rcases hz_bin i j r with h0 | h1 <;> linarith
      have hmul : 0 ≤ M1 i * (1 - canonicalLiftZ y i j r) :=
        mul_nonneg ((hu i j).trans (hM i j)) (sub_nonneg.mpr hz_le1)
      rw [hy0, mul_zero]; linarith [hu i j]
    · have hz1 : canonicalLiftZ y i j r = 1 := by
        have h1 : 1 ≤ canonicalLiftZ y i j r := by
          rw [canonicalLiftZ_apply, ← hy1]
          exact Finset.single_le_sum (fun k _ ↦ hy.to_isFeasibleRSPLP.nonneg i j k)
            (Finset.mem_Iic.mpr le_rfl)
        rcases hz_bin i j r with h0 | h1' <;> linarith
      rw [hy1, hz1]; ring_nf; exact le_rfl
  · intro i j r
    rcases hy.1 i j r with hy0 | hy1
    · have hv0 : 0 ≤ canonicalLiftV y i r := by
        dsimp only [canonicalLiftV]; split_ifs <;> norm_num
      rw [hy0, mul_zero]; exact mul_nonneg ((hu i j).trans (hM i j)) hv0
    · have hrow : ∑ j' : S, y i j' r = 1 := le_antisymm (hy.2.2 i r)
        (hy1 ▸ Finset.single_le_sum (fun j' _ ↦ hy.to_isFeasibleRSPLP.nonneg i j' r)
          (Finset.mem_univ j))
      rw [hy1, canonicalLiftV_of_le (by rw [hsumK i]; exact_mod_cast (hrow1 i r).mp hrow),
        mul_one, mul_one]
      exact hM i j
  · intro i r; dsimp only [canonicalLiftV]; split_ifs <;> simp
  · intro i r; exact ⟨min (K i) (r.1 + 1), ht_eq_min i r⟩

/-- Existential form of the repaired projection theorem: every left-aligned binary `[R-SP-LP]`
solution lifts to a feasible `[R-SP2]` tuple with equal objective (`objRSP2 = objRSPLP`). -/
theorem exists_isFeasibleRSP2_of_isLeftAligned [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLPInt θ y) (hleft : IsLeftAlignedRSPLP y)
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i) (p₀ : ℝ) :
    ∃ z t v, IsFeasibleRSP2 θ u M1 y z t v ∧ objRSP2 u p₀ y = objRSPLP u p₀ y :=
  ⟨canonicalLiftZ y, canonicalLiftT y, canonicalLiftV y,
    canonicalLift_isFeasibleRSP2_of_isLeftAligned hy hleft hu hM p₀⟩

/-- Exact characterization of the projection of `[R-SP2]` onto `y`-space: under
`0 ≤ u i j ≤ M1 i`, `y` extends to `[R-SP2]` iff `y` is binary `[R-SP-LP]`-feasible and
left-aligned. -/
theorem exists_isFeasibleRSP2_iff [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {y : D → S → Fin θ → ℝ} :
    (∃ z t v, IsFeasibleRSP2 θ u M1 y z t v) ↔
      IsFeasibleRSPLPInt θ y ∧ IsLeftAlignedRSPLP y :=
  ⟨fun ⟨_, _, _, h⟩ ↦ ⟨h.to_isFeasibleRSPLPInt, h.to_isLeftAlignedRSPLP⟩,
    fun ⟨hy, hleft⟩ ↦
      let ⟨z, t, v, hfeas, _⟩ := exists_isFeasibleRSP2_of_isLeftAligned hy hleft hu hM 0
      ⟨z, t, v, hfeas⟩⟩

/-- When `0 < p₀ < 1`, `rankProb p₀` is strictly decreasing. -/
private lemma rankProb_strictAnti {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    StrictAnti (rankProb p₀) := fun _ _ hr ↦
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hp1) (sub_lt_self 1 hp0) hr) hp0

/-- When `0 < p₀ < 1` and `∀ i j, 0 < u i j`, every optimal binary solution of `[R-SP-LP]`
is automatically left-aligned. -/
theorem isOptimalRSPLPInt_isLeftAligned_of_strict_pos [Fintype D] [Fintype S] {θ : ℕ}
    {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) {u : D → S → ℝ} (hu : ∀ i j, 0 < u i j)
    {y : D → S → Fin θ → ℝ} (hy : IsOptimalRSPLPInt θ u p₀ y) :
    IsLeftAlignedRSPLP y := by
  classical
  by_contra hnot
  dsimp only [IsLeftAlignedRSPLP] at hnot
  push Not at hnot
  obtain ⟨i₀, r₁, r₂, hr_le, hr_lt⟩ := hnot
  have hr_ne : r₁ ≠ r₂ := by rintro rfl; exact lt_irrefl _ hr_lt
  have hr_strict : r₁ < r₂ := lt_of_le_of_ne hr_le hr_ne
  have hrow1_0 : ∑ j : S, y i₀ j r₁ = 0 := by
    rcases row_sum_eq_zero_or_one hy.1 i₀ r₁ with h0 | h1
    · exact h0
    · rcases row_sum_eq_zero_or_one hy.1 i₀ r₂ with h0' | h1' <;> linarith
  have hrow2_1 : ∑ j : S, y i₀ j r₂ = 1 :=
    (row_sum_eq_zero_or_one hy.1 i₀ r₂).resolve_left fun h0 ↦ by linarith
  have hy1_zero : ∀ j : S, y i₀ j r₁ = 0 := fun j ↦ le_antisymm
    ((Finset.single_le_sum (fun j' _ ↦ hy.1.to_isFeasibleRSPLP.nonneg i₀ j' r₁)
      (Finset.mem_univ j)).trans_eq hrow1_0) (hy.1.to_isFeasibleRSPLP.nonneg i₀ j r₁)
  have hex_j : ∃ j₀ : S, y i₀ j₀ r₂ = 1 := by
    by_contra hno; push Not at hno
    have hzero : ∑ j : S, y i₀ j r₂ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (hy.1.1 i₀ j r₂).resolve_right (hno j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j
  let y' : D → S → Fin θ → ℝ := fun i j r ↦
    if i = i₀ ∧ j = j₀ ∧ r = r₁ then 1
    else if i = i₀ ∧ j = j₀ ∧ r = r₂ then 0
    else y i j r
  have hy'_bin : ∀ i j r, y' i j r = 0 ∨ y' i j r = 1 := fun i j r ↦ by
    dsimp only [y']; split_ifs <;> simp [hy.1.1 i j r]
  have hy'_sup : ∀ j : S, ∑ i : D, ∑ r : Fin θ, y' i j r ≤ 1 := fun j ↦ by
    have hsum_eq : ∑ i : D, ∑ r : Fin θ, y' i j r = ∑ i : D, ∑ r : Fin θ, y i j r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = i₀ ∧ j = j₀
      · have hdiff : ∀ r : Fin θ, y' i j r = y i j r + (if r = r₁ then (1 : ℝ) else 0) -
            (if r = r₂ then (1 : ℝ) else 0) := fun r ↦ by
          dsimp only [y']; by_cases h1 : r = r₁
          · simp [hij, h1, hr_ne, hy1_zero j₀]
          · by_cases h2 : r = r₂
            · simp [hij, h2, hj₀]
            · simp [h1, h2]
        simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [y']
        split_ifs with ha hb
        · exact False.elim (hij ⟨ha.1, ha.2.1⟩)
        · exact False.elim (hij ⟨hb.1, hb.2.1⟩)
        · rfl
    rw [hsum_eq]; exact hy.1.2.1 j
  have hy'_dem : ∀ i : D, ∀ r : Fin θ, ∑ j : S, y' i j r ≤ 1 := fun i r ↦ by
    by_cases hir : i = i₀ ∧ r = r₁
    · rcases hir with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by dsimp only [y']; simp [hne, hy1_zero j])
        (fun hm ↦ False.elim (hm (Finset.mem_univ j₀)))]
      dsimp only [y']; simp
    · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hy.1.2.2 i r)
      dsimp only [y']
      split_ifs with ha hb
      · exact False.elim (hir ⟨ha.1, ha.2.2⟩)
      · exact hy.1.to_isFeasibleRSPLP.nonneg i j r
      · exact le_rfl
  have hpt : ∀ (r₀ : Fin θ) (C : ℝ),
      (∑ i : D, ∑ j : S, ∑ r : Fin θ, if i = i₀ ∧ j = j₀ ∧ r = r₀ then C else 0) = C :=
    fun r₀ C ↦ by
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro hr; exact False.elim (hr (Finset.mem_univ _))
      · intro j _ hj; simp [hj]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
      · intro i _ hi; simp [hi]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hobj_diff : objRSPLP u p₀ y' - objRSPLP u p₀ y =
      (rankProb p₀ r₁.1 - rankProb p₀ r₂.1) * u i₀ j₀ := by
    have hterm : ∀ i j r,
        rankProb p₀ r.1 * u i j * y' i j r - rankProb p₀ r.1 * u i j * y i j r =
          (if i = i₀ ∧ j = j₀ ∧ r = r₁ then rankProb p₀ r₁.1 * u i₀ j₀ else 0) -
            (if i = i₀ ∧ j = j₀ ∧ r = r₂ then rankProb p₀ r₂.1 * u i₀ j₀ else 0) :=
      fun i j r ↦ by
        dsimp only [y']
        by_cases ha : i = i₀ ∧ j = j₀ ∧ r = r₁
        · rw [ha.1, ha.2.1, ha.2.2]; simp [hr_ne, hy1_zero j₀]
        · by_cases hb : i = i₀ ∧ j = j₀ ∧ r = r₂
          · rw [hb.1, hb.2.1, hb.2.2]; simp [hr_ne.symm, hj₀]
          · simp [ha, hb]
    simp_rw [objRSPLP_def, ← Finset.sum_sub_distrib, hterm, Finset.sum_sub_distrib]
    rw [hpt r₁ _, hpt r₂ _]; ring
  have hpos : 0 < (rankProb p₀ r₁.1 - rankProb p₀ r₂.1) * u i₀ j₀ :=
    mul_pos (sub_pos.mpr (rankProb_strictAnti hp0 hp1 hr_strict)) (hu i₀ j₀)
  linarith [hy.2 y' ⟨hy'_bin, hy'_sup, hy'_dem⟩]

/-- Any left-aligned binary optimal solution of `[R-SP-LP]` extends via the canonical lift to an
optimal solution of `[R-SP2]`. -/
theorem exists_isOptimalRSP2_of_isOptimalRSPLPInt_of_isLeftAligned [Fintype D] [Fintype S]
    {θ : ℕ} {p₀ : ℝ} {u : D → S → ℝ} {M1 : D → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    (hM : ∀ i j, u i j ≤ M1 i) {y : D → S → Fin θ → ℝ} (hy : IsOptimalRSPLPInt θ u p₀ y)
    (hleft : IsLeftAlignedRSPLP y) :
    ∃ z t v, IsOptimalRSP2 θ u M1 p₀ y z t v := by
  obtain ⟨z, t, v, hfeas, hobj⟩ := exists_isFeasibleRSP2_of_isLeftAligned hy.1 hleft hu hM p₀
  exact ⟨z, t, v, hfeas, fun y' _ _ _ hfeas' ↦
    by simpa [hobj] using hy.2 y' hfeas'.to_isFeasibleRSPLPInt⟩

/-- Under `0 < p₀ < 1` and `0 < u i j ≤ M1 i`, every binary optimal solution of `[R-SP-LP]`
extends via the canonical lift to an optimal solution of `[R-SP2]`. -/
theorem exists_isOptimalRSP2_of_isOptimalRSPLPInt_of_strict_pos [Fintype D] [Fintype S]
    {θ : ℕ} {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 < u i j) (hM : ∀ i j, u i j ≤ M1 i) {y : D → S → Fin θ → ℝ}
    (hy : IsOptimalRSPLPInt θ u p₀ y) :
    ∃ z t v, IsOptimalRSP2 θ u M1 p₀ y z t v :=
  exists_isOptimalRSP2_of_isOptimalRSPLPInt_of_isLeftAligned (fun i j ↦ (hu i j).le) hM hy
    (isOptimalRSPLPInt_isLeftAligned_of_strict_pos hp0 hp1 hu hy)

/-- Helper: descending-utility bijection on a finite supplier subset. -/
private lemma exists_desc_equiv {S : Type*} (f : S → ℝ) (T : Finset S) :
    ∃ ord : Fin T.card ≃ T, Antitone (fun r : Fin T.card ↦ f (ord r).1) := by
  classical
  let e₀ : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  refine ⟨(Tuple.sortDesc (fun r ↦ f (e₀ r).1)).trans e₀, ?_⟩
  simpa [Function.comp_def] using Tuple.antitone_sortDesc (fun r ↦ f (e₀ r).1)

/-- Every binary feasible recommendation `x` lifts to a left-aligned binary `[R-SP-LP]` solution
`y` projecting to `x` with `objRSPLP u p₀ y = objE u ξ μ x`. -/
theorem exists_isFeasibleRSPLPInt_leftAligned_of_isFeasibleRec [Fintype D] [Fintype S]
    [MeasurableSpace Ω] {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ y : D → S → Fin θ → ℝ,
      IsFeasibleRSPLPInt θ y ∧ IsLeftAlignedRSPLP y ∧
        (∀ i j, ∑ r : Fin θ, y i j r = x i j) ∧ objRSPLP u (p₀ : ℝ) y = objE u ξ μ x := by
  classical
  choose ord hanti using fun i : D ↦ exists_desc_equiv (u i) (activeSupSet x i)
  let k (i : D) : ℕ := (activeSupSet x i).card
  let y : D → S → Fin θ → ℝ := fun i j r ↦
    if h : j ∈ activeSupSet x i then if ((ord i).symm ⟨j, h⟩).1 = r.1 then 1 else 0 else 0
  have hy_proj : ∀ i j, ∑ r : Fin θ, y i j r = x i j := fun i j ↦ by
    dsimp only [y]
    by_cases hj : j ∈ activeSupSet x i
    · let r₀ : Fin θ := Fin.castLE (card_activeSupSet_le hx i) ((ord i).symm ⟨j, hj⟩)
      rw [Finset.sum_eq_single r₀]
      · simp [hj, r₀, mem_activeSupSet_iff.mp hj]
      · intro r _ hne
        have hval : ((ord i).symm ⟨j, hj⟩).1 ≠ r.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hj, hval]
      · exact fun hr ↦ False.elim (hr (Finset.mem_univ r₀))
    · have hx0 : x i j = 0 := (hx.1 i j).resolve_right fun h1 ↦ hj (mem_activeSupSet_iff.mpr h1)
      simp [hj, hx0]
  have hcol_sum : ∀ i (r : Fin θ) (f : S → ℝ),
      (∑ j : S, f j * y i j r) = if h : r.1 < k i then f (ord i ⟨r.1, h⟩).1 else 0 :=
    fun i r f ↦ by
      by_cases hr : r.1 < k i
      · let j₀ : S := (ord i ⟨r.1, hr⟩).1
        have hj₀ : j₀ ∈ activeSupSet x i := (ord i ⟨r.1, hr⟩).2
        have hy0 : y i j₀ r = 1 := by dsimp only [y]; split_ifs <;> simp_all [j₀]
        rw [Finset.sum_eq_single j₀]
        · simp [hy0, hr, j₀]
        · intro j _ hne; dsimp only [y]; split_ifs with hj hval
          · exfalso; apply hne
            have hs := congrArg (fun s ↦ (ord i s).1)
              (Fin.ext hval : (ord i).symm ⟨j, hj⟩ = ⟨r.1, hr⟩)
            simpa [j₀] using hs
          · simp
          · simp
        · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
      · have hzero : ∀ j : S, y i j r = 0 := fun j ↦ by
          dsimp only [y]; split_ifs with hj hval
          · exact False.elim (hr (hval ▸ ((ord i).symm ⟨j, hj⟩).2))
          · rfl
          · rfl
        simp [hr, hzero]
  have hrow_val : ∀ i (r : Fin θ), ∑ j : S, y i j r = if r.1 < k i then 1 else 0 := fun i r ↦ by
    have h := hcol_sum i r (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [h]; split_ifs <;> simp
  refine ⟨y, ⟨fun i j r ↦ by dsimp only [y]; split_ifs <;> simp,
      fun j ↦ by simp_rw [hy_proj]; exact hx.2.2 j,
      fun i r ↦ by rw [hrow_val i r]; split_ifs <;> norm_num⟩,
    fun i r₁ r₂ hle ↦ by
      rw [hrow_val i r₁, hrow_val i r₂]
      split_ifs with h2 h1
      · exact le_rfl
      · exact False.elim (h1 (lt_of_le_of_lt (Fin.le_def.mp hle) h2))
      · norm_num
      · exact le_rfl,
    hy_proj, ?_⟩
  rw [objRSPLP_def, objE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [valE_eq_sum_rank_homo (hu i) (hLaw i) (hIndep i) x (ord i) (hanti i), Finset.sum_comm]
  have hterm : ∀ r : Fin θ,
      (∑ j : S, rankProb (p₀ : ℝ) r.1 * u i j * y i j r) =
        if h : r.1 < k i then ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord i ⟨r.1, h⟩).1
        else 0 :=
    fun r ↦ by
      have h := hcol_sum i r (fun j ↦ rankProb (p₀ : ℝ) r.1 * u i j)
      simp_rw [mul_assoc] at h ⊢
      rw [h]; split_ifs with hr
      · rw [rankProb_apply, mul_assoc]
      · rfl
  simp_rw [hterm]
  have hsub :
      (∑ r : Fin θ, if h : r.1 < k i then
          ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord i ⟨r.1, h⟩).1 else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin θ ↦ r.1 < k i),
          if h : r.1 < k i then
            ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord i ⟨r.1, h⟩).1 else 0 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin θ ↦ r.1 < k i) Finset.univ)]
    intro r _ hr
    have hnot : ¬ r.1 < k i := fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    simp [hnot]
  rw [hsub]
  exact Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s _ ↦ ⟨Fin.castLE (card_activeSupSet_le hx i) s,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
    (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2])

/-- Repaired **Corollary 1 (Section EC.1.2)** for `[R-SP2]`: optimal `[SP]` recommendations
correspond 1-to-1 (via `x i j = ∑ r, y i j r`) with optimal `[R-SP2]` solutions for all
`p₀ : unitInterval` and `0 ≤ u i j ≤ M1 i`. -/
theorem isOptimalSP_iff_exists_isOptimalRSP2 [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    (x : D → S → ℝ) :
    IsOptimalSP θ u ξ μ x ↔
      ∃ y z t v, IsOptimalRSP2 θ u M1 (p₀ : ℝ) y z t v ∧
        ∀ i j, ∑ r : Fin θ, y i j r = x i j := by
  constructor
  · intro hsp
    obtain ⟨y, hy_int, hy_left, hy_proj, hy_obj⟩ :=
      exists_isFeasibleRSPLPInt_leftAligned_of_isFeasibleRec hu hLaw hIndep hsp.1
    obtain ⟨z, t, v, hfeas, hobj2⟩ :=
      exists_isFeasibleRSP2_of_isLeftAligned hy_int hy_left hu hM (p₀ : ℝ)
    refine ⟨y, z, t, v, ⟨hfeas, fun y' _ _ _ hfeas' ↦ ?_⟩, hy_proj⟩
    obtain ⟨hx', hle'⟩ :=
      objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hfeas'.to_isFeasibleRSPLPInt
    have hopt := hsp.2 (fun i j ↦ ∑ r : Fin θ, y' i j r) hx'
    rw [objRSP2_eq_objRSPLP, hobj2]; linarith
  · rintro ⟨y, z, t, v, hopt, hy_proj⟩
    have hx_eq : (fun i j ↦ ∑ r : Fin θ, y i j r) = x := funext fun i ↦ funext (hy_proj i)
    obtain ⟨hx, hle⟩ :=
      objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hopt.1.to_isFeasibleRSPLPInt
    rw [hx_eq] at hx hle
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    obtain ⟨y', hy'_int, hy'_left, -, hy'_obj⟩ :=
      exists_isFeasibleRSPLPInt_leftAligned_of_isFeasibleRec hu hLaw hIndep hx'
    obtain ⟨z', t', v', hfeas', hobj2'⟩ :=
      exists_isFeasibleRSP2_of_isLeftAligned hy'_int hy'_left hu hM (p₀ : ℝ)
    have hopt2 := hopt.2 y' z' t' v' hfeas'
    rw [objRSP2_eq_objRSPLP, objRSP2_eq_objRSPLP] at hopt2
    linarith

/-- `[R-SP2]` always admits an optimal solution whenever `0 ≤ u i j ≤ M1 i`. -/
theorem exists_isOptimalRSP2 [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : unitInterval) (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i) :
    ∃ y z t v, IsOptimalRSP2 θ u M1 (p₀ : ℝ) y z t v := by
  classical
  let F : Finset (D → S → Fin θ → Bool) := Finset.univ.filter fun b ↦
    let y : D → S → Fin θ → ℝ := fun i j r ↦ if b i j r then 1 else 0
    IsFeasibleRSPLPInt θ y ∧ IsLeftAlignedRSPLP y
  have hFne : F.Nonempty := ⟨fun _ _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ _ ↦ by simp⟩, fun _ _ _ _ ↦ by simp⟩⟩
  obtain ⟨bstar, hbstar, hmax⟩ :=
    Finset.exists_max_image F
      (fun b ↦ objRSP2 u (p₀ : ℝ) fun i j r ↦ if b i j r then 1 else 0) hFne
  let ystar : D → S → Fin θ → ℝ := fun i j r ↦ if bstar i j r then 1 else 0
  have hystar := (Finset.mem_filter.mp hbstar).2
  obtain ⟨z, t, v, hfeas, -⟩ :=
    exists_isFeasibleRSP2_of_isLeftAligned hystar.1 hystar.2 hu hM (p₀ : ℝ)
  refine ⟨ystar, z, t, v, hfeas, fun y' _ _ _ hfeas' ↦ ?_⟩
  let b' : D → S → Fin θ → Bool := fun i j r ↦ decide (y' i j r = 1)
  have hb'_eq : (fun i j r ↦ if b' i j r then (1 : ℝ) else 0) = y' := by
    ext i j r; rcases hfeas'.to_isFeasibleRSPLPInt.1 i j r with h | h <;> simp [b', h]
  have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hb'_eq]; exact ⟨hfeas'.to_isFeasibleRSPLPInt, hfeas'.to_isLeftAlignedRSPLP⟩⟩
  simpa [ystar, hb'_eq] using hmax b' hb'_mem

/-- Optimal objective values of `[R-SP2]` and `[R-SP-LP]` coincide whenever `0 ≤ u i j ≤ M1 i`. -/
theorem objRSPLP_eq_objRSP2_of_isOptimal [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {y_lp y_2 z : D → S → Fin θ → ℝ} {t v : D → Fin θ → ℝ}
    (hlp : IsOptimalRSPLP θ u (p₀ : ℝ) y_lp) (h2 : IsOptimalRSP2 θ u M1 (p₀ : ℝ) y_2 z t v) :
    objRSPLP u (p₀ : ℝ) y_lp = objRSP2 u (p₀ : ℝ) y_2 := by
  obtain ⟨x_sp, hsp⟩ := exists_isOptimalSP θ u ξ μ
  obtain ⟨y_x, z_x, t_x, v_x, hopt_x, hy_proj⟩ :=
    (isOptimalSP_iff_exists_isOptimalRSP2 hu hM hLaw hIndep x_sp).mp hsp
  have h2_eq : objRSP2 u (p₀ : ℝ) y_2 = objRSP2 u (p₀ : ℝ) y_x :=
    le_antisymm (hopt_x.2 y_2 z t v h2.1) (h2.2 y_x z_x t_x v_x hopt_x.1)
  have hsp_le_yx : objE u ξ μ x_sp ≤ objRSP2 u (p₀ : ℝ) y_x := by
    obtain ⟨y', hy'_int, hy'_left, -, hy'_obj⟩ :=
      exists_isFeasibleRSPLPInt_leftAligned_of_isFeasibleRec hu hLaw hIndep hsp.1
    obtain ⟨z', t', v', hfeas', hobj'⟩ :=
      exists_isFeasibleRSP2_of_isLeftAligned hy'_int hy'_left hu hM (p₀ : ℝ)
    linarith [hopt_x.2 y' z' t' v' hfeas']
  have hyx_le_sp : objRSP2 u (p₀ : ℝ) y_x ≤ objE u ξ μ x_sp := by
    have hx_eq : (fun i j ↦ ∑ r : Fin θ, y_x i j r) = x_sp := funext fun i ↦ funext (hy_proj i)
    obtain ⟨-, hle⟩ :=
      objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hopt_x.1.to_isFeasibleRSPLPInt
    rw [hx_eq] at hle; linarith [objRSP2_eq_objRSPLP u (p₀ : ℝ) y_x]
  rw [objRSPLP_eq_objE_of_isOptimal hu hLaw hIndep hsp hlp, h2_eq]
  exact (le_antisymm hyx_le_sp hsp_le_yx).symm

end RepairedProjection

end Papers.arxiv_2510_19122
