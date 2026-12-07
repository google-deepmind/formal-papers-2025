module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, Ganesh Murugesan, "Measuring
   Ransomware Lateral Movement Susceptibility via Privilege-Weighted Adjacency Matrix
   Exponentiation", arXiv:2508.21005 (v2), https://arxiv.org/abs/2508.21005v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
import PaperLib.Computability.Complexity.MiddleStep
import TauCeti.Combinatorics.Digraph.ArrowWalk
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Probabilistic Lateral-Movement Model and Metrics (`arXiv:2508.21005v2`)

Formalizes the noisy-OR pivot-potential aggregation, probabilistic matrix operators,
iterative compromise-probability matrices `W_k` and `P_k`, susceptibility metrics (`LMS_K`,
`BRE_K`), and formal guarantees of Tyagi and Murugesan (`arXiv:2508.21005v2`), under standard
Lean axioms.

## Main declarations

- **Noisy-OR and pivot potential**: `probUnion`, `probUnionFinset`, `pivotPotential`,
  `pivotPotential_mem_unitInterval`, and `pivotPotential_le_adjMatrix`.
- **Probabilistic matrix operators and iteration**: `probMatUnion`, `probMatMul`, `probMatMulMax`,
  `probPower`, `probReach`, `probReachLimit`, `supNormDiff`, boundedness, monotonicity, monotone
  convergence (`tendsto_probReach_probReachLimit`, `exists_supNormDiff_probReach_lt`),
  stopping-test and acyclic stabilization (`probReach_stopping_imp_power_zero`,
  `probReach_stopping_iff`, `probReach_stopping_iff_lt_one`,
  `isAcyclic_probReach_eq_card_sub_one`, `isAcyclic_probReach_stabilizes_of_eq`), and
  super-distributivity / closure inequalities.
- **Metrics**: `lms` and `bre`, bounds, diagonal relation (`bre_eq_lms_of_diag_one`), and
  monotonicity in hop count and pivot weights.

## Source correspondence

- `\label{eq:pivot-potential}` (Section 3.3): pivot-potential matrix `W` via noisy-OR across
  enabling mechanisms;
- `\label{subsec:probmethod}` (Section 4.1): `⊗`, `⊕`, conservative max bound, stopping rule,
  and layered iteration `W_k`, `P_k`;
- `\label{sec:quantifying-metrics}`, `\label{subsec:bre-metric}`
  (Section 5): `LMS_K` and `BRE_K`;
- `\label{subsec:monotonicity}`,
  `\label{subsec:algebraic-path}` (Sections 6.1–6.4): monotonicity, `[0, 1]` closure,
  convergence, acyclic truncation, stopping test, super-distributivity, and closure inequalities.

## Formalization Notes

- Sections 6.3–6.4: general-graph stopping-test sufficiency, `n - 1` truncation on cyclic
  digraphs, and the equality `P = P ⊕ (P ⊗ W)` fail in general and are refuted in
  `ErrataAndNonCollapse.lean` and `README.md#formalization-notes`; this module proves the sharp
  acyclic and
  inequality repairs.
-/

public section

namespace Papers.arxiv_2508_21005

open scoped BigOperators

/-! ### 1. Scalar & Finset Noisy-OR (Sec 3.3, 4.1, 6.4) -/

/-- Probabilistic union (noisy-OR) of two probabilities: `1 - (1 - a) * (1 - b)`. -/
def probUnion (a b : ℝ) : ℝ := 1 - (1 - a) * (1 - b)

theorem probUnion_def : probUnion = fun a b ↦ 1 - (1 - a) * (1 - b) := by rfl

theorem probUnion_apply (a b : ℝ) : probUnion a b = 1 - (1 - a) * (1 - b) := by rfl

@[simp]
theorem probUnion_zero_left (b : ℝ) : probUnion 0 b = b := by
  rw [probUnion_apply]; ring

@[simp]
theorem probUnion_zero_right (a : ℝ) : probUnion a 0 = a := by
  rw [probUnion_apply]; ring

@[simp]
theorem probUnion_one_left (b : ℝ) : probUnion 1 b = 1 := by
  rw [probUnion_apply]; ring

@[simp]
theorem probUnion_one_right (a : ℝ) : probUnion a 1 = 1 := by
  rw [probUnion_apply]; ring

theorem probUnion_comm (a b : ℝ) : probUnion a b = probUnion b a := by
  simp only [probUnion_apply]; ring

theorem probUnion_assoc (a b c : ℝ) :
    probUnion (probUnion a b) c = probUnion a (probUnion b c) := by
  simp only [probUnion_apply]; ring

theorem probUnion_eq_add_sub_mul (a b : ℝ) : probUnion a b = a + b - a * b := by
  rw [probUnion_apply]; ring

theorem one_sub_probUnion (a b : ℝ) : 1 - probUnion a b = (1 - a) * (1 - b) := by
  rw [probUnion_apply]; ring

theorem probUnion_mem_unitInterval {a b : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) : probUnion a b ∈ unitInterval := by
  rw [probUnion_apply]
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hb1 : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  have hmul_nonneg : 0 ≤ (1 - a) * (1 - b) := mul_nonneg ha1 hb1
  have hmul_le : (1 - a) * (1 - b) ≤ 1 := by
    calc (1 - a) * (1 - b) ≤ 1 * (1 - b) :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 ha.1) hb1
      _ = 1 - b := one_mul _
      _ ≤ 1 := sub_le_self 1 hb.1
  exact ⟨sub_nonneg.mpr hmul_le, sub_le_self 1 hmul_nonneg⟩

theorem le_probUnion_left {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a ≤ probUnion a b := by
  rw [probUnion_apply]
  have h1 : 0 ≤ (1 - a) * b := mul_nonneg (sub_nonneg.mpr ha) hb
  linarith

theorem le_probUnion_right {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : b ≤ probUnion a b := by
  rw [probUnion_comm]
  exact le_probUnion_left hb ha

theorem probUnion_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₂ : a₂ ≤ 1) (hb₂ : b₂ ≤ 1)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : probUnion a₁ b₁ ≤ probUnion a₂ b₂ := by
  simp only [probUnion_apply]
  have h1 : 1 - a₂ ≤ 1 - a₁ := sub_le_sub_left ha 1
  have h2 : 1 - b₂ ≤ 1 - b₁ := sub_le_sub_left hb 1
  have hmul : (1 - a₂) * (1 - b₂) ≤ (1 - a₁) * (1 - b₁) :=
    mul_le_mul h1 h2 (sub_nonneg.mpr hb₂) (by linarith)
  linarith

theorem lt_probUnion_self {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a < probUnion a a := by
  rw [probUnion_apply]
  have : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
  linarith

theorem probUnion_nonidempotent : ∃ a ∈ unitInterval, probUnion a a ≠ a := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [probUnion_apply]
  norm_num

theorem probUnion_lt_one {a b : ℝ} (ha : a < 1) (hb : b < 1) : probUnion a b < 1 := by
  rw [probUnion_apply]
  have : 0 < (1 - a) * (1 - b) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  linarith

theorem probUnion_pos_iff {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    0 < probUnion a b ↔ 0 < a ∨ 0 < b := by
  rw [probUnion_apply]
  constructor
  · intro h
    by_contra hneg
    push Not at hneg
    have ha0 : a = 0 := le_antisymm hneg.1 ha.1
    have hb0 : b = 0 := le_antisymm hneg.2 hb.1
    subst ha0 hb0
    norm_num at h
  · rintro (ha0 | hb0)
    · have h1 : (1 - a) * (1 - b) ≤ 1 - a :=
        mul_le_of_le_one_right (sub_nonneg.mpr ha.2) (sub_le_self 1 hb.1)
      linarith
    · have h1 : (1 - a) * (1 - b) ≤ 1 - b :=
        mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (sub_le_self 1 ha.1)
      linarith

theorem probUnion_eq_left_iff (a b : ℝ) :
    probUnion a b = a ↔ a = 1 ∨ b = 0 := by
  rw [probUnion_apply]
  have hdiff : 1 - (1 - a) * (1 - b) - a = (1 - a) * b := by ring
  constructor
  · intro h
    have hmul : (1 - a) * b = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; linarith
    · right; exact h2
  · rintro (rfl | rfl) <;> ring

/-- Left scalar super-distributivity of multiplication over noisy-OR on `[0, 1]`. -/
theorem mul_probUnion_le {a b c : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) (hc : c ∈ unitInterval) :
    a * probUnion b c ≤ probUnion (a * b) (a * c) := by
  simp only [probUnion_apply]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hdiff : 1 - (1 - a * b) * (1 - a * c) - a * (1 - (1 - b) * (1 - c)) =
      a * (1 - a) * b * c := by ring
  have hnonneg : 0 ≤ a * (1 - a) * b * c := by
    have := ha.1; have := hb.1; have := hc.1
    positivity
  linarith

/-- Right scalar super-distributivity of multiplication over noisy-OR on `[0, 1]`. -/
theorem probUnion_mul_le {a b c : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) (hc : c ∈ unitInterval) :
    probUnion b c * a ≤ probUnion (b * a) (c * a) := by
  simpa only [mul_comm _ a] using mul_probUnion_le ha hb hc

/-- Finset noisy-OR aggregation: `1 - ∏ m ∈ s, (1 - f m)`. -/
def probUnionFinset {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  1 - ∏ m ∈ s, (1 - f m)

theorem probUnionFinset_def {ι : Type*} :
    (probUnionFinset : Finset ι → (ι → ℝ) → ℝ) = fun s f ↦ 1 - ∏ m ∈ s, (1 - f m) := by
  rfl

theorem probUnionFinset_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    probUnionFinset s f = 1 - ∏ m ∈ s, (1 - f m) := by
  rfl

@[simp]
theorem probUnionFinset_empty {ι : Type*} (f : ι → ℝ) :
    probUnionFinset (∅ : Finset ι) f = 0 := by
  simp [probUnionFinset_apply]

@[simp]
theorem probUnionFinset_singleton {ι : Type*} (m : ι) (f : ι → ℝ) :
    probUnionFinset ({m} : Finset ι) f = f m := by
  simp [probUnionFinset_apply]

@[simp]
theorem probUnionFinset_insert {ι : Type*} [DecidableEq ι] {m : ι} {s : Finset ι}
    (hm : m ∉ s) (f : ι → ℝ) :
    probUnionFinset (insert m s) f = probUnion (f m) (probUnionFinset s f) := by
  simp only [probUnionFinset_apply, probUnion_apply, Finset.prod_insert hm]
  ring

theorem probUnionFinset_probUnion {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    probUnionFinset s (fun m ↦ probUnion (f m) (g m)) =
      probUnion (probUnionFinset s f) (probUnionFinset s g) := by
  simp only [probUnionFinset_apply, probUnion_apply]
  have hsub : ∀ m, 1 - (1 - (1 - f m) * (1 - g m)) = (1 - f m) * (1 - g m) := fun m ↦ by
    ring
  simp_rw [hsub, Finset.prod_mul_distrib]
  ring

theorem probUnionFinset_mem_unitInterval {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ m ∈ s, f m ∈ unitInterval) : probUnionFinset s f ∈ unitInterval := by
  rw [probUnionFinset_apply]
  have hnonneg : 0 ≤ ∏ m ∈ s, (1 - f m) :=
    Finset.prod_nonneg fun m hm ↦ sub_nonneg.mpr (hf m hm).2
  have hle : ∏ m ∈ s, (1 - f m) ≤ 1 :=
    Finset.prod_le_one₀ (fun m hm ↦ sub_nonneg.mpr (hf m hm).2)
      fun m hm ↦ sub_le_self 1 (hf m hm).1
  exact ⟨sub_nonneg.mpr hle, sub_le_self 1 hnonneg⟩

theorem probUnionFinset_mono {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ m ∈ t, f m ∈ unitInterval) :
    probUnionFinset s f ≤ probUnionFinset t f := by
  classical
  simp only [probUnionFinset_apply]
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ m ∈ t \ s, (1 - f m) ≤ 1 :=
    Finset.prod_le_one₀ (fun m hm ↦ sub_nonneg.mpr (hf m (Finset.sdiff_subset hm)).2)
      fun m hm ↦ sub_le_self 1 (hf m (Finset.sdiff_subset hm)).1
  have h2 : 0 ≤ ∏ m ∈ s, (1 - f m) :=
    Finset.prod_nonneg fun m hm ↦ sub_nonneg.mpr (hf m (hst hm)).2
  have hmul : (∏ m ∈ t \ s, (1 - f m)) * (∏ m ∈ s, (1 - f m)) ≤
      ∏ m ∈ s, (1 - f m) :=
    mul_le_of_le_one_left h2 h1
  linarith

theorem probUnionFinset_le_of_forall_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hg : ∀ m ∈ s, g m ∈ unitInterval)
    (hfg : ∀ m ∈ s, f m ≤ g m) : probUnionFinset s f ≤ probUnionFinset s g := by
  simp only [probUnionFinset_apply]
  have hprod : ∏ m ∈ s, (1 - g m) ≤ ∏ m ∈ s, (1 - f m) :=
    Finset.prod_le_prod₀ (fun m hm ↦ sub_nonneg.mpr (hg m hm).2)
      fun m hm ↦ sub_le_sub_left (hfg m hm) 1
  linarith

theorem le_probUnionFinset_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ m ∈ s, f m ∈ unitInterval) {m : ι} (hm : m ∈ s) :
    f m ≤ probUnionFinset s f := by
  calc
    f m = probUnionFinset ({m} : Finset ι) f := (probUnionFinset_singleton m f).symm
    _ ≤ probUnionFinset s f :=
      probUnionFinset_mono (Finset.singleton_subset_iff.mpr hm) hf

theorem probUnionFinset_pos_iff {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ m ∈ s, f m ∈ unitInterval) :
    0 < probUnionFinset s f ↔ ∃ m ∈ s, 0 < f m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : f a ∈ unitInterval := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ m ∈ s, f m ∈ unitInterval :=
      fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [probUnionFinset_insert ha,
      probUnion_pos_iff ha_mem (probUnionFinset_mem_unitInterval hs_mem), ih hs_mem]
    simp

theorem probUnionFinset_eq_zero_iff {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ m ∈ s, f m ∈ unitInterval) :
    probUnionFinset s f = 0 ↔ ∀ m ∈ s, f m = 0 := by
  have hmem := probUnionFinset_mem_unitInterval hf
  constructor
  · intro hzero m hm
    by_contra hne
    have hpos : 0 < f m := lt_of_le_of_ne (hf m hm).1 (Ne.symm hne)
    have hpos_union : 0 < probUnionFinset s f :=
      (probUnionFinset_pos_iff hf).mpr ⟨m, hm, hpos⟩
    linarith
  · intro hzero
    rw [probUnionFinset_apply]
    have hprod : ∏ m ∈ s, (1 - f m) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by rw [hzero m hm, sub_zero]
    linarith

theorem probUnionFinset_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    probUnionFinset s f = 1 ↔ ∃ m ∈ s, f m = 1 := by
  rw [probUnionFinset_apply]
  have h1 : 1 - ∏ m ∈ s, (1 - f m) = 1 ↔ ∏ m ∈ s, (1 - f m) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨m, hm, hsub⟩; exact ⟨m, hm, by linarith⟩
  · rintro ⟨m, hm, heq⟩; exact ⟨m, hm, by linarith⟩

theorem probUnionFinset_lt_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ m ∈ s, f m < 1) : probUnionFinset s f < 1 := by
  rw [probUnionFinset_apply]
  have hpos : 0 < ∏ m ∈ s, (1 - f m) := Finset.prod_pos fun m hm ↦ sub_pos.mpr (hf m hm)
  linarith

theorem probUnionFinset_biUnion {α ι : Type*} [DecidableEq ι] {s : Finset α}
    {t : α → Finset ι} (ht : Set.PairwiseDisjoint (s : Set α) t) (f : ι → ℝ) :
    probUnionFinset (s.biUnion t) f =
      probUnionFinset s fun a ↦ probUnionFinset (t a) f := by
  simp only [probUnionFinset_apply, Finset.prod_biUnion ht, sub_sub_cancel]

theorem probUnionFinset_nested {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α → β → ℝ) :
    probUnionFinset s (fun a ↦ probUnionFinset t (g a)) =
      1 - ∏ a ∈ s, ∏ b ∈ t, (1 - g a b) := by
  simp [probUnionFinset_apply]

theorem probUnionFinset_product {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α → β → ℝ) :
    probUnionFinset (s ×ˢ t) (fun p ↦ g p.1 p.2) =
      1 - ∏ a ∈ s, ∏ b ∈ t, (1 - g a b) := by
  rw [probUnionFinset_apply, Finset.prod_product]

theorem probUnionFinset_product_eq_nested {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α → β → ℝ) :
    probUnionFinset (s ×ˢ t) (fun p ↦ g p.1 p.2) =
      probUnionFinset s fun a ↦ probUnionFinset t (g a) := by
  rw [probUnionFinset_product, probUnionFinset_nested]

/-- Pivot-potential matrix `W_{ij} = 1 - ∏_{m ∈ S_{ij}} (1 - π(m))` (Eq. `eq:pivot-potential`). -/
def pivotPotential {V M : Type*} (S : V → V → Finset M) (π : M → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ probUnionFinset (S i j) π

theorem pivotPotential_def {V M : Type*} (S : V → V → Finset M) (π : M → ℝ) :
    pivotPotential S π = Matrix.of fun i j ↦ probUnionFinset (S i j) π := by
  rfl

@[simp]
theorem pivotPotential_apply {V M : Type*} (S : V → V → Finset M) (π : M → ℝ) (i j : V) :
    pivotPotential S π i j = probUnionFinset (S i j) π := by
  rfl

theorem pivotPotential_mem_unitInterval {V M : Type*} (S : V → V → Finset M) {π : M → ℝ}
    (hπ : ∀ m, π m ∈ unitInterval) (i j : V) : pivotPotential S π i j ∈ unitInterval :=
  probUnionFinset_mem_unitInterval fun m _ ↦ hπ m

theorem pivotPotential_le_adjMatrix {V M : Type*} (D : Digraph V) (S : V → V → Finset M)
    {π : M → ℝ} (hS : ∀ i j, (S i j).Nonempty → D.Adj i j)
    (hπ : ∀ m, π m ∈ unitInterval) (i j : V) :
    pivotPotential S π i j ≤ D.adjMatrix ℝ i j := by
  by_cases hadj : D.Adj i j
  · rw [D.adjMatrix_apply_of_adj hadj]
    exact (pivotPotential_mem_unitInterval S hπ i j).2
  · rw [D.adjMatrix_apply_of_not_adj hadj, pivotPotential_apply]
    have hempty : S i j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hadj (hS i j hne)
    rw [hempty, probUnionFinset_empty]

/-! ### 2. Probabilistic Matrix Operators (Sec 4.1, 6.4) -/

/-- Entrywise probabilistic union (noisy-OR) of two matrices. -/
def probMatUnion {V : Type*} (X Y : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ probUnion (X i j) (Y i j)

theorem probMatUnion_def {V : Type*} (X Y : Matrix V V ℝ) :
    probMatUnion X Y = Matrix.of fun i j ↦ probUnion (X i j) (Y i j) := by
  rfl

@[simp]
theorem probMatUnion_apply {V : Type*} (X Y : Matrix V V ℝ) (i j : V) :
    probMatUnion X Y i j = probUnion (X i j) (Y i j) := by
  rfl

theorem probMatUnion_comm {V : Type*} (X Y : Matrix V V ℝ) :
    probMatUnion X Y = probMatUnion Y X := by
  ext i j; exact probUnion_comm (X i j) (Y i j)

theorem probMatUnion_assoc {V : Type*} (X Y Z : Matrix V V ℝ) :
    probMatUnion (probMatUnion X Y) Z = probMatUnion X (probMatUnion Y Z) := by
  ext i j; exact probUnion_assoc (X i j) (Y i j) (Z i j)

@[simp]
theorem probMatUnion_zero_left {V : Type*} (Y : Matrix V V ℝ) :
    probMatUnion 0 Y = Y := by
  ext i j; simp

@[simp]
theorem probMatUnion_zero_right {V : Type*} (X : Matrix V V ℝ) :
    probMatUnion X 0 = X := by
  ext i j; simp

theorem probMatUnion_mem_unitInterval {V : Type*} {X Y : Matrix V V ℝ}
    (hX : ∀ i j, X i j ∈ unitInterval) (hY : ∀ i j, Y i j ∈ unitInterval) (i j : V) :
    probMatUnion X Y i j ∈ unitInterval :=
  probUnion_mem_unitInterval (hX i j) (hY i j)

theorem le_probMatUnion_left {V : Type*} {X Y : Matrix V V ℝ}
    (hX : ∀ i j, X i j ≤ 1) (hY : ∀ i j, 0 ≤ Y i j) (i j : V) :
    X i j ≤ probMatUnion X Y i j :=
  le_probUnion_left (hX i j) (hY i j)

theorem le_probMatUnion_right {V : Type*} {X Y : Matrix V V ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, Y i j ≤ 1) (i j : V) :
    Y i j ≤ probMatUnion X Y i j :=
  le_probUnion_right (hX i j) (hY i j)

theorem probMatUnion_mono {V : Type*} {X₁ X₂ Y₁ Y₂ : Matrix V V ℝ}
    (hX₂ : ∀ i j, X₂ i j ≤ 1) (hY₂ : ∀ i j, Y₂ i j ≤ 1)
    (hX : ∀ i j, X₁ i j ≤ X₂ i j) (hY : ∀ i j, Y₁ i j ≤ Y₂ i j) (i j : V) :
    probMatUnion X₁ Y₁ i j ≤ probMatUnion X₂ Y₂ i j :=
  probUnion_mono (hX₂ i j) (hY₂ i j) (hX i j) (hY i j)

theorem probMatUnion_nonidempotent {V : Type*} [Nonempty V] :
    ∃ X : Matrix V V ℝ, (∀ i j, X i j ∈ unitInterval) ∧ probMatUnion X X ≠ X := by
  refine ⟨Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  intro heq
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := congr_fun (congr_fun heq v) v
  simp only [probMatUnion_apply, Matrix.of_apply, probUnion_apply] at h
  norm_num at h

/-- Probabilistic composition product `X ⊗ Y` parameterized by a scalar step operator `mulOp`. -/
def probMatMul {V : Type*} [Fintype V] (mulOp : ℝ → ℝ → ℝ) (X Y : Matrix V V ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ probUnionFinset Finset.univ fun m ↦ mulOp (X i m) (Y m j)

theorem probMatMul_def {V : Type*} [Fintype V] (mulOp : ℝ → ℝ → ℝ) (X Y : Matrix V V ℝ) :
    probMatMul mulOp X Y =
      Matrix.of fun i j ↦ probUnionFinset Finset.univ fun m ↦ mulOp (X i m) (Y m j) := by
  rfl

@[simp]
theorem probMatMul_apply {V : Type*} [Fintype V] (mulOp : ℝ → ℝ → ℝ)
    (X Y : Matrix V V ℝ) (i j : V) :
    probMatMul mulOp X Y i j =
      probUnionFinset Finset.univ fun m ↦ mulOp (X i m) (Y m j) := by
  rfl

theorem probMatMul_mem_unitInterval {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    {X Y : Matrix V V ℝ} (hX : ∀ i j, X i j ∈ unitInterval)
    (hY : ∀ i j, Y i j ∈ unitInterval) (i j : V) :
    probMatMul mulOp X Y i j ∈ unitInterval :=
  probUnionFinset_mem_unitInterval fun m _ ↦ hMul (X i m) (hX i m) (Y m j) (hY m j)

theorem probMatMul_mono {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    {X₁ X₂ Y₁ Y₂ : Matrix V V ℝ}
    (hX₁ : ∀ i j, X₁ i j ∈ unitInterval) (hX₂ : ∀ i j, X₂ i j ∈ unitInterval)
    (hY₁ : ∀ i j, Y₁ i j ∈ unitInterval) (hY₂ : ∀ i j, Y₂ i j ∈ unitInterval)
    (hX : ∀ i j, X₁ i j ≤ X₂ i j) (hY : ∀ i j, Y₁ i j ≤ Y₂ i j) (i j : V) :
    probMatMul mulOp X₁ Y₁ i j ≤ probMatMul mulOp X₂ Y₂ i j := by
  simp only [probMatMul_apply]
  refine probUnionFinset_le_of_forall_le
    (fun m _ ↦ hMulUnit _ (hX₂ i m) _ (hY₂ m j)) ?_
  intro m _
  exact hMulMono _ _ _ _ (hX₁ i m) (hX₂ i m) (hY₁ m j) (hY₂ m j) (hX i m) (hY m j)

theorem probMatMul_superdist_left {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hSuper : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, ∀ c ∈ unitInterval,
      mulOp a (probUnion b c) ≤ probUnion (mulOp a b) (mulOp a c))
    {X Y Z : Matrix V V ℝ} (hX : ∀ i j, X i j ∈ unitInterval)
    (hY : ∀ i j, Y i j ∈ unitInterval) (hZ : ∀ i j, Z i j ∈ unitInterval) (i j : V) :
    probMatMul mulOp X (probMatUnion Y Z) i j ≤
      probMatUnion (probMatMul mulOp X Y) (probMatMul mulOp X Z) i j := by
  simp only [probMatMul_apply, probMatUnion_apply, ← probUnionFinset_probUnion]
  refine probUnionFinset_le_of_forall_le
    (fun m _ ↦ probUnion_mem_unitInterval (hMulUnit _ (hX i m) _ (hY m j))
      (hMulUnit _ (hX i m) _ (hZ m j))) ?_
  intro m _
  exact hSuper _ (hX i m) _ (hY m j) _ (hZ m j)

theorem probMatMul_superdist_right {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hSuper : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, ∀ c ∈ unitInterval,
      mulOp (probUnion b c) a ≤ probUnion (mulOp b a) (mulOp c a))
    {X Y Z : Matrix V V ℝ} (hX : ∀ i j, X i j ∈ unitInterval)
    (hY : ∀ i j, Y i j ∈ unitInterval) (hZ : ∀ i j, Z i j ∈ unitInterval) (i j : V) :
    probMatMul mulOp (probMatUnion Y Z) X i j ≤
      probMatUnion (probMatMul mulOp Y X) (probMatMul mulOp Z X) i j := by
  simp only [probMatMul_apply, probMatUnion_apply, ← probUnionFinset_probUnion]
  refine probUnionFinset_le_of_forall_le
    (fun m _ ↦ probUnion_mem_unitInterval (hMulUnit _ (hY i m) _ (hX m j))
      (hMulUnit _ (hZ i m) _ (hX m j))) ?_
  intro m _
  exact hSuper _ (hX m j) _ (hY i m) _ (hZ i m)

private theorem mul_mem_unitInterval {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    a * b ∈ unitInterval := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha.2 hb.1
    _ = b := one_mul b
    _ ≤ 1 := hb.2

theorem probMatMul_mul_superdist_left {V : Type*} [Fintype V] {X Y Z : Matrix V V ℝ}
    (hX : ∀ i j, X i j ∈ unitInterval) (hY : ∀ i j, Y i j ∈ unitInterval)
    (hZ : ∀ i j, Z i j ∈ unitInterval) (i j : V) :
    probMatMul (· * ·) X (probMatUnion Y Z) i j ≤
      probMatUnion (probMatMul (· * ·) X Y) (probMatMul (· * ·) X Z) i j :=
  probMatMul_superdist_left (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
    (fun _ ha _ hb _ hc ↦ mul_probUnion_le ha hb hc) hX hY hZ i j

theorem probMatMul_mul_superdist_right {V : Type*} [Fintype V] {X Y Z : Matrix V V ℝ}
    (hX : ∀ i j, X i j ∈ unitInterval) (hY : ∀ i j, Y i j ∈ unitInterval)
    (hZ : ∀ i j, Z i j ∈ unitInterval) (i j : V) :
    probMatMul (· * ·) (probMatUnion Y Z) X i j ≤
      probMatUnion (probMatMul (· * ·) Y X) (probMatMul (· * ·) Z X) i j :=
  probMatMul_superdist_right (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
    (fun _ ha _ hb _ hc ↦ probUnion_mul_le ha hb hc) hX hY hZ i j

theorem probMatMul_one_left {V : Type*} [Fintype V] [DecidableEq V] {mulOp : ℝ → ℝ → ℝ}
    (h0 : ∀ b ∈ unitInterval, mulOp 0 b = 0)
    (h1 : ∀ b ∈ unitInterval, mulOp 1 b = b)
    {Y : Matrix V V ℝ} (hY : ∀ i j, Y i j ∈ unitInterval) :
    probMatMul mulOp 1 Y = Y := by
  ext i j
  rw [probMatMul_apply, probUnionFinset_apply]
  have hprod : (∏ m : V, (1 - mulOp ((1 : Matrix V V ℝ) i m) (Y m j))) = 1 - Y i j := by
    rw [Fintype.prod_eq_single i]
    · rw [Matrix.one_apply_eq, h1 _ (hY i j)]
    · intro m hmi
      rw [Matrix.one_apply_ne (Ne.symm hmi), h0 _ (hY m j), sub_zero]
  change 1 - (∏ m : V, (1 - mulOp ((1 : Matrix V V ℝ) i m) (Y m j))) = Y i j
  rw [hprod]
  ring

theorem probMatMul_zero_left {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (h0 : ∀ b, mulOp 0 b = 0) (Y : Matrix V V ℝ) :
    probMatMul mulOp 0 Y = 0 := by
  ext i j
  simp [probMatMul_apply, probUnionFinset_apply, h0]

theorem probMatMul_zero_right {V : Type*} [Fintype V] {mulOp : ℝ → ℝ → ℝ}
    (h0 : ∀ a, mulOp a 0 = 0) (X : Matrix V V ℝ) :
    probMatMul mulOp X 0 = 0 := by
  ext i j
  simp [probMatMul_apply, probUnionFinset_apply, h0]

/-- Conservative maximum lower bound on probabilistic composition (Sec 4.1). -/
def probMatMulMax {V : Type*} [Fintype V] [Nonempty V] (mulOp : ℝ → ℝ → ℝ)
    (X Y : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun m ↦ mulOp (X i m) (Y m j)

theorem probMatMulMax_def {V : Type*} [Fintype V] [Nonempty V] (mulOp : ℝ → ℝ → ℝ)
    (X Y : Matrix V V ℝ) :
    probMatMulMax mulOp X Y =
      Matrix.of fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun m ↦ mulOp (X i m) (Y m j) := by
  rfl

@[simp]
theorem probMatMulMax_apply {V : Type*} [Fintype V] [Nonempty V] (mulOp : ℝ → ℝ → ℝ)
    (X Y : Matrix V V ℝ) (i j : V) :
    probMatMulMax mulOp X Y i j =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ mulOp (X i m) (Y m j) := by
  rfl

theorem probMatMulMax_le_probMatMul {V : Type*} [Fintype V] [Nonempty V] {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    {X Y : Matrix V V ℝ} (hX : ∀ i j, X i j ∈ unitInterval)
    (hY : ∀ i j, Y i j ∈ unitInterval) (i j : V) :
    probMatMulMax mulOp X Y i j ≤ probMatMul mulOp X Y i j := by
  rw [probMatMulMax_apply, probMatMul_apply]
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  exact le_probUnionFinset_of_mem
    (fun m' _ ↦ hMul _ (hX i m') _ (hY m' j)) hm

/-! ### 3. Iteration `W_k`, `P_k` and Formal Properties (Sec 4.1, 6.1–6.4) -/

/-- The `k`-hop probabilistic power `W_k`, with `W_0 = I`, `W_1 = W`, and
`W_{k+1} = W_k ⊗ W`. -/
def probPower {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | 1 => W
  | k + 2 => probMatMul mulOp (probPower W mulOp (k + 1)) W

@[simp]
theorem probPower_zero {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : probPower W mulOp 0 = 1 := by
  rfl

@[simp]
theorem probPower_one {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : probPower W mulOp 1 = W := by
  rfl

@[simp]
theorem probPower_succ_succ {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) (k : ℕ) :
    probPower W mulOp (k + 2) = probMatMul mulOp (probPower W mulOp (k + 1)) W := by
  rfl

theorem probPower_succ {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    probPower W mulOp (k + 1) = probMatMul mulOp (probPower W mulOp k) W := by
  cases k with
  | zero => contradiction
  | succ m => exact probPower_succ_succ W mulOp m

private theorem one_matrix_mem_unitInterval {V : Type*} [DecidableEq V] (i j : V) :
    (1 : Matrix V V ℝ) i j ∈ unitInterval := by
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne h]

theorem probPower_mem_unitInterval {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probPower W mulOp k i j ∈ unitInterval := by
  induction k generalizing i j with
  | zero => exact one_matrix_mem_unitInterval i j
  | succ k ih =>
    cases k with
    | zero => exact hW i j
    | succ m =>
      rw [probPower_succ_succ]
      exact probMatMul_mem_unitInterval hMul ih hW i j

theorem probPower_mono_weight {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW₁ : ∀ i j, W₁ i j ∈ unitInterval) (hW₂ : ∀ i j, W₂ i j ∈ unitInterval)
    (hW : ∀ i j, W₁ i j ≤ W₂ i j) (k : ℕ) (i j : V) :
    probPower W₁ mulOp k i j ≤ probPower W₂ mulOp k i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => exact hW i j
    | succ m =>
      rw [probPower_succ_succ, probPower_succ_succ]
      exact probMatMul_mono hMulUnit hMulMono
        (probPower_mem_unitInterval hMulUnit hW₁ (m + 1))
        (probPower_mem_unitInterval hMulUnit hW₂ (m + 1))
        hW₁ hW₂ ih hW i j

theorem probPower_lt_one_of_lt_one_of {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulLt : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, b < 1 → mulOp a b < 1)
    (hW : ∀ i j, W i j ∈ unitInterval) (hW_lt : ∀ i j, W i j < 1) (k : ℕ) (i j : V) :
    probPower W mulOp (k + 1) i j < 1 := by
  cases k with
  | zero => exact hW_lt i j
  | succ m =>
    rw [probPower_succ_succ, probMatMul_apply]
    refine probUnionFinset_lt_one fun x _ ↦ hMulLt _
      (probPower_mem_unitInterval hMulUnit hW (m + 1) i x) _ (hW x j) (hW_lt x j)

theorem probPower_lt_one_of_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, W i j ∈ unitInterval) (hW_lt : ∀ i j, W i j < 1)
    (k : ℕ) (i j : V) : probPower W (· * ·) (k + 1) i j < 1 :=
  probPower_lt_one_of_lt_one_of (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
    (fun a ha b hb hb1 ↦ by
      calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha.2 hb.1
        _ = b := one_mul b
        _ < 1 := hb1)
    hW hW_lt k i j

/-- Cumulative `K`-hop compromise probability matrix `P_K` (`P_0 = I`,
`P_{k+1} = P_k ⊕ W_{k+1}`). -/
def probReach {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | k + 1 => probMatUnion (probReach W mulOp k) (probPower W mulOp (k + 1))

@[simp]
theorem probReach_zero {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : probReach W mulOp 0 = 1 := by
  rfl

theorem probReach_succ {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) (k : ℕ) :
    probReach W mulOp (k + 1) =
      probMatUnion (probReach W mulOp k) (probPower W mulOp (k + 1)) := by
  rfl

@[simp]
theorem probReach_one {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (mulOp : ℝ → ℝ → ℝ) : probReach W mulOp 1 = probMatUnion 1 W := by
  rfl

/-- Boundedness (Sec 6.2): every entry of `P_k` lies in `[0, 1]`. -/
theorem probReach_mem_unitInterval {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probReach W mulOp k i j ∈ unitInterval := by
  induction k generalizing i j with
  | zero => exact one_matrix_mem_unitInterval i j
  | succ k ih =>
    rw [probReach_succ]
    exact probMatUnion_mem_unitInterval ih (probPower_mem_unitInterval hMul hW (k + 1)) i j

/-- Single-step monotonicity (Sec 6.1): `(P_k)_{ij} ≤ (P_{k+1})_{ij}`. -/
theorem probReach_le_succ {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probReach W mulOp k i j ≤ probReach W mulOp (k + 1) i j := by
  rw [probReach_succ]
  exact le_probMatUnion_left
    (fun x y ↦ (probReach_mem_unitInterval hMul hW k x y).2)
    (fun x y ↦ (probPower_mem_unitInterval hMul hW (k + 1) x y).1) i j

theorem probReach_monotone {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (i j : V) :
    Monotone fun k ↦ probReach W mulOp k i j :=
  monotone_nat_of_le_succ fun k ↦ probReach_le_succ hMul hW k i j

/-- Monotonicity (Sec 6.1): `k ≤ l → (P_k)_{ij} ≤ (P_l)_{ij}`. -/
theorem probReach_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) (i j : V) :
    probReach W mulOp k i j ≤ probReach W mulOp l i j :=
  probReach_monotone hMul hW i j hkl

theorem probPower_le_probReach {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probPower W mulOp k i j ≤ probReach W mulOp k i j := by
  cases k with
  | zero => simp
  | succ m =>
    rw [probReach_succ]
    exact le_probMatUnion_right
      (fun x y ↦ (probReach_mem_unitInterval hMul hW m x y).1)
      (fun x y ↦ (probPower_mem_unitInterval hMul hW (m + 1) x y).2) i j

theorem probReach_mono_weight {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW₁ : ∀ i j, W₁ i j ∈ unitInterval) (hW₂ : ∀ i j, W₂ i j ∈ unitInterval)
    (hW : ∀ i j, W₁ i j ≤ W₂ i j) (k : ℕ) (i j : V) :
    probReach W₁ mulOp k i j ≤ probReach W₂ mulOp k i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [probReach_succ, probReach_succ]
    exact probMatUnion_mono
      (fun x y ↦ (probReach_mem_unitInterval hMulUnit hW₂ k x y).2)
      (fun x y ↦ (probPower_mem_unitInterval hMulUnit hW₂ (k + 1) x y).2)
      ih (probPower_mono_weight hMulUnit hMulMono hW₁ hW₂ hW (k + 1)) i j

theorem probReach_diag_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) (k : ℕ) (i : V) :
    probReach W mulOp k i i = 1 := by
  induction k with
  | zero => simp [Matrix.one_apply_eq]
  | succ k ih =>
    rw [probReach_succ, probMatUnion_apply, ih, probUnion_one_left]

theorem probReach_offDiag_lt_one_of {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulLt : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, b < 1 → mulOp a b < 1)
    (hW : ∀ i j, W i j ∈ unitInterval) (hW_lt : ∀ i j, W i j < 1)
    (k : ℕ) {i j : V} (hij : i ≠ j) :
    probReach W mulOp k i j < 1 := by
  induction k with
  | zero => simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    rw [probReach_succ, probMatUnion_apply]
    exact probUnion_lt_one ih (probPower_lt_one_of_lt_one_of hMulUnit hMulLt hW hW_lt k i j)

theorem probReach_offDiag_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, W i j ∈ unitInterval) (hW_lt : ∀ i j, W i j < 1)
    (k : ℕ) {i j : V} (hij : i ≠ j) :
    probReach W (· * ·) k i j < 1 := by
  induction k with
  | zero => simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    rw [probReach_succ, probMatUnion_apply]
    exact probUnion_lt_one ih (probPower_lt_one_of_lt_one hW hW_lt k i j)

/-! ### 4. Convergence, Stopping, Algebraic Path & DAG Truncation (Sec 6.3–6.4) -/

/-- Entrywise limit matrix `P_∞ = lim_{k → ∞} P_k` defined via `⨆ k, (P_k)_{ij}`
(Sec 6.3). -/
noncomputable def probReachLimit {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ⨆ k : ℕ, probReach W mulOp k i j

theorem probReachLimit_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) :
    probReachLimit W mulOp = Matrix.of fun i j ↦ ⨆ k : ℕ, probReach W mulOp k i j := by
  rfl

@[simp]
theorem probReachLimit_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) (i j : V) :
    probReachLimit W mulOp i j = ⨆ k : ℕ, probReach W mulOp k i j := by
  rfl

private theorem probReach_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (i j : V) :
    BddAbove (Set.range fun k ↦ probReach W mulOp k i j) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (probReach_mem_unitInterval hMul hW k i j).2⟩

theorem probReach_le_probReachLimit {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probReach W mulOp k i j ≤ probReachLimit W mulOp i j := by
  rw [probReachLimit_apply]
  exact le_ciSup (probReach_bddAbove hMul hW i j) k

theorem probReachLimit_mem_unitInterval {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (i j : V) :
    probReachLimit W mulOp i j ∈ unitInterval := by
  refine ⟨?_, ?_⟩
  · exact le_trans (probReach_mem_unitInterval hMul hW 0 i j).1
      (probReach_le_probReachLimit hMul hW 0 i j)
  · rw [probReachLimit_apply]
    exact ciSup_le fun k ↦ (probReach_mem_unitInterval hMul hW k i j).2

/-- Monotone bounded convergence (Sec 6.3): `(P_k)_{ij} → (P_∞)_{ij}` as `k → ∞`. -/
theorem tendsto_probReach_probReachLimit {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (i j : V) :
    Filter.Tendsto (fun k ↦ probReach W mulOp k i j) Filter.atTop
      (nhds (probReachLimit W mulOp i j)) := by
  rw [probReachLimit_apply]
  exact tendsto_atTop_ciSup (probReach_monotone hMul hW i j) (probReach_bddAbove hMul hW i j)

theorem probReach_succ_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) (k : ℕ) (i j : V) :
    probReach W mulOp (k + 1) i j - probReach W mulOp k i j =
      (1 - probReach W mulOp k i j) * probPower W mulOp (k + 1) i j := by
  rw [probReach_succ, probMatUnion_apply, probUnion_apply]
  ring

/-- Stopping fixed-point consequence (Sec 6.3): `P_{k+1} = P_k` implies `(W_{k+1})_{ij} = 0`
wherever `(P_k)_{ij} < 1`. -/
theorem probReach_stopping_imp_power_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ} {k : ℕ} {i j : V}
    (hstop : probReach W mulOp (k + 1) = probReach W mulOp k)
    (hlt : probReach W mulOp k i j < 1) :
    probPower W mulOp (k + 1) i j = 0 := by
  have hsub : (1 - probReach W mulOp k i j) * probPower W mulOp (k + 1) i j = 0 := by
    rw [← probReach_succ_sub_eq, hstop, sub_self]
  have hne : 1 - probReach W mulOp k i j ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Stopping fixed-point characterization: `P_{k+1} = P_k` iff `(W_{k+1})_{ij} = 0` wherever
`(P_k)_{ij} ≠ 1`. -/
theorem probReach_stopping_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ) (k : ℕ) :
    probReach W mulOp (k + 1) = probReach W mulOp k ↔
      ∀ i j : V, probReach W mulOp k i j ≠ 1 → probPower W mulOp (k + 1) i j = 0 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [probReach_succ, probMatUnion_apply, probUnion_eq_left_iff, or_iff_not_imp_left]

/-- Under `[0, 1]` closure, `P_{k+1} = P_k` iff `(W_{k+1})_{ij} = 0` wherever `(P_k)_{ij} < 1`.
-/
theorem probReach_stopping_iff_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) :
    probReach W mulOp (k + 1) = probReach W mulOp k ↔
      ∀ i j : V, probReach W mulOp k i j < 1 → probPower W mulOp (k + 1) i j = 0 := by
  rw [probReach_stopping_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hle : probReach W mulOp k i j ≤ 1 := (probReach_mem_unitInterval hMul hW k i j).2
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hlt ↦ h hlt.2, fun h hne ↦ h ⟨hle, hne⟩⟩

/-- Entrywise supremum norm `‖X - Y‖_∞` used in the stopping rule (Sec 4.1). -/
def supNormDiff {V : Type*} [Fintype V] [Nonempty V] (X Y : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ |X p.1 p.2 - Y p.1 p.2|

theorem supNormDiff_def {V : Type*} [Fintype V] [Nonempty V] (X Y : Matrix V V ℝ) :
    supNormDiff X Y =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ |X p.1 p.2 - Y p.1 p.2| := by
  rfl

@[simp]
theorem supNormDiff_apply {V : Type*} [Fintype V] [Nonempty V] (X Y : Matrix V V ℝ) :
    supNormDiff X Y =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ |X p.1 p.2 - Y p.1 p.2| := by
  rfl

theorem abs_sub_le_supNormDiff {V : Type*} [Fintype V] [Nonempty V]
    (X Y : Matrix V V ℝ) (i j : V) : |X i j - Y i j| ≤ supNormDiff X Y := by
  rw [supNormDiff_apply]
  exact Finset.le_sup' (fun p : V × V ↦ |X p.1 p.2 - Y p.1 p.2|) (Finset.mem_univ (i, j))

theorem supNormDiff_nonneg {V : Type*} [Fintype V] [Nonempty V] (X Y : Matrix V V ℝ) :
    0 ≤ supNormDiff X Y := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact le_trans (abs_nonneg _) (abs_sub_le_supNormDiff X Y v v)

theorem supNormDiff_lt_iff {V : Type*} [Fintype V] [Nonempty V]
    {X Y : Matrix V V ℝ} {ε : ℝ} :
    supNormDiff X Y < ε ↔ ∀ i j : V, |X i j - Y i j| < ε := by
  rw [supNormDiff_apply, Finset.sup'_lt_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

theorem exists_supNormDiff_probReach_lt {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      supNormDiff (probReach W mulOp (k + 1)) (probReach W mulOp k) < ε := by
  have hlim : ∀ p : V × V, Filter.Tendsto
      (fun k ↦ probReach W mulOp (k + 1) p.1 p.2 - probReach W mulOp k p.1 p.2)
      Filter.atTop (nhds 0) := by
    intro p
    have h1 := tendsto_probReach_probReachLimit hMul hW p.1 p.2
    have h2 : Filter.Tendsto (fun k ↦ probReach W mulOp (k + 1) p.1 p.2) Filter.atTop
        (nhds (probReachLimit W mulOp p.1 p.2)) :=
      h1.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [sub_self] using h2.sub h1
  have hev : ∀ p : V × V, ∀ᶠ k in Filter.atTop,
      |probReach W mulOp (k + 1) p.1 p.2 - probReach W mulOp k p.1 p.2| < ε := by
    intro p
    have hgt : Set.Iio ε ∈ nhds (|(0 : ℝ)|) := by
      rw [abs_zero]
      exact Iio_mem_nhds hε
    exact (hlim p).abs.eventually hgt
  have hall : ∀ᶠ k in Filter.atTop, ∀ p ∈ (Finset.univ : Finset (V × V)),
      |probReach W mulOp (k + 1) p.1 p.2 - probReach W mulOp k p.1 p.2| < ε :=
    (Filter.eventually_all.mpr hev).mono fun k hk p _ ↦ hk p
  rw [Filter.eventually_atTop] at hall
  obtain ⟨K, hK⟩ := hall
  exact ⟨K, fun k hk ↦ supNormDiff_lt_iff.mpr fun i j ↦ hK k hk (i, j) (Finset.mem_univ _)⟩

/-- Algebraic-path closure inequality (Sec 6.4): `P_k ⊗ W ≤ P_{k+1}` entrywise. -/
theorem probMatMul_probReach_le_probReach_succ {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hSuperRight : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, ∀ c ∈ unitInterval,
      mulOp (probUnion b c) a ≤ probUnion (mulOp b a) (mulOp c a))
    (h0l : ∀ b ∈ unitInterval, mulOp 0 b = 0)
    (h1l : ∀ b ∈ unitInterval, mulOp 1 b = b)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probMatMul mulOp (probReach W mulOp k) W i j ≤ probReach W mulOp (k + 1) i j := by
  induction k generalizing i j with
  | zero =>
    rw [probReach_zero, probMatMul_one_left h0l h1l hW, probReach_one]
    exact le_probMatUnion_right (fun x y ↦ (one_matrix_mem_unitInterval x y).1)
      (fun x y ↦ (hW x y).2) i j
  | succ k ih =>
    rw [probReach_succ W mulOp k]
    calc
      probMatMul mulOp (probMatUnion (probReach W mulOp k) (probPower W mulOp (k + 1))) W i j
        ≤ probMatUnion (probMatMul mulOp (probReach W mulOp k) W)
            (probMatMul mulOp (probPower W mulOp (k + 1)) W) i j :=
          probMatMul_superdist_right hMulUnit hSuperRight hW
            (probReach_mem_unitInterval hMulUnit hW k)
            (probPower_mem_unitInterval hMulUnit hW (k + 1)) i j
      _ = probMatUnion (probMatMul mulOp (probReach W mulOp k) W)
            (probPower W mulOp (k + 2)) i j := by
          rw [← probPower_succ_succ W mulOp k]
      _ ≤ probMatUnion (probReach W mulOp (k + 1)) (probPower W mulOp (k + 2)) i j :=
          probMatUnion_mono
            (fun x y ↦ (probReach_mem_unitInterval hMulUnit hW (k + 1) x y).2)
            (fun x y ↦ (probPower_mem_unitInterval hMulUnit hW (k + 2) x y).2)
            ih (fun _ _ ↦ le_rfl) i j
      _ = probReach W mulOp (k + 2) i j := by
          rw [probReach_succ W mulOp (k + 1), probReach_succ W mulOp k]

theorem probReach_le_probReach_union_mul {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probReach W mulOp k i j ≤
      probMatUnion (probReach W mulOp k) (probMatMul mulOp (probReach W mulOp k) W) i j :=
  le_probMatUnion_left (fun x y ↦ (probReach_mem_unitInterval hMulUnit hW k x y).2)
    (fun x y ↦ (probMatMul_mem_unitInterval hMulUnit
      (probReach_mem_unitInterval hMulUnit hW k) hW x y).1) i j

theorem probReach_succ_le_probReach_union_mul {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (h0l : ∀ b ∈ unitInterval, mulOp 0 b = 0)
    (h1l : ∀ b ∈ unitInterval, mulOp 1 b = b)
    (hW : ∀ i j, W i j ∈ unitInterval) (k : ℕ) (i j : V) :
    probReach W mulOp (k + 1) i j ≤
      probMatUnion (probReach W mulOp k) (probMatMul mulOp (probReach W mulOp k) W) i j := by
  rw [probReach_succ]
  refine probMatUnion_mono
    (fun x y ↦ (probReach_mem_unitInterval hMulUnit hW k x y).2)
    (fun x y ↦ (probMatMul_mem_unitInterval hMulUnit
      (probReach_mem_unitInterval hMulUnit hW k) hW x y).2)
    (fun _ _ ↦ le_rfl) ?_ i j
  intro x y
  cases k with
  | zero =>
    rw [probReach_zero, probPower_one, probMatMul_one_left h0l h1l hW]
  | succ m =>
    rw [probPower_succ_succ]
    exact probMatMul_mono hMulUnit hMulMono
      (probPower_mem_unitInterval hMulUnit hW (m + 1))
      (probReach_mem_unitInterval hMulUnit hW (m + 1))
      hW hW (probPower_le_probReach hMulUnit hW (m + 1)) (fun _ _ ↦ le_rfl) x y

/-- Limit algebraic-path closure inequality (Sec 6.4): `P_∞ ⊗ W ≤ P_∞` under `(· * ·)`. -/
theorem probMatMul_probReachLimit_le {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : ∀ i j, W i j ∈ unitInterval) (i j : V) :
    probMatMul (· * ·) (probReachLimit W (· * ·)) W i j ≤
      probReachLimit W (· * ·) i j := by
  have hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a * b ∈ unitInterval :=
    fun _ ha _ hb ↦ mul_mem_unitInterval ha hb
  have htend : Filter.Tendsto
      (fun k ↦ probMatMul (· * ·) (probReach W (· * ·) k) W i j) Filter.atTop
      (nhds (probMatMul (· * ·) (probReachLimit W (· * ·)) W i j)) := by
    simp only [probMatMul_apply, probUnionFinset_apply]
    refine tendsto_const_nhds.sub (tendsto_finsetProd Finset.univ fun m _ ↦ ?_)
    exact tendsto_const_nhds.sub
      ((tendsto_probReach_probReachLimit hMulUnit hW i m).mul tendsto_const_nhds)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
  have hstep := probMatMul_probReach_le_probReach_succ hMulUnit
    (fun _ ha _ hb _ hc ↦ probUnion_mul_le ha hb hc)
    (fun b _ ↦ zero_mul b) (fun b _ ↦ one_mul b) hW k i j
  exact le_trans hstep (probReach_le_probReachLimit hMulUnit hW (k + 1) i j)

private theorem reachesExact_of_probPower_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, W i j ∈ unitInterval)
    (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) :
    ∀ k i j, probPower W mulOp k i j ≠ 0 → Relation.ReachesExact D.Adj k i j := by
  have hadj_of_ne : ∀ u v, W u v ≠ 0 → D.Adj u v := by
    intro u v hne
    by_contra hnot
    have hle := hW_le u v
    rw [D.adjMatrix_apply_of_not_adj hnot] at hle
    exact hne (le_antisymm hle (hW u v).1)
  intro k
  induction k with
  | zero =>
    intro i j hne
    rw [probPower_zero] at hne
    by_cases hij : i = j
    · subst hij; exact (Relation.reachesExact_zero D.Adj i i).mpr rfl
    · exact absurd (Matrix.one_apply_ne hij) hne
  | succ k ih =>
    cases k with
    | zero =>
      intro i j hne
      rw [probPower_one] at hne
      exact Relation.ReachesExact.of_rel (hadj_of_ne i j hne)
    | succ m =>
      intro i j hne
      rw [probPower_succ_succ, probMatMul_apply, probUnionFinset_apply] at hne
      have hex : ∃ x : V, mulOp (probPower W mulOp (m + 1) i x) (W x j) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hprod : ∏ x : V, (1 - mulOp (probPower W mulOp (m + 1) i x) (W x j)) = 1 :=
          Finset.prod_eq_one fun x _ ↦ by rw [hnone x, sub_zero]
        exact hne (by linarith)
      obtain ⟨x, hx⟩ := hex
      have h1 : probPower W mulOp (m + 1) i x ≠ 0 := fun h0 ↦ hx (by rw [h0, h0l])
      have h2 : W x j ≠ 0 := fun h0 ↦ hx (by rw [h0, h0r])
      exact (ih i x h1).tail (hadj_of_ne x j h2)

private theorem exists_arrowWalk_length_eq_of_reachesExact {V : Type*} {D : Digraph V} :
    ∀ {k : ℕ} {i j : V}, Relation.ReachesExact D.Adj k i j →
      ∃ p : TauCeti.ArrowWalk D.AdjHom i j, p.length = k
  | 0, i, j, h => by
    rw [Relation.reachesExact_zero] at h
    subst h
    exact ⟨TauCeti.ArrowWalk.nil i, rfl⟩
  | k + 1, i, j, h => by
    rw [Relation.reachesExact_succ_right] at h
    obtain ⟨z, hiz, hzj⟩ := h
    obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_of_reachesExact hiz
    exact ⟨p.cons ⟨hzj⟩, by simp [hp]⟩

/-- Acyclic finite stabilization of `W_k` (Sec 6.3): on a DAG, `W_k = 0` for `k ≥ |V|`. -/
theorem isAcyclic_probPower_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, W i j ∈ unitInterval)
    (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {k : ℕ} (hk : Fintype.card V ≤ k) : probPower W mulOp k = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_contra hne
  have hreach := reachesExact_of_probPower_ne_zero hW hW_le h0l h0r k i j hne
  obtain ⟨p, hlen⟩ := exists_arrowWalk_length_eq_of_reachesExact hreach
  have hpath : p.IsPath := hD.isPath_arrowWalk p
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hpath
  have hvlen : p.vertices.length = k + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
      List.length_map, TauCeti.ArrowWalk.length_arrows, hlen]
  have hcard : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  omega

/-- Acyclic finite stabilization of `P_k` (Sec 6.3): `P_k = P_{|V| - 1}` for all
`k ≥ |V| - 1`. -/
theorem isAcyclic_probReach_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, W i j ∈ unitInterval)
    (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    probReach W mulOp k = probReach W mulOp (Fintype.card V - 1) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    ext i; exact isEmptyElim i
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have hpow : probPower W mulOp (Fintype.card V - 1 + d + 1) = 0 :=
        isAcyclic_probPower_eq_zero hD hW hW_le h0l h0r (by omega)
      rw [show Fintype.card V - 1 + (d + 1) = (Fintype.card V - 1 + d) + 1 by omega,
        probReach_succ, hpow, probMatUnion_zero_right, ih (by omega)]

theorem isAcyclic_probReachLimit_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval)
    (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) :
    probReachLimit W mulOp = probReach W mulOp (Fintype.card V - 1) := by
  ext i j
  refine le_antisymm ?_ (probReach_le_probReachLimit hMulUnit hW (Fintype.card V - 1) i j)
  rw [probReachLimit_apply]
  refine ciSup_le fun k ↦ ?_
  by_cases hk : k ≤ Fintype.card V - 1
  · exact probReach_mono hMulUnit hW hk i j
  · rw [isAcyclic_probReach_eq_card_sub_one hD hW hW_le h0l h0r (by omega)]

/-- If `W_k = 0` for some `k ≥ 1` and `mulOp 0 b = 0`, then `W_m = 0` for all `m ≥ k`. -/
theorem probPower_eq_zero_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ} (h0l : ∀ b, mulOp 0 b = 0)
    {k : ℕ} (hk : 1 ≤ k) (hzero : probPower W mulOp k = 0) :
    ∀ m : ℕ, k ≤ m → probPower W mulOp m = 0 := by
  intro m hkm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hzero
  | succ d ih =>
    have hk1 : 1 ≤ k + d := Nat.le_trans hk (Nat.le_add_right k d)
    rw [← Nat.add_assoc, probPower_succ W mulOp hk1, ih, probMatMul_zero_left h0l]

/-- Once the `(k + 1)`-hop layer vanishes (`W_{k+1} = 0`), `P_m = P_k` for all `m ≥ k`. -/
theorem probReach_stabilizes_of_power_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ} (h0l : ∀ b, mulOp 0 b = 0)
    (k : ℕ) (hzero : probPower W mulOp (k + 1) = 0) :
    ∀ m : ℕ, k ≤ m → probReach W mulOp m = probReach W mulOp k := by
  intro m hkm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : probPower W mulOp (k + d + 1) = 0 :=
      probPower_eq_zero_of_eq_zero h0l (Nat.le_add_left 1 k) hzero (k + d + 1) (by omega)
    rw [← Nat.add_assoc, probReach_succ, hpow, probMatUnion_zero_right, ih]

/-- Stopping-test soundness on acyclic digraphs with sub-unit weights: if `D` is acyclic and
`W < 1` entrywise, then `P_{k+1} = P_k` implies `P_m = P_k` for all `m ≥ k`. -/
theorem isAcyclic_probReach_stabilizes_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulLt : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, b < 1 → mulOp a b < 1)
    (hW : ∀ i j, W i j ∈ unitInterval) (hW_lt : ∀ i j, W i j < 1)
    (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {k : ℕ} (hstop : probReach W mulOp (k + 1) = probReach W mulOp k) :
    ∀ m : ℕ, k ≤ m → probReach W mulOp m = probReach W mulOp k := by
  have hzero : probPower W mulOp (k + 1) = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_contra hne
      have hreach := reachesExact_of_probPower_ne_zero hW hW_le h0l h0r (k + 1) i i hne
      exact hD i hreach.transGen_of_succ
    · have hlt := probReach_offDiag_lt_one_of hMulUnit hMulLt hW hW_lt k hij
      exact probReach_stopping_imp_power_zero hstop hlt
  exact probReach_stabilizes_of_power_eq_zero h0l k hzero

/-! ### 5. Susceptibility and Blast-Radius Metrics (Sec 5) -/

/-- Lateral-Movement Susceptibility (`LMS_K`), the mean of off-diagonal entries of `P`
(Sec 5.1). -/
noncomputable def lms {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, if i ≠ j then P i j else 0) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

theorem lms_def {V : Type*} [Fintype V] [DecidableEq V] :
    (lms : Matrix V V ℝ → ℝ) = fun P ↦
      (∑ i : V, ∑ j : V, if i ≠ j then P i j else 0) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rfl

theorem lms_apply {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    lms P = (∑ i : V, ∑ j : V, if i ≠ j then P i j else 0) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rfl

/-- Blast-Radius Estimate (`BRE_K`), the mean of all entries of `P` as a percentage (Sec 5.2). -/
noncomputable def bre {V : Type*} [Fintype V] (P : Matrix V V ℝ) : ℝ :=
  ((∑ i : V, ∑ j : V, P i j) / ((Fintype.card V : ℝ) ^ 2)) * 100

theorem bre_def {V : Type*} [Fintype V] :
    (bre : Matrix V V ℝ → ℝ) = fun P ↦
      ((∑ i : V, ∑ j : V, P i j) / ((Fintype.card V : ℝ) ^ 2)) * 100 := by
  rfl

theorem bre_apply {V : Type*} [Fintype V] (P : Matrix V V ℝ) :
    bre P = ((∑ i : V, ∑ j : V, P i j) / ((Fintype.card V : ℝ) ^ 2)) * 100 := by
  rfl

private theorem card_mul_card_sub_one_nonneg (n : ℕ) :
    0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · have h1 : (0 : ℝ) ≤ (n + 2 : ℕ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    exact mul_nonneg h1 h2

private theorem sum_offDiag_ones {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 1 ≤ Fintype.card V) :
    (∑ i : V, ∑ j : V, if i ≠ j then (1 : ℝ) else 0) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hinner : ∀ i : V,
      (∑ j : V, if i ≠ j then (1 : ℝ) else 0) = (Fintype.card V : ℝ) - 1 := by
    intro i
    have heq : (∑ j : V, if i ≠ j then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_erase, ne_comm]
    rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hcard, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem lms_nonneg {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : ∀ i j, i ≠ j → 0 ≤ P i j) : 0 ≤ lms P := by
  rw [lms_apply]
  refine div_nonneg ?_ (card_mul_card_sub_one_nonneg (Fintype.card V))
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hij
  · exact hP i j hij
  · exact le_rfl

theorem lms_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hP : ∀ i j, i ≠ j → P i j ∈ unitInterval) : lms P ≤ 1 := by
  rw [lms_apply]
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.mpr hcard
    nlinarith
  rw [div_le_one hden_pos, ← sum_offDiag_ones hcard.le]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hij
  · exact (hP i j hij).2
  · exact le_rfl

theorem lms_mono {V : Type*} [Fintype V] [DecidableEq V] {P Q : Matrix V V ℝ}
    (hPQ : ∀ i j, i ≠ j → P i j ≤ Q i j) : lms P ≤ lms Q := by
  simp only [lms_apply]
  refine div_le_div_of_nonneg_right ?_ (card_mul_card_sub_one_nonneg (Fintype.card V))
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hij
  · exact hPQ i j hij
  · exact le_rfl

theorem bre_nonneg {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : 0 ≤ bre P := by
  rw [bre_apply]
  refine mul_nonneg (div_nonneg ?_ (sq_nonneg _)) (by norm_num)
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP i j

theorem card_div_le_bre {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hdiag : ∀ i, P i i = 1) (hP : ∀ i j, 0 ≤ P i j) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) ^ 2) * 100 ≤ bre P := by
  rw [bre_apply]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)
  calc
    (Fintype.card V : ℝ) = ∑ i : V, P i i := by
      simp [hdiag]
    _ ≤ ∑ i : V, ∑ j : V, P i j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.single_le_sum (fun j _ ↦ hP i j) (Finset.mem_univ i)

theorem hundred_div_card_le_bre {V : Type*} [Fintype V] [Nonempty V] {P : Matrix V V ℝ}
    (hdiag : ∀ i, P i i = 1) (hP : ∀ i j, 0 ≤ P i j) :
    100 / (Fintype.card V : ℝ) ≤ bre P := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := card_div_le_bre hdiag hP
  have heq : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) ^ 2) * 100 =
      100 / (Fintype.card V : ℝ) := by
    field_simp
  rwa [heq] at h

theorem bre_le_hundred {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : ∀ i j, P i j ≤ 1) : bre P ≤ 100 := by
  rw [bre_apply]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      exact sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV))
    have hsum : (∑ i : V, ∑ j : V, P i j) ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc
        ∑ i : V, ∑ j : V, P i j ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hP i j
        _ = (Fintype.card V : ℝ) ^ 2 := by
          simp [sq]
    have hdiv : (∑ i : V, ∑ j : V, P i j) / ((Fintype.card V : ℝ) ^ 2) ≤ 1 :=
      (div_le_one hpos).mpr hsum
    linarith

theorem bre_mono {V : Type*} [Fintype V] {P Q : Matrix V V ℝ}
    (hPQ : ∀ i j, P i j ≤ Q i j) : bre P ≤ bre Q := by
  simp only [bre_apply]
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPQ i j) (sq_nonneg _))
    (by norm_num)

theorem bre_eq_lms_of_diag_one {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hdiag : ∀ i, P i i = 1) :
    bre P = ((1 + ((Fintype.card V : ℝ) - 1) * lms P) / (Fintype.card V : ℝ)) * 100 := by
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.mpr hcard
    linarith
  have hsplit : (∑ i : V, ∑ j : V, P i j) =
      (Fintype.card V : ℝ) + ∑ i : V, ∑ j : V, if i ≠ j then P i j else 0 := by
    have hrow : ∀ i : V,
        (∑ j : V, P i j) = 1 + ∑ j : V, if i ≠ j then P i j else 0 := by
      intro i
      have heq : (∑ j : V, P i j) = P i i + ∑ j ∈ Finset.univ.erase i, P i j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [heq, hdiag i]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_erase, ne_comm]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [bre_apply, lms_apply, hsplit]
  field_simp

theorem lms_probReach_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) :
    lms (probReach W mulOp k) ≤ lms (probReach W mulOp l) :=
  lms_mono fun i j _ ↦ probReach_mono hMul hW hkl i j

theorem bre_probReach_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) :
    bre (probReach W mulOp k) ≤ bre (probReach W mulOp l) :=
  bre_mono fun i j ↦ probReach_mono hMul hW hkl i j

theorem lms_probReach_mono_weight {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW₁ : ∀ i j, W₁ i j ∈ unitInterval) (hW₂ : ∀ i j, W₂ i j ∈ unitInterval)
    (hW : ∀ i j, W₁ i j ≤ W₂ i j) (k : ℕ) :
    lms (probReach W₁ mulOp k) ≤ lms (probReach W₂ mulOp k) :=
  lms_mono fun i j _ ↦ probReach_mono_weight hMulUnit hMulMono hW₁ hW₂ hW k i j

theorem bre_probReach_mono_weight {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW₁ : ∀ i j, W₁ i j ∈ unitInterval) (hW₂ : ∀ i j, W₂ i j ∈ unitInterval)
    (hW : ∀ i j, W₁ i j ≤ W₂ i j) (k : ℕ) :
    bre (probReach W₁ mulOp k) ≤ bre (probReach W₂ mulOp k) :=
  bre_mono fun i j ↦ probReach_mono_weight hMulUnit hMulMono hW₁ hW₂ hW k i j

end Papers.arxiv_2508_21005
