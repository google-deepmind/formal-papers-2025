module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.Model
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Algebra.Spectrum


/-!
# Multi-Step Markov Chain Transition Matrices $\mathcal{Q}$ and $Q$

This module formalizes the finite-state Markov chain state spaces and transition matrices
$\mathcal{Q}$ (`\eqref{eq:transitionmatrixQ}`) and $Q$ (`\eqref{def:matrixQ}`) associated with
the $(k_m - 1)$-step connectivity process along a fixed ray in Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 2.1):

1. **State spaces and shift operator**:
   `State km` (`Fin km → Bool`), `zeroState km`, `oneState km`, `NonzeroState km`, and
   `shiftBoolVec x b`.
2. **Transition matrices $\mathcal{Q}$ and $Q$**:
   `surviveProb`, `fullTransMatrix`, `transMatrix`, nonnegativity, row-stochasticity of
   $\mathcal{Q}$, block-triangular matrix powers `fullTransMatrix_pow_nonzero`, attractiveness and
   monotonicity of $Q^n \mathbf{1}$ (`transMatrix_pow_oneVec_props`), and the operator norm
   identity `norm_transMatrix_pow_eq`.

## Main declarations

- `Papers.arxiv_2510_03922.State`, `Papers.arxiv_2510_03922.NonzeroState`:
  state spaces $\{0, 1\}^{k_m}$ and $\{0, 1\}^{k_m} \setminus \{\mathbf{0}\}$.
- `Papers.arxiv_2510_03922.fullTransMatrix`, `Papers.arxiv_2510_03922.transMatrix`:
  full Markov transition matrix $\mathcal{Q}$ and restricted submatrix $Q$.
- `Papers.arxiv_2510_03922.transMatrix_pow_oneVec_props`,
  `Papers.arxiv_2510_03922.norm_transMatrix_pow_eq`: attractiveness, monotonicity, and
  operator norm identity $\|Q(\mathbf{p})^n\|_1 = (Q(\mathbf{p})^n \mathbf{1})(\mathbf{1})$.

## Source correspondence

- `multirange251208.tex`, Section 1 eq. `\eqref{def:matrixQ}`
  (lines 116–127) and Section 2.1 (lines 329–380).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ENNReal unitInterval Matrix.Norms.Operator

namespace Papers.arxiv_2510_03922

/-! ### 1. State space and shift operation -/

section StateSpace

/-- Binary window state space $\{0, 1\}^{k_m}$. -/
abbrev State (km : ℕ) : Type := Fin km → Bool

/-- The absorbing all-zero state $\mathbf{0} \in \{0, 1\}^{k_m}$. -/
def zeroState (km : ℕ) : State km := fun _ ↦ false

@[simp]
theorem zeroState_apply (km : ℕ) (i : Fin km) : zeroState km i = false := rfl

/-- The maximal all-one initial state $\mathbf{1} \in \{0, 1\}^{k_m}$. -/
def oneState (km : ℕ) : State km := fun _ ↦ true

@[simp]
theorem oneState_apply (km : ℕ) (i : Fin km) : oneState km i = true := rfl

/-- The non-absorbing state space $\{0, 1\}^{k_m} \setminus \{\mathbf{0}\}$. -/
abbrev NonzeroState (km : ℕ) : Type := { x : State km // x ≠ zeroState km }

theorem zeroState_le {km : ℕ} (x : State km) : zeroState km ≤ x :=
  fun _ ↦ Bool.false_le _

theorem le_oneState {km : ℕ} (x : State km) : x ≤ oneState km :=
  fun _ ↦ Bool.le_true _

theorem oneState_ne_zeroState {km : ℕ} (hkm : 0 < km) : oneState km ≠ zeroState km := by
  intro h
  have := congrFun h ⟨0, hkm⟩
  simp at this

instance instNonemptyNonzeroState {km : ℕ} [NeZero km] : Nonempty (NonzeroState km) :=
  ⟨⟨oneState km, oneState_ne_zeroState (NeZero.pos km)⟩⟩

/-- Left-shift of a length-`km` binary window appending `b` at the last coordinate. -/
def shiftBoolVec {km : ℕ} (x : State km) (b : Bool) : State km :=
  fun i ↦ if h : i.1 + 1 < km then x ⟨i.1 + 1, h⟩ else b

theorem shiftBoolVec_def {km : ℕ} (x : State km) (b : Bool) :
    shiftBoolVec x b = fun i ↦ if h : i.1 + 1 < km then x ⟨i.1 + 1, h⟩ else b := rfl

@[simp]
theorem shiftBoolVec_last {km : ℕ} (hkm : 0 < km) (x : State km) (b : Bool) :
    shiftBoolVec x b ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩ = b := by
  simp only [shiftBoolVec]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem shiftBoolVec_castSucc {km : ℕ} (x : State km) (b : Bool) (i : Fin km)
    (hi : i.1 + 1 < km) :
    shiftBoolVec x b i = x ⟨i.1 + 1, hi⟩ := by
  simp [shiftBoolVec, hi]

theorem shiftBoolVec_zeroState {km : ℕ} :
    shiftBoolVec (zeroState km) false = zeroState km := by
  ext i
  simp only [shiftBoolVec, zeroState]
  split_ifs <;> rfl

theorem shiftBoolVec_mono {km : ℕ} {x y : State km} (hxy : x ≤ y) {b₁ b₂ : Bool} (hb : b₁ ≤ b₂) :
    shiftBoolVec x b₁ ≤ shiftBoolVec y b₂ := by
  intro i
  simp only [shiftBoolVec]
  split_ifs with h
  · exact hxy ⟨i.1 + 1, h⟩
  · exact hb

theorem shiftBoolVec_true_ne_zeroState {km : ℕ} (hkm : 0 < km) (x : State km) :
    shiftBoolVec x true ≠ zeroState km := by
  intro h
  have := congrFun h ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩
  simp [shiftBoolVec_last hkm] at this

end StateSpace

/-! ### 2. Transition matrices $\mathcal{Q}$ and $Q$ -/

section TransitionMatrices

/-- One-step failure probability $\prod_{j=1}^m (1 - p_j)^{x_{k_m - k_j + 1}}$ in
`\eqref{def:matrixQ}` and `\eqref{eq:transitionmatrixQ}`. -/
noncomputable def surviveProb {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x : State km) : ℝ :=
  ∏ j : Fin m,
    if h : km - k j < km then
      if x ⟨km - k j, h⟩ then 1 - (p j : ℝ) else 1
    else 1

theorem surviveProb_def {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x : State km) :
    surviveProb k p x =
      ∏ j : Fin m,
        if h : km - k j < km then
          if x ⟨km - k j, h⟩ then 1 - (p j : ℝ) else 1
        else 1 := rfl

theorem surviveProb_nonneg {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x : State km) : 0 ≤ surviveProb k p x := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (p j).2.2
  · exact zero_le_one
  · exact zero_le_one

private theorem finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hg_nonneg : 0 ≤ g a := le_trans ha0 hag
    nlinarith

theorem surviveProb_le_one {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x : State km) : surviveProb k p x ≤ 1 := by
  refine finset_prod_le_one_real Finset.univ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · split_ifs
    · exact sub_nonneg.mpr (p j).2.2
    · exact zero_le_one
    · exact zero_le_one
  · split_ifs
    · exact sub_le_self 1 (p j).2.1
    · exact le_rfl
    · exact le_rfl

@[simp]
theorem surviveProb_zeroState {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval) (km : ℕ) :
    surviveProb k p (zeroState km) = 1 := by
  simp [surviveProb, zeroState]

theorem surviveProb_antitone_state {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} {x y : State km} (hxy : x ≤ y) :
    surviveProb k p y ≤ surviveProb k p x := by
  refine finset_prod_le_prod_real Finset.univ _ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · split_ifs
    · exact sub_nonneg.mpr (p j).2.2
    · exact zero_le_one
    · exact zero_le_one
  · split_ifs with h1 h2 h3
    · exact le_rfl
    · exact sub_le_self 1 (p j).2.1
    · have hle := hxy ⟨km - k j, h1⟩
      rw [Bool.not_eq_true] at h2
      rw [h2] at hle
      exact absurd (hle ‹x ⟨km - k j, h1⟩ = true›) Bool.false_ne_true
    · exact le_rfl
    · exact le_rfl

theorem surviveProb_antitone_prob {m : ℕ} (k : Fin m → ℕ) {p q : Fin m → unitInterval}
    (hpq : p ≤ q) {km : ℕ} (x : State km) :
    surviveProb k q x ≤ surviveProb k p x := by
  refine finset_prod_le_prod_real Finset.univ _ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · split_ifs
    · exact sub_nonneg.mpr (q j).2.2
    · exact zero_le_one
    · exact zero_le_one
  · split_ifs
    · exact sub_le_sub_left (Subtype.coe_le_coe.mpr (hpq j)) 1
    · exact le_rfl
    · exact le_rfl

private theorem continuous_finset_prod_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun a ↦ ∏ j ∈ s, f j a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert x s hx ih =>
    have heq : (fun a ↦ ∏ j ∈ insert x s, f j a) = fun a ↦ f x a * ∏ j ∈ s, f j a := by
      ext a
      rw [Finset.prod_insert hx]
    rw [heq]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem continuous_surviveProb {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (x : State km) :
    Continuous (fun p : Fin m → unitInterval ↦ surviveProb k p x) := by
  unfold surviveProb
  refine continuous_finset_prod_real Finset.univ _ fun j _ ↦ ?_
  split_ifs
  · exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply j))
  · exact continuous_const
  · exact continuous_const

/-- Full Markov chain transition matrix $\mathcal{Q}(\mathbf{x}, \mathbf{y})$ on $\{0, 1\}^{k_m}$
from `\eqref{eq:transitionmatrixQ}`. -/
noncomputable def fullTransMatrix {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} : Matrix (State km) (State km) ℝ :=
  fun x y ↦
    if y = shiftBoolVec x false then surviveProb k p x
    else if y = shiftBoolVec x true then 1 - surviveProb k p x
    else 0

theorem fullTransMatrix_def {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x y : State km) :
    fullTransMatrix k p x y =
      if y = shiftBoolVec x false then surviveProb k p x
      else if y = shiftBoolVec x true then 1 - surviveProb k p x
      else 0 := rfl

/-- Restricted transition submatrix $Q(\mathbf{x}, \mathbf{y})$ on
$\{0, 1\}^{k_m} \setminus \{\mathbf{0}\}$ from `\eqref{def:matrixQ}`. -/
noncomputable def transMatrix {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} : Matrix (NonzeroState km) (NonzeroState km) ℝ :=
  fun x y ↦ fullTransMatrix k p x.1 y.1

theorem transMatrix_def {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x y : NonzeroState km) :
    transMatrix k p x y = fullTransMatrix k p x.1 y.1 := rfl

theorem matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (r : ℕ) (i j : n), 0 ≤ (A ^ r) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | r + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (matrix_pow_nonneg hA r i k) (hA k j)

theorem fullTransMatrix_nonneg {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x y : State km) : 0 ≤ fullTransMatrix k p x y := by
  unfold fullTransMatrix
  split_ifs
  · exact surviveProb_nonneg k p x
  · exact sub_nonneg.mpr (surviveProb_le_one k p x)
  · exact le_rfl

theorem transMatrix_nonneg {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (x y : NonzeroState km) : 0 ≤ transMatrix k p x y :=
  fullTransMatrix_nonneg k p x.1 y.1

theorem continuous_transMatrix {m : ℕ} (k : Fin m → ℕ) {km : ℕ} :
    Continuous (fun p : Fin m → unitInterval ↦ transMatrix k p (km := km)) := by
  refine continuous_matrix fun x y ↦ ?_
  unfold transMatrix fullTransMatrix
  split_ifs
  · exact continuous_surviveProb k x.1
  · exact continuous_const.sub (continuous_surviveProb k x.1)
  · exact continuous_const

theorem fullTransMatrix_zeroState_zeroState {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) (km : ℕ) :
    fullTransMatrix k p (zeroState km) (zeroState km) = 1 := by
  simp [fullTransMatrix, shiftBoolVec_zeroState]

theorem fullTransMatrix_zeroState_of_ne {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) {km : ℕ} {y : State km} (hy : y ≠ zeroState km) :
    fullTransMatrix k p (zeroState km) y = 0 := by
  simp [fullTransMatrix, shiftBoolVec_zeroState, hy]

theorem fullTransMatrix_row_sum {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) (x : State km) :
    ∑ y : State km, fullTransMatrix k p x y = 1 := by
  have hne : shiftBoolVec x false ≠ shiftBoolVec x true := by
    intro h
    have := congrFun h ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩
    simp [shiftBoolVec_last hkm] at this
  have hsupp : ∀ y ∈ (Finset.univ : Finset (State km)),
      y ∉ ({shiftBoolVec x false, shiftBoolVec x true} : Finset (State km)) →
      fullTransMatrix k p x y = 0 := by
    intro y _ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [fullTransMatrix, hy.1, hy.2]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp, Finset.sum_pair hne]
  simp [fullTransMatrix, hne.symm]

private theorem sum_nonzeroState {km : ℕ} (g : State km → ℝ) :
    ∑ z ∈ Finset.univ.erase (zeroState km), g z = ∑ z : NonzeroState km, g z.1 := by
  rw [Finset.sum_subtype (Finset.univ.erase (zeroState km)) (fun _ ↦ Finset.mem_erase)]
  refine Finset.sum_bij (fun z _ ↦ ⟨z.1, z.2.1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : NonzeroState km → State km) h))
    (fun z _ ↦ ⟨⟨z.1, z.2, Finset.mem_univ z.1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

theorem fullTransMatrix_pow_nonzero {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} :
    ∀ (n : ℕ) (x y : NonzeroState km),
      (fullTransMatrix k p ^ n) x.1 y.1 = (transMatrix k p ^ n) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | n + 1, x, y => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : ∑ z : State km,
        (fullTransMatrix k p ^ n) x.1 z * fullTransMatrix k p z y.1 =
        (fullTransMatrix k p ^ n) x.1 (zeroState km) *
          fullTransMatrix k p (zeroState km) y.1 +
        ∑ z : NonzeroState km,
          (fullTransMatrix k p ^ n) x.1 z.1 * fullTransMatrix k p z.1 y.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroState km))]
      congr 1
      exact sum_nonzeroState _
    rw [hsplit, fullTransMatrix_zeroState_of_ne k p y.2, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [fullTransMatrix_pow_nonzero k p n x z]
    rfl

/-- Zero-extension of a vector on `NonzeroState km` to `State km` by setting `0` at
`zeroState km`. -/
noncomputable def extendZero {km : ℕ} (f : NonzeroState km → ℝ) (x : State km) : ℝ :=
  if hx : x = zeroState km then 0 else f ⟨x, hx⟩

theorem extendZero_nonneg {km : ℕ} {f : NonzeroState km → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : State km) : 0 ≤ extendZero f x := by
  unfold extendZero
  split_ifs
  · exact le_rfl
  · exact hf _

theorem extendZero_mono {km : ℕ} {f : NonzeroState km → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y : NonzeroState km, x.1 ≤ y.1 → f x ≤ f y)
    {x y : State km} (hxy : x ≤ y) :
    extendZero f x ≤ extendZero f y := by
  unfold extendZero
  split_ifs with hx hy hy
  · exact le_rfl
  · exact hf0 _
  · exfalso
    apply hx
    ext i
    have hle := hxy i
    cases hxi : x i
    · rfl
    · rw [hxi, hy] at hle
      exact absurd (hle rfl) Bool.false_ne_true
  · exact hf ⟨x, hx⟩ ⟨y, hy⟩ hxy

theorem transMatrix_mulVec_apply {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) (f : NonzeroState km → ℝ) (x : NonzeroState km) :
    (transMatrix k p *ᵥ f) x =
      surviveProb k p x.1 * extendZero f (shiftBoolVec x.1 false) +
        (1 - surviveProb k p x.1) * extendZero f (shiftBoolVec x.1 true) := by
  have hne : shiftBoolVec x.1 false ≠ shiftBoolVec x.1 true := by
    intro h
    have := congrFun h ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩
    simp [shiftBoolVec_last hkm] at this
  have hsum : (transMatrix k p *ᵥ f) x =
      ∑ y : State km, fullTransMatrix k p x.1 y * extendZero f y := by
    calc (transMatrix k p *ᵥ f) x
        = ∑ y : NonzeroState km, fullTransMatrix k p x.1 y.1 * extendZero f y.1 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [transMatrix, extendZero]
            split_ifs with h
            · exact absurd h y.2
            · rfl
      _ = ∑ y ∈ Finset.univ.erase (zeroState km),
            fullTransMatrix k p x.1 y * extendZero f y :=
            (sum_nonzeroState (fun y ↦ fullTransMatrix k p x.1 y * extendZero f y)).symm
      _ = ∑ y : State km, fullTransMatrix k p x.1 y * extendZero f y := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun y : State km ↦ fullTransMatrix k p x.1 y * extendZero f y)
              (Finset.mem_univ (zeroState km))]
            simp [extendZero]
  rw [hsum]
  have hsupp : ∀ y ∈ (Finset.univ : Finset (State km)),
      y ∉ ({shiftBoolVec x.1 false, shiftBoolVec x.1 true} : Finset (State km)) →
      fullTransMatrix k p x.1 y * extendZero f y = 0 := by
    intro y _ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [fullTransMatrix, hy.1, hy.2]
  rw [← Finset.sum_subset (f := fun y : State km ↦ fullTransMatrix k p x.1 y * extendZero f y)
    (Finset.subset_univ _) hsupp]
  rw [Finset.sum_pair (ι := State km) (M := ℝ) hne]
  simp [fullTransMatrix, hne.symm]

private theorem affine_comb_mono {s₁ s₂ a₁ a₂ b₁ b₂ : ℝ}
    (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ 1)
    (ha : a₁ ≤ a₂) (hab2 : a₂ ≤ b₂) (hb : b₁ ≤ b₂) :
    (1 - s₁) * a₁ + s₁ * b₁ ≤ (1 - s₂) * a₂ + s₂ * b₂ := by
  nlinarith

theorem transMatrix_pow_oneVec_props {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (hkm : 0 < km) :
    ∀ n : ℕ,
      (∀ (p : Fin m → unitInterval) (x : NonzeroState km),
        0 ≤ (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ)) x) ∧
      (∀ (p : Fin m → unitInterval) (x y : NonzeroState km), x.1 ≤ y.1 →
        (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ)) x ≤
          (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ)) y) ∧
      (∀ {p q : Fin m → unitInterval}, p ≤ q → ∀ (x : NonzeroState km),
        (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ)) x ≤
          (transMatrix k q ^ n *ᵥ (1 : NonzeroState km → ℝ)) x)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih_nonneg, ih_state, ih_prob⟩ := transMatrix_pow_oneVec_props k hkm n
    have hstep : ∀ (p : Fin m → unitInterval) (x : NonzeroState km),
        (transMatrix k p ^ (n + 1) *ᵥ (1 : NonzeroState km → ℝ)) x =
          (transMatrix k p *ᵥ (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ))) x := by
      intro p x
      rw [pow_succ', Matrix.mulVec_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · intro p x
      rw [hstep, transMatrix_mulVec_apply k p hkm]
      exact add_nonneg
        (mul_nonneg (surviveProb_nonneg k p x.1) (extendZero_nonneg (ih_nonneg p) _))
        (mul_nonneg (sub_nonneg.mpr (surviveProb_le_one k p x.1))
          (extendZero_nonneg (ih_nonneg p) _))
    · intro p x y hxy
      rw [hstep, hstep, transMatrix_mulVec_apply k p hkm, transMatrix_mulVec_apply k p hkm]
      have ha : extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec x.1 false) ≤
          extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec y.1 false) :=
        extendZero_mono (ih_nonneg p) (ih_state p) (shiftBoolVec_mono hxy le_rfl)
      have hb : extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec x.1 true) ≤
          extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec y.1 true) :=
        extendZero_mono (ih_nonneg p) (ih_state p) (shiftBoolVec_mono hxy le_rfl)
      have hab : extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec y.1 false) ≤
          extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec y.1 true) :=
        extendZero_mono (ih_nonneg p) (ih_state p) (shiftBoolVec_mono le_rfl (Bool.false_le true))
      have hs12 : 1 - surviveProb k p x.1 ≤ 1 - surviveProb k p y.1 :=
        sub_le_sub_left (surviveProb_antitone_state k p hxy) 1
      have hcomb := affine_comb_mono
        (sub_nonneg.mpr (surviveProb_le_one k p x.1)) hs12
        (sub_le_self 1 (surviveProb_nonneg k p y.1)) ha hab hb
      linarith
    · intro p q hpq x
      rw [hstep, hstep, transMatrix_mulVec_apply k p hkm, transMatrix_mulVec_apply k q hkm]
      have ha : extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec x.1 false) ≤
          extendZero (transMatrix k q ^ n *ᵥ 1) (shiftBoolVec x.1 false) := by
        unfold extendZero
        split_ifs
        · exact le_rfl
        · exact ih_prob hpq _
      have hb : extendZero (transMatrix k p ^ n *ᵥ 1) (shiftBoolVec x.1 true) ≤
          extendZero (transMatrix k q ^ n *ᵥ 1) (shiftBoolVec x.1 true) := by
        unfold extendZero
        split_ifs
        · exact le_rfl
        · exact ih_prob hpq _
      have hab : extendZero (transMatrix k q ^ n *ᵥ 1) (shiftBoolVec x.1 false) ≤
          extendZero (transMatrix k q ^ n *ᵥ 1) (shiftBoolVec x.1 true) :=
        extendZero_mono (ih_nonneg q) (ih_state q) (shiftBoolVec_mono le_rfl (Bool.false_le true))
      have hs12 : 1 - surviveProb k q x.1 ≥ 1 - surviveProb k p x.1 :=
        sub_le_sub_left (surviveProb_antitone_prob k hpq x.1) 1
      have hcomb := affine_comb_mono
        (sub_nonneg.mpr (surviveProb_le_one k p x.1)) hs12
        (sub_le_self 1 (surviveProb_nonneg k q x.1)) ha hab hb
      linarith

theorem norm_transMatrix_pow_eq {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) (n : ℕ) :
    ‖((transMatrix k p ^ n).map (↑) : Matrix (NonzeroState km) (NonzeroState km) ℂ)‖ =
      (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩ := by
  have : NeZero km := ⟨Nat.ne_of_gt hkm⟩
  let x₁ : NonzeroState km := ⟨oneState km, oneState_ne_zeroState hkm⟩
  have hnonneg : ∀ x y : NonzeroState km, 0 ≤ (transMatrix k p ^ n) x y :=
    matrix_pow_nonneg (transMatrix_nonneg k p (km := km)) n
  have hrow : ∀ x : NonzeroState km,
      ∑ y : NonzeroState km, ‖((transMatrix k p ^ n).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) x y‖ =
      (transMatrix k p ^ n *ᵥ (1 : NonzeroState km → ℝ)) x := by
    intro x
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnonneg x _),
      Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [Matrix.linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset (NonzeroState km)).sup fun x : NonzeroState km ↦
      ∑ y : NonzeroState km, ‖((transMatrix k p ^ n).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) x y‖₊) =
      ∑ y : NonzeroState km, ‖((transMatrix k p ^ n).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) x₁ y‖₊ := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ ?_)
      (Finset.le_sup (f := fun x : NonzeroState km ↦
        ∑ y : NonzeroState km, ‖((transMatrix k p ^ n).map (↑) :
          Matrix (NonzeroState km) (NonzeroState km) ℂ) x y‖₊) (Finset.mem_univ x₁))
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
    simp only [coe_nnNorm]
    rw [hrow x, hrow x₁]
    exact (transMatrix_pow_oneVec_props k hkm n).2.1 p x x₁ (le_oneState x.1)
  rw [hsup, NNReal.coe_sum]
  simp only [coe_nnNorm]
  exact hrow x₁

end TransitionMatrices

end Papers.arxiv_2510_03922
