module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hypercubic Lattice Cellular Complex and Dual Lattice

This module constructs the cellular chain and cochain complex of the periodic $D$-dimensional
hypercubic lattice $\Lambda_D(L) = (\mathbb{Z}/L\mathbb{Z})^D$, together with oriented
$p$-links, $p$-plaquettes, self-avoiding closed $p$-surfaces $\Gamma_p$, and the
Poincaré/Hodge dual-cell equivalence $\Lambda_D(L) \simeq \widehat{\Lambda}_D(L)$.

## Main declarations

- `HypercubicCell`: oriented $p$-links `(pos, dirs)` on $(\mathbb{Z}/L\mathbb{Z})^D$.
- `inc`: cellular incidence numbers in `{-1, 0, 1}`.
- `bdry`, `cobdry`: boundary and coboundary operators, with `bdry_bdry_eq_zero` and
  `cobdry_cobdry_eq_zero`.
- `hypercubicChainComplex`: canonical `ChainComplex (ModuleCat ℤ) ℕ` realization.
- `plaquette`, `plaquette_card`, `cofaces_card`: $p$-plaquettes of cardinality `2 * (p + 1)` and
  `2 * (D - p)` cofaces per $p$-link.
- `IsSelfAvoidingSurface`: non-empty, closed, unit-coefficient, non-branching $p$-surfaces
  $\Gamma_p$.
- `dualCell`, `dualCell_inc`: dual-lattice bijection between $p$-cells and $(D - p)$-cells
  intertwining incidence up to orientation signs.

## Source correspondence

- Source: `arXiv_ver1.tex` (`arXiv:2507.06555v1`),
  Section 2 (lines 235–286), Section 3.1 (lines 540–555, 695), and
  Section 5.1 (lines 1942–1961, 2018–2038).

## Formalization Notes

None in the cellular complex structure itself.
-/

public section

namespace Papers.arxiv_2507_06555

open Finset

/-- An oriented $p$-link (open $p$-cell) in the $D$-dimensional periodic hypercubic lattice
$(\mathbb{Z}/L\mathbb{Z})^D$, specified by its base lattice vertex `pos` and its `p`-element
set of coordinate axes `dirs`. -/
@[ext]
structure HypercubicCell (D L p : ℕ) where
  /-- Base lattice vertex in $(\mathbb{Z}/L\mathbb{Z})^D$. -/
  pos : Fin D → ZMod L
  /-- Set of `p` coordinate directions spanned by the cell. -/
  dirs : Finset (Fin D)
  /-- Cardinality constraint `dirs.card = p`. -/
  card_eq : dirs.card = p
  deriving DecidableEq

/-- Reindex a `HypercubicCell` along a degree equality `p = q`. -/
def HypercubicCell.reindex {D L p q : ℕ} (h : p = q) (c : HypercubicCell D L p) :
    HypercubicCell D L q :=
  ⟨c.pos, c.dirs, c.card_eq.trans h⟩

@[simp]
lemma HypercubicCell.reindex_pos {D L p q : ℕ} (h : p = q) (c : HypercubicCell D L p) :
    (c.reindex h).pos = c.pos := by rfl

@[simp]
lemma HypercubicCell.reindex_dirs {D L p q : ℕ} (h : p = q) (c : HypercubicCell D L p) :
    (c.reindex h).dirs = c.dirs := by rfl

@[simp]
lemma HypercubicCell.reindex_refl {D L p : ℕ} (c : HypercubicCell D L p) :
    c.reindex rfl = c := by cases c; rfl

/-- Equivalence between `HypercubicCell D L p` and a product type for `Fintype`. -/
def hypercubicCellEquiv (D L p : ℕ) :
    HypercubicCell D L p ≃ (Fin D → ZMod L) × { I : Finset (Fin D) // I.card = p } where
  toFun c := ⟨c.pos, ⟨c.dirs, c.card_eq⟩⟩
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv c := by cases c; rfl
  right_inv q := by rcases q with ⟨x, ⟨I, hI⟩⟩; rfl

@[simp]
lemma hypercubicCellEquiv_apply (D L p : ℕ) (c : HypercubicCell D L p) :
    hypercubicCellEquiv D L p c = ⟨c.pos, ⟨c.dirs, c.card_eq⟩⟩ := by rfl

@[simp]
lemma hypercubicCellEquiv_symm_apply (D L p : ℕ)
    (q : (Fin D → ZMod L) × { I : Finset (Fin D) // I.card = p }) :
    (hypercubicCellEquiv D L p).symm q = ⟨q.1, q.2.1, q.2.2⟩ := by rfl

instance instFintypeHypercubicCell (D L p : ℕ) [NeZero L] :
    Fintype (HypercubicCell D L p) :=
  Fintype.ofEquiv _ (hypercubicCellEquiv D L p).symm

/-- Standard lattice basis vector $e_\mu \in (\mathbb{Z}/L\mathbb{Z})^D$ in direction `μ`. -/
def unitVec (D L : ℕ) (μ : Fin D) : Fin D → ZMod L :=
  Pi.single μ (1 : ZMod L)

lemma unitVec_def (D L : ℕ) (μ : Fin D) :
    unitVec D L μ = Pi.single μ (1 : ZMod L) := by rfl

@[simp]
lemma unitVec_self (D L : ℕ) (μ : Fin D) : unitVec D L μ μ = 1 := by
  rw [unitVec_def, Pi.single_eq_same]

@[simp]
lemma unitVec_ne (D L : ℕ) {μ ν : Fin D} (h : ν ≠ μ) : unitVec D L μ ν = 0 := by
  rw [unitVec_def, Pi.single_eq_of_ne h]

lemma add_unitVec_ne_self {D L : ℕ} (hL : 2 ≤ L) (x : Fin D → ZMod L) (μ : Fin D) :
    x + unitVec D L μ ≠ x := by
  intro h
  have hμ := congrArg (fun f : Fin D → ZMod L ↦ f μ - x μ) h
  simp only [Pi.add_apply, unitVec_self, add_sub_cancel_left, sub_self] at hμ
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero hμ

lemma sub_unitVec_ne_self {D L : ℕ} (hL : 2 ≤ L) (x : Fin D → ZMod L) (μ : Fin D) :
    x - unitVec D L μ ≠ x := by
  intro h
  have hμ := congrArg (fun f : Fin D → ZMod L ↦ x μ - f μ) h
  simp only [Pi.sub_apply, unitVec_self, sub_sub_cancel, sub_self] at hμ
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero hμ

/-- The rank (number of strictly smaller elements in `I`) of direction `μ`. -/
def dirRank {D : ℕ} (I : Finset (Fin D)) (μ : Fin D) : ℕ :=
  (I.filter (· < μ)).card

lemma dirRank_def {D : ℕ} (I : Finset (Fin D)) (μ : Fin D) :
    dirRank I μ = (I.filter (· < μ)).card := by rfl

lemma dirRank_erase_of_lt {D : ℕ} {I : Finset (Fin D)} {μ ν : Fin D} (hμν : μ < ν)
    (hμ : μ ∈ I) : dirRank (I.erase μ) ν + 1 = dirRank I ν := by
  rw [dirRank_def, dirRank_def, filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨hμ, hμν⟩)

lemma dirRank_erase_of_gt {D : ℕ} {I : Finset (Fin D)} {μ ν : Fin D} (hνμ : ν < μ) :
    dirRank (I.erase μ) ν = dirRank I ν := by
  rw [dirRank_def, dirRank_def]
  congr 1
  ext α
  simp only [mem_filter, mem_erase, and_congr_left_iff]
  intro hαν
  exact and_iff_right (ne_of_lt (lt_trans hαν hνμ))

private lemma erase_injOn_mem {α : Type*} [DecidableEq α] {I : Finset α}
    {μ ν : α} (hν : ν ∈ I) (heq : I.erase μ = I.erase ν) : μ = ν := by
  by_contra hne
  have hmem : ν ∈ I.erase μ := mem_erase.mpr ⟨Ne.symm hne, hν⟩
  rw [heq] at hmem
  exact (mem_erase.mp hmem).1 rfl

/-- Cellular incidence number $\mathrm{Inc}(c_1, c_0) \in \{-1, 0, 1\}$ between a $(p+1)$-cell
`c₁` and a $p$-cell `c₀` on $(\mathbb{Z}/L\mathbb{Z})^D$.
If $c_1 = (x, I)$ and $c_0 = (y, I \setminus \{\mu\})$ for $\mu \in I$ of rank $k$, then
$y = x$ receives sign $(-1)^k$ and $y = x + e_\mu$ receives sign $-(-1)^k$. -/
def inc {D L p : ℕ} (c₁ : HypercubicCell D L (p + 1)) (c₀ : HypercubicCell D L p) : ℤ :=
  ∑ μ ∈ c₁.dirs,
    if c₀.dirs = c₁.dirs.erase μ then
      (-1 : ℤ) ^ dirRank c₁.dirs μ *
        ((if c₀.pos = c₁.pos then 1 else 0) -
          (if c₀.pos = c₁.pos + unitVec D L μ then 1 else 0))
    else 0

lemma inc_def {D L p : ℕ} (c₁ : HypercubicCell D L (p + 1)) (c₀ : HypercubicCell D L p) :
    inc c₁ c₀ = ∑ μ ∈ c₁.dirs,
      if c₀.dirs = c₁.dirs.erase μ then
        (-1 : ℤ) ^ dirRank c₁.dirs μ *
          ((if c₀.pos = c₁.pos then 1 else 0) -
            (if c₀.pos = c₁.pos + unitVec D L μ then 1 else 0))
      else 0 := by rfl

lemma inc_eq_of_mem_erase {D L p : ℕ} (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) {μ : Fin D} (hμ : μ ∈ c₁.dirs)
    (hdirs : c₀.dirs = c₁.dirs.erase μ) :
    inc c₁ c₀ = (-1 : ℤ) ^ dirRank c₁.dirs μ *
      ((if c₀.pos = c₁.pos then 1 else 0) -
        (if c₀.pos = c₁.pos + unitVec D L μ then 1 else 0)) := by
  rw [inc_def, Finset.sum_eq_single μ]
  · simp [hdirs]
  · intro ν _ hne
    have hne_erase : c₀.dirs ≠ c₁.dirs.erase ν := by
      intro heq
      exact hne (erase_injOn_mem hμ (heq.symm.trans hdirs))
    simp [hne_erase]
  · intro hnot; exact absurd hμ hnot

lemma inc_eq_zero_of_forall_erase_ne {D L p : ℕ} (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) (h : ∀ μ ∈ c₁.dirs, c₀.dirs ≠ c₁.dirs.erase μ) :
    inc c₁ c₀ = 0 := by
  rw [inc_def]
  exact Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right_iff.mpr (fun heq ↦ absurd heq (h μ hμ))

/-- Every cellular incidence number takes value in `{-1, 0, 1}` (equation (121)). -/
theorem inc_mem_neg_one_zero_one {D L p : ℕ} (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) :
    inc c₁ c₀ = -1 ∨ inc c₁ c₀ = 0 ∨ inc c₁ c₀ = 1 := by
  by_cases h : ∃ μ ∈ c₁.dirs, c₀.dirs = c₁.dirs.erase μ
  · rcases h with ⟨μ, hμ, hdirs⟩
    rw [inc_eq_of_mem_erase c₁ c₀ hμ hdirs]
    rcases Nat.even_or_odd (dirRank c₁.dirs μ) with hev | hod
    · rw [hev.neg_one_pow]
      split_ifs <;> decide
    · rw [hod.neg_one_pow]
      split_ifs <;> decide
  · push Not at h
    rw [inc_eq_zero_of_forall_erase_ne c₁ c₀ h]
    exact Or.inr (Or.inl rfl)

@[simp]
lemma inc_reindex {D L p q : ℕ} (hp : p = q) (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) :
    inc (c₁.reindex (congrArg (· + 1) hp)) (c₀.reindex hp) = inc c₁ c₀ := by rfl

lemma inc_ne_zero_iff {D L p : ℕ} (hL : 2 ≤ L) (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) :
    inc c₁ c₀ ≠ 0 ↔
      ∃ μ ∈ c₁.dirs, c₀.dirs = c₁.dirs.erase μ ∧
        (c₀.pos = c₁.pos ∨ c₀.pos = c₁.pos + unitVec D L μ) := by
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    by_cases hex : ∃ μ ∈ c₁.dirs, c₀.dirs = c₁.dirs.erase μ
    · rcases hex with ⟨μ, hμ, hdirs⟩
      have hpos := hnot μ hμ hdirs
      rw [inc_eq_of_mem_erase c₁ c₀ hμ hdirs] at hne
      simp only [hpos.1, ↓reduceIte, hpos.2, sub_self, mul_zero, ne_eq, not_true_eq_false] at hne
    · push Not at hex
      exact hne (inc_eq_zero_of_forall_erase_ne c₁ c₀ hex)
  · rintro ⟨μ, hμ, hdirs, hpos⟩
    rw [inc_eq_of_mem_erase c₁ c₀ hμ hdirs]
    have hpow : (-1 : ℤ) ^ dirRank c₁.dirs μ ≠ 0 := pow_ne_zero _ (by decide)
    have hdiff : ((if c₀.pos = c₁.pos then (1 : ℤ) else 0) -
        if c₀.pos = c₁.pos + unitVec D L μ then 1 else 0) ≠ 0 := by
      rcases hpos with h1 | h2
      · have hne : c₁.pos ≠ c₁.pos + unitVec D L μ := (add_unitVec_ne_self hL c₁.pos μ).symm
        simp only [h1, ↓reduceIte, hne]
        decide
      · have hne : c₁.pos + unitVec D L μ ≠ c₁.pos := add_unitVec_ne_self hL c₁.pos μ
        simp only [h2, ↓reduceIte, hne]
        decide
    exact mul_ne_zero hpow hdiff

section ChainComplex

/-- Cellular boundary operator $\Delta$ sending $(p+1)$-chains to $p$-chains (equation (119)). -/
def bdry {D L p : ℕ} [NeZero L] :
    (HypercubicCell D L (p + 1) → ℤ) →+ (HypercubicCell D L p → ℤ) where
  toFun α c₀ := ∑ c₁ : HypercubicCell D L (p + 1), α c₁ * inc c₁ c₀
  map_zero' := by ext c₀; simp
  map_add' α β := by
    ext c₀
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bdry_apply {D L p : ℕ} [NeZero L] (α : HypercubicCell D L (p + 1) → ℤ)
    (c₀ : HypercubicCell D L p) :
    bdry α c₀ = ∑ c₁ : HypercubicCell D L (p + 1), α c₁ * inc c₁ c₀ := by
  rw [bdry]; rfl

/-- Cellular coboundary operator $\nabla$ sending $p$-cochains with coefficients in an abelian
group `M` to $(p+1)$-cochains (equation (120)). -/
def cobdry {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M] :
    (HypercubicCell D L p → M) →+ (HypercubicCell D L (p + 1) → M) where
  toFun θ c₁ := ∑ c₀ : HypercubicCell D L p, inc c₁ c₀ • θ c₀
  map_zero' := by ext c₁; simp
  map_add' θ₁ θ₂ := by
    ext c₁
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma cobdry_apply {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M]
    (θ : HypercubicCell D L p → M) (c₁ : HypercubicCell D L (p + 1)) :
    cobdry θ c₁ = ∑ c₀ : HypercubicCell D L p, inc c₁ c₀ • θ c₀ := by
  rw [cobdry]; rfl

/-- Adjointness of boundary and coboundary operators:
$\sum_{c_1} \alpha(c_1) \bullet (\nabla \theta)(c_1) =
  \sum_{c_0} (\Delta \alpha)(c_0) \bullet \theta(c_0)$. -/
theorem sum_smul_cobdry_eq_sum_bdry_smul {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M]
    (α : HypercubicCell D L (p + 1) → ℤ) (θ : HypercubicCell D L p → M) :
    ∑ c₁ : HypercubicCell D L (p + 1), α c₁ • cobdry θ c₁ =
      ∑ c₀ : HypercubicCell D L p, bdry α c₀ • θ c₀ := by
  simp only [cobdry_apply, bdry_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [mul_smul]

private lemma sum_cell_of_dirs_eq {D L p : ℕ} [NeZero L] (I : Finset (Fin D)) (hI : I.card = p)
    (x₀ x₁ : Fin D → ZMod L) (f : HypercubicCell D L p → ℤ) :
    ∑ c : HypercubicCell D L p,
      (if c.dirs = I then ((if c.pos = x₀ then 1 else 0) - (if c.pos = x₁ then 1 else 0)) * f c
        else 0) =
      f ⟨x₀, I, hI⟩ - f ⟨x₁, I, hI⟩ := by
  have h1 : ∀ x : Fin D → ZMod L,
      ∑ c : HypercubicCell D L p,
        (if c.dirs = I then (if c.pos = x then (1 : ℤ) else 0) * f c else 0) =
        f ⟨x, I, hI⟩ := by
    intro x
    rw [Finset.sum_eq_single ⟨x, I, hI⟩]
    · simp
    · intro c _ hne
      by_cases hdirs : c.dirs = I
      · have hpos : c.pos ≠ x := fun hp ↦ hne (HypercubicCell.ext hp hdirs)
        simp [hdirs, hpos]
      · simp [hdirs]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hsplit : (∑ c : HypercubicCell D L p,
      (if c.dirs = I then
        ((if c.pos = x₀ then (1 : ℤ) else 0) - (if c.pos = x₁ then (1 : ℤ) else 0)) * f c
        else 0)) =
      (∑ c : HypercubicCell D L p,
        if c.dirs = I then (if c.pos = x₀ then (1 : ℤ) else 0) * f c else 0) -
      (∑ c : HypercubicCell D L p,
        if c.dirs = I then (if c.pos = x₁ then (1 : ℤ) else 0) * f c else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hdirs : c.dirs = I <;> simp [hdirs, sub_mul]
  rw [hsplit, h1 x₀, h1 x₁]

/-- Incidence matrix squared vanishes:
$\sum_{c_1} \mathrm{Inc}(c_2, c_1) \mathrm{Inc}(c_1, c_0) = 0$. -/
theorem sum_inc_mul_inc_eq_zero {D L p : ℕ} [NeZero L]
    (c₂ : HypercubicCell D L (p + 2)) (c₀ : HypercubicCell D L p) :
    ∑ c₁ : HypercubicCell D L (p + 1), inc c₂ c₁ * inc c₁ c₀ = 0 := by
  have hexp : ∀ c₁ : HypercubicCell D L (p + 1),
      inc c₂ c₁ * inc c₁ c₀ =
        ∑ μ ∈ c₂.dirs,
          if c₁.dirs = c₂.dirs.erase μ then
            ((if c₁.pos = c₂.pos then (1 : ℤ) else 0) -
              (if c₁.pos = c₂.pos + unitVec D L μ then 1 else 0)) *
              ((-1 : ℤ) ^ dirRank c₂.dirs μ * inc c₁ c₀)
          else 0 := by
    intro c₁
    rw [inc_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases h : c₁.dirs = c₂.dirs.erase μ
    · simp only [h, ↓reduceIte]; ring
    · simp [h]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ μ ∈ c₂.dirs,
      (∑ c₁ : HypercubicCell D L (p + 1),
        if c₁.dirs = c₂.dirs.erase μ then
          ((if c₁.pos = c₂.pos then (1 : ℤ) else 0) -
            (if c₁.pos = c₂.pos + unitVec D L μ then 1 else 0)) *
            ((-1 : ℤ) ^ dirRank c₂.dirs μ * inc c₁ c₀)
        else 0) =
        ∑ ν ∈ c₂.dirs.erase μ,
          if c₀.dirs = (c₂.dirs.erase μ).erase ν then
            (-1 : ℤ) ^ (dirRank c₂.dirs μ + dirRank (c₂.dirs.erase μ) ν) *
              (((if c₀.pos = c₂.pos then (1 : ℤ) else 0) -
                (if c₀.pos = c₂.pos + unitVec D L ν then 1 else 0)) -
               ((if c₀.pos = c₂.pos + unitVec D L μ then 1 else 0) -
                (if c₀.pos = c₂.pos + unitVec D L μ + unitVec D L ν then 1 else 0)))
          else 0 := by
    intro μ hμ
    have hcard : (c₂.dirs.erase μ).card = p + 1 := by
      rw [card_erase_of_mem hμ, c₂.card_eq]; omega
    rw [sum_cell_of_dirs_eq (c₂.dirs.erase μ) hcard c₂.pos (c₂.pos + unitVec D L μ)
      (fun c₁ ↦ (-1 : ℤ) ^ dirRank c₂.dirs μ * inc c₁ c₀)]
    simp only [inc_def, mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h : c₀.dirs = (c₂.dirs.erase μ).erase ν
    · simp only [h, ↓reduceIte, pow_add]; ring
    · simp [h]
  rw [Finset.sum_congr rfl hinner]
  let F : Fin D → Fin D → ℤ := fun μ ν ↦
    if c₀.dirs = (c₂.dirs.erase μ).erase ν then
      (-1 : ℤ) ^ (dirRank c₂.dirs μ + dirRank (c₂.dirs.erase μ) ν) *
        (((if c₀.pos = c₂.pos then (1 : ℤ) else 0) -
          (if c₀.pos = c₂.pos + unitVec D L ν then 1 else 0)) -
         ((if c₀.pos = c₂.pos + unitVec D L μ then 1 else 0) -
          (if c₀.pos = c₂.pos + unitVec D L μ + unitVec D L ν then 1 else 0)))
    else 0
  change ∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs.erase μ, F μ ν = 0
  have h2 : (∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs.erase μ, F μ ν) +
      (∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs.erase μ, F μ ν) = 0 := by
    have hswap : ∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs.erase μ, F μ ν =
        ∑ ν ∈ c₂.dirs, ∑ μ ∈ c₂.dirs.erase ν, F μ ν := by
      have hs1 : ∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs.erase μ, F μ ν =
          ∑ μ ∈ c₂.dirs, ∑ ν ∈ c₂.dirs, if μ = ν then (0 : ℤ) else F μ ν := by
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [← Finset.add_sum_erase c₂.dirs (fun ν ↦ if μ = ν then (0 : ℤ) else F μ ν) hμ]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun ν hν ↦
          (ite_eq_right fun h ↦ absurd h.symm (mem_erase.mp hν).1).symm
      have hs2 : ∑ ν ∈ c₂.dirs, ∑ μ ∈ c₂.dirs.erase ν, F μ ν =
          ∑ ν ∈ c₂.dirs, ∑ μ ∈ c₂.dirs, if μ = ν then (0 : ℤ) else F μ ν := by
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [← Finset.add_sum_erase c₂.dirs (fun μ ↦ if μ = ν then (0 : ℤ) else F μ ν) hν]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun μ hμ ↦
          (ite_eq_right fun h ↦ absurd h (mem_erase.mp hμ).1).symm
      rw [hs1, hs2, Finset.sum_comm]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rcases mem_erase.mp hν with ⟨hνμ, hνI⟩
    dsimp only [F]
    rw [Finset.erase_right_comm]
    by_cases hdirs : c₀.dirs = (c₂.dirs.erase ν).erase μ
    · simp only [hdirs, ↓reduceIte]
      have hpos_sym : c₂.pos + unitVec D L μ + unitVec D L ν =
          c₂.pos + unitVec D L ν + unitVec D L μ := by
        rw [add_assoc, add_comm (unitVec D L μ), ← add_assoc]
      have hsign : (-1 : ℤ) ^ (dirRank c₂.dirs μ + dirRank (c₂.dirs.erase μ) ν) =
          -((-1 : ℤ) ^ (dirRank c₂.dirs ν + dirRank (c₂.dirs.erase ν) μ)) := by
        rcases lt_trichotomy μ ν with hlt | heq | hgt
        · have h1 := dirRank_erase_of_lt hlt hμ
          have h2 := dirRank_erase_of_gt hlt (I := c₂.dirs)
          have hexp2 : dirRank c₂.dirs ν + dirRank (c₂.dirs.erase ν) μ =
              dirRank c₂.dirs μ + dirRank (c₂.dirs.erase μ) ν + 1 := by
            rw [h2, ← h1]; ring
          rw [hexp2, pow_succ]; ring
        · exact absurd heq hνμ.symm
        · have h1 := dirRank_erase_of_lt hgt hνI
          have h2 := dirRank_erase_of_gt hgt (I := c₂.dirs)
          have hexp2 : dirRank c₂.dirs μ + dirRank (c₂.dirs.erase μ) ν =
              dirRank c₂.dirs ν + dirRank (c₂.dirs.erase ν) μ + 1 := by
            rw [h2, ← h1]; ring
          rw [hexp2, pow_succ]; ring
      rw [hpos_sym, hsign]
      ring
    · simp [hdirs]
  omega

/-- The boundary of a boundary vanishes: $\Delta(\Delta \alpha) = 0$. -/
theorem bdry_bdry_eq_zero {D L p : ℕ} [NeZero L]
    (α : HypercubicCell D L (p + 2) → ℤ) :
    bdry (bdry α) = 0 := by
  ext c₀
  simp only [bdry_apply, Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_inc_mul_inc_eq_zero c₂ c₀, mul_zero]

/-- The coboundary of a coboundary vanishes: $\nabla(\nabla \theta) = 0$. -/
theorem cobdry_cobdry_eq_zero {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M]
    (θ : HypercubicCell D L p → M) :
    cobdry (cobdry θ) = 0 := by
  ext c₂
  simp only [cobdry_apply, Pi.zero_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul, sum_inc_mul_inc_eq_zero c₂ c₀, zero_smul]

/-- Canonical `Mathlib` `ChainComplex (ModuleCat ℤ) ℕ` of the hypercubic lattice
$\Lambda_D(L)$. -/
noncomputable def hypercubicChainComplex (D L : ℕ) [NeZero L] :
    ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (fun p ↦ ModuleCat.of ℤ (HypercubicCell D L p → ℤ))
    (fun _ ↦ ModuleCat.ofHom bdry.toIntLinearMap)
    (fun p ↦ by
      ext α
      exact congrFun (bdry_bdry_eq_zero α) _)

end ChainComplex

section PlaquettesAndSurfaces

/-- The positive $p$-plaquette $\mathrm{P}_p = \partial c_1$ bounded by a $(p+1)$-link `c₁`. -/
def plaquette {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1)) :
    HypercubicCell D L p → ℤ :=
  bdry (Pi.single c₁ 1)

lemma plaquette_def {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1)) :
    plaquette c₁ = bdry (Pi.single c₁ 1) := by rfl

@[simp]
lemma plaquette_apply {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1))
    (c₀ : HypercubicCell D L p) :
    plaquette c₁ c₀ = inc c₁ c₀ := by
  rw [plaquette_def, bdry_apply, Finset.sum_eq_single c₁]
  · simp
  · intro c _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hnot; exact absurd (mem_univ _) hnot

lemma plaquette_sum_smul {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M]
    (c₁ : HypercubicCell D L (p + 1)) (θ : HypercubicCell D L p → M) :
    ∑ c₀ : HypercubicCell D L p, plaquette c₁ c₀ • θ c₀ = cobdry θ c₁ := by
  simp only [plaquette_apply, cobdry_apply]

/-- Oriented $p$-plaquette: `(cell, neg?)` represents `+plaquette cell` when `neg? = false` and
`-plaquette cell` when `neg? = true`. -/
abbrev OrientedPlaquette (D L p : ℕ) := HypercubicCell D L (p + 1) × Bool

/-- The underlying $p$-chain of an oriented $p$-plaquette. -/
def OrientedPlaquette.toChain {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p) :
    HypercubicCell D L p → ℤ :=
  if P.2 then -plaquette P.1 else plaquette P.1

lemma OrientedPlaquette.toChain_def {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p) :
    P.toChain = if P.2 then -plaquette P.1 else plaquette P.1 := by rfl

@[simp]
lemma OrientedPlaquette.toChain_false {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1)) :
    OrientedPlaquette.toChain (P := (c₁, false)) = plaquette c₁ := by
  rw [OrientedPlaquette.toChain]; rfl

@[simp]
lemma OrientedPlaquette.toChain_true {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1)) :
    OrientedPlaquette.toChain (P := (c₁, true)) = -plaquette c₁ := by
  rw [OrientedPlaquette.toChain]; rfl

/-- Orientation reversal $P^{-1}$ of an oriented $p$-plaquette. -/
def OrientedPlaquette.rev {D L p : ℕ} (P : OrientedPlaquette D L p) : OrientedPlaquette D L p :=
  (P.1, !P.2)

lemma OrientedPlaquette.rev_def {D L p : ℕ} (P : OrientedPlaquette D L p) :
    P.rev = (P.1, !P.2) := by rfl

@[simp]
lemma OrientedPlaquette.rev_fst {D L p : ℕ} (P : OrientedPlaquette D L p) :
    P.rev.1 = P.1 := by rfl

@[simp]
lemma OrientedPlaquette.rev_snd {D L p : ℕ} (P : OrientedPlaquette D L p) :
    P.rev.2 = !P.2 := by rfl

@[simp]
lemma OrientedPlaquette.toChain_rev {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p) :
    P.rev.toChain = -P.toChain := by
  rcases P with ⟨c₁, b⟩
  cases b <;> simp [OrientedPlaquette.rev, OrientedPlaquette.toChain]

@[simp]
lemma OrientedPlaquette.rev_rev {D L p : ℕ} (P : OrientedPlaquette D L p) :
    P.rev.rev = P := by
  rcases P with ⟨c₁, b⟩
  simp [OrientedPlaquette.rev]

/-- Number of $p$-links in the support of a $p$-plaquette is `2 * (p + 1)` when `2 ≤ L`
(line 278 of the source). -/
theorem plaquette_card {D L p : ℕ} [NeZero L] (hL : 2 ≤ L) (c₁ : HypercubicCell D L (p + 1)) :
    (Finset.univ.filter fun c₀ : HypercubicCell D L p ↦ plaquette c₁ c₀ ≠ 0).card =
      2 * (p + 1) := by
  let pair : { μ : Fin D // μ ∈ c₁.dirs } → Finset (HypercubicCell D L p) := fun ⟨μ, hμ⟩ ↦
    {⟨c₁.pos, c₁.dirs.erase μ, by rw [card_erase_of_mem hμ, c₁.card_eq]; omega⟩,
     ⟨c₁.pos + unitVec D L μ, c₁.dirs.erase μ,
       by rw [card_erase_of_mem hμ, c₁.card_eq]; omega⟩}
  have hsub : (Finset.univ.filter fun c₀ : HypercubicCell D L p ↦ plaquette c₁ c₀ ≠ 0) =
      c₁.dirs.attach.biUnion pair := by
    ext c₀
    simp only [mem_filter, mem_univ, true_and, plaquette_apply, inc_ne_zero_iff hL,
      mem_biUnion, mem_attach, Subtype.exists]
    constructor
    · rintro ⟨μ, hμ, hdirs, hpos⟩
      refine ⟨μ, hμ, ?_⟩
      dsimp only [pair]
      simp only [mem_insert, mem_singleton]
      rcases hpos with h1 | h2
      · left; exact HypercubicCell.ext h1 hdirs
      · right; exact HypercubicCell.ext h2 hdirs
    · rintro ⟨μ, hμ, hmem⟩
      dsimp only [pair] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨μ, hμ, rfl, Or.inl rfl⟩
      · exact ⟨μ, hμ, rfl, Or.inr rfl⟩
  rw [hsub, Finset.card_biUnion]
  · have h2 : ∀ x ∈ c₁.dirs.attach, (pair x).card = 2 := by
      rintro ⟨μ, hμ⟩ _
      dsimp only [pair]
      rw [Finset.card_pair]
      intro heq
      exact (add_unitVec_ne_self hL c₁.pos μ).symm (congrArg HypercubicCell.pos heq)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_attach, c₁.card_eq,
      smul_eq_mul, mul_comm]
  · rintro ⟨μ, hμ⟩ _ ⟨ν, hν⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    dsimp only [pair] at hc1 hc2
    simp only [mem_insert, mem_singleton] at hc1 hc2
    have hd1 : c.dirs = c₁.dirs.erase μ := by rcases hc1 with rfl | rfl <;> rfl
    have hd2 : c.dirs = c₁.dirs.erase ν := by rcases hc2 with rfl | rfl <;> rfl
    have hμν : μ = ν := erase_injOn_mem hν (hd1.symm.trans hd2)
    exact hne (Subtype.ext hμν)

/-- Every $p$-link has exactly `2 * (D - p)` $(p+1)$-cofaces when `2 ≤ L`
(footnote 1, line 695 of the source). -/
theorem cofaces_card {D L p : ℕ} [NeZero L] (hL : 2 ≤ L) (c₀ : HypercubicCell D L p) :
    (Finset.univ.filter fun c₁ : HypercubicCell D L (p + 1) ↦ inc c₁ c₀ ≠ 0).card =
      2 * (D - p) := by
  let pair : { μ : Fin D // μ ∈ c₀.dirsᶜ } → Finset (HypercubicCell D L (p + 1)) :=
    fun ⟨μ, hμ⟩ ↦
      have hnot : μ ∉ c₀.dirs := mem_compl.mp hμ
      {⟨c₀.pos, insert μ c₀.dirs, by rw [card_insert_of_notMem hnot, c₀.card_eq]⟩,
       ⟨c₀.pos - unitVec D L μ, insert μ c₀.dirs,
         by rw [card_insert_of_notMem hnot, c₀.card_eq]⟩}
  have hsub : (Finset.univ.filter fun c₁ : HypercubicCell D L (p + 1) ↦ inc c₁ c₀ ≠ 0) =
      c₀.dirsᶜ.attach.biUnion pair := by
    ext c₁
    simp only [mem_filter, mem_univ, true_and, inc_ne_zero_iff hL,
      mem_biUnion, mem_attach, Subtype.exists]
    constructor
    · rintro ⟨μ, hμ, hdirs, hpos⟩
      have hnot : μ ∉ c₀.dirs := by rw [hdirs]; exact notMem_erase μ c₁.dirs
      have hμc : μ ∈ c₀.dirsᶜ := mem_compl.mpr hnot
      have hins : insert μ c₀.dirs = c₁.dirs := by rw [hdirs, insert_erase hμ]
      refine ⟨μ, hμc, ?_⟩
      dsimp only [pair]
      simp only [mem_insert, mem_singleton]
      rcases hpos with h1 | h2
      · left; exact HypercubicCell.ext h1.symm hins.symm
      · right; exact HypercubicCell.ext (eq_sub_of_add_eq h2.symm) hins.symm
    · rintro ⟨μ, hμc, hmem⟩
      have hnot : μ ∉ c₀.dirs := mem_compl.mp hμc
      dsimp only [pair] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨μ, mem_insert_self μ _, (erase_insert hnot).symm, Or.inl rfl⟩
      · refine ⟨μ, mem_insert_self μ _, (erase_insert hnot).symm, Or.inr ?_⟩
        simp
  rw [hsub, Finset.card_biUnion]
  · have h2 : ∀ x ∈ c₀.dirsᶜ.attach, (pair x).card = 2 := by
      rintro ⟨μ, hμ⟩ _
      dsimp only [pair]
      rw [Finset.card_pair]
      intro heq
      exact (sub_unitVec_ne_self hL c₀.pos μ).symm (congrArg HypercubicCell.pos heq)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_attach, card_compl,
      Fintype.card_fin, c₀.card_eq, smul_eq_mul, mul_comm]
  · rintro ⟨μ, hμ⟩ _ ⟨ν, hν⟩ _ hne
    have hm1 : μ ∉ c₀.dirs := mem_compl.mp hμ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    dsimp only [pair] at hc1 hc2
    simp only [mem_insert, mem_singleton] at hc1 hc2
    have hd1 : c.dirs = insert μ c₀.dirs := by rcases hc1 with rfl | rfl <;> rfl
    have hd2 : c.dirs = insert ν c₀.dirs := by rcases hc2 with rfl | rfl <;> rfl
    have hmem : μ ∈ insert ν c₀.dirs := by rw [← hd2, hd1]; exact mem_insert_self μ _
    rcases mem_insert.mp hmem with heq | hmem0
    · exact hne (Subtype.ext heq)
    · exact hm1 hmem0

/-- $L^1$-link count $|C_p| = \sum_{L_p} |C_p(L_p)|$ of a $p$-chain (line 276). -/
def chainWeight {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) : ℕ :=
  ∑ c : HypercubicCell D L p, (C c).natAbs

lemma chainWeight_def {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) :
    chainWeight C = ∑ c : HypercubicCell D L p, (C c).natAbs := by rfl

@[simp]
lemma chainWeight_neg {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) :
    chainWeight (-C) = chainWeight C := by
  simp [chainWeight_def (-C), chainWeight_def C]

lemma chainWeight_pos_of_ne_zero {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : C ≠ 0) : 0 < chainWeight C := by
  by_contra h
  rw [not_lt, Nat.le_zero, chainWeight_def, Finset.sum_eq_zero_iff] at h
  apply hC
  ext c
  exact Int.natAbs_eq_zero.mp (h c (mem_univ c))

/-- Closedness condition for a $p$-chain ($\Delta C = 0$ for $p \ge 1$; trivial for $p = 0$). -/
def IsClosedChain {D L : ℕ} [NeZero L] : {p : ℕ} → (HypercubicCell D L p → ℤ) → Prop
  | 0, _ => True
  | _ + 1, C => bdry C = 0

lemma isClosedChain_zero_iff {D L : ℕ} [NeZero L] (C : HypercubicCell D L 0 → ℤ) :
    IsClosedChain C ↔ True := by rfl

@[simp]
lemma isClosedChain_zero {D L : ℕ} [NeZero L] (C : HypercubicCell D L 0 → ℤ) :
    IsClosedChain C :=
  (isClosedChain_zero_iff C).mpr trivial

@[simp]
lemma isClosedChain_succ_iff {D L p : ℕ} [NeZero L] (C : HypercubicCell D L (p + 1) → ℤ) :
    IsClosedChain C ↔ bdry C = 0 := by rfl

lemma isClosedChain_neg {D L : ℕ} [NeZero L] {p : ℕ} {C : HypercubicCell D L p → ℤ}
    (hC : IsClosedChain C) : IsClosedChain (-C) := by
  cases p with
  | zero => trivial
  | succ q => simp only [isClosedChain_succ_iff] at hC ⊢; rw [map_neg, hC, neg_zero]

lemma isClosedChain_add {D L : ℕ} [NeZero L] {p : ℕ} {C₁ C₂ : HypercubicCell D L p → ℤ}
    (h₁ : IsClosedChain C₁) (h₂ : IsClosedChain C₂) : IsClosedChain (C₁ + C₂) := by
  cases p with
  | zero => trivial
  | succ q => simp only [isClosedChain_succ_iff] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, add_zero]

lemma isClosedChain_plaquette {D L p : ℕ} [NeZero L] (c₁ : HypercubicCell D L (p + 1)) :
    IsClosedChain (plaquette c₁) := by
  cases p with
  | zero => trivial
  | succ q => exact bdry_bdry_eq_zero (Pi.single c₁ 1)

/-- `v` is a `q`-face of a `p`-cell `c`, defined inductively as a chain of nonzero incidences
`inc ≠ 0` from `c` down to `v`. -/
inductive IsCellFace {D L : ℕ} :
    {q p : ℕ} → HypercubicCell D L q → HypercubicCell D L p → Prop
  | refl {p : ℕ} (c : HypercubicCell D L p) : IsCellFace c c
  | step {q p : ℕ} {v : HypercubicCell D L q} {e : HypercubicCell D L (q + 1)}
      {c : HypercubicCell D L p} : inc e v ≠ 0 → IsCellFace e c → IsCellFace v c

lemma IsCellFace.trans {D L : ℕ} {r q p : ℕ} {u : HypercubicCell D L r}
    {v : HypercubicCell D L q} {w : HypercubicCell D L p}
    (h1 : IsCellFace u v) (h2 : IsCellFace v w) : IsCellFace u w := by
  induction h1 with
  | refl => exact h2
  | step hinc _ ih => exact IsCellFace.step hinc (ih h2)

lemma isCellFace_of_inc {D L p : ℕ} {c₁ : HypercubicCell D L (p + 1)}
    {c₀ : HypercubicCell D L p} (h : inc c₁ c₀ ≠ 0) : IsCellFace c₀ c₁ :=
  IsCellFace.step h (IsCellFace.refl c₁)

lemma isCellFace_equiv_iff {D L : ℕ} (φ : ∀ {k}, HypercubicCell D L k ≃ HypercubicCell D L k)
    (hinc : ∀ {k} (c : HypercubicCell D L (k + 1)) (e : HypercubicCell D L k),
      inc (φ c) (φ e) ≠ 0 ↔ inc c e ≠ 0)
    {q p : ℕ} (v : HypercubicCell D L q) (c : HypercubicCell D L p) :
    IsCellFace (φ v) (φ c) ↔ IsCellFace v c := by
  have fwd : ∀ {q p} {v : HypercubicCell D L q} {c : HypercubicCell D L p},
      IsCellFace v c → IsCellFace (φ v) (φ c) := by
    intro q p v c h
    induction h with
    | refl x => exact IsCellFace.refl (φ x)
    | step h _ ih => exact IsCellFace.step ((hinc _ _).mpr h) ih
  have bwd : ∀ {q p} {v : HypercubicCell D L q} {c : HypercubicCell D L p},
      IsCellFace v c → IsCellFace (φ.symm v) (φ.symm c) := by
    intro q p v c h
    induction h with
    | refl x => exact IsCellFace.refl (φ.symm x)
    | @step q p v e c h _ ih =>
        have h' : inc (φ (φ.symm e)) (φ (φ.symm v)) ≠ 0 := by
          simpa [Equiv.apply_symm_apply] using h
        exact IsCellFace.step ((hinc _ _).mp h') ih
  refine ⟨fun h ↦ ?_, fwd⟩
  simpa [Equiv.symm_apply_apply] using bwd h

lemma isCellFace_pos_dirs {D L : ℕ} (hL : 2 ≤ L) :
    ∀ {q p : ℕ} {v : HypercubicCell D L q} {c : HypercubicCell D L p},
      IsCellFace v c →
        v.dirs ⊆ c.dirs ∧
        (∀ μ, μ ∈ v.dirs → v.pos μ = c.pos μ) ∧
        (∀ μ, μ ∉ c.dirs → v.pos μ = c.pos μ) ∧
        (∀ μ, μ ∈ c.dirs \ v.dirs → v.pos μ = c.pos μ ∨ v.pos μ = c.pos μ + 1) := by
  intro q p v c h
  induction h with
  | refl c =>
      refine ⟨Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun μ hμ ↦ ?_⟩
      simp at hμ
  | @step q p v e c hinc _ ih =>
      rcases (inc_ne_zero_iff hL e v).mp hinc with ⟨α, hα, hdirs, hpos⟩
      rcases ih with ⟨hsub, hv_in, hv_out, hv_diff⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro μ hμ
        rw [hdirs] at hμ
        exact hsub (mem_erase.mp hμ).2
      · intro μ hμ
        rw [hdirs] at hμ
        have hne : μ ≠ α := (mem_erase.mp hμ).1
        have hμe : μ ∈ e.dirs := (mem_erase.mp hμ).2
        have hpe : v.pos μ = e.pos μ := by
          rcases hpos with h1 | h2
          · rw [h1]
          · rw [h2, Pi.add_apply, unitVec_ne D L hne, add_zero]
        exact hpe.trans (hv_in μ hμe)
      · intro μ hμ
        have hμe : μ ∉ e.dirs := fun hm ↦ hμ (hsub hm)
        have hne : μ ≠ α := fun heq ↦ hμe (heq ▸ hα)
        have hpe : v.pos μ = e.pos μ := by
          rcases hpos with h1 | h2
          · rw [h1]
          · rw [h2, Pi.add_apply, unitVec_ne D L hne, add_zero]
        exact hpe.trans (hv_out μ hμ)
      · intro μ hμ
        rcases mem_sdiff.mp hμ with ⟨hμc, hμv⟩
        by_cases hμα : μ = α
        · subst hμα
          have hec : e.pos μ = c.pos μ := hv_in μ hα
          rcases hpos with h1 | h2
          · left; rw [h1, hec]
          · right; rw [h2, Pi.add_apply, unitVec_self, hec]
        · have hμe : μ ∉ e.dirs := fun hm ↦ hμv (hdirs ▸ mem_erase.mpr ⟨hμα, hm⟩)
          have hpe : v.pos μ = e.pos μ := by
            rcases hpos with h1 | h2
            · rw [h1]
            · rw [h2, Pi.add_apply, unitVec_ne D L hμα, add_zero]
          simpa [hpe] using hv_diff μ (mem_sdiff.mpr ⟨hμc, hμe⟩)

private lemma isCellFace_of_pos_dirs_aux {D L : ℕ} (hL : 2 ≤ L) :
    ∀ k {q : ℕ} (v : HypercubicCell D L q) (c : HypercubicCell D L (q + k)),
      v.dirs ⊆ c.dirs →
      (∀ μ, μ ∈ v.dirs → v.pos μ = c.pos μ) →
      (∀ μ, μ ∉ c.dirs → v.pos μ = c.pos μ) →
      (∀ μ, μ ∈ c.dirs \ v.dirs → v.pos μ = c.pos μ ∨ v.pos μ = c.pos μ + 1) →
      IsCellFace v c := by
  intro k
  induction k with
  | zero =>
      intro q v c hsub hin hout _
      have heq_dirs : v.dirs = c.dirs :=
        eq_of_subset_of_card_le hsub (by rw [v.card_eq, c.card_eq, Nat.add_zero])
      have heq_pos : v.pos = c.pos := by
        ext μ
        by_cases hμ : μ ∈ c.dirs
        · exact hin μ (heq_dirs ▸ hμ)
        · exact hout μ hμ
      have hvc : v = c := HypercubicCell.ext heq_pos heq_dirs
      exact hvc ▸ IsCellFace.refl c
  | succ k ih =>
      intro q v c hsub hin hout hdiff
      have hcard_lt : v.dirs.card < c.dirs.card := by rw [v.card_eq, c.card_eq]; omega
      obtain ⟨α, hαc, hαv⟩ : ∃ α, α ∈ c.dirs ∧ α ∉ v.dirs := by
        by_contra h
        push Not at h
        exact absurd (card_le_card fun x hx ↦ h x hx) (not_le.mpr hcard_lt)
      have hα_pos := hdiff α (mem_sdiff.mpr ⟨hαc, hαv⟩)
      let epos : Fin D → ZMod L := fun μ ↦ if μ = α then c.pos α else v.pos μ
      let e : HypercubicCell D L (q + 1) :=
        ⟨epos, insert α v.dirs, by rw [card_insert_of_notMem hαv, v.card_eq]⟩
      have hinc : inc e v ≠ 0 := by
        rw [inc_ne_zero_iff hL]
        refine ⟨α, mem_insert_self α v.dirs, (erase_insert hαv).symm, ?_⟩
        rcases hα_pos with h1 | h2
        · left; ext μ; by_cases hμ : μ = α <;> simp [e, epos, hμ, h1]
        · right; ext μ; by_cases hμ : μ = α
          · subst hμ; simp [e, epos, h2]
          · simp [e, epos, hμ]
      have he_sub : e.dirs ⊆ c.dirs := insert_subset_iff.mpr ⟨hαc, hsub⟩
      have he_in : ∀ μ, μ ∈ e.dirs → e.pos μ = c.pos μ := by
        intro μ hμ
        rcases mem_insert.mp hμ with rfl | hμv
        · simp [e, epos]
        · have hne : μ ≠ α := fun heq ↦ hαv (heq ▸ hμv)
          simp [e, epos, hne, hin μ hμv]
      have he_out : ∀ μ, μ ∉ c.dirs → e.pos μ = c.pos μ := by
        intro μ hμ
        have hne : μ ≠ α := fun heq ↦ hμ (heq ▸ hαc)
        simp [e, epos, hne, hout μ hμ]
      have he_diff : ∀ μ, μ ∈ c.dirs \ e.dirs →
          e.pos μ = c.pos μ ∨ e.pos μ = c.pos μ + 1 := by
        intro μ hμ
        rcases mem_sdiff.mp hμ with ⟨hμc, hμe⟩
        have hne : μ ≠ α := fun heq ↦ hμe (heq ▸ mem_insert_self α v.dirs)
        have hμv : μ ∉ v.dirs := fun hm ↦ hμe (mem_insert_of_mem hm)
        simpa [e, epos, hne] using hdiff μ (mem_sdiff.mpr ⟨hμc, hμv⟩)
      have hadd : q + (k + 1) = (q + 1) + k := by omega
      have hrec : IsCellFace e (c.reindex hadd) :=
        ih e (c.reindex hadd) he_sub he_in he_out he_diff
      have hrec' : IsCellFace e c := by
        have aux : ∀ {r} {c' : HypercubicCell D L r} (hr : r = q + (k + 1)),
            IsCellFace e c' → IsCellFace e (c'.reindex hr) := by
          intro r c' hr hf; subst hr; simpa using hf
        simpa [HypercubicCell.reindex] using aux hadd.symm hrec
      exact IsCellFace.step hinc hrec'

lemma isCellFace_iff_pos_dirs {D L q p : ℕ} (hL : 2 ≤ L) (hqp : q ≤ p)
    (v : HypercubicCell D L q) (c : HypercubicCell D L p) :
    IsCellFace v c ↔
      v.dirs ⊆ c.dirs ∧
      (∀ μ, μ ∈ v.dirs → v.pos μ = c.pos μ) ∧
      (∀ μ, μ ∉ c.dirs → v.pos μ = c.pos μ) ∧
      (∀ μ, μ ∈ c.dirs \ v.dirs → v.pos μ = c.pos μ ∨ v.pos μ = c.pos μ + 1) := by
  refine ⟨isCellFace_pos_dirs hL, fun ⟨hsub, hin, hout, hdiff⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqp
  exact isCellFace_of_pos_dirs_aux hL k v c hsub hin hout hdiff

/-- Codimension-1 face-adjacency relation in the link of a `q`-cell `v` inside a `(p + 1)`-chain
`C`: two active `(p + 1)`-cells containing `v` are adjacent iff they share a `p`-face `e`
containing `v`. -/
def LinkAdj {D L p q : ℕ} (C : HypercubicCell D L (p + 1) → ℤ)
    (v : HypercubicCell D L q) (c₁ c₂ : HypercubicCell D L (p + 1)) : Prop :=
  C c₁ ≠ 0 ∧ C c₂ ≠ 0 ∧ IsCellFace v c₁ ∧ IsCellFace v c₂ ∧
    ∃ e : HypercubicCell D L p, IsCellFace v e ∧ inc c₁ e ≠ 0 ∧ inc c₂ e ≠ 0

lemma linkAdj_iff {D L p q : ℕ} (C : HypercubicCell D L (p + 1) → ℤ)
    (v : HypercubicCell D L q) (c₁ c₂ : HypercubicCell D L (p + 1)) :
    LinkAdj C v c₁ c₂ ↔ C c₁ ≠ 0 ∧ C c₂ ≠ 0 ∧ IsCellFace v c₁ ∧ IsCellFace v c₂ ∧
      ∃ e : HypercubicCell D L p, IsCellFace v e ∧ inc c₁ e ≠ 0 ∧ inc c₂ e ≠ 0 := by rfl

lemma linkAdj_neg_iff {D L p q : ℕ} (C : HypercubicCell D L (p + 1) → ℤ)
    (v : HypercubicCell D L q) (c₁ c₂ : HypercubicCell D L (p + 1)) :
    LinkAdj (-C) v c₁ c₂ ↔ LinkAdj C v c₁ c₂ := by
  simp [linkAdj_iff (-C) v, linkAdj_iff C v]

lemma linkAdj_symm {D L p q : ℕ} {C : HypercubicCell D L (p + 1) → ℤ}
    {v : HypercubicCell D L q} {c₁ c₂ : HypercubicCell D L (p + 1)}
    (h : LinkAdj C v c₁ c₂) : LinkAdj C v c₂ c₁ :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.elim fun e ⟨hve, h1, h2⟩ ↦ ⟨e, hve, h2, h1⟩⟩

lemma eq_or_linkAdj_plaquette_of_isCellFace {D L k q : ℕ} [NeZero L] (hL : 2 ≤ L)
    (c₁ : HypercubicCell D L (k + 2)) (v : HypercubicCell D L q)
    {a b : HypercubicCell D L (k + 1)}
    (ha : plaquette c₁ a ≠ 0) (hb : plaquette c₁ b ≠ 0)
    (hva : IsCellFace v a) (hvb : IsCellFace v b) :
    a = b ∨ LinkAdj (plaquette c₁) v a b := by
  rcases (inc_ne_zero_iff hL c₁ a).mp (by simpa [plaquette_apply] using ha) with
    ⟨α, hα, hadirs, hapos⟩
  rcases (inc_ne_zero_iff hL c₁ b).mp (by simpa [plaquette_apply] using hb) with
    ⟨β, hβ, hbdirs, hbpos⟩
  have hva_pd := isCellFace_pos_dirs hL hva
  have hvb_pd := isCellFace_pos_dirs hL hvb
  have hv_c₁ := isCellFace_pos_dirs hL (hva.trans (isCellFace_of_inc (by simpa using ha)))
  by_cases hαβ : α = β
  · subst hαβ
    have hα_not_a : α ∉ a.dirs := by rw [hadirs]; exact notMem_erase α c₁.dirs
    have hα_not_b : α ∉ b.dirs := by rw [hbdirs]; exact notMem_erase α c₁.dirs
    have hv_a := hva_pd.2.2.1 α hα_not_a
    have hv_b := hvb_pd.2.2.1 α hα_not_b
    have hab_α : a.pos α = b.pos α := hv_a.symm.trans hv_b
    have hab_pos : a.pos = b.pos := by
      rcases hapos with ha1 | ha2 <;> rcases hbpos with hb1 | hb2
      · rw [ha1, hb1]
      · exfalso
        have h : c₁.pos α = c₁.pos α + 1 := by simpa [ha1, hb2] using hab_α
        exact (add_unitVec_ne_self hL c₁.pos α).symm (by
          ext μ; by_cases hμ : μ = α
          · subst hμ; simpa using h.symm
          · simp [unitVec_ne D L hμ])
      · exfalso
        have h : c₁.pos α + 1 = c₁.pos α := by simpa [ha2, hb1] using hab_α
        exact add_unitVec_ne_self hL c₁.pos α (by
          ext μ; by_cases hμ : μ = α
          · subst hμ; simpa using h
          · simp [unitVec_ne D L hμ])
      · rw [ha2, hb2]
    have hab : a = b := HypercubicCell.ext hab_pos (hadirs.trans hbdirs.symm)
    exact Or.inl hab
  · have hα_not_a : α ∉ a.dirs := by rw [hadirs]; exact notMem_erase α c₁.dirs
    have hβ_not_b : β ∉ b.dirs := by rw [hbdirs]; exact notMem_erase β c₁.dirs
    have hβ_in_a : β ∈ a.dirs := hadirs ▸ mem_erase.mpr ⟨Ne.symm hαβ, hβ⟩
    have hα_in_b : α ∈ b.dirs := hbdirs ▸ mem_erase.mpr ⟨hαβ, hα⟩
    let epos : Fin D → ZMod L := fun μ ↦
      if μ = α then v.pos α else if μ = β then v.pos β else c₁.pos μ
    have hecard : ((c₁.dirs.erase α).erase β).card = k := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hαβ, hβ⟩), card_erase_of_mem hα, c₁.card_eq]
      omega
    let e : HypercubicCell D L k := ⟨epos, (c₁.dirs.erase α).erase β, hecard⟩
    have hinc_a : inc a e ≠ 0 := by
      rw [inc_ne_zero_iff hL]
      refine ⟨β, hβ_in_a, by rw [hadirs], ?_⟩
      have haβ : a.pos β = c₁.pos β := by
        rcases hapos with ha1 | ha2
        · rw [ha1]
        · rw [ha2, Pi.add_apply, unitVec_ne D L (Ne.symm hαβ), add_zero]
      have hva_α : v.pos α = a.pos α := hva_pd.2.2.1 α hα_not_a
      have hvb_β : v.pos β = b.pos β := hvb_pd.2.2.1 β hβ_not_b
      rcases hbpos with hb1 | hb2
      · left; ext μ
        by_cases hμα : μ = α
        · rw [hμα]; simp [e, epos, hva_α]
        · by_cases hμβ : μ = β
          · rw [hμβ]; simp [e, epos, Ne.symm hαβ, hvb_β, hb1, haβ]
          · simp only [e, epos, hμα, hμβ, ↓reduceIte]
            rcases hapos with ha1 | ha2
            · rw [ha1]
            · rw [ha2, Pi.add_apply, unitVec_ne D L hμα, add_zero]
      · right; ext μ
        by_cases hμα : μ = α
        · rw [hμα]; simp [e, epos, unitVec_ne D L hαβ, hva_α]
        · by_cases hμβ : μ = β
          · rw [hμβ]; simp [e, epos, Ne.symm hαβ, hvb_β, hb2, haβ]
          · simp only [e, epos, hμα, hμβ, ↓reduceIte,
              Pi.add_apply, unitVec_ne D L hμβ, add_zero]
            rcases hapos with ha1 | ha2
            · rw [ha1]
            · rw [ha2, Pi.add_apply, unitVec_ne D L hμα, add_zero]
    have hinc_b : inc b e ≠ 0 := by
      rw [inc_ne_zero_iff hL]
      refine ⟨α, hα_in_b, by rw [hbdirs]; ext x; simp only [e, mem_erase]; tauto, ?_⟩
      have hbα : b.pos α = c₁.pos α := by
        rcases hbpos with hb1 | hb2
        · rw [hb1]
        · rw [hb2, Pi.add_apply, unitVec_ne D L hαβ, add_zero]
      have hva_α : v.pos α = a.pos α := hva_pd.2.2.1 α hα_not_a
      have hvb_β : v.pos β = b.pos β := hvb_pd.2.2.1 β hβ_not_b
      rcases hapos with ha1 | ha2
      · left; ext μ
        by_cases hμα : μ = α
        · rw [hμα]; simp [e, epos, hva_α, ha1, hbα]
        · by_cases hμβ : μ = β
          · rw [hμβ]; simp [e, epos, Ne.symm hαβ, hvb_β]
          · simp only [e, epos, hμα, hμβ, ↓reduceIte]
            rcases hbpos with hb1 | hb2
            · rw [hb1]
            · rw [hb2, Pi.add_apply, unitVec_ne D L hμβ, add_zero]
      · right; ext μ
        by_cases hμα : μ = α
        · rw [hμα]; simp [e, epos, hva_α, ha2, hbα]
        · by_cases hμβ : μ = β
          · rw [hμβ]; simp [e, epos, Ne.symm hαβ, hvb_β]
          · simp only [e, epos, hμα, hμβ, ↓reduceIte,
              Pi.add_apply, unitVec_ne D L hμα, add_zero]
            rcases hbpos with hb1 | hb2
            · rw [hb1]
            · rw [hb2, Pi.add_apply, unitVec_ne D L hμβ, add_zero]
    have hve : IsCellFace v e := by
      have hsub_e : v.dirs ⊆ e.dirs := by
        intro μ hμ
        exact mem_erase.mpr ⟨fun heq ↦ hβ_not_b (heq ▸ hvb_pd.1 hμ),
          mem_erase.mpr ⟨fun heq ↦ hα_not_a (heq ▸ hva_pd.1 hμ), hv_c₁.1 hμ⟩⟩
      have hqk : q ≤ k := by
        simpa [v.card_eq, e.card_eq] using card_le_card hsub_e
      rw [isCellFace_iff_pos_dirs hL hqk]
      refine ⟨hsub_e, ?_, ?_, ?_⟩
      · intro μ hμ
        have hμα : μ ≠ α := fun heq ↦ hα_not_a (heq ▸ hva_pd.1 hμ)
        have hμβ : μ ≠ β := fun heq ↦ hβ_not_b (heq ▸ hvb_pd.1 hμ)
        simp [e, epos, hμα, hμβ, hv_c₁.2.1 μ hμ]
      · intro μ hμ
        by_cases hμα : μ = α
        · rw [hμα]; simp [e, epos]
        · by_cases hμβ : μ = β
          · rw [hμβ]; simp [e, epos, Ne.symm hαβ]
          · have hμc₁ : μ ∉ c₁.dirs :=
              fun hm ↦ hμ (mem_erase.mpr ⟨hμβ, mem_erase.mpr ⟨hμα, hm⟩⟩)
            simp [e, epos, hμα, hμβ, hv_c₁.2.2.1 μ hμc₁]
      · intro μ hμ
        rcases mem_sdiff.mp hμ with ⟨hμe, hμv⟩
        have hμα : μ ≠ α := (mem_erase.mp (mem_erase.mp hμe).2).1
        have hμβ : μ ≠ β := (mem_erase.mp hμe).1
        have hμc₁ : μ ∈ c₁.dirs := (mem_erase.mp (mem_erase.mp hμe).2).2
        simpa [e, epos, hμα, hμβ] using hv_c₁.2.2.2 μ (mem_sdiff.mpr ⟨hμc₁, hμv⟩)
    exact Or.inr ⟨ha, hb, hva, hvb, e, hve, hinc_a, hinc_b⟩

lemma linkAdj_plaquette_of_isCellFace {D L k q : ℕ} [NeZero L] (hL : 2 ≤ L)
    (c₁ : HypercubicCell D L (k + 2)) (v : HypercubicCell D L q)
    {a b : HypercubicCell D L (k + 1)}
    (ha : plaquette c₁ a ≠ 0) (hb : plaquette c₁ b ≠ 0)
    (hva : IsCellFace v a) (hvb : IsCellFace v b) :
    Relation.ReflTransGen (LinkAdj (plaquette c₁) v) a b :=
  (eq_or_linkAdj_plaquette_of_isCellFace hL c₁ v ha hb hva hvb).elim
    (fun h ↦ h ▸ Relation.ReflTransGen.refl) Relation.ReflTransGen.single

/-- Non-branching condition for a self-avoiding $p$-surface (Section 2, `arXiv_ver1.tex:246`):
every $(p-1)$-cell lies in the boundary of at most two active $p$-links of `C`, and for `p ≥ 2`
every lower-dimensional $q$-cell (`q ≤ p - 2`) has a connected face-adjacency link in `C`
(excluding self-intersections along both codimension-1 and lower-dimensional $q$-cells). -/
def IsNonBranching {D L : ℕ} [NeZero L] : {p : ℕ} → (HypercubicCell D L p → ℤ) → Prop
  | 0, _ => True
  | p + 1, C =>
      (∀ e : HypercubicCell D L p,
        (Finset.univ.filter fun c ↦ C c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2) ∧
      (∀ (q : ℕ), q < p → ∀ v : HypercubicCell D L q,
        ∀ c₁ c₂ : HypercubicCell D L (p + 1),
          C c₁ ≠ 0 → C c₂ ≠ 0 → IsCellFace v c₁ → IsCellFace v c₂ →
            Relation.ReflTransGen (LinkAdj C v) c₁ c₂)

lemma isNonBranching_zero_iff {D L : ℕ} [NeZero L] (C : HypercubicCell D L 0 → ℤ) :
    IsNonBranching C ↔ True := by rfl

@[simp]
lemma isNonBranching_zero {D L : ℕ} [NeZero L] (C : HypercubicCell D L 0 → ℤ) :
    IsNonBranching C :=
  (isNonBranching_zero_iff C).mpr trivial

lemma isNonBranching_succ_iff {D L p : ℕ} [NeZero L] (C : HypercubicCell D L (p + 1) → ℤ) :
    IsNonBranching C ↔
      (∀ e : HypercubicCell D L p,
        (Finset.univ.filter fun c ↦ C c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2) ∧
      (∀ (q : ℕ), q < p → ∀ v : HypercubicCell D L q,
        ∀ c₁ c₂ : HypercubicCell D L (p + 1),
          C c₁ ≠ 0 → C c₂ ≠ 0 → IsCellFace v c₁ → IsCellFace v c₂ →
            Relation.ReflTransGen (LinkAdj C v) c₁ c₂) := by rfl

lemma isNonBranching_one_iff {D L : ℕ} [NeZero L] (C : HypercubicCell D L 1 → ℤ) :
    IsNonBranching C ↔ ∀ e : HypercubicCell D L 0,
      (Finset.univ.filter fun c ↦ C c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2 := by
  simpa using (isNonBranching_succ_iff C)

/-- Self-avoiding closed $p$-dimensional surface $C_p \in \Gamma_p$ (line 246): a nonzero, closed,
unit-coefficient ($\{-1, 0, 1\}$), non-branching $p$-chain. -/
def IsSelfAvoidingSurface {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) : Prop :=
  C ≠ 0 ∧ IsClosedChain C ∧ (∀ c, C c = -1 ∨ C c = 0 ∨ C c = 1) ∧ IsNonBranching C

lemma isSelfAvoidingSurface_iff {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) :
    IsSelfAvoidingSurface C ↔
      C ≠ 0 ∧ IsClosedChain C ∧ (∀ c, C c = -1 ∨ C c = 0 ∨ C c = 1) ∧ IsNonBranching C := by rfl

lemma IsSelfAvoidingSurface.ne_zero {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : IsSelfAvoidingSurface C) : C ≠ 0 := hC.1

lemma IsSelfAvoidingSurface.closed {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : IsSelfAvoidingSurface C) : IsClosedChain C := hC.2.1

lemma IsSelfAvoidingSurface.unit {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : IsSelfAvoidingSurface C) : ∀ c, C c = -1 ∨ C c = 0 ∨ C c = 1 := hC.2.2.1

lemma IsSelfAvoidingSurface.nonBranching {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : IsSelfAvoidingSurface C) : IsNonBranching C := hC.2.2.2

lemma isSelfAvoidingSurface_neg {D L p : ℕ} [NeZero L] {C : HypercubicCell D L p → ℤ}
    (hC : IsSelfAvoidingSurface C) : IsSelfAvoidingSurface (-C) := by
  rcases hC with ⟨hne, hcl, hunit, hnb⟩
  refine ⟨neg_ne_zero.mpr hne, isClosedChain_neg hcl, fun c ↦ ?_, ?_⟩
  · rcases hunit c with h | h | h <;> simp [h]
  · cases p with
    | zero => trivial
    | succ q =>
      refine ⟨fun e ↦ by simpa [neg_ne_zero] using hnb.1 e, ?_⟩
      intro r hr v c₁ c₂ hc₁ hc₂ hv₁ hv₂
      have hconn := hnb.2 r hr v c₁ c₂ (neg_ne_zero.mp hc₁) (neg_ne_zero.mp hc₂) hv₁ hv₂
      clear hc₁ hc₂ hv₁ hv₂
      induction hconn with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact Relation.ReflTransGen.tail ih ((linkAdj_neg_iff C v _ _).mpr hab)

/-- An oriented $p$-plaquette shares at least one active $p$-link with a $p$-chain `C` iff their
supports intersect. -/
def SharesLink {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ)
    (P : OrientedPlaquette D L p) : Prop :=
  ∃ c : HypercubicCell D L p, C c ≠ 0 ∧ P.toChain c ≠ 0

lemma sharesLink_iff {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ)
    (P : OrientedPlaquette D L p) :
    SharesLink C P ↔ ∃ c : HypercubicCell D L p, C c ≠ 0 ∧ P.toChain c ≠ 0 := by rfl

instance instDecidableSharesLink {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ)
    (P : OrientedPlaquette D L p) : Decidable (SharesLink C P) :=
  inferInstanceAs (Decidable (∃ c, C c ≠ 0 ∧ P.toChain c ≠ 0))

lemma sharesLink_rev_iff {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ)
    (P : OrientedPlaquette D L p) : SharesLink C P.rev ↔ SharesLink C P := by
  simp [sharesLink_iff C P.rev, sharesLink_iff C P]

/-- Every $p$-plaquette is a self-avoiding surface when `2 ≤ L`. -/
theorem isSelfAvoidingSurface_plaquette {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (c₁ : HypercubicCell D L (p + 1)) :
    IsSelfAvoidingSurface (plaquette c₁) := by
  refine ⟨?_, isClosedChain_plaquette c₁, ?_, ?_⟩
  · intro hzero
    have hcard := plaquette_card hL c₁
    have h0 : ∀ x, plaquette c₁ x = 0 := congrFun hzero
    simp only [h0, ne_eq, not_true_eq_false, filter_false, card_empty] at hcard
    omega
  · intro c₀
    rw [plaquette_apply]
    exact inc_mem_neg_one_zero_one c₁ c₀
  · cases p with
    | zero => trivial
    | succ q =>
      refine ⟨fun e ↦ ?_, fun r _ v a b ha hb hva hvb ↦
        linkAdj_plaquette_of_isCellFace hL c₁ v ha hb hva hvb⟩
      by_cases hsub : e.dirs ⊆ c₁.dirs
      · have hcard2 : (c₁.dirs \ e.dirs).card = 2 := by
          rw [card_sdiff_of_subset hsub, c₁.card_eq, e.card_eq]; omega
        let f : { μ : Fin D // μ ∈ c₁.dirs \ e.dirs } → HypercubicCell D L (q + 1) :=
          fun ⟨μ, hμ⟩ ↦
            ⟨if e.pos μ = c₁.pos μ then c₁.pos else c₁.pos + unitVec D L μ,
             c₁.dirs.erase μ,
             by rw [card_erase_of_mem (mem_sdiff.mp hμ).1, c₁.card_eq]; omega⟩
        have hsubset : (Finset.univ.filter fun c : HypercubicCell D L (q + 1) ↦
            plaquette c₁ c ≠ 0 ∧ inc c e ≠ 0) ⊆ (c₁.dirs \ e.dirs).attach.image f := by
          intro c hc
          simp only [mem_filter, mem_univ, true_and, plaquette_apply,
            inc_ne_zero_iff hL] at hc
          rcases hc with ⟨⟨μ, hμ, hdirs, hpos⟩, ⟨ν, hν, hedirs, hepos⟩⟩
          have hμν : ν ≠ μ := by
            rw [hdirs] at hν
            exact (mem_erase.mp hν).1
          have hμ_notin : μ ∉ e.dirs := by
            rw [hedirs, hdirs]
            intro hmem
            exact (mem_erase.mp (mem_erase.mp hmem).2).1 rfl
          have hμ_diff : μ ∈ c₁.dirs \ e.dirs := mem_sdiff.mpr ⟨hμ, hμ_notin⟩
          have heμ : e.pos μ = c.pos μ := by
            rcases hepos with he1 | he2
            · rw [he1]
            · rw [he2, Pi.add_apply, unitVec_ne D L hμν.symm, add_zero]
          refine mem_image.mpr ⟨⟨μ, hμ_diff⟩, mem_attach _ _, ?_⟩
          dsimp only [f]
          rcases hpos with hp1 | hp2
          · have heq : e.pos μ = c₁.pos μ := by rw [heμ, hp1]
            exact HypercubicCell.ext (by simp [heq, hp1]) hdirs.symm
          · have hne : e.pos μ ≠ c₁.pos μ := by
              rw [heμ, hp2, Pi.add_apply, unitVec_self]
              intro h
              have : Fact (1 < L) := ⟨by omega⟩
              exact one_ne_zero (add_left_cancel (a := c₁.pos μ) (by simpa using h.symm))
            exact HypercubicCell.ext (by simp [hne, hp2]) hdirs.symm
        calc (Finset.univ.filter fun c : HypercubicCell D L (q + 1) ↦
                plaquette c₁ c ≠ 0 ∧ inc c e ≠ 0).card
            ≤ ((c₁.dirs \ e.dirs).attach.image f).card := Finset.card_le_card hsubset
          _ ≤ (c₁.dirs \ e.dirs).attach.card := Finset.card_image_le
          _ = 2 := by rw [Finset.card_attach, hcard2]
      · have hempty : (Finset.univ.filter fun c : HypercubicCell D L (q + 1) ↦
            plaquette c₁ c ≠ 0 ∧ inc c e ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c _ ⟨h1, h2⟩
          rw [plaquette_apply, inc_ne_zero_iff hL] at h1
          rw [inc_ne_zero_iff hL] at h2
          rcases h1 with ⟨μ, _, hdirs, _⟩
          rcases h2 with ⟨ν, _, hedirs, _⟩
          apply hsub
          intro α hα
          rw [hedirs, hdirs] at hα
          exact (mem_erase.mp (mem_erase.mp hα).2).2
        rw [hempty, Finset.card_empty]
        omega

end PlaquettesAndSurfaces

section DualLattice

/-- Orientation sign $\varepsilon(I) = \prod_{\nu \in I} (-1)^{\nu + 1}$ intertwining primal
and dual incidence numbers. -/
def orientSign {D : ℕ} (I : Finset (Fin D)) : ℤ :=
  ∏ ν ∈ I, (-1 : ℤ) ^ (ν.val + 1)

lemma orientSign_def {D : ℕ} (I : Finset (Fin D)) :
    orientSign I = ∏ ν ∈ I, (-1 : ℤ) ^ (ν.val + 1) := by rfl

lemma orientSign_sq {D : ℕ} (I : Finset (Fin D)) : orientSign I * orientSign I = 1 := by
  simp only [orientSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ν _ ↦ ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma orientSign_mul_erase {D : ℕ} {I : Finset (Fin D)} {μ : Fin D} (hμ : μ ∈ I) :
    orientSign I * orientSign (I.erase μ) = (-1 : ℤ) ^ (μ.val + 1) := by
  rw [orientSign_def I, orientSign_def (I.erase μ)]
  rw [← Finset.mul_prod_erase I _ hμ, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∏ ν ∈ I.erase μ, (-1 : ℤ) ^ (ν.val + 1) * (-1 : ℤ) ^ (ν.val + 1) = 1 := by
    refine Finset.prod_eq_one fun ν _ ↦ ?_
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [h1, mul_one]

/-- Base vertex position of the dual cell corresponding to `(x, I)` on $(\mathbb{Z}/L\mathbb{Z})^D$:
$x + \sum_{\nu \in I} e_\nu$. -/
def dualPos {D L : ℕ} (x : Fin D → ZMod L) (I : Finset (Fin D)) : Fin D → ZMod L :=
  x + ∑ ν ∈ I, unitVec D L ν

lemma dualPos_def {D L : ℕ} (x : Fin D → ZMod L) (I : Finset (Fin D)) :
    dualPos x I = x + ∑ ν ∈ I, unitVec D L ν := by rfl

lemma dualPos_erase {D L : ℕ} (x : Fin D → ZMod L) {I : Finset (Fin D)} {μ : Fin D}
    (hμ : μ ∈ I) :
    dualPos x (I.erase μ) = dualPos x I - unitVec D L μ := by
  simp only [dualPos]
  rw [← Finset.add_sum_erase I _ hμ]
  abel

lemma dualPos_add_erase {D L : ℕ} (x : Fin D → ZMod L) {I : Finset (Fin D)} {μ : Fin D}
    (hμ : μ ∈ I) :
    dualPos (x + unitVec D L μ) (I.erase μ) = dualPos x I := by
  simp only [dualPos]
  rw [← Finset.add_sum_erase I _ hμ]
  abel

/-- Poincaré/Hodge duality bijection between primal $p$-cells and dual $(D - p)$-cells
on $\Lambda_D(L)$. -/
def dualCell {D L p : ℕ} (hp : p ≤ D) :
    HypercubicCell D L p ≃ HypercubicCell D L (D - p) where
  toFun c :=
    ⟨dualPos c.pos c.dirs, c.dirsᶜ, by rw [card_compl, Fintype.card_fin, c.card_eq]⟩
  invFun d :=
    ⟨d.pos - ∑ ν ∈ d.dirsᶜ, unitVec D L ν, d.dirsᶜ,
      by rw [card_compl, Fintype.card_fin, d.card_eq]; omega⟩
  left_inv c := by
    ext : 1
    · simp [dualPos]
    · simp
  right_inv d := by
    ext : 1
    · simp [dualPos]
    · simp

@[simp]
lemma dualCell_pos {D L p : ℕ} (hp : p ≤ D) (c : HypercubicCell D L p) :
    (dualCell hp c).pos = dualPos c.pos c.dirs := by
  cases c; rw [dualCell]; rfl

@[simp]
lemma dualCell_dirs {D L p : ℕ} (hp : p ≤ D) (c : HypercubicCell D L p) :
    (dualCell hp c).dirs = c.dirsᶜ := by
  cases c; rw [dualCell]; rfl

@[simp]
lemma dualCell_symm_pos {D L p : ℕ} (hp : p ≤ D) (d : HypercubicCell D L (D - p)) :
    ((dualCell hp).symm d).pos = d.pos - ∑ ν ∈ d.dirsᶜ, unitVec D L ν := by
  cases d; rw [dualCell]; rfl

@[simp]
lemma dualCell_symm_dirs {D L p : ℕ} (hp : p ≤ D) (d : HypercubicCell D L (D - p)) :
    ((dualCell hp).symm d).dirs = d.dirsᶜ := by
  cases d; rw [dualCell]; rfl

lemma dirRank_add_compl_erase {D : ℕ} {I : Finset (Fin D)} {μ : Fin D} :
    dirRank I μ + dirRank (I.erase μ)ᶜ μ = μ.val := by
  have h1 : (I.erase μ)ᶜ = insert μ Iᶜ := by
    ext α
    simp only [mem_compl, mem_erase, mem_insert]
    tauto
  rw [h1, dirRank_def, dirRank_def, filter_insert, ite_eq_right (lt_irrefl μ)]
  have hdisj : Disjoint (I.filter (· < μ)) (Iᶜ.filter (· < μ)) := by
    rw [Finset.disjoint_left]
    intro α hα1 hα2
    exact (mem_compl.mp (mem_filter.mp hα2).1) (mem_filter.mp hα1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : I.filter (· < μ) ∪ Iᶜ.filter (· < μ) = Finset.univ.filter (· < μ) := by
    ext α
    simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
    tauto
  rw [hunion]
  have him : (Finset.univ.filter (· < μ)).image Fin.val = Finset.range μ.val := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and, Fin.lt_def, mem_range]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact hα
    · intro hk; exact ⟨⟨k, lt_trans hk μ.isLt⟩, hk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

/-- Exact dual-lattice incidence intertwining identity (Section 5.1):
$\varepsilon(c_1.\mathrm{dirs}) \mathrm{Inc}(c_1, c_0) =
  \varepsilon(c_0.\mathrm{dirs}) \mathrm{Inc}(\widehat{c}_0, \widehat{c}_1)$. -/
theorem dualCell_inc {D L p : ℕ} (hp : p + 1 ≤ D)
    (c₁ : HypercubicCell D L (p + 1)) (c₀ : HypercubicCell D L p) :
    orientSign c₁.dirs * inc c₁ c₀ =
      orientSign c₀.dirs *
        inc ((dualCell (by omega) c₀).reindex (by omega)) (dualCell hp c₁) := by
  have hcard_eq : D - p = (D - (p + 1)) + 1 := by omega
  let d₀ := (dualCell (by omega) c₀).reindex hcard_eq
  let d₁ := dualCell hp c₁
  by_cases hex : ∃ μ ∈ c₁.dirs, c₀.dirs = c₁.dirs.erase μ
  · rcases hex with ⟨μ, hμ, hdirs⟩
    have hμd : μ ∈ d₀.dirs := by
      simp [d₀, hdirs, mem_compl]
    have hdirsd : d₁.dirs = d₀.dirs.erase μ := by
      ext α
      simp only [d₁, d₀, HypercubicCell.reindex_dirs, dualCell_dirs, hdirs, mem_compl, mem_erase]
      by_cases hα : α = μ <;> simp [hα, hμ]
    rw [inc_eq_of_mem_erase c₁ c₀ hμ hdirs, inc_eq_of_mem_erase d₀ d₁ hμd hdirsd]
    have hpos1 : d₁.pos = d₀.pos ↔ c₀.pos = c₁.pos + unitVec D L μ := by
      simp only [d₁, d₀, HypercubicCell.reindex_pos, dualCell_pos]
      constructor
      · intro h
        have heq : c₀.pos + ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν =
            c₁.pos + ∑ ν ∈ c₁.dirs, unitVec D L ν := by
          simpa [dualPos, hdirs] using h.symm
        rw [← Finset.add_sum_erase c₁.dirs _ hμ] at heq
        apply add_right_cancel (b := ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν)
        rw [heq]
        abel
      · intro h
        rw [h, hdirs]
        exact (dualPos_add_erase c₁.pos hμ).symm
    have hpos2 : d₁.pos = d₀.pos + unitVec D L μ ↔ c₀.pos = c₁.pos := by
      simp only [d₁, d₀, HypercubicCell.reindex_pos, dualCell_pos]
      constructor
      · intro h
        have heq : c₁.pos + ∑ ν ∈ c₁.dirs, unitVec D L ν =
            c₀.pos + ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν + unitVec D L μ := by
          simpa [dualPos, hdirs] using h
        rw [← Finset.add_sum_erase c₁.dirs _ hμ] at heq
        apply add_right_cancel (b := ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν + unitVec D L μ)
        calc c₀.pos + (∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν + unitVec D L μ)
            = c₀.pos + ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν + unitVec D L μ := by abel
          _ = c₁.pos + (unitVec D L μ + ∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν) := heq.symm
          _ = c₁.pos + (∑ ν ∈ c₁.dirs.erase μ, unitVec D L ν + unitVec D L μ) := by abel
      · intro h
        rw [h, hdirs, dualPos_erase c₁.pos hμ]
        abel
    have hpow : (-1 : ℤ) ^ dirRank d₀.dirs μ =
        (-1 : ℤ) ^ μ.val * (-1 : ℤ) ^ dirRank c₁.dirs μ := by
      have hd_dirs : d₀.dirs = (c₁.dirs.erase μ)ᶜ := by simp [d₀, hdirs]
      rw [hd_dirs]
      have hsum := dirRank_add_compl_erase (I := c₁.dirs) (μ := μ)
      have hpow2 : (-1 : ℤ) ^ (dirRank c₁.dirs μ + dirRank (c₁.dirs.erase μ)ᶜ μ) =
          (-1 : ℤ) ^ μ.val := congrArg (fun k ↦ (-1 : ℤ) ^ k) hsum
      rw [pow_add] at hpow2
      calc (-1 : ℤ) ^ dirRank (c₁.dirs.erase μ)ᶜ μ
          = ((-1 : ℤ) ^ dirRank c₁.dirs μ * (-1 : ℤ) ^ dirRank c₁.dirs μ) *
              (-1 : ℤ) ^ dirRank (c₁.dirs.erase μ)ᶜ μ := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        _ = (-1 : ℤ) ^ dirRank c₁.dirs μ *
              ((-1 : ℤ) ^ dirRank c₁.dirs μ * (-1 : ℤ) ^ dirRank (c₁.dirs.erase μ)ᶜ μ) := by
            ring
        _ = (-1 : ℤ) ^ μ.val * (-1 : ℤ) ^ dirRank c₁.dirs μ := by
            rw [hpow2]; ring
    have hsign_rel : orientSign c₁.dirs = orientSign c₀.dirs * (-1 : ℤ) ^ (μ.val + 1) := by
      rw [hdirs]
      calc orientSign c₁.dirs
          = orientSign c₁.dirs * (orientSign (c₁.dirs.erase μ) * orientSign (c₁.dirs.erase μ)) := by
            rw [orientSign_sq, mul_one]
        _ = orientSign (c₁.dirs.erase μ) * (orientSign c₁.dirs * orientSign (c₁.dirs.erase μ)) := by
            ring
        _ = orientSign (c₁.dirs.erase μ) * (-1 : ℤ) ^ (μ.val + 1) := by
            rw [orientSign_mul_erase hμ]
    simp only [hpos1, hpos2, hpow, hsign_rel, pow_succ]
    ring
  · push Not at hex
    have hexd : ∀ μ ∈ d₀.dirs, d₁.dirs ≠ d₀.dirs.erase μ := by
      intro μ hμd heq
      have hc1 : μ ∈ c₁.dirs := by
        by_contra hnot
        have : μ ∈ d₁.dirs := by simpa [d₁] using hnot
        rw [heq] at this
        exact (mem_erase.mp this).1 rfl
      apply hex μ hc1
      have hμc₀ : μ ∉ c₀.dirs := by simpa [d₀] using hμd
      ext α
      have hmem : α ∈ d₁.dirsᶜ ↔ α ∈ (d₀.dirs.erase μ)ᶜ := by
        simp only [heq]
      simp only [d₁, d₀, HypercubicCell.reindex_dirs, dualCell_dirs, mem_compl, mem_erase,
        not_not] at hmem
      simp only [mem_erase]
      by_cases hα : α = μ
      · simp [hα, hμc₀]
      · simp only [hα, ne_eq, not_false_eq_true, true_and, not_not] at hmem
        simpa [hα] using hmem.symm
    change orientSign c₁.dirs * inc c₁ c₀ = orientSign c₀.dirs * inc d₀ d₁
    rw [inc_eq_zero_of_forall_erase_ne c₁ c₀ hex,
      inc_eq_zero_of_forall_erase_ne d₀ d₁ hexd, mul_zero, mul_zero]

end DualLattice

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  HypercubicCell.pos HypercubicCell.dirs instDecidableEqHypercubicCell
  instDecidableEqHypercubicCell.decEq HypercubicCell.reindex hypercubicCellEquiv
  instFintypeHypercubicCell unitVec dirRank inc bdry cobdry hypercubicChainComplex
  plaquette OrientedPlaquette OrientedPlaquette.toChain OrientedPlaquette.rev
  chainWeight IsClosedChain LinkAdj IsNonBranching IsSelfAvoidingSurface SharesLink
  instDecidableSharesLink orientSign dualPos dualCell

end Papers.arxiv_2507_06555
