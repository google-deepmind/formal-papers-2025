module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Normed.MStructure
public import PaperLib.Analysis.NormedSpace.KadecKlee
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Definitions and Basic Properties for $\mathscr{F}$-Simultaneous Approximative $\tau$-Compactness

This module establishes the foundational definitions and basic regularity lemmas for the study of
the $\mathscr{F}$-simultaneous approximative $\tau$-compactness property ($\tau$-$\mathscr{F}$-SACP)
in real Banach spaces (`arXiv:2501.03347`, Section 1).

## Main declarations

- `TopologyMode`, `IsClosedTau`, `TendstoTau`, `HasSubseqTau`, `IsCompactTau`, `IsNhdsTau`:
  unified parameterization over the norm and weak topologies (`\tau`).
- `NonemptyFiniteSets`, `NonemptyClosedConvexSets`, `NonemptyClosedBoundedSets`,
  `dualAttainmentSet`, `normAttainingDuals`, `IsLEmbedded`: standard Banach-space set families,
  support sets $J_X(f)$, norm-attaining functionals $NA(X)$, and $L$-embedded spaces.
- `BoundedNonnegFn`, `IsMonotoneFn`, `IsWeaklyStrictlyMonotoneFn`, `IsCoerciveFn`,
  `IsConvexConeFn`, `familyCm`, `familyCwm`, `familyCmc`, `familyCwmc`: the cone
  $\ell_\infty^+(F)$ and the four function classes $\mathscr{F}_{cm}, \mathscr{F}_{cwm},
  \mathscr{F}_{cmc}, \mathscr{F}_{cwmc}$.
- `genRadius`, `restrictedRad`, `restrictedCent`, `approxRestrictedCent`, `weightedRadius`,
  `restrictedWeightedRad`, `restrictedWeightedCent`, `chebyshevRadius`, `restrictedChebyshevRad`,
  `restrictedChebyshevCent`: generalized $f$-radii and restricted $f$-centers.
- `IsTauStronglyProximinal`, `IsApproxTauCompact`, `HasRestrictedFCenterProp`,
  `HasTauFPropertyP1`, `HasTauFSACP`, `HasWeightedTauSACP`: $\tau$-strong proximinality,
  approximative $\tau$-compactness, $\mathscr{F}$-rcp, $\tau$-$\mathscr{F}$-property-$(P_1)$,
  $\tau$-$\mathscr{F}$-SACP, and weighted-$\tau$-SACP.
- `IsTauCLUR`, `IsTauALUR`, `IsTauALURDoubleLimit`, `HasNamiokaPhelps`, `IsFrechetSmooth`:
  $\tau$-CLUR, $\tau$-ALUR, Namioka–Phelps, and Fréchet smoothness predicates, together with
  Šmulian's sequential dual characterization of Fréchet smoothness.
- `lipschitzOn_bounded_of_mem_familyCm`, `convexOn_genRadius`, `continuous_genRadius`,
  `genRadius_le_liminf_of_tendstoTau`, `genRadiusDoubleDual`,
  `HasTauFSACP.nonempty_restrictedCent`: local Lipschitz continuity, convexity, weak/norm lower
  semicontinuity of $r_f(\cdot, F)$, and existence of restricted $f$-centers.

## Source correspondence

- Section 1 (`arXiv:2501.03347v1`, Section 1.1): Definitions 1.1–1.7, the two unnumbered Notation
  blocks, and cited properties from Veselý (1997, Proposition 1.4).
-/

public section

open Bornology Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2501_03347

/-! ### Norm and weak topology parameterization (`\tau`) -/

/-- Choice of topology $\tau$ on a real normed space: either the norm topology or the weak
topology. -/
inductive TopologyMode : Type
  | norm : TopologyMode
  | weak : TopologyMode
  deriving DecidableEq, Repr

section TopologyAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `V : Set E` is closed with respect to `mode`. -/
@[expose] def IsClosedTau (mode : TopologyMode) (V : Set E) : Prop :=
  match mode with
  | .norm => IsClosed V
  | .weak => IsClosed (toWeakSpace ℝ E '' V)

/-- Convergence of a sequence `u : ℕ → E` to `x : E` with respect to `mode`. -/
@[expose] def TendstoTau (mode : TopologyMode) (u : ℕ → E) (x : E) : Prop :=
  match mode with
  | .norm => Tendsto u atTop (𝓝 x)
  | .weak => Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))

/-- Existence of a `mode`-convergent subsequence of `u : ℕ → E` with limit in `V`. -/
@[expose] def HasSubseqTau (mode : TopologyMode) (V : Set E) (u : ℕ → E) : Prop :=
  ∃ v ∈ V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoTau mode (u ∘ φ) v

/-- Compactness of `K : Set E` with respect to `mode`. -/
@[expose] def IsCompactTau (mode : TopologyMode) (K : Set E) : Prop :=
  match mode with
  | .norm => IsCompact K
  | .weak => IsCompact (toWeakSpace ℝ E '' K)

/-- `W : Set E` is a `mode`-neighborhood of `x : E`. -/
@[expose] def IsNhdsTau (mode : TopologyMode) (x : E) (W : Set E) : Prop :=
  match mode with
  | .norm => W ∈ 𝓝 x
  | .weak => toWeakSpace ℝ E '' W ∈ 𝓝 (toWeakSpace ℝ E x)

@[simp]
theorem isClosedTau_norm_iff {V : Set E} : IsClosedTau .norm V ↔ IsClosed V := Iff.rfl

@[simp]
theorem isClosedTau_weak_iff {V : Set E} :
    IsClosedTau .weak V ↔ IsClosed (toWeakSpace ℝ E '' V) := Iff.rfl

@[simp]
theorem tendstoTau_norm_iff {u : ℕ → E} {x : E} :
    TendstoTau .norm u x ↔ Tendsto u atTop (𝓝 x) := Iff.rfl

@[simp]
theorem tendstoTau_weak_iff {u : ℕ → E} {x : E} :
    TendstoTau .weak u x ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := Iff.rfl

@[simp]
theorem isCompactTau_norm_iff {K : Set E} : IsCompactTau .norm K ↔ IsCompact K := Iff.rfl

@[simp]
theorem isCompactTau_weak_iff {K : Set E} :
    IsCompactTau .weak K ↔ IsCompact (toWeakSpace ℝ E '' K) := Iff.rfl

@[simp]
theorem isNhdsTau_norm_iff {x : E} {W : Set E} : IsNhdsTau .norm x W ↔ W ∈ 𝓝 x := Iff.rfl

@[simp]
theorem isNhdsTau_weak_iff {x : E} {W : Set E} :
    IsNhdsTau .weak x W ↔ toWeakSpace ℝ E '' W ∈ 𝓝 (toWeakSpace ℝ E x) := Iff.rfl

/-- Norm convergence implies `mode`-convergence for any `mode : TopologyMode`. -/
theorem tendstoTau_of_tendsto_norm (mode : TopologyMode) {u : ℕ → E} {x : E}
    (hu : Tendsto u atTop (𝓝 x)) : TendstoTau mode u x := by
  cases mode
  · exact hu
  · exact ((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hu

/-- A norm-closed subset is `IsClosedTau .norm`, and a norm-closed convex subset is
`IsClosedTau mode` for both norm and weak topologies (Mazur's theorem). -/
theorem isClosedTau_of_isClosed_of_convex (mode : TopologyMode) {V : Set E}
    (hclosed : IsClosed V) (hconv : Convex ℝ V) : IsClosedTau mode V := by
  cases mode
  · exact hclosed
  · simp only [IsClosedTau]
    have hcl : closure (toWeakSpace ℝ E '' V) = toWeakSpace ℝ E '' V := by
      rw [← hconv.toWeakSpace_closure ℝ, hclosed.closure_eq]
    exact hcl ▸ isClosed_closure

/-- If `V` is `mode`-closed and `u : ℕ → E` takes values in `V` and converges in `mode` to `x`,
then `x ∈ V`. -/
theorem mem_of_isClosedTau_of_tendstoTau {mode : TopologyMode} {V : Set E}
    (hV : IsClosedTau mode V) {u : ℕ → E} (huV : ∀ n, u n ∈ V) {x : E}
    (hx : TendstoTau mode u x) : x ∈ V := by
  cases mode
  · exact hV.mem_of_tendsto hx (.of_forall huV)
  · have hmem : toWeakSpace ℝ E x ∈ toWeakSpace ℝ E '' V :=
      hV.mem_of_tendsto hx (.of_forall fun n ↦ mem_image_of_mem _ (huV n))
    exact (toWeakSpace ℝ E).injective.mem_set_image.mp hmem

/-- A `mode`-compact set is sequentially compact in `mode` (metric sequential compactness for norm,
Šmulian's theorem for the weak topology). -/
theorem isCompactTau_hasSubseqTau {mode : TopologyMode} {K : Set E}
    (hK : IsCompactTau mode K) {u : ℕ → E} (hu : ∀ n, u n ∈ K) :
    HasSubseqTau mode K u := by
  cases mode
  · obtain ⟨v, hvK, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
    exact ⟨v, hvK, φ, hφ, hlim⟩
  · have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    obtain ⟨w, hw, φ, hφ, hlim⟩ := hseq (fun n ↦ mem_image_of_mem _ (hu n))
    obtain ⟨v, hvK, rfl⟩ := hw
    exact ⟨v, hvK, φ, hφ, hlim⟩

end TopologyAPI

/-! ### Standard collections of subsets, support sets, and $L$-embedded spaces -/

section Collections

variable (X : Type*) [NormedAddCommGroup X]

/-- $\mathcal{F}(X)$: the collection of all nonempty finite subsets of `X`. -/
@[expose] def NonemptyFiniteSets : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ F.Finite}

/-- $\mathcal{CC}(X)$: the collection of all nonempty closed and convex subsets of `X`. -/
@[expose] def NonemptyClosedConvexSets [NormedSpace ℝ X] : Set (Set X) :=
  {V : Set X | V.Nonempty ∧ IsClosed V ∧ Convex ℝ V}

/-- $\mathcal{CB}(X)$: the collection of all nonempty closed and bounded subsets of `X`. -/
@[expose] def NonemptyClosedBoundedSets : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ IsClosed F ∧ IsBounded F}

variable {X}

/-- Every nonempty finite subset of `X` is closed and bounded
(`\mathcal{F}(X) ⊆ \mathcal{CB}(X)`). -/
theorem nonemptyFiniteSets_subset_nonemptyClosedBoundedSets :
    NonemptyFiniteSets X ⊆ NonemptyClosedBoundedSets X := by
  rintro F ⟨hne, hfin⟩
  exact ⟨hne, hfin.isClosed, hfin.isBounded⟩

variable [NormedSpace ℝ X]

/-- For $f \in S_{X^*}$, the support set $J_X(f) = \{x \in S_X \mid f(x) = 1\}$. -/
@[expose] def dualAttainmentSet (f : StrongDual ℝ X) : Set X :=
  {x ∈ sphere (0 : X) 1 | f x = 1}

/-- $NA(X)$: the set of norm-one continuous linear functionals $f \in S_{X^*}$ that attain their
norm on the unit sphere (equivalently on the closed unit ball). -/
@[expose] def normAttainingDuals : Set (StrongDual ℝ X) :=
  {f ∈ sphere (0 : StrongDual ℝ X) 1 | (dualAttainmentSet f).Nonempty}

@[simp]
theorem mem_dualAttainmentSet_iff {f : StrongDual ℝ X} {x : X} :
    x ∈ dualAttainmentSet f ↔ ‖x‖ = 1 ∧ f x = 1 := by
  simp [dualAttainmentSet]

@[simp]
theorem mem_normAttainingDuals_iff {f : StrongDual ℝ X} :
    f ∈ normAttainingDuals ↔ ‖f‖ = 1 ∧ ∃ x : X, ‖x‖ = 1 ∧ f x = 1 := by
  simp only [normAttainingDuals, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero, Set.Nonempty,
    mem_dualAttainmentSet_iff]

variable (X)

/-- A Banach space `X` is **$L$-embedded** if its canonical image in `StrongDual ℝ (StrongDual ℝ X)`
is an $L$-summand (`Submodule.IsLSummand`). -/
@[expose] def IsLEmbedded : Prop :=
  (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap).IsLSummand

end Collections

/-! ### The cone $\ell_\infty^+(F)$ and classes of monotone convex functions -/

/-- $\ell_\infty^+(F)$: bounded nonnegative real-valued functions on a nonempty set `F`. -/
@[ext]
structure BoundedNonnegFn {α : Type*} (F : Set α) where
  /-- The underlying function on `F`. -/
  toFun : F → ℝ
  /-- Pointwise nonnegativity. -/
  nonneg' : ∀ t : F, 0 ≤ toFun t
  /-- Boundedness above on `F`. -/
  bddAbove' : BddAbove (range toFun)

namespace BoundedNonnegFn

variable {α : Type*} {F : Set α}

instance : CoeFun (BoundedNonnegFn F) (fun _ ↦ F → ℝ) where
  coe := BoundedNonnegFn.toFun

theorem nonneg (φ : BoundedNonnegFn F) (t : F) : 0 ≤ φ t := φ.nonneg' t

theorem bddAbove (φ : BoundedNonnegFn F) : BddAbove (range φ) := φ.bddAbove'

instance : LE (BoundedNonnegFn F) where
  le φ₁ φ₂ := ∀ t : F, φ₁ t ≤ φ₂ t

theorem le_iff {φ₁ φ₂ : BoundedNonnegFn F} : φ₁ ≤ φ₂ ↔ ∀ t : F, φ₁ t ≤ φ₂ t := Iff.rfl

instance : PartialOrder (BoundedNonnegFn F) where
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ t := (h₁₂ t).trans (h₂₃ t)
  le_antisymm _ _ h₁₂ h₂₁ := BoundedNonnegFn.ext (funext fun t ↦ le_antisymm (h₁₂ t) (h₂₁ t))

/-- The constant function `c : ℝ` in `BoundedNonnegFn F` for `0 ≤ c`. -/
@[expose] def const (c : ℝ) (hc : 0 ≤ c) : BoundedNonnegFn F where
  toFun _ := c
  nonneg' _ := hc
  bddAbove' := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

@[simp]
theorem const_apply (c : ℝ) (hc : 0 ≤ c) (t : F) : const (F := F) c hc t = c := rfl

/-- Nonnegative linear combination $a \varphi_1 + b \varphi_2$ in $\ell_\infty^+(F)$ for
$a, b \ge 0$. -/
@[expose] def linComb (a : ℝ) (ha : 0 ≤ a) (φ₁ : BoundedNonnegFn F)
    (b : ℝ) (hb : 0 ≤ b) (φ₂ : BoundedNonnegFn F) : BoundedNonnegFn F where
  toFun t := a * φ₁ t + b * φ₂ t
  nonneg' t := add_nonneg (mul_nonneg ha (φ₁.nonneg t)) (mul_nonneg hb (φ₂.nonneg t))
  bddAbove' := by
    obtain ⟨M₁, hM₁⟩ := φ₁.bddAbove
    obtain ⟨M₂, hM₂⟩ := φ₂.bddAbove
    refine ⟨a * M₁ + b * M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ (mem_range_self t)) ha)
      (mul_le_mul_of_nonneg_left (hM₂ (mem_range_self t)) hb)

@[simp]
theorem linComb_apply (a : ℝ) (ha : 0 ≤ a) (φ₁ : BoundedNonnegFn F)
    (b : ℝ) (hb : 0 ≤ b) (φ₂ : BoundedNonnegFn F) (t : F) :
    linComb a ha φ₁ b hb φ₂ t = a * φ₁ t + b * φ₂ t := rfl

/-- The supremum norm $\|\varphi\|_\infty = \sup_{t \in F} \varphi(t)$ on $\ell_\infty^+(F)$. -/
@[expose] noncomputable def supNorm (φ : BoundedNonnegFn F) : ℝ :=
  sSup (range φ)

theorem supNorm_nonneg (hF : F.Nonempty) (φ : BoundedNonnegFn F) : 0 ≤ φ.supNorm := by
  obtain ⟨x, hx⟩ := hF
  exact le_csSup_of_le φ.bddAbove (mem_range_self (⟨x, hx⟩ : F)) (φ.nonneg ⟨x, hx⟩)

theorem apply_le_supNorm (φ : BoundedNonnegFn F) (t : F) : φ t ≤ φ.supNorm :=
  le_csSup φ.bddAbove (mem_range_self t)

theorem supNorm_le_iff (hF : F.Nonempty) (φ : BoundedNonnegFn F) {M : ℝ} :
    φ.supNorm ≤ M ↔ ∀ t : F, φ t ≤ M := by
  have hne : (range φ).Nonempty := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨φ ⟨x, hx⟩, mem_range_self (⟨x, hx⟩ : F)⟩
  refine ⟨fun h t ↦ (φ.apply_le_supNorm t).trans h, fun h ↦ csSup_le hne ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h t

/-- The supremum distance $\sup_{t \in F} |\varphi_1(t) - \varphi_2(t)|$ on $\ell_\infty^+(F)$. -/
@[expose] noncomputable def supDist (φ₁ φ₂ : BoundedNonnegFn F) : ℝ :=
  sSup (range fun t : F ↦ |φ₁ t - φ₂ t|)

theorem bddAbove_abs_sub (φ₁ φ₂ : BoundedNonnegFn F) :
    BddAbove (range fun t : F ↦ |φ₁ t - φ₂ t|) := by
  obtain ⟨M₁, hM₁⟩ := φ₁.bddAbove
  obtain ⟨M₂, hM₂⟩ := φ₂.bddAbove
  refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  calc
    |φ₁ t - φ₂ t| ≤ |φ₁ t| + |φ₂ t| := abs_sub _ _
    _ = φ₁ t + φ₂ t := by rw [abs_of_nonneg (φ₁.nonneg t), abs_of_nonneg (φ₂.nonneg t)]
    _ ≤ max M₁ 0 + max M₂ 0 :=
      add_le_add ((hM₁ (mem_range_self t)).trans (le_max_left _ _))
        ((hM₂ (mem_range_self t)).trans (le_max_left _ _))

theorem supDist_nonneg (hF : F.Nonempty) (φ₁ φ₂ : BoundedNonnegFn F) :
    0 ≤ supDist φ₁ φ₂ := by
  obtain ⟨x, hx⟩ := hF
  exact le_csSup_of_le (bddAbove_abs_sub φ₁ φ₂) (mem_range_self (⟨x, hx⟩ : F)) (abs_nonneg _)

theorem abs_sub_le_supDist (φ₁ φ₂ : BoundedNonnegFn F) (t : F) :
    |φ₁ t - φ₂ t| ≤ supDist φ₁ φ₂ :=
  le_csSup (bddAbove_abs_sub φ₁ φ₂) (mem_range_self t)

theorem supDist_le_iff (hF : F.Nonempty) (φ₁ φ₂ : BoundedNonnegFn F) {M : ℝ} :
    supDist φ₁ φ₂ ≤ M ↔ ∀ t : F, |φ₁ t - φ₂ t| ≤ M := by
  have hne : (range fun t : F ↦ |φ₁ t - φ₂ t|).Nonempty := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨|φ₁ ⟨x, hx⟩ - φ₂ ⟨x, hx⟩|, mem_range_self (⟨x, hx⟩ : F)⟩
  refine ⟨fun h t ↦ (abs_sub_le_supDist φ₁ φ₂ t).trans h, fun h ↦ csSup_le hne ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h t

theorem supDist_comm (φ₁ φ₂ : BoundedNonnegFn F) : supDist φ₁ φ₂ = supDist φ₂ φ₁ := by
  simp only [supDist, abs_sub_comm]

end BoundedNonnegFn

section FunctionClasses

variable {α : Type*} {F : Set α}

/-- Definition 1.1(a): `f : BoundedNonnegFn F → ℝ` is **monotone** if
`φ₁ ≤ φ₂ → f φ₁ ≤ f φ₂`. -/
@[expose] def IsMonotoneFn (f : BoundedNonnegFn F → ℝ) : Prop :=
  ∀ ⦃φ₁ φ₂ : BoundedNonnegFn F⦄, φ₁ ≤ φ₂ → f φ₁ ≤ f φ₂

/-- Definition 1.1(b): `f : BoundedNonnegFn F → ℝ` is **weakly strictly monotone** if it is
monotone and strict pointwise inequality `∀ t, φ₁ t < φ₂ t` implies `f φ₁ < f φ₂`. -/
@[expose] def IsWeaklyStrictlyMonotoneFn (f : BoundedNonnegFn F → ℝ) : Prop :=
  IsMonotoneFn f ∧ ∀ ⦃φ₁ φ₂ : BoundedNonnegFn F⦄, (∀ t : F, φ₁ t < φ₂ t) → f φ₁ < f φ₂

/-- Definition 1.1(c): `f : BoundedNonnegFn F → ℝ` is **coercive** if `f φ → ∞` as
`‖φ‖_∞ → ∞`. -/
@[expose] def IsCoerciveFn (f : BoundedNonnegFn F → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ φ : BoundedNonnegFn F, R ≤ φ.supNorm → M ≤ f φ

/-- Convexity of `f : BoundedNonnegFn F → ℝ` on the convex cone $\ell_\infty^+(F)$. -/
@[expose] def IsConvexConeFn (f : BoundedNonnegFn F → ℝ) : Prop :=
  ∀ ⦃φ₁ φ₂ : BoundedNonnegFn F⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b),
    a + b = 1 → f (BoundedNonnegFn.linComb a ha φ₁ b hb φ₂) ≤ a * f φ₁ + b * f φ₂

/-- Section 1 Notation (1): $\mathscr{F}_{cm}(F)$, the class of convex monotone functions
`BoundedNonnegFn F → ℝ` taking nonnegative values. -/
@[expose] def familyCm (F : Set α) : Set (BoundedNonnegFn F → ℝ) :=
  {f | (∀ φ, 0 ≤ f φ) ∧ IsConvexConeFn f ∧ IsMonotoneFn f}

/-- Section 1 Notation (2): $\mathscr{F}_{cwm}(F)$, the class of convex weakly strictly monotone
nonnegative functions on $\ell_\infty^+(F)$. -/
@[expose] def familyCwm (F : Set α) : Set (BoundedNonnegFn F → ℝ) :=
  {f | (∀ φ, 0 ≤ f φ) ∧ IsConvexConeFn f ∧ IsWeaklyStrictlyMonotoneFn f}

/-- Section 1 Notation (3): $\mathscr{F}_{cmc}(F)$, the class of convex monotone coercive
nonnegative functions on $\ell_\infty^+(F)$. -/
@[expose] def familyCmc (F : Set α) : Set (BoundedNonnegFn F → ℝ) :=
  {f | (∀ φ, 0 ≤ f φ) ∧ IsConvexConeFn f ∧ IsMonotoneFn f ∧ IsCoerciveFn f}

/-- Section 1 Notation (4): $\mathscr{F}_{cwmc}(F)$, the class of convex weakly strictly monotone
coercive nonnegative functions on $\ell_\infty^+(F)$. -/
@[expose] def familyCwmc (F : Set α) : Set (BoundedNonnegFn F → ℝ) :=
  {f | (∀ φ, 0 ≤ f φ) ∧ IsConvexConeFn f ∧ IsWeaklyStrictlyMonotoneFn f ∧ IsCoerciveFn f}

theorem familyCwm_subset_familyCm : familyCwm F ⊆ familyCm F :=
  fun _ ⟨h0, hconv, hwsm⟩ ↦ ⟨h0, hconv, hwsm.1⟩

theorem familyCmc_subset_familyCm : familyCmc F ⊆ familyCm F :=
  fun _ ⟨h0, hconv, hmon, _⟩ ↦ ⟨h0, hconv, hmon⟩

theorem familyCwmc_subset_familyCwm : familyCwmc F ⊆ familyCwm F :=
  fun _ ⟨h0, hconv, hwsm, _⟩ ↦ ⟨h0, hconv, hwsm⟩

theorem familyCwmc_subset_familyCmc : familyCwmc F ⊆ familyCmc F :=
  fun _ ⟨h0, hconv, hwsm, hcoer⟩ ↦ ⟨h0, hconv, hwsm.1, hcoer⟩

/-- Local Lipschitz continuity of any convex monotone nonnegative function on bounded subsets of
$\ell_\infty^+(F)$ (Veselý 1997, Proposition 1.4). -/
theorem lipschitzOn_bounded_of_mem_familyCm (hF : F.Nonempty) {f : BoundedNonnegFn F → ℝ}
    (hf : f ∈ familyCm F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ⦃φ₁ φ₂ : BoundedNonnegFn F⦄,
      φ₁.supNorm ≤ R → φ₂.supNorm ≤ R → |f φ₁ - f φ₂| ≤ L * BoundedNonnegFn.supDist φ₁ φ₂ := by
  obtain ⟨hf0, hconv, hmon⟩ := hf
  let cR : BoundedNonnegFn F := BoundedNonnegFn.const (R + 2) (by linarith)
  refine ⟨f cR, hf0 cR, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  set δ := BoundedNonnegFn.supDist φ₁ φ₂
  have hδ0 : 0 ≤ δ := BoundedNonnegFn.supDist_nonneg hF φ₁ φ₂
  by_cases hδ_gt : 1 < δ
  · have hle1 : φ₁ ≤ cR := fun t ↦ by
      have ht := (φ₁.apply_le_supNorm t).trans hφ₁
      change φ₁ t ≤ R + 2
      linarith
    have hle2 : φ₂ ≤ cR := fun t ↦ by
      have ht := (φ₂.apply_le_supNorm t).trans hφ₂
      change φ₂ t ≤ R + 2
      linarith
    have hf1 : f φ₁ ≤ f cR := hmon hle1
    have hf2 : f φ₂ ≤ f cR := hmon hle2
    have habs : |f φ₁ - f φ₂| ≤ f cR :=
      abs_sub_le_iff.mpr ⟨by linarith [hf0 φ₂], by linarith [hf0 φ₁]⟩
    calc
      |f φ₁ - f φ₂| ≤ f cR * 1 := by linarith
      _ ≤ f cR * δ := mul_le_mul_of_nonneg_left hδ_gt.le (hf0 cR)
  · push Not at hδ_gt
    by_cases hδ_eq : δ = 0
    · have heq : φ₁ = φ₂ := by
        ext t
        have ht := (BoundedNonnegFn.abs_sub_le_supDist φ₁ φ₂ t).trans_eq hδ_eq
        exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)
      simp [heq, hδ_eq]
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_eq)
      have one_sided (ψ₁ ψ₂ : BoundedNonnegFn F) (hψ₁ : ψ₁.supNorm ≤ R) (hψ₂ : ψ₂.supNorm ≤ R)
          (hdist : BoundedNonnegFn.supDist ψ₁ ψ₂ = δ) : f ψ₁ - f ψ₂ ≤ f cR * δ := by
        let χ : BoundedNonnegFn F :=
          { toFun := fun t ↦ ψ₂ t + ((1 + δ) / δ) * |ψ₁ t - ψ₂ t|
            nonneg' := fun t ↦ add_nonneg (ψ₂.nonneg t) (mul_nonneg (by positivity) (abs_nonneg _))
            bddAbove' := by
              obtain ⟨M, hM⟩ := ψ₂.bddAbove
              refine ⟨M + ((1 + δ) / δ) * δ, ?_⟩
              rintro _ ⟨t, rfl⟩
              have ht : |ψ₁ t - ψ₂ t| ≤ δ := hdist ▸ BoundedNonnegFn.abs_sub_le_supDist ψ₁ ψ₂ t
              exact add_le_add (hM (mem_range_self t))
                (mul_le_mul_of_nonneg_left ht (by positivity)) }
        have hχ_le : χ ≤ cR := fun t ↦ by
          have ht : |ψ₁ t - ψ₂ t| ≤ δ := hdist ▸ BoundedNonnegFn.abs_sub_le_supDist ψ₁ ψ₂ t
          have hmul : ((1 + δ) / δ) * |ψ₁ t - ψ₂ t| ≤ 1 + δ := by
            calc
              ((1 + δ) / δ) * |ψ₁ t - ψ₂ t| ≤ ((1 + δ) / δ) * δ :=
                mul_le_mul_of_nonneg_left ht (by positivity)
              _ = 1 + δ := div_mul_cancel₀ _ hδ_pos.ne'
          calc
            χ t = ψ₂ t + ((1 + δ) / δ) * |ψ₁ t - ψ₂ t| := rfl
            _ ≤ R + (1 + δ) := add_le_add ((ψ₂.apply_le_supNorm t).trans hψ₂) hmul
            _ ≤ R + 2 := by linarith
        have ha : 0 ≤ 1 / (1 + δ) := by positivity
        have hb : 0 ≤ δ / (1 + δ) := by positivity
        have hab : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp
        have hdom : ψ₁ ≤ BoundedNonnegFn.linComb (1 / (1 + δ)) ha ψ₂ (δ / (1 + δ)) hb χ := by
          intro t
          have hle_abs : ψ₁ t ≤ ψ₂ t + |ψ₁ t - ψ₂ t| := by
            linarith [le_abs_self (ψ₁ t - ψ₂ t)]
          simp only [BoundedNonnegFn.linComb_apply, χ]
          have hiden :
              (1 / (1 + δ)) * ψ₂ t + (δ / (1 + δ)) * (ψ₂ t + ((1 + δ) / δ) * |ψ₁ t - ψ₂ t|) =
                ψ₂ t + |ψ₁ t - ψ₂ t| := by
            field_simp [hδ_pos.ne', (show 1 + δ ≠ 0 by linarith)]
            ring
          linarith
        have h1 := (hmon hdom).trans (hconv ha hb hab)
        have h2 : (1 / (1 + δ)) * f ψ₂ + (δ / (1 + δ)) * f χ ≤ f ψ₂ + δ * f cR := by
          have hle_psi : (1 / (1 + δ)) * f ψ₂ ≤ 1 * f ψ₂ := by
            gcongr
            · exact hf0 ψ₂
            · rw [div_le_one (by linarith)]; linarith
          have hle_chi : (δ / (1 + δ)) * f χ ≤ δ * f cR := by
            calc
              (δ / (1 + δ)) * f χ ≤ (δ / (1 + δ)) * f cR :=
                mul_le_mul_of_nonneg_left (hmon hχ_le) hb
              _ ≤ δ * f cR := by
                gcongr
                · exact hf0 cR
                · exact div_le_self hδ0 (by linarith)
          linarith
        linarith [mul_comm (f cR) δ]
      exact abs_sub_le_iff.mpr
        ⟨one_sided φ₁ φ₂ hφ₁ hφ₂ rfl,
          one_sided φ₂ φ₁ hφ₂ hφ₁ (BoundedNonnegFn.supDist_comm φ₂ φ₁)⟩

end FunctionClasses

/-! ### Generalized radius $r_f(x, F)$ and restricted centers $\mathrm{Cent}_V^f(F)$ -/

section GeneralizedCentersSeminormed

variable {X : Type*} [NormedAddCommGroup X] {F : Set X}

/-- The distance profile $t \mapsto \|x - t\|$ on a bounded set `F : Set X` as an element of
$\ell_\infty^+(F)$. -/
@[expose] def distProfile (x : X) (hF : IsBounded F) : BoundedNonnegFn F where
  toFun t := ‖x - (t : X)‖
  nonneg' _ := norm_nonneg _
  bddAbove' := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF
    refine ⟨‖x‖ + C, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc
      ‖x - (t : X)‖ ≤ ‖x‖ + ‖(t : X)‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + C := by linarith [hC t t.2]

@[simp]
theorem distProfile_apply (x : X) (hF : IsBounded F) (t : F) :
    distProfile x hF t = ‖x - (t : X)‖ := rfl

theorem distProfile_supNorm_le (x : X) (hne : F.Nonempty) (hF : IsBounded F)
    {M : ℝ} (hM : ∀ t ∈ F, ‖t‖ ≤ M) :
    (distProfile x hF).supNorm ≤ ‖x‖ + M := by
  rw [BoundedNonnegFn.supNorm_le_iff hne]
  intro t
  calc
    ‖x - (t : X)‖ ≤ ‖x‖ + ‖(t : X)‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + M := by linarith [hM t t.2]

/-- Section 1 Notation(1): $r_f(x, F) = f((\|x - a\|)_{a \in F})$. -/
@[expose] def genRadius (f : BoundedNonnegFn F → ℝ) (x : X) (hF : IsBounded F) : ℝ :=
  f (distProfile x hF)

theorem genRadius_def (f : BoundedNonnegFn F → ℝ) (x : X) (hF : IsBounded F) :
    genRadius f x hF = f (distProfile x hF) := rfl

/-- Section 1 Notation(2): $\mathrm{rad}_V^f(F) = \inf_{v \in V} r_f(v, F)$. -/
@[expose] noncomputable def restrictedRad (V : Set X) (f : BoundedNonnegFn F → ℝ)
    (hF : IsBounded F) : ℝ :=
  sInf ((fun v : X ↦ genRadius f v hF) '' V)

theorem restrictedRad_def (V : Set X) (f : BoundedNonnegFn F → ℝ) (hF : IsBounded F) :
    restrictedRad V f hF = sInf ((fun v : X ↦ genRadius f v hF) '' V) := rfl

/-- Section 1 Notation(3):
$\mathrm{Cent}_V^f(F) = \{v \in V \mid r_f(v, F) = \mathrm{rad}_V^f(F)\}$. -/
@[expose] noncomputable def restrictedCent (V : Set X) (f : BoundedNonnegFn F → ℝ)
    (hF : IsBounded F) : Set X :=
  {v ∈ V | genRadius f v hF = restrictedRad V f hF}

/-- Section 1 Notation(4): $\delta\text{-}\mathrm{Cent}_V^f(F) =
\{v \in V \mid r_f(v, F) \le \mathrm{rad}_V^f(F) + \delta\}$. -/
@[expose] noncomputable def approxRestrictedCent (δ : ℝ) (V : Set X) (f : BoundedNonnegFn F → ℝ)
    (hF : IsBounded F) : Set X :=
  {v ∈ V | genRadius f v hF ≤ restrictedRad V f hF + δ}

@[simp]
theorem mem_restrictedCent_iff {V : Set X} {f : BoundedNonnegFn F → ℝ} {hF : IsBounded F}
    {v : X} : v ∈ restrictedCent V f hF ↔ v ∈ V ∧ genRadius f v hF = restrictedRad V f hF :=
  Iff.rfl

@[simp]
theorem mem_approxRestrictedCent_iff {δ : ℝ} {V : Set X} {f : BoundedNonnegFn F → ℝ}
    {hF : IsBounded F} {v : X} :
    v ∈ approxRestrictedCent δ V f hF ↔ v ∈ V ∧ genRadius f v hF ≤ restrictedRad V f hF + δ :=
  Iff.rfl

theorem restrictedCent_subset_approxRestrictedCent {δ : ℝ} (hδ : 0 ≤ δ) (V : Set X)
    (f : BoundedNonnegFn F → ℝ) (hF : IsBounded F) :
    restrictedCent V f hF ⊆ approxRestrictedCent δ V f hF := by
  rintro v ⟨hvV, hveq⟩
  exact ⟨hvV, by linarith⟩

/-- The weighted functional $f_\rho(a) = \sup_{t \in F} \rho(t) a(t)$ for
$\rho \in \ell_\infty^+(F)$. -/
@[expose] noncomputable def weightedFn (ρ : BoundedNonnegFn F) (a : BoundedNonnegFn F) : ℝ :=
  sSup (range fun t : F ↦ ρ t * a t)

/-- Section 1 Notation: weighted farthest distance $r_\rho(x, F)$. -/
@[expose] noncomputable def weightedRadius (ρ : BoundedNonnegFn F) (x : X)
    (hF : IsBounded F) : ℝ :=
  genRadius (weightedFn ρ) x hF

/-- Section 1 Notation: restricted weighted radius $\mathrm{rad}_V^\rho(F)$. -/
@[expose] noncomputable def restrictedWeightedRad (V : Set X) (ρ : BoundedNonnegFn F)
    (hF : IsBounded F) : ℝ :=
  restrictedRad V (weightedFn ρ) hF

/-- Section 1 Notation: restricted weighted center $\mathrm{Cent}_V^\rho(F)$. -/
@[expose] noncomputable def restrictedWeightedCent (V : Set X) (ρ : BoundedNonnegFn F)
    (hF : IsBounded F) : Set X :=
  restrictedCent V (weightedFn ρ) hF

/-- Section 1 Notation: farthest distance $r(x, F) = \sup_{t \in F} \|x - t\|$. -/
@[expose] noncomputable def chebyshevRadius (x : X) (hF : IsBounded F) : ℝ :=
  weightedRadius (BoundedNonnegFn.const 1 zero_le_one) x hF

/-- Section 1 Notation: restricted Chebyshev radius $\mathrm{rad}_V(F)$. -/
@[expose] noncomputable def restrictedChebyshevRad (V : Set X) (hF : IsBounded F) : ℝ :=
  restrictedWeightedRad V (BoundedNonnegFn.const 1 zero_le_one) hF

/-- Section 1 Notation: restricted Chebyshev center $\mathrm{Cent}_V(F)$. -/
@[expose] noncomputable def restrictedChebyshevCent (V : Set X) (hF : IsBounded F) : Set X :=
  restrictedWeightedCent V (BoundedNonnegFn.const 1 zero_le_one) hF

theorem bddBelow_genRadius_image (V : Set X) {f : BoundedNonnegFn F → ℝ}
    (hf : ∀ φ, 0 ≤ f φ) (hF : IsBounded F) :
    BddBelow ((fun v : X ↦ genRadius f v hF) '' V) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hf _⟩

theorem restrictedRad_le_genRadius {V : Set X} {f : BoundedNonnegFn F → ℝ}
    (hf : ∀ φ, 0 ≤ f φ) (hF : IsBounded F) {v : X} (hv : v ∈ V) :
    restrictedRad V f hF ≤ genRadius f v hF :=
  csInf_le (bddBelow_genRadius_image V hf hF) (mem_image_of_mem _ hv)

theorem le_restrictedRad_iff {V : Set X} (hV : V.Nonempty)
    {f : BoundedNonnegFn F → ℝ} (hf : ∀ φ, 0 ≤ f φ) (hF : IsBounded F) {c : ℝ} :
    c ≤ restrictedRad V f hF ↔ ∀ v ∈ V, c ≤ genRadius f v hF := by
  refine ⟨fun h v hv ↦ h.trans (restrictedRad_le_genRadius hf hF hv), fun h ↦ ?_⟩
  exact le_csInf (hV.image _) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

theorem approxRestrictedCent_nonempty {V : Set X} (hV : V.Nonempty)
    {f : BoundedNonnegFn F → ℝ} (hf : ∀ φ, 0 ≤ f φ) (hF : IsBounded F)
    {δ : ℝ} (hδ : 0 < δ) :
    (approxRestrictedCent δ V f hF).Nonempty := by
  have _ := bddBelow_genRadius_image V hf hF
  have hlt : restrictedRad V f hF < restrictedRad V f hF + δ := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨v, hv, rfl⟩, hvlt⟩ := exists_lt_of_csInf_lt (hV.image _) hlt
  exact ⟨v, hv, hvlt.le⟩

/-- For $f \in \mathscr{F}_{cm}(F)$, $x \mapsto r_f(x, F)$ is norm-continuous on $X$. -/
theorem continuous_genRadius (hne : F.Nonempty) {f : BoundedNonnegFn F → ℝ}
    (hf : f ∈ familyCm F) (hF : IsBounded F) :
    Continuous (fun x : X ↦ genRadius f x hF) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF
  let R := ‖x₀‖ + 1 + max C 0
  have hR : 0 ≤ R := by positivity
  obtain ⟨L, hL0, hLip⟩ := lipschitzOn_bounded_of_mem_familyCm hne hf hR
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
  have hx_eps : ‖x - x₀‖ < ε / (L + 1) := hx.trans_le (min_le_right _ _)
  have hp0 : (distProfile x₀ hF).supNorm ≤ R := by
    refine (distProfile_supNorm_le x₀ hne hF fun t ht ↦ hC t ht).trans ?_
    dsimp [R]
    linarith [le_max_left C 0]
  have hp : (distProfile x hF).supNorm ≤ R := by
    have hnorm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc
        ‖x‖ = ‖x₀ + (x - x₀)‖ := by abel_nf
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by linarith
    refine (distProfile_supNorm_le x hne hF fun t ht ↦ hC t ht).trans ?_
    dsimp [R]
    linarith [le_max_left C 0]
  have hdist : BoundedNonnegFn.supDist (distProfile x hF) (distProfile x₀ hF) ≤ ‖x - x₀‖ := by
    rw [BoundedNonnegFn.supDist_le_iff hne]
    intro t
    calc
      |‖x - (t : X)‖ - ‖x₀ - (t : X)‖| ≤ ‖(x - (t : X)) - (x₀ - (t : X))‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖x - x₀‖ := by rw [sub_sub_sub_cancel_right]
  calc
    |genRadius f x hF - genRadius f x₀ hF| ≤
        L * BoundedNonnegFn.supDist (distProfile x hF) (distProfile x₀ hF) := hLip hp hp0
    _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hdist hL0
    _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hx_eps (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

end GeneralizedCentersSeminormed

section GeneralizedCentersNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Set X}

/-- For $f \in \mathscr{F}_{cm}(F)$, $x \mapsto r_f(x, F)$ is convex on $X$. -/
theorem convexOn_genRadius {f : BoundedNonnegFn F → ℝ}
    (hf : f ∈ familyCm F) (hF : IsBounded F) :
    ConvexOn ℝ univ (fun x : X ↦ genRadius f x hF) := by
  obtain ⟨_, hconv, hmon⟩ := hf
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdom : distProfile (a • x + b • y) hF ≤
      BoundedNonnegFn.linComb a ha (distProfile x hF) b hb (distProfile y hF) := by
    intro t
    have hsplit : a • x + b • y - (t : X) = a • (x - (t : X)) + b • (y - (t : X)) := by
      calc
        a • x + b • y - (t : X) = a • x + b • y - (a + b) • (t : X) := by rw [hab, one_smul]
        _ = a • (x - (t : X)) + b • (y - (t : X)) := by module
    calc
      ‖a • x + b • y - (t : X)‖ = ‖a • (x - (t : X)) + b • (y - (t : X))‖ := by rw [hsplit]
      _ ≤ ‖a • (x - (t : X))‖ + ‖b • (y - (t : X))‖ := norm_add_le _ _
      _ = a * ‖x - (t : X)‖ + b * ‖y - (t : X)‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  exact (hmon hdom).trans (hconv ha hb hab)

/-- For $f \in \mathscr{F}_{cm}(F)$, $x \mapsto r_f(x, F)$ is `mode`-lower semicontinuous on $X$
(in particular, sequentially lower semicontinuous under both norm and weak topologies). -/
theorem genRadius_le_liminf_of_tendstoTau (mode : TopologyMode) (hne : F.Nonempty)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCm F) (hF : IsBounded F)
    {u : ℕ → X} {x : X} (hu : TendstoTau mode u x) {c : ℝ}
    (hc : Tendsto (fun n ↦ genRadius f (u n) hF) atTop (𝓝 c)) :
    genRadius f x hF ≤ c := by
  by_contra! hlt
  let m : ℝ := (c + genRadius f x hF) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmx : m < genRadius f x hF := by dsimp [m]; linarith
  let S : Set X := {y : X | genRadius f y hF ≤ m}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_genRadius hne hf hF) continuous_const
  have hS_conv : Convex ℝ S := by
    simpa [S] using (convexOn_genRadius hf hF).convex_le m
  have hS_tau : IsClosedTau mode S := isClosedTau_of_isClosed_of_convex mode hS_closed hS_conv
  let U : Set X := {y : X | m < genRadius f y hF}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_genRadius hne hf hF)
  have hev : ∀ᶠ n in atTop, u n ∈ U := by
    cases mode
    · exact hu.eventually (hU_open.mem_nhds hmx)
    · have hS_w : IsClosed (toWeakSpace ℝ X '' S) := hS_tau
      have hU_w : IsOpen ((toWeakSpace ℝ X '' S)ᶜ) := hS_w.isOpen_compl
      have hmem : toWeakSpace ℝ X x ∈ (toWeakSpace ℝ X '' S)ᶜ := by
        intro hxS
        obtain ⟨y, hyS, hyx⟩ := hxS
        have heq : y = x := (toWeakSpace ℝ X).injective hyx
        subst heq
        exact (not_le.mpr hmx) hyS
      have hev_w := hu.eventually (hU_w.mem_nhds hmem)
      refine hev_w.mono fun n hn ↦ ?_
      change m < genRadius f (u n) hF
      by_contra! hle
      exact hn (mem_image_of_mem _ hle)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htail : Tendsto (fun k ↦ genRadius f (u (N + k)) hF) atTop (𝓝 c) :=
    hc.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat N)
  have hm_le_c : m ≤ c := ge_of_tendsto' htail fun k ↦
    le_of_lt (show m < genRadius f (u (N + k)) hF from hN (N + k) (Nat.le_add_right N k))
  linarith

/-- For $f \in \mathscr{F}_{cm}(F)$ and $F \subseteq X$ bounded, the canonical bidual extension
$\Lambda \mapsto f((\|\Lambda - \iota(t)\|)_{t \in F})$ (Veselý 1997, Proposition 1.4(iv)). -/
@[expose] noncomputable def genRadiusDoubleDual (f : BoundedNonnegFn F → ℝ)
    (Λ : StrongDual ℝ (StrongDual ℝ X)) (hF : IsBounded F) : ℝ :=
  f { toFun := fun t ↦ ‖Λ - NormedSpace.inclusionInDoubleDual ℝ X (t : X)‖
      nonneg' := fun _ ↦ norm_nonneg _
      bddAbove' := by
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF
        refine ⟨‖Λ‖ + C, ?_⟩
        rintro _ ⟨t, rfl⟩
        have hnorm_t : ‖NormedSpace.inclusionInDoubleDual ℝ X (t : X)‖ = ‖(t : X)‖ :=
          (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (t : X)
        calc
          ‖Λ - NormedSpace.inclusionInDoubleDual ℝ X (t : X)‖
            ≤ ‖Λ‖ + ‖NormedSpace.inclusionInDoubleDual ℝ X (t : X)‖ := norm_sub_le _ _
          _ = ‖Λ‖ + ‖(t : X)‖ := by rw [hnorm_t]
          _ ≤ ‖Λ‖ + C := by linarith [hC t t.2] }

theorem genRadiusDoubleDual_apply_inclusion (f : BoundedNonnegFn F → ℝ) (x : X)
    (hF : IsBounded F) :
    genRadiusDoubleDual f (NormedSpace.inclusionInDoubleDual ℝ X x) hF = genRadius f x hF := by
  simp only [genRadiusDoubleDual, genRadius]
  refine congrArg f ?_
  ext t
  simp only [distProfile_apply, ← map_sub]
  exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (x - (t : X))

end GeneralizedCentersNormed

/-! ### $\tau$-strong proximinality and $\tau$-$\mathscr{F}$-SACP -/

section SACPDefinitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The $\delta$-metric projection set
$P_V(x, \delta) = \{v \in V \mid \|v - x\| < d(x, V) + \delta\}$. -/
@[expose] def approxMetricProjSet (V : Set X) (x : X) (δ : ℝ) : Set X :=
  {v ∈ V | ‖v - x‖ < infDist x V + δ}

/-- Definition 1.2(a): a `mode`-closed subset `V` of `X` is **$\tau$-strongly proximinal** if
`P_V(x)` is nonempty for every `x : X` and for every `mode`-neighborhood `W` of `0`, there exists
`δ > 0` such that `P_V(x, δ) ⊆ P_V(x) + W`. -/
@[expose] def IsTauStronglyProximinal (mode : TopologyMode) (V : Set X) : Prop :=
  ∀ x : X, (NormedSpace.metricProjSet V x).Nonempty ∧
    ∀ W : Set X, IsNhdsTau mode 0 W →
      ∃ δ : ℝ, 0 < δ ∧
        approxMetricProjSet V x δ ⊆
          {z : X | ∃ p ∈ NormedSpace.metricProjSet V x, ∃ w ∈ W, z = p + w}

/-- Definition 1.2(b): a `mode`-closed subset `V` of `X` is **approximatively $\tau$-compact** if
for every `x : X` and every sequence `v : ℕ → X` in `V` satisfying `‖x - v n‖ → infDist x V`,
`(v n)` has a `mode`-convergent subsequence with limit in `V`. -/
@[expose] def IsApproxTauCompact (mode : TopologyMode) (V : Set X) : Prop :=
  ∀ x : X, ∀ v : ℕ → X, (∀ n, v n ∈ V) →
    Tendsto (fun n ↦ ‖x - v n‖) atTop (𝓝 (infDist x V)) → HasSubseqTau mode V v

/-- Family assignment $\mathscr{F}$ attaching a set of admissible functions
`BoundedNonnegFn F → ℝ` to each bounded subset `F : Set X`. -/
abbrev FunctionFamily (X : Type*) :=
  ∀ F : Set X, Set (BoundedNonnegFn F → ℝ)

/-- Definition 1.3(a): the triplet `(X, V, 𝔉)` has the **restricted $\mathscr{F}$-center property**
($\mathscr{F}$-rcp) if $\mathrm{Cent}_V^f(F) \neq \emptyset$ for all $F \in \mathfrak{F}$ and
$f \in \mathscr{F}(F)$. -/
@[expose] def HasRestrictedFCenterProp (V : Set X) (𝔉 : Set (Set X))
    (ℱ : FunctionFamily X) : Prop :=
  ∀ F ∈ 𝔉, ∀ hF : IsBounded F, ∀ f ∈ ℱ F, (restrictedCent V f hF).Nonempty

/-- Definition 1.3(b): the triplet `(X, V, 𝔉)` has **$\tau$-$\mathscr{F}$-property-$(P_1)$** if
$\mathrm{Cent}_V^f(F) \neq \emptyset$ and for all `mode`-neighborhoods `W` of `0`, there exists
`δ > 0` such that $\delta\text{-}\mathrm{Cent}_V^f(F) \subseteq \mathrm{Cent}_V^f(F) + W`. -/
@[expose] def HasTauFPropertyP1 (mode : TopologyMode) (V : Set X) (𝔉 : Set (Set X))
    (ℱ : FunctionFamily X) : Prop :=
  ∀ F ∈ 𝔉, ∀ hF : IsBounded F, ∀ f ∈ ℱ F,
    (restrictedCent V f hF).Nonempty ∧
      ∀ W : Set X, IsNhdsTau mode 0 W →
        ∃ δ : ℝ, 0 < δ ∧
          approxRestrictedCent δ V f hF ⊆
            {z : X | ∃ p ∈ restrictedCent V f hF, ∃ w ∈ W, z = p + w}

/-- Definition 1.3(c): the triplet `(X, V, 𝔉)` has the **$\mathscr{F}$-simultaneous approximative
$\tau$-compactness property** ($\tau$-$\mathscr{F}$-SACP) if for all $F \in \mathfrak{F}$,
$f \in \mathscr{F}(F)$, and every `(v n)` in `V` with $r_f(v_n, F) \to \mathrm{rad}_V^f(F)$,
`(v n)` has a `mode`-convergent subsequence with limit in `V`. -/
@[expose] def HasTauFSACP (mode : TopologyMode) (V : Set X) (𝔉 : Set (Set X))
    (ℱ : FunctionFamily X) : Prop :=
  ∀ F ∈ 𝔉, ∀ hF : IsBounded F, ∀ f ∈ ℱ F, ∀ v : ℕ → X, (∀ n, v n ∈ V) →
    Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 (restrictedRad V f hF)) →
      HasSubseqTau mode V v

/-- Definition 1.3(d): the triplet `(X, V, 𝔉)` has the **weighted simultaneous approximative
$\tau$-compactness property** (weighted-$\tau$-SACP) if for all $F \in \mathfrak{F}$, all
nontrivial bounded weights $\rho \in \ell_\infty^+(F)$ (i.e., `∃ t : F, 0 < ρ t`), and any
sequence `(v n)` in `V` with $r_\rho(v_n, F) \to \mathrm{rad}_V^\rho(F)$, `(v n)` has a
`mode`-convergent subsequence in `V`. -/
@[expose] def HasWeightedTauSACP (mode : TopologyMode) (V : Set X) (𝔉 : Set (Set X)) : Prop :=
  ∀ F ∈ 𝔉, ∀ hF : IsBounded F, ∀ ρ : BoundedNonnegFn F, (∃ t : F, 0 < ρ t) →
    ∀ v : ℕ → X, (∀ n, v n ∈ V) →
      Tendsto (fun n ↦ weightedRadius ρ (v n) hF) atTop (𝓝 (restrictedWeightedRad V ρ hF)) →
        HasSubseqTau mode V v

/-- Monotonicity of `HasTauFSACP` under shrinking the function family `ℱ₁ ⊆ ℱ₂`. -/
theorem HasTauFSACP.mono_family {mode : TopologyMode} {V : Set X} {𝔉 : Set (Set X)}
    {ℱ₁ ℱ₂ : FunctionFamily X} (h : HasTauFSACP mode V 𝔉 ℱ₂) (hsub : ∀ F, ℱ₁ F ⊆ ℱ₂ F) :
    HasTauFSACP mode V 𝔉 ℱ₁ :=
  fun F hF𝔉 hF f hf v hvV hlim ↦ h F hF𝔉 hF f (hsub F hf) v hvV hlim

/-- Monotonicity of `HasTauFSACP` under shrinking the set collection `𝔉₁ ⊆ 𝔉₂`. -/
theorem HasTauFSACP.mono_sets {mode : TopologyMode} {V : Set X} {𝔉₁ 𝔉₂ : Set (Set X)}
    {ℱ : FunctionFamily X} (h : HasTauFSACP mode V 𝔉₂ ℱ) (hsub : 𝔉₁ ⊆ 𝔉₂) :
    HasTauFSACP mode V 𝔉₁ ℱ :=
  fun F hF𝔉 hF f hf v hvV hlim ↦ h F (hsub hF𝔉) hF f hf v hvV hlim

/-- Veselý (1997, Proposition 1.4(i)): if `(X, V, 𝔉)` has $\tau$-$\mathscr{F}$-SACP and `V` is
nonempty, then `(X, V, 𝔉)` has $\mathscr{F}$-rcp (`\mathrm{Cent}_V^f(F)` is nonempty)
whenever `F.Nonempty` and `f ∈ familyCm F`. -/
theorem HasTauFSACP.nonempty_restrictedCent {mode : TopologyMode} {V : Set X}
    (hV_ne : V.Nonempty) {𝔉 : Set (Set X)}
    {ℱ : FunctionFamily X} (hsacp : HasTauFSACP mode V 𝔉 ℱ)
    {F : Set X} (hF𝔉 : F ∈ 𝔉) (hne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ ℱ F) (hf_cm : f ∈ familyCm F) :
    (restrictedCent V f hF).Nonempty := by
  have hex (n : ℕ) : ∃ v ∈ V, genRadius f v hF ≤ restrictedRad V f hF + 1 / ((n : ℝ) + 1) :=
    approxRestrictedCent_nonempty hV_ne hf_cm.1 hF (by positivity)
  choose v hvV hv_le using hex
  have hlim : Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 (restrictedRad V f hF)) := by
    have hup : Tendsto (fun n : ℕ ↦ restrictedRad V f hF + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (restrictedRad V f hF)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ restrictedRad_le_genRadius hf_cm.1 hF (hvV n)) hv_le
  obtain ⟨v₀, hv₀V, φ, hφ_mono, hφ_lim⟩ := hsacp F hF𝔉 hF f hf v hvV hlim
  have hφ_rad : Tendsto (fun k ↦ genRadius f (v (φ k)) hF) atTop (𝓝 (restrictedRad V f hF)) :=
    hlim.comp hφ_mono.tendsto_atTop
  have hle : genRadius f v₀ hF ≤ restrictedRad V f hF :=
    genRadius_le_liminf_of_tendstoTau mode hne hf_cm hF hφ_lim hφ_rad
  exact ⟨v₀, hv₀V, le_antisymm hle (restrictedRad_le_genRadius hf_cm.1 hF hv₀V)⟩

end SACPDefinitions

/-! ### Rotundity, Namioka–Phelps, and Fréchet smoothness definitions -/

section GeometryProperties

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Definition 1.5(a) (Vlasov 1973): `X` is **$\tau$-compactly locally uniformly rotund**
($\tau$-CLUR) if for every $x \in S_X$ and every sequence $(x_n) \subseteq B_X$ with
$\|\frac{1}{2}(x_n + x)\| \to 1$, `(x n)` has a `mode`-convergent subsequence. -/
@[expose] def IsTauCLUR (mode : TopologyMode) : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∀ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) →
    Tendsto (fun n ↦ ‖(2 : ℝ)⁻¹ • (u n + x)‖) atTop (𝓝 1) → HasSubseqTau mode univ u

/-- Definition 1.5(b) (Bandyopadhyay–Huang–Lin 2004, sequential double-limit form): `X` is
**$\tau$-almost locally uniformly rotund** ($\tau$-ALUR) if for all $x, x_n \in S_X$ and
$h_m \in S_{X^*}$ such that $\lim_m \lim_n h_m(\frac{1}{2}(x_n + x)) = 1$,
$x_n \xrightarrow{\tau} x$. -/
@[expose] def IsTauALURDoubleLimit (mode : TopologyMode) : Prop :=
  ∀ (x : X) (u : ℕ → X) (h : ℕ → StrongDual ℝ X) (c : ℕ → ℝ),
    ‖x‖ = 1 → (∀ n, ‖u n‖ = 1) → (∀ m, ‖h m‖ = 1) →
    (∀ m, Tendsto (fun n ↦ h m ((2 : ℝ)⁻¹ • (u n + x))) atTop (𝓝 (c m))) →
    Tendsto c atTop (𝓝 1) → TendstoTau mode u x

/-- Definition 1.5(b) (Bandyopadhyay–Huang–Lin 2004, norm-attaining functional characterization):
`X` is **$\tau$-ALUR** if for every $f \in NA(X)$ and every sequence $(x_n) \subseteq B_X$ with
$f(x_n) \to 1$, `(x n)` is `mode`-convergent. -/
@[expose] def IsTauALUR (mode : TopologyMode) : Prop :=
  ∀ f ∈ normAttainingDuals (X := X), ∀ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) →
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 1) → ∃ x : X, TendstoTau mode u x

/-- Definition 1.6 (Namioka–Phelps 1975): `X` has the **Namioka–Phelps property** if weak-*
and norm convergence coincide on the dual unit sphere $S_{X^*}$. -/
@[expose] def HasNamiokaPhelps : Prop :=
  ∀ f : StrongDual ℝ X, ∀ fn : ℕ → StrongDual ℝ X,
    ‖f‖ = 1 → (∀ n, ‖fn n‖ = 1) →
    Tendsto (fun n ↦ StrongDual.toWeakDual (fn n)) atTop (𝓝 (StrongDual.toWeakDual f)) →
    Tendsto fn atTop (𝓝 f)

/-- Definition 1.7(b): `X` is **Fréchet smooth** if the norm function `x ↦ ‖x‖` is Fréchet
differentiable at every point of the unit sphere $S_X$. -/
@[expose] def IsFrechetSmooth : Prop :=
  ∀ x : X, ‖x‖ = 1 → DifferentiableAt ℝ (norm : X → ℝ) x

variable {X}

/-- Forward implication from the double-limit definition of $\tau$-ALUR to the `NA(X)`
characterization (Definition 1.5(b)). -/
theorem IsTauALURDoubleLimit.toIsTauALUR {mode : TopologyMode}
    (h : IsTauALURDoubleLimit X mode) : IsTauALUR X mode := by
  intro f hf u hu_ball hfu
  rw [mem_normAttainingDuals_iff] at hf
  obtain ⟨hf_norm, x, hx_norm, hfx⟩ := hf
  refine ⟨x, ?_⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hfu tendsto_const_nhds (fun n ↦ ?_) hu_ball
    calc
      f (u n) ≤ |f (u n)| := le_abs_self _
      _ ≤ ‖f‖ * ‖u n‖ := f.le_opNorm _
      _ = ‖u n‖ := by rw [hf_norm, one_mul]
  have hev_pos : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖u n‖ :=
    hnorm_lim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_pos
  let v : ℕ → X := fun n ↦ ‖u (n + N)‖⁻¹ • u (n + N)
  have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
    have hpos : 0 < ‖u (n + N)‖ := lt_trans (by norm_num) (hN (n + N) (Nat.le_add_left N n))
    rw [norm_smul_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  have hfv : Tendsto (fun n ↦ f (v n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (‖u (n + N)‖)⁻¹ * f (u (n + N))) atTop (𝓝 (1⁻¹ * 1)) :=
      (hnorm_lim.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero |>.mul
        (hfu.comp (tendsto_add_atTop_nat N))
    simpa [v, map_smul, smul_eq_mul] using h1
  have hmid : Tendsto (fun n ↦ f ((2 : ℝ)⁻¹ • (v n + x))) atTop (𝓝 1) := by
    have hlin : (fun n ↦ f ((2 : ℝ)⁻¹ • (v n + x))) = fun n ↦ (2 : ℝ)⁻¹ * (f (v n) + 1) := by
      ext n
      simp only [map_add, map_smul, smul_eq_mul, hfx]
    rw [hlin]
    have h2 : Tendsto (fun n ↦ (2 : ℝ)⁻¹ * (f (v n) + 1)) atTop (𝓝 ((2 : ℝ)⁻¹ * (1 + 1))) :=
      tendsto_const_nhds.mul (hfv.add tendsto_const_nhds)
    have h21 : (2 : ℝ)⁻¹ * (1 + 1) = 1 := by norm_num
    rwa [h21] at h2
  have hv_tau : TendstoTau mode v x :=
    h x v (fun _ ↦ f) (fun _ ↦ 1) hx_norm hv_norm (fun _ ↦ hf_norm) (fun _ ↦ hmid)
      tendsto_const_nhds
  have hv_shift : TendstoTau mode (fun n ↦ u (n + N)) x := by
    cases mode
    · rw [tendstoTau_norm_iff] at hv_tau ⊢
      have hprod : Tendsto (fun n ↦ ‖u (n + N)‖ • v n) atTop (𝓝 ((1 : ℝ) • x)) :=
        (hnorm_lim.comp (tendsto_add_atTop_nat N)).smul hv_tau
      have heq : (fun n ↦ ‖u (n + N)‖ • v n) = fun n ↦ u (n + N) := by
        ext n
        have hpos : 0 < ‖u (n + N)‖ := lt_trans (by norm_num) (hN (n + N) (Nat.le_add_left N n))
        simp [v, smul_smul, mul_inv_cancel₀ hpos.ne']
      rwa [heq, one_smul] at hprod
    · rw [tendstoTau_weak_iff] at hv_tau ⊢
      have hprod : Tendsto (fun n ↦ ‖u (n + N)‖ • toWeakSpace ℝ X (v n)) atTop
          (𝓝 ((1 : ℝ) • toWeakSpace ℝ X x)) :=
        (hnorm_lim.comp (tendsto_add_atTop_nat N)).smul hv_tau
      have heq : (fun n ↦ ‖u (n + N)‖ • toWeakSpace ℝ X (v n)) =
          fun n ↦ toWeakSpace ℝ X (u (n + N)) := by
        ext n
        have hpos : 0 < ‖u (n + N)‖ := lt_trans (by norm_num) (hN (n + N) (Nat.le_add_left N n))
        rw [← map_smul]
        congr 1
        simp [v, smul_smul, mul_inv_cancel₀ hpos.ne']
      rwa [heq, one_smul] at hprod
  cases mode
  · rw [tendstoTau_norm_iff] at hv_shift ⊢
    exact (tendsto_add_atTop_iff_nat N).mp hv_shift
  · rw [tendstoTau_weak_iff] at hv_shift ⊢
    exact (tendsto_add_atTop_iff_nat N).mp hv_shift

/-- Šmulian's theorem (forward direction): if `X` is Fréchet smooth, then at every $x \in S_X$,
every sequence $(f_n) \subseteq S_{X^*}$ with $f_n(x) \to 1$ converges in norm to the unique
support functional of $x$. -/
theorem IsFrechetSmooth.tendsto_dual_of_tendsto_apply_one (hsm : IsFrechetSmooth X)
    {x : X} (hx : ‖x‖ = 1) {fn : ℕ → StrongDual ℝ X} (hfn : ∀ n, ‖fn n‖ = 1)
    (hlim : Tendsto (fun n ↦ fn n x) atTop (𝓝 1)) :
    ∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧ f x = 1 ∧ Tendsto fn atTop (𝓝 f) := by
  have hdiff := hsm x hx
  set L : StrongDual ℝ X := fderiv ℝ (norm : X → ℝ) x
  have hhas : HasFDerivAt (norm : X → ℝ) L x := hdiff.hasFDerivAt
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_tend_zero : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdir (z : X) :
      Tendsto (fun n ↦ (t n)⁻¹ * (‖x + t n • z‖ - ‖x‖)) atTop (𝓝 (L z)) := by
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h0 : Tendsto (fun n ↦ t n • z) atTop (𝓝 ((0 : ℝ) • z)) :=
        ht_tend_zero.smul tendsto_const_nhds
      have ht_tend : Tendsto (fun n ↦ x + t n • z) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add h0
      have h1 := (hasFDerivAt_iff_tendsto.mp hhas).comp ht_tend
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1
      have h1_mul := h1.const_mul ‖z‖
      rw [mul_zero] at h1_mul
      have hdiff_tend :
          Tendsto (fun n ↦ |(t n)⁻¹ * (‖x + t n • z‖ - ‖x‖) - L z|) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h1_mul
        dsimp only [Function.comp_def]
        have hnorm_tz : ‖x + t n • z - x‖ = t n * ‖z‖ := by
          simp [norm_smul, abs_of_pos (ht_pos n)]
        rw [hnorm_tz, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
        have habs_inv : |(t n)⁻¹| = (t n)⁻¹ := abs_of_pos (inv_pos.mpr (ht_pos n))
        have hrew :
            ‖z‖ * ((t n * ‖z‖)⁻¹ * ‖‖x + t n • z‖ - ‖x‖ - L (t n • z)‖) =
              |(t n)⁻¹ * (‖x + t n • z‖ - ‖x‖) - L z| := by
          rw [Real.norm_eq_abs, mul_inv, mul_comm (t n)⁻¹, ← mul_assoc, ← mul_assoc,
            mul_inv_cancel₀ hz_pos.ne', one_mul, ← habs_inv,
            ← abs_mul, mul_sub, map_smul, smul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (ht_pos n).ne', one_mul, habs_inv]
        exact hrew.ge
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_tend)
  have hLx : L x = 1 := by
    have hconst : (fun n ↦ (t n)⁻¹ * (‖x + t n • x‖ - ‖x‖)) = fun _ ↦ (1 : ℝ) := by
      ext n
      have h1t : 0 < 1 + t n := by linarith [ht_pos n]
      have hxx : x + t n • x = (1 + t n) • x := by module
      rw [hxx, norm_smul_of_nonneg h1t.le, hx, mul_one, add_sub_cancel_left,
        inv_mul_cancel₀ (ht_pos n).ne']
    have hx_dir := hdir x
    rw [hconst] at hx_dir
    exact tendsto_nhds_unique hx_dir tendsto_const_nhds
  have hL_norm : ‖L‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_) ?_
    · have hslope_bound (n : ℕ) : |(t n)⁻¹ * (‖x + t n • y‖ - ‖x‖)| ≤ ‖y‖ := by
        rw [abs_mul, abs_inv, abs_of_pos (ht_pos n), inv_mul_eq_div, div_le_iff₀ (ht_pos n)]
        calc
          |‖x + t n • y‖ - ‖x‖| ≤ ‖(x + t n • y) - x‖ := abs_norm_sub_norm_le _ _
          _ = ‖y‖ * t n := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n), mul_comm]
      have hnorm_tend := (hdir y).norm
      simpa [Real.norm_eq_abs, one_mul] using le_of_tendsto' hnorm_tend hslope_bound
    · simpa [hLx, hx] using L.le_opNorm x
  refine ⟨L, hL_norm, hLx, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hasymp := hasFDerivAt_iff_tendsto.mp hhas
  rw [Metric.tendsto_nhds] at hasymp
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp (hasymp (ε / 4) hε4)
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hev_fn : ∀ᶠ n in atTop, 1 - (ε / 4) * r < fn n x :=
    hlim.eventually (Ioi_mem_nhds (by linarith [mul_pos hε4 hr]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_fn
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hop : ‖fn n - L‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · let u := ‖y‖⁻¹ • y
      have hu : ‖u‖ = 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      have hru_dist : dist (x + r • u) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le, hu, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have happrox := hδ_bound hru_dist
      simp only [dist_zero_right, Real.norm_eq_abs, add_sub_cancel_left, norm_smul_of_nonneg hr.le,
        hu, mul_one] at happrox
      have happrox_div : |‖x + r • u‖ - ‖x‖ - L (r • u)| ≤ (ε / 4) * r := by
        rw [abs_mul, abs_inv, abs_of_pos hr, abs_abs, inv_mul_eq_div, div_lt_iff₀ hr] at happrox
        linarith
      have hfn_le : fn n (x + r • u) ≤ ‖x + r • u‖ := by
        calc
          fn n (x + r • u) ≤ |fn n (x + r • u)| := le_abs_self _
          _ ≤ ‖fn n‖ * ‖x + r • u‖ := (fn n).le_opNorm _
          _ = ‖x + r • u‖ := by rw [hfn n, one_mul]
      have hdiff_u : (fn n - L) u ≤ ε / 2 := by
        have hlin1 : fn n (x + r • u) = fn n x + r * fn n u := by simp [map_add, map_smul]
        have hlin2 : L (r • u) = r * L u := by simp [map_smul]
        have h1 : r * (fn n u - L u) ≤ r * (ε / 2) := by
          have ha := (abs_le.mp happrox_div).2
          have hfnx := hN n hn
          rw [hx] at ha
          linarith
        exact le_of_mul_le_mul_left h1 hr
      have hdiff_neg_u : (fn n - L) (-u) ≤ ε / 2 := by
        have hu' : ‖-u‖ = 1 := by simp [hu]
        have hru_dist' : dist (x + r • (-u)) x < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le, hu', mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        have happrox' := hδ_bound hru_dist'
        simp only [dist_zero_right, Real.norm_eq_abs, add_sub_cancel_left,
          norm_smul_of_nonneg hr.le, hu', mul_one] at happrox'
        have happrox_div' : |‖x + r • (-u)‖ - ‖x‖ - L (r • (-u))| ≤ (ε / 4) * r := by
          rw [abs_mul, abs_inv, abs_of_pos hr, abs_abs, inv_mul_eq_div, div_lt_iff₀ hr] at happrox'
          linarith
        have hfn_le' : fn n (x + r • (-u)) ≤ ‖x + r • (-u)‖ := by
          calc
            fn n (x + r • (-u)) ≤ |fn n (x + r • (-u))| := le_abs_self _
            _ ≤ ‖fn n‖ * ‖x + r • (-u)‖ := (fn n).le_opNorm _
            _ = ‖x + r • (-u)‖ := by rw [hfn n, one_mul]
        have hlin1 : fn n (x + r • (-u)) = fn n x + r * fn n (-u) := by simp [map_add, map_smul]
        have hlin2 : L (r • (-u)) = r * L (-u) := by simp [map_smul]
        have h1 : r * (fn n (-u) - L (-u)) ≤ r * (ε / 2) := by
          have ha := (abs_le.mp happrox_div').2
          have hfnx := hN n hn
          rw [hx] at ha
          linarith
        exact le_of_mul_le_mul_left h1 hr
      have habs_u : |(fn n - L) u| ≤ ε / 2 := by
        rw [abs_le]
        refine ⟨?_, hdiff_u⟩
        have hneg : (fn n - L) (-u) = -(fn n - L) u := map_neg _ _
        linarith
      have hy_eq : y = ‖y‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)]
      rw [hy_eq, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg y),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), hu, mul_one]
      calc
        ‖y‖ * |(fn n - L) u| ≤ ‖y‖ * (ε / 2) := mul_le_mul_of_nonneg_left habs_u (norm_nonneg y)
        _ = (ε / 2) * ‖y‖ := mul_comm _ _
  linarith

end GeometryProperties

end Papers.arxiv_2501_03347
