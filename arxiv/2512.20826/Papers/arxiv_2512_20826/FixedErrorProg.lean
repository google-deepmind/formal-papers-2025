module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Papers.arxiv_2512_20826.Defs

import PaperLib.Optimization.Minimax.SionMinimax
import Papers.arxiv_2512_20826.Separation
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Fixed-Estimator Worst-Case Error Convex Program (`arxiv-2512.20826`)

Formalization of Section 3.1 standard-simplex variational identities, finite-dimensional
linear-projection minimax threshold swap, and fixed-estimator worst-case error convex optimization
program (Proposition 4, Eq. (8)) of `arXiv:2512.20826v1` over
Mathlib's canonical `Convexity.StdSimplex`.

## Main declarations

* `sum_mul_le_iSup_of_stdSimplex`, `exists_stdSimplex_sum_mul_eq_iSup`, `iSup_eq_sSup_stdSimplex`,
  `iInf_le_sum_mul_of_stdSimplex`, `exists_stdSimplex_sum_mul_eq_iInf`, `iInf_eq_sInf_stdSimplex`:
  variational extremum identities over `Convexity.StdSimplex ℝ I`.
* `forall_mem_add_iInf_le_iff_exists_stdSimplex`: linear-projection minimax threshold swap over
  arbitrary convex sets `K` in real vector spaces.
* `IsFixedErrorProgFeasible`, `isFixedErrorProgFeasible_def`, `isFixedErrorProgFeasible_iff`,
  `isFixedErrorProgFeasible_iff_supportFun`, `forall_abs_sub_le_iff_exists_fixedErrorProgFeasible`,
  `isLeast_fixedErrorProg`, `sSup_abs_sub_eq_sInf_fixedErrorProg`,
  `iSup_abs_sub_eq_iInf_fixedErrorProg_ereal`, `sSup_abs_sub_eq_sInf_fixedErrorProg_dual`,
  `worstCaseError_supAffineFun_eq_sInf`: fixed sup-affine worst-case error convex program
  (Proposition 4).
* `fixedErrorProg_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 3.1 (lines 870--875, 920--924, 1036--1040, standard simplex `\cS^I`):
  `sum_mul_le_iSup_of_stdSimplex`, `exists_stdSimplex_sum_mul_eq_iSup`, `iSup_eq_sSup_stdSimplex`,
  `iInf_le_sum_mul_of_stdSimplex`, `exists_stdSimplex_sum_mul_eq_iInf`, `iInf_eq_sInf_stdSimplex`.
* Section 3.1 (Proposition 4, Eq. (8), lines 878--970):
  `forall_mem_add_iInf_le_iff_exists_stdSimplex`, `IsFixedErrorProgFeasible`,
  `isFixedErrorProgFeasible_iff_supportFun`, `forall_abs_sub_le_iff_exists_fixedErrorProgFeasible`,
  `isLeast_fixedErrorProg`, `sSup_abs_sub_eq_sInf_fixedErrorProg`,
  `iSup_abs_sub_eq_iInf_fixedErrorProg_ereal`, `sSup_abs_sub_eq_sInf_fixedErrorProg_dual`,
  `worstCaseError_supAffineFun_eq_sInf`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2512_20826

/-! ### 1. Standard simplex variational identities -/

section StdSimplex

/-- Simplex-weighted average is bounded above by the supremum. -/
theorem sum_mul_le_iSup_of_stdSimplex {I : Type*} [Fintype I]
    (σ : Convexity.StdSimplex ℝ I) (x : I → ℝ) :
    ∑ i : I, σ.weights i * x i ≤ ⨆ i : I, x i := by
  have hbdd : BddAbove (Set.range x) := Set.Finite.bddAbove (Set.finite_range x)
  calc ∑ i : I, σ.weights i * x i
      ≤ ∑ i : I, σ.weights i * ⨆ j : I, x j :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd i) (σ.weights_nonneg i)
    _ = (∑ i : I, σ.weights i) * ⨆ j : I, x j := (Finset.sum_mul _ _ _).symm
    _ = ⨆ i : I, x i := by rw [σ.total_of_fintype, one_mul]

/-- The supremum of a finite real tuple is attained by a vertex in the standard simplex. -/
theorem exists_stdSimplex_sum_mul_eq_iSup {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    ∃ σ : Convexity.StdSimplex ℝ I, ∑ i : I, σ.weights i * x i = ⨆ i : I, x i := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  refine ⟨Convexity.StdSimplex.single i₀, ?_⟩
  have hsup : (⨆ i : I, x i) = x i₀ := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range x)) i₀)
    rw [← hi₀]
    exact Finset.le_sup' x (Finset.mem_univ i)
  rw [hsup]
  simp [Finsupp.single_apply]

/-- Variational characterization of the maximum as a supremum over the standard simplex. -/
theorem iSup_eq_sSup_stdSimplex {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    (⨆ i : I, x i) =
      sSup (Set.range fun σ : Convexity.StdSimplex ℝ I ↦ ∑ i : I, σ.weights i * x i) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hEq⟩ := exists_stdSimplex_sum_mul_eq_iSup x
    have hbdd :
        BddAbove (Set.range fun τ : Convexity.StdSimplex ℝ I ↦ ∑ i : I, τ.weights i * x i) :=
      ⟨⨆ i : I, x i, by rintro _ ⟨τ, rfl⟩; exact sum_mul_le_iSup_of_stdSimplex τ x⟩
    rw [← hEq]
    exact le_csSup hbdd ⟨σ, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    exact sum_mul_le_iSup_of_stdSimplex σ x

private lemma neg_iSup_eq_iInf_neg {I : Type*} (x : I → ℝ) :
    -(⨆ i : I, x i) = ⨅ i : I, (-x i) := by
  rw [iSup, iInf, Real.sInf_def]
  have hset : -(Set.range fun i : I ↦ -x i) = Set.range x := by
    ext r
    simp only [Set.mem_neg, Set.mem_range]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by linarith⟩
  rw [hset]

/-- Simplex-weighted average is bounded below by the infimum. -/
theorem iInf_le_sum_mul_of_stdSimplex {I : Type*} [Fintype I]
    (σ : Convexity.StdSimplex ℝ I) (x : I → ℝ) :
    (⨅ i : I, x i) ≤ ∑ i : I, σ.weights i * x i := by
  have hle := sum_mul_le_iSup_of_stdSimplex σ (-x)
  have hneg : (⨅ i : I, x i) = -(⨆ i : I, (-x i)) := by
    simpa using (neg_iSup_eq_iInf_neg (-x)).symm
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hle
  linarith

/-- The infimum of a finite real tuple is attained by a vertex in the standard simplex. -/
theorem exists_stdSimplex_sum_mul_eq_iInf {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    ∃ σ : Convexity.StdSimplex ℝ I, ∑ i : I, σ.weights i * x i = ⨅ i : I, x i := by
  obtain ⟨σ, hEq⟩ := exists_stdSimplex_sum_mul_eq_iSup (-x)
  refine ⟨σ, ?_⟩
  have hneg : (⨅ i : I, x i) = -(⨆ i : I, (-x i)) := by
    simpa using (neg_iSup_eq_iInf_neg (-x)).symm
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hEq
  linarith

/-- Variational characterization of the minimum as an infimum over the standard simplex. -/
theorem iInf_eq_sInf_stdSimplex {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    (⨅ i : I, x i) =
      sInf (Set.range fun σ : Convexity.StdSimplex ℝ I ↦ ∑ i : I, σ.weights i * x i) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    exact iInf_le_sum_mul_of_stdSimplex σ x
  · obtain ⟨σ, hEq⟩ := exists_stdSimplex_sum_mul_eq_iInf x
    have hbdd :
        BddBelow (Set.range fun τ : Convexity.StdSimplex ℝ I ↦ ∑ i : I, τ.weights i * x i) :=
      ⟨⨅ i : I, x i, by rintro _ ⟨τ, rfl⟩; exact iInf_le_sum_mul_of_stdSimplex τ x⟩
    rw [← hEq]
    exact csInf_le hbdd ⟨σ, rfl⟩

end StdSimplex

/-! ### 2. Finite-dimensional linear-projection minimax threshold swap -/

section MinimaxSwap

/-- Minimax threshold swap over an arbitrary convex set `K` in a real vector space:
a uniform bound `η₀ f + ⨅ i, (η i f + d i) ≤ κ` over `f ∈ K` holds if and only if there exist
simplex weights `σ : Convexity.StdSimplex ℝ I` bounding the `EReal`-valued support function of
`η₀ + ∑ i, σ.weights i • η i` on `K` by `κ - ∑ i, σ.weights i * d i`. -/
theorem forall_mem_add_iInf_le_iff_exists_stdSimplex
    {F I : Type*} [AddCommGroup F] [Module ℝ F] [Fintype I] [Nonempty I]
    {K : Set F} (hK : Convex ℝ K) (η₀ : F →ₗ[ℝ] ℝ) (η : I → F →ₗ[ℝ] ℝ)
    (d : I → ℝ) (κ : ℝ) :
    (∀ f ∈ K, η₀ f + (⨅ i : I, (η i f + d i)) ≤ κ) ↔
      ∃ σ : Convexity.StdSimplex ℝ I,
        esupportFun K (fun f ↦ η₀ f + ∑ i : I, σ.weights i * η i f) ≤
          ((κ - ∑ i : I, σ.weights i * d i : ℝ) : EReal) := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty I›
    let Φ : F →ₗ[ℝ] ℝ × (I → ℝ) := η₀.prod (LinearMap.pi η)
    let X : Set (ℝ × (I → ℝ)) := Φ '' K
    let Y : Set (I → ℝ) :=
      Set.range (fun t : Convexity.StdSimplex ℝ I ↦ (t.weights : I → ℝ))
    let L : (ℝ × (I → ℝ)) → (I → ℝ) → ℝ :=
      fun p w ↦ -(p.1 + ∑ i : I, w i * (p.2 i + d i))
    have hX_conv : Convex ℝ X := hK.linear_image Φ
    have hY_ne : Y.Nonempty := ⟨(Convexity.StdSimplex.single i₀).weights, ⟨_, rfl⟩⟩
    have hY_conv : Convex ℝ Y := Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ I
    have hY_comp : IsCompact Y :=
      isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
    have hcont_x : ∀ w ∈ Y, ContinuousOn (fun p ↦ L p w) X := by
      intro w _
      refine Continuous.continuousOn ?_
      change Continuous (fun p : ℝ × (I → ℝ) ↦ -(p.1 + ∑ i : I, w i * (p.2 i + d i)))
      fun_prop
    have hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun p ↦ L p w) := by
      intro w _
      let M : (ℝ × (I → ℝ)) →ₗ[ℝ] ℝ :=
        -(LinearMap.fst ℝ ℝ (I → ℝ) +
          ∑ i : I, w i • ((LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (I → ℝ))))
      have hL_eq : (fun p ↦ L p w) = fun p ↦ M p + (-∑ i : I, w i * d i) := by
        ext p
        simp only [L, M, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.snd_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        ring
      rw [hL_eq]
      exact (M.convexOn hX_conv).add (convexOn_const _ hX_conv)
    have hcont_y : ∀ p ∈ X, ContinuousOn (fun w ↦ L p w) Y := by
      intro p _
      refine Continuous.continuousOn ?_
      change Continuous (fun w : I → ℝ ↦ -(p.1 + ∑ i : I, w i * (p.2 i + d i)))
      fun_prop
    have hconc : ∀ p ∈ X, ConcaveOn ℝ Y (fun w ↦ L p w) := by
      intro p _
      let N : (I → ℝ) →ₗ[ℝ] ℝ :=
        -∑ i : I, (p.2 i + d i) • LinearMap.proj (R := ℝ) i
      have hL_eq : (fun w ↦ L p w) = fun w ↦ N w + (-p.1) := by
        ext w
        simp only [L, N, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul]
        have hcomm : ∑ i : I, (p.2 i + d i) * w i = ∑ i : I, w i * (p.2 i + d i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith
      rw [hL_eq]
      exact (N.concaveOn hY_conv).add (concaveOn_const _ hY_conv)
    have hΦ_eval : ∀ f : F, Φ f = (η₀ f, fun i ↦ η i f) := fun f ↦ by ext <;> simp [Φ]
    have hpoint : ∀ p ∈ X, ∃ w ∈ Y, (-κ) ≤ L p w := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨σ, hσ_eq⟩ := exists_stdSimplex_sum_mul_eq_iInf (fun i ↦ η i f + d i)
      refine ⟨(σ.weights : I → ℝ), ⟨σ, rfl⟩, ?_⟩
      have hf_le := h f hf
      have hL_val : L (Φ f) (σ.weights : I → ℝ) =
          -(η₀ f + ∑ i : I, σ.weights i * (η i f + d i)) := by rw [hΦ_eval]
      rw [hL_val, hσ_eq]
      linarith
    obtain ⟨w, ⟨σ, rfl⟩, hσ_all⟩ :=
      (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
        hY_ne hY_conv hY_comp hcont_x hconv hcont_y hconc).mp hpoint
    refine ⟨σ, esupportFun_le_coe_iff.mpr fun f hf ↦ ?_⟩
    have hle := hσ_all (Φ f) ⟨f, hf, rfl⟩
    have hL_val : L (Φ f) (σ.weights : I → ℝ) =
        -(η₀ f + ∑ i : I, σ.weights i * η i f + ∑ i : I, σ.weights i * d i) := by
      rw [hΦ_eval]
      simp only [L, mul_add, Finset.sum_add_distrib]
      ring
    rw [hL_val] at hle
    linarith
  · rintro ⟨σ, hsupp⟩ f hf
    have hle := esupportFun_le_coe_iff.mp hsupp f hf
    have hinf := iInf_le_sum_mul_of_stdSimplex σ (fun i ↦ η i f + d i)
    simp only [mul_add, Finset.sum_add_distrib] at hinf
    linarith

end MinimaxSwap

/-! ### 3. Fixed-estimator worst-case error convex program -/

section FixedErrorProgram

private lemma iSup_sub_iSup_le_iff {F I : Type*} [AddCommGroup F] [Module ℝ F] [Finite I]
    [Nonempty I] {K : Set F} (αᵢ βᵢ : I → F →ₗ[ℝ] ℝ) (a d : I → ℝ) (e : ℝ) :
    (∀ f ∈ K, (⨆ i : I, (αᵢ i f + a i)) - (⨆ i : I, (βᵢ i f + d i)) ≤ e) ↔
      ∀ iStar : I, ∀ f ∈ K,
        αᵢ iStar f + (⨅ i : I, ((-βᵢ i) f + (-d i))) ≤ e - a iStar := by
  have hneg : ∀ f : F,
      (⨅ i : I, ((-βᵢ i) f + (-d i))) = -(⨆ i : I, (βᵢ i f + d i)) := fun f ↦ by
    rw [neg_iSup_eq_iInf_neg (fun i : I ↦ βᵢ i f + d i)]
    refine iInf_congr fun i ↦ by simp only [LinearMap.neg_apply]; ring
  constructor
  · intro h iStar f hf
    have hi : αᵢ iStar f + a iStar ≤ ⨆ i : I, (αᵢ i f + a i) :=
      le_ciSup (Finite.bddAbove_range fun i ↦ αᵢ i f + a i) iStar
    linarith [h f hf, hneg f]
  · intro h f hf
    have hsup : ⨆ iStar : I, (αᵢ iStar f + a iStar) ≤ e + ⨆ i : I, (βᵢ i f + d i) :=
      ciSup_le fun iStar ↦ by linarith [h iStar f hf, hneg f]
    linarith

variable {F I : Type*} [AddCommGroup F] [Module ℝ F] [Fintype I]

/-- Feasibility predicate for the convex optimization program computing the worst-case difference
between a sup-linear functional `sup_i γᵢ` and a sup-affine functional `sup_i (νᵢ + b_i)` on `K`. -/
def IsFixedErrorProgFeasible (K : Set F) (γᵢ νᵢ : I → F →ₗ[ℝ] ℝ) (b : I → ℝ) (e : ℝ)
    (σ τ : I → Convexity.StdSimplex ℝ I) : Prop :=
  (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ i : I, (σ iStar).weights i * νᵢ i f) ≤
    ((e + ∑ i : I, (σ iStar).weights i * b i : ℝ) : EReal)) ∧
  (∀ iStar, esupportFun K (fun f ↦ νᵢ iStar f - ∑ i : I, (τ iStar).weights i * γᵢ i f) ≤
    ((e - b iStar : ℝ) : EReal))

@[simp, grind =]
theorem isFixedErrorProgFeasible_iff {K : Set F} {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ} {e : ℝ}
    {σ τ : I → Convexity.StdSimplex ℝ I} :
    IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ ↔
      (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ i : I, (σ iStar).weights i * νᵢ i f) ≤
        ((e + ∑ i : I, (σ iStar).weights i * b i : ℝ) : EReal)) ∧
      (∀ iStar, esupportFun K (fun f ↦ νᵢ iStar f - ∑ i : I, (τ iStar).weights i * γᵢ i f) ≤
        ((e - b iStar : ℝ) : EReal)) := Iff.rfl

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsFixedErrorProgFeasible`. -/
theorem isFixedErrorProgFeasible_def (K : Set F) (γᵢ νᵢ : I → F →ₗ[ℝ] ℝ) (b : I → ℝ) (e : ℝ)
    (σ τ : I → Convexity.StdSimplex ℝ I) :
    IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ =
      ((∀ iStar, esupportFun K
          (fun f ↦ γᵢ iStar f - ∑ i : I, (σ iStar).weights i * νᵢ i f) ≤
        ((e + ∑ i : I, (σ iStar).weights i * b i : ℝ) : EReal)) ∧
       (∀ iStar, esupportFun K
          (fun f ↦ νᵢ iStar f - ∑ i : I, (τ iStar).weights i * γᵢ i f) ≤
        ((e - b iStar : ℝ) : EReal))) :=
  propext isFixedErrorProgFeasible_iff

/-- Real-valued `supportFun` characterization of `IsFixedErrorProgFeasible` on a nonempty model set
`K`, including explicit `BddAbove` guards. -/
theorem isFixedErrorProgFeasible_iff_supportFun {K : Set F} (hK_ne : K.Nonempty)
    {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ} {e : ℝ} {σ τ : I → Convexity.StdSimplex ℝ I} :
    IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ ↔
      (∀ iStar,
        BddAbove ((fun f ↦ γᵢ iStar f - ∑ i : I, (σ iStar).weights i * νᵢ i f) '' K) ∧
        supportFun K (fun f ↦ γᵢ iStar f - ∑ i : I, (σ iStar).weights i * νᵢ i f) ≤
          e + ∑ i : I, (σ iStar).weights i * b i) ∧
      (∀ iStar,
        BddAbove ((fun f ↦ νᵢ iStar f - ∑ i : I, (τ iStar).weights i * γᵢ i f) '' K) ∧
        supportFun K (fun f ↦ νᵢ iStar f - ∑ i : I, (τ iStar).weights i * γᵢ i f) ≤
          e - b iStar) := by
  simp_rw [isFixedErrorProgFeasible_iff, esupportFun_le_coe_iff,
    bddAbove_and_supportFun_le_iff hK_ne]

/-- Equivalence between the uniform error bound `∀ f ∈ K, |γ f - ν f| ≤ e` and feasibility of the
fixed-error convex program over a convex set `K`. -/
theorem forall_abs_sub_le_iff_exists_fixedErrorProgFeasible [Nonempty I]
    {K : Set F} (hK : Convex ℝ K) {γ ν : F → ℝ} {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ}
    (hγ : ∀ f ∈ K, γ f = ⨆ i : I, γᵢ i f)
    (hν : ∀ f ∈ K, ν f = ⨆ i : I, (νᵢ i f + b i)) (e : ℝ) :
    (∀ f ∈ K, |γ f - ν f| ≤ e) ↔
      ∃ σ τ : I → Convexity.StdSimplex ℝ I, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ := by
  have hdecouple : (∀ f ∈ K, |γ f - ν f| ≤ e) ↔
      (∀ f ∈ K, γ f - ν f ≤ e) ∧ (∀ f ∈ K, ν f - γ f ≤ e) :=
    ⟨fun h ↦ ⟨fun f hf ↦ (abs_sub_le_iff.mp (h f hf)).1,
        fun f hf ↦ (abs_sub_le_iff.mp (h f hf)).2⟩,
      fun ⟨h₁, h₂⟩ f hf ↦ abs_sub_le_iff.mpr ⟨h₁ f hf, h₂ f hf⟩⟩
  have hfirst : (∀ f ∈ K, γ f - ν f ≤ e) ↔
      ∀ iStar : I, ∃ σ : Convexity.StdSimplex ℝ I,
        esupportFun K (fun f ↦ γᵢ iStar f - ∑ i : I, σ.weights i * νᵢ i f) ≤
          ((e + ∑ i : I, σ.weights i * b i : ℝ) : EReal) := by
    have hrw : (∀ f ∈ K, γ f - ν f ≤ e) ↔
        ∀ f ∈ K, (⨆ i : I, (γᵢ i f + 0)) - (⨆ i : I, (νᵢ i f + b i)) ≤ e :=
      forall₂_congr fun f hf ↦ by simp [hγ f hf, hν f hf]
    rw [hrw, iSup_sub_iSup_le_iff]
    refine forall_congr' fun iStar ↦ ?_
    simp only [sub_zero]
    rw [forall_mem_add_iInf_le_iff_exists_stdSimplex hK (γᵢ iStar) (fun i ↦ -νᵢ i)
      (fun i ↦ -b i) e]
    refine exists_congr fun σ ↦ ?_
    have hfun : (fun f ↦ γᵢ iStar f + ∑ i : I, σ.weights i * (-νᵢ i) f) =
        fun f ↦ γᵢ iStar f - ∑ i : I, σ.weights i * νᵢ i f := by
      ext f; simp [LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hrhs : e - ∑ i : I, σ.weights i * (-b i) = e + ∑ i : I, σ.weights i * b i := by
      simp [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hfun, hrhs]
  have hsecond : (∀ f ∈ K, ν f - γ f ≤ e) ↔
      ∀ iStar : I, ∃ τ : Convexity.StdSimplex ℝ I,
        esupportFun K (fun f ↦ νᵢ iStar f - ∑ i : I, τ.weights i * γᵢ i f) ≤
          ((e - b iStar : ℝ) : EReal) := by
    have hrw : (∀ f ∈ K, ν f - γ f ≤ e) ↔
        ∀ f ∈ K, (⨆ i : I, (νᵢ i f + b i)) - (⨆ i : I, (γᵢ i f + 0)) ≤ e :=
      forall₂_congr fun f hf ↦ by simp [hγ f hf, hν f hf]
    rw [hrw, iSup_sub_iSup_le_iff]
    refine forall_congr' fun iStar ↦ ?_
    simp only [neg_zero]
    rw [forall_mem_add_iInf_le_iff_exists_stdSimplex hK (νᵢ iStar) (fun i ↦ -γᵢ i)
      (fun _ ↦ 0) (e - b iStar)]
    refine exists_congr fun τ ↦ ?_
    have hfun : (fun f ↦ νᵢ iStar f + ∑ i : I, τ.weights i * (-γᵢ i) f) =
        fun f ↦ νᵢ iStar f - ∑ i : I, τ.weights i * γᵢ i f := by
      ext f; simp [LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hrhs : e - b iStar - ∑ i : I, τ.weights i * (0 : ℝ) = e - b iStar := by simp
    rw [hfun, hrhs]
  rw [hdecouple, hfirst, hsecond]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨σ, τ, hfeas⟩ ↦ ?_⟩
  · choose σ hσ using h₁
    choose τ hτ using h₂
    exact ⟨σ, τ, isFixedErrorProgFeasible_iff.mpr ⟨hσ, hτ⟩⟩
  · obtain ⟨hσ, hτ⟩ := isFixedErrorProgFeasible_iff.mp hfeas
    exact ⟨fun iStar ↦ ⟨σ iStar, hσ iStar⟩, fun iStar ↦ ⟨τ iStar, hτ iStar⟩⟩

/-- Attainment of the fixed-error convex optimization program at `sSup (|γ - ν| '' K)` when `K`
is convex and nonempty and `|γ - ν|` is bounded above on `K`. -/
theorem isLeast_fixedErrorProg [Nonempty I] {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty)
    {γ ν : F → ℝ} {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ}
    (hγ : ∀ f ∈ K, γ f = ⨆ i : I, γᵢ i f)
    (hν : ∀ f ∈ K, ν f = ⨆ i : I, (νᵢ i f + b i))
    (hbdd : BddAbove ((fun f ↦ |γ f - ν f|) '' K)) :
    IsLeast {e : ℝ | ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ}
      (sSup ((fun f ↦ |γ f - ν f|) '' K)) := by
  refine ⟨?_, ?_⟩
  · change ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b (sSup ((fun f ↦ |γ f - ν f|) '' K)) σ τ
    rw [← forall_abs_sub_le_iff_exists_fixedErrorProgFeasible hK hγ hν]
    exact fun f hf ↦ le_csSup hbdd ⟨f, hf, rfl⟩
  · rintro e (he : ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ)
    rw [← forall_abs_sub_le_iff_exists_fixedErrorProgFeasible hK hγ hν] at he
    exact csSup_le (hK_ne.image _) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ he f hf

/-- Worst-case difference identity for a sup-linear functional `γ` and a sup-affine functional `ν`
on a nonempty convex model `K`: the supremum `sSup (|γ - ν| '' K)` equals the infimum value of the
fixed-error convex optimization program. -/
theorem sSup_abs_sub_eq_sInf_fixedErrorProg [Nonempty I] {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) {γ ν : F → ℝ} {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ}
    (hγ : ∀ f ∈ K, γ f = ⨆ i : I, γᵢ i f)
    (hν : ∀ f ∈ K, ν f = ⨆ i : I, (νᵢ i f + b i))
    (hbdd : BddAbove ((fun f ↦ |γ f - ν f|) '' K)) :
    sSup ((fun f ↦ |γ f - ν f|) '' K) =
      sInf {e : ℝ | ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ} :=
  (isLeast_fixedErrorProg hK hK_ne hγ hν hbdd).csInf_eq.symm

/-- Unconditional `EReal` equality between `⨆ f ∈ K, |γ f - ν f|` and the infimum of feasible
real error thresholds `e` over any convex set `K` (including empty or unbounded cases). -/
theorem iSup_abs_sub_eq_iInf_fixedErrorProg_ereal [Nonempty I] {K : Set F} (hK : Convex ℝ K)
    {γ ν : F → ℝ} {γᵢ νᵢ : I → F →ₗ[ℝ] ℝ} {b : I → ℝ}
    (hγ : ∀ f ∈ K, γ f = ⨆ i : I, γᵢ i f)
    (hν : ∀ f ∈ K, ν f = ⨆ i : I, (νᵢ i f + b i)) :
    (⨆ f ∈ K, ((|γ f - ν f| : ℝ) : EReal)) =
      ⨅ (e : ℝ) (_ : ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ), (e : EReal) := by
  apply le_antisymm
  · refine le_iInf₂ fun e he ↦ ?_
    rw [← forall_abs_sub_le_iff_exists_fixedErrorProgFeasible hK hγ hν] at he
    exact iSup₂_le fun f hf ↦ EReal.coe_le_coe_iff.mpr (he f hf)
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    have hall : ∀ f ∈ K, |γ f - ν f| ≤ r := fun f hf ↦
      EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun f (_ : f ∈ K) ↦ ((|γ f - ν f| : ℝ) : EReal))
        f hf).trans hr_gt.le)
    have hfeas : ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b r σ τ :=
      (forall_abs_sub_le_iff_exists_fixedErrorProgFeasible hK hγ hν r).mp hall
    have hinf_le : (⨅ (e : ℝ) (_ : ∃ σ τ, IsFixedErrorProgFeasible K γᵢ νᵢ b e σ τ),
        (e : EReal)) ≤ (r : EReal) := iInf₂_le r hfeas
    exact not_le_of_gt hr_lt hinf_le

end FixedErrorProgram

section FixedErrorNormedAndObs

/-- Continuous-dual specialization of `sSup_abs_sub_eq_sInf_fixedErrorProg` on a seminormed real
vector space. -/
theorem sSup_abs_sub_eq_sInf_fixedErrorProg_dual {F I : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [Fintype I] [Nonempty I] {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) {γ ν : F → ℝ} {γᵢ νᵢ : I → StrongDual ℝ F} {b : I → ℝ}
    (hγ : ∀ f ∈ K, γ f = ⨆ i : I, γᵢ i f)
    (hν : ∀ f ∈ K, ν f = ⨆ i : I, (νᵢ i f + b i))
    (hbdd : BddAbove ((fun f ↦ |γ f - ν f|) '' K)) :
    sSup ((fun f ↦ |γ f - ν f|) '' K) =
      sInf {e : ℝ | ∃ σ τ,
        IsFixedErrorProgFeasible K (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ))
          (fun i ↦ (νᵢ i : F →ₗ[ℝ] ℝ)) b e σ τ} :=
  sSup_abs_sub_eq_sInf_fixedErrorProg hK hK_ne hγ hν hbdd

/-- Worst-case estimation error `worstCaseError K Λ γ (supAffineFun c₀ c)` of a fixed sup-affine
estimator expressed as the optimal value of the fixed-error convex optimization program. -/
theorem worstCaseError_supAffineFun_eq_sInf {F I : Type*} [AddCommGroup F] [Module ℝ F]
    [Fintype I] [Nonempty I] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty)
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) {γ : F → ℝ} {γᵢ : I → F →ₗ[ℝ] ℝ} (hγ : IsSupLinear γ γᵢ)
    (c₀ : I → ℝ) (c : I → Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ dist (γ f) (supAffineFun c₀ c (Λ f))) '' K)) :
    worstCaseError K Λ γ (supAffineFun c₀ c) =
      sInf {e : ℝ | ∃ σ τ,
        IsFixedErrorProgFeasible K γᵢ
          (fun i ↦ ∑ k : Fin m, c i k • (LinearMap.proj k).comp Λ) c₀ e σ τ} := by
  have himg : ((fun f ↦ dist (γ f) (supAffineFun c₀ c (Λ f))) '' K) =
      ((fun f ↦ |γ f - supAffineFun c₀ c (Λ f)|) '' K) := by
    ext r
    simp [Real.dist_eq]
  rw [worstCaseError_def, himg]
  refine sSup_abs_sub_eq_sInf_fixedErrorProg hK hK_ne (fun f _ ↦ isSupLinear_iff.mp hγ f)
    (fun f _ ↦ ?_) (himg ▸ hbdd)
  rw [supAffineFun_def]
  refine iSup_congr fun i ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    smul_eq_mul]
  ring

end FixedErrorNormedAndObs

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 4 on
`EuclideanSpace ℝ (Fin 2)` with `I = Fin 2`, `m = 1`, and `K = Metric.closedBall 0 1`. -/
theorem fixedErrorProg_nonvacuity_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Λ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun f _ ↦ f 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let γᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      fun i ↦
        { toFun := fun f ↦ f i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun f ↦ ⨆ i : Fin 2, γᵢ i f
    let c₀ : Fin 2 → ℝ := ![0, 0]
    let c : Fin 2 → Fin 1 → ℝ := ![ ![1], ![0] ]
    let σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
      ![Convexity.StdSimplex.single 0, Convexity.StdSimplex.single 1]
    let τ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
      ![Convexity.StdSimplex.single 0, Convexity.StdSimplex.single 0]
    K.Nonempty ∧ Convex ℝ K ∧ IsSupLinear γ γᵢ ∧
      IsFixedErrorProgFeasible K γᵢ
        (fun i ↦ ∑ k : Fin 1, c i k • (LinearMap.proj k).comp Λ) c₀ 1 σ τ ∧
      worstCaseError K Λ γ (supAffineFun c₀ c) = 1 ∧
      worstCaseError K Λ γ (supAffineFun c₀ c) =
        sInf {e : ℝ | ∃ σ' τ',
          IsFixedErrorProgFeasible K γᵢ
            (fun i ↦ ∑ k : Fin 1, c i k • (LinearMap.proj k).comp Λ) c₀ e σ' τ'} := by
  intro K Λ γᵢ γ c₀ c σ τ
  have hΛ : ∀ f : EuclideanSpace ℝ (Fin 2), Λ f = fun _ ↦ f 0 := fun _ ↦ rfl
  have hγᵢ : ∀ (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2)), γᵢ i f = f i := fun _ _ ↦ rfl
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK : Convex ℝ K := convex_closedBall 0 1
  have hγ : IsSupLinear γ γᵢ := isSupLinear_iff.mpr fun _ ↦ rfl
  have hcoord : ∀ f ∈ K, |f 0| ≤ 1 ∧ |f 1| ≤ 1 := fun f hf ↦ by
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    exact ⟨(PiLp.norm_apply_le f 0).trans hf1, (PiLp.norm_apply_le f 1).trans hf1⟩
  have hγ_eq : ∀ f : EuclideanSpace ℝ (Fin 2), γ f = max (f 0) (f 1) := fun f ↦ by
    have hbdd_f : BddAbove (Set.range fun i : Fin 2 ↦ γᵢ i f) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le (le_ciSup hbdd_f 0) (le_ciSup hbdd_f 1))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hδ_eq : ∀ f : EuclideanSpace ℝ (Fin 2), supAffineFun c₀ c (Λ f) = max (f 0) 0 := fun f ↦ by
    rw [supAffineFun_def]
    have hbdd_d :
        BddAbove (Set.range fun i : Fin 2 ↦ c₀ i + ∑ k : Fin 1, c i k * Λ f k) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · simp [c₀, c, hΛ]
      · simp [c₀, c, hΛ]
    · simpa [c₀, c, hΛ] using le_ciSup hbdd_d 0
    · simpa [c₀, c, hΛ] using le_ciSup hbdd_d 1
  have hpt : ∀ f ∈ K, dist (γ f) (supAffineFun c₀ c (Λ f)) ≤ 1 := fun f hf ↦ by
    obtain ⟨hf0, hf1⟩ := hcoord f hf
    rw [Real.dist_eq, hγ_eq f, hδ_eq f, abs_sub_le_iff]
    constructor
    · have h1 : f 0 ≤ max (f 0) 0 + 1 := by linarith [le_max_left (f 0) 0]
      have h2 : f 1 ≤ max (f 0) 0 + 1 := by linarith [le_max_right (f 0) 0, (abs_le.mp hf1).2]
      linarith [max_le h1 h2]
    · have h1 : f 0 ≤ max (f 0) (f 1) + 1 := by linarith [le_max_left (f 0) (f 1)]
      have h2 : (0 : ℝ) ≤ max (f 0) (f 1) + 1 := by
        linarith [le_max_left (f 0) (f 1), (abs_le.mp hf0).1]
      linarith [max_le h1 h2]
  have hfeas :
      IsFixedErrorProgFeasible K γᵢ
        (fun i ↦ ∑ k : Fin 1, c i k • (LinearMap.proj k).comp Λ) c₀ 1 σ τ := by
    rw [isFixedErrorProgFeasible_iff]
    constructor
    · intro iStar
      rw [esupportFun_le_coe_iff]
      intro f hf
      obtain ⟨_, hf1⟩ := hcoord f hf
      fin_cases iStar
      · simp [σ, hγᵢ, c, c₀, hΛ, Finsupp.single_apply]
      · have hf1_hi : f 1 ≤ 1 := (abs_le.mp hf1).2
        simpa [σ, hγᵢ, c, c₀, hΛ, Finsupp.single_apply] using hf1_hi
    · intro iStar
      rw [esupportFun_le_coe_iff]
      intro f hf
      obtain ⟨hf0, _⟩ := hcoord f hf
      fin_cases iStar
      · simp [τ, hγᵢ, c, c₀, hΛ, Finsupp.single_apply]
      · have hf0_lo : -f 0 ≤ 1 := by linarith [(abs_le.mp hf0).1]
        simpa [τ, hγᵢ, c, c₀, hΛ, Finsupp.single_apply] using hf0_lo
  obtain ⟨hbdd_wc, hwc_le⟩ := (bddAbove_and_worstCaseError_le_iff hK_ne).mpr hpt
  let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hf₁ : f₁ ∈ K := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simp [f₁, Fin.sum_univ_two]
  have hwc_ge : 1 ≤ worstCaseError K Λ γ (supAffineFun c₀ c) := by
    have hmem := dist_le_worstCaseError_of_mem hbdd_wc hf₁
    have hdist : dist (γ f₁) (supAffineFun c₀ c (Λ f₁)) = 1 := by
      rw [Real.dist_eq, hγ_eq f₁, hδ_eq f₁]
      simp [f₁]
    linarith
  have hwc_eq : worstCaseError K Λ γ (supAffineFun c₀ c) = 1 := le_antisymm hwc_le hwc_ge
  exact ⟨hK_ne, hK, hγ, hfeas, hwc_eq,
    worstCaseError_supAffineFun_eq_sInf hK hK_ne Λ hγ c₀ c hbdd_wc⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
