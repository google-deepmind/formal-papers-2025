module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Univariate Multinode Coverings and Multinode Shepard Basis Functions

This module formalizes univariate multinode coverings, multinode Shepard basis functions, their
smoothness, and their first, second, and general $r$-th order derivatives in Lean with standard
axioms:

1. **Multinode coverings (`MultinodeCovering`)**: strictly increasing global nodes
   $x_0 < \dots < x_{n-1}$ covered by $s$ stencils $F_k$ of $p$ strictly increasing node indices,
   together with stencil sets $F_k$ and non-empty active stencil index sets $\mathcal{K}_i$.
2. **Multinode basis functions (`MultinodeCovering.multinodeBasis`)**: inverse-distance product
   ratios $B_{\mu, k}(x)$ extended continuously at all nodes $x_i$, positive-denominator cleared
   representations, nonnegativity, partition of unity, $C^m$ smoothness for $m < \mu$, $C^\infty$
   rational smoothness for even $\mu = 2q \ge 2$, and nodal vanishing and active-sum identities.
3. **First, second, and general $r$-th order derivatives**: off-node logarithmic-derivative
   formulas for $B'_{\mu, k}$ and $B''_{\mu, k}$, and the repaired Leibniz quotient recursion for
   $B^{(r)}_{2q, k}$ with upper summation index $r - 1$.

## Main declarations

* `Papers.arxiv_2508_08067.MultinodeCovering`: ordered univariate node set with $s$ covering
  stencils of size $p$.
* `Papers.arxiv_2508_08067.MultinodeCovering.multinodeBasis`: multinode Shepard basis function
  $B_{\mu, k}(x)$.
* `Papers.arxiv_2508_08067.MultinodeCovering.deriv_multinodeBasis_of_ne_nodes` and
  `Papers.arxiv_2508_08067.MultinodeCovering.deriv_multinodeBasis_even_of_ne_nodes`: first
  derivative formula for $B_{\mu, k}(x)$ away from the nodes.
* `Papers.arxiv_2508_08067.MultinodeCovering.iteratedDeriv_two_multinodeBasis_of_ne_nodes` and
  `Papers.arxiv_2508_08067.MultinodeCovering.iteratedDeriv_two_multinodeBasis_even_of_ne_nodes`:
  second derivative formula for $B_{\mu, k}(x)$ away from the nodes.
* `Papers.arxiv_2508_08067.MultinodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor` and
  `Papers.arxiv_2508_08067.MultinodeCovering.iteratedDeriv_multinodeBasis_even_polyClearedFactor`:
  repaired $r$-th derivative Leibniz quotient recursion for $\mu = 2q$.

## Source correspondence

`paper.tex`, Sections 2.1 and 2.2:
* Multinode basis and active sets:
  `MultinodeCovering.multinodeBasis`, `MultinodeCovering.activeStencils`,
  `MultinodeCovering.multinodeBasis_nonneg`, `MultinodeCovering.sum_multinodeBasis_eq_one`,
  `MultinodeCovering.multinodeBasis_node_of_not_mem`,
  `MultinodeCovering.sum_activeStencils_multinodeBasis_node`,
  `MultinodeCovering.iteratedDeriv_multinodeBasis_node_of_not_mem`,
  `MultinodeCovering.sum_activeStencils_iteratedDeriv_multinodeBasis_node`.
* First and second derivatives:
  `MultinodeCovering.deriv_multinodeBasis_of_ne_nodes`,
  `MultinodeCovering.deriv_multinodeBasis_even_of_ne_nodes`,
  `MultinodeCovering.iteratedDeriv_two_multinodeBasis_of_ne_nodes`,
  `MultinodeCovering.iteratedDeriv_two_multinodeBasis_even_of_ne_nodes`.
* General $r$-th derivative recursion (repaired from $n - 1$ to $r - 1$):
  `MultinodeCovering.clearedFactor`, `MultinodeCovering.polyClearedFactor`,
  `MultinodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor`,
  `MultinodeCovering.iteratedDeriv_multinodeBasis_even_polyClearedFactor`.

## Formalization Notes

* Section 2.1 (properties (i) and (iii)) omits $j \notin F_k$ in the nodal vanishing statements
  $B_{\mu, k}(x_j) = 0$ and $B_{\mu, k}^{(m)}(x_j) = 0$; `MultinodeBasis.lean` states the exact
  hypotheses (`j ∉ C.stencilSet k`) while `MultinodeShepard.lean` constructs explicit
  counterexamples at shared nodes.
* Section 2.2 (general $r$-th derivative display) writes $\sum_{i=0}^{n-1}$ instead of
  $\sum_{i=0}^{r-1}$ (`Finset.range r`), repaired in
  `MultinodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor` and
  `MultinodeCovering.iteratedDeriv_multinodeBasis_even_polyClearedFactor`.
-/

public section

open Filter Set Function
open scoped Topology ContDiff

namespace Papers.arxiv_2508_08067

/-! ### 1. Univariate Multinode Coverings -/

/-- Univariate multinode covering of `n` strictly increasing global nodes on `ℝ` by `s` stencils,
each consisting of `p` strictly increasing node indices, covering every global node. -/
@[ext]
structure MultinodeCovering (n s p : ℕ) where
  /-- Strictly increasing global interpolation nodes $x_0 < x_1 < \dots < x_{n-1}$. -/
  nodes : Fin n → ℝ
  /-- Strict monotonicity of the global node sequence. -/
  strictMono_nodes : StrictMono nodes
  /-- Stencil index map selecting `p` ordered node indices for each of the `s` covering subsets. -/
  stencil : Fin s → Fin p → Fin n
  /-- Strict monotonicity of the node indices within each stencil. -/
  strictMono_stencil : ∀ k : Fin s, StrictMono (stencil k)
  /-- Covering condition: every global node belongs to at least one stencil. -/
  covered : ∀ i : Fin n, ∃ k : Fin s, ∃ r : Fin p, stencil k r = i

namespace MultinodeCovering

section CoveringAPI

variable {n s p : ℕ}

/-- Global interpolation nodes are pairwise distinct. -/
theorem injective_nodes (C : MultinodeCovering n s p) : Injective C.nodes :=
  C.strictMono_nodes.injective

/-- Node indices within each stencil `k` are pairwise distinct. -/
theorem injective_stencil (C : MultinodeCovering n s p) (k : Fin s) : Injective (C.stencil k) :=
  (C.strictMono_stencil k).injective

/-- Local node map $r \mapsto x_{k_r}$ for stencil `k`. -/
@[expose] def stencilNodes (C : MultinodeCovering n s p) (k : Fin s) (r : Fin p) : ℝ :=
  C.nodes (C.stencil k r)

theorem stencilNodes_def (C : MultinodeCovering n s p) (k : Fin s) (r : Fin p) :
    C.stencilNodes k r = C.nodes (C.stencil k r) := rfl

/-- The local node sequence of each stencil `k` is strictly increasing. -/
theorem strictMono_stencilNodes (C : MultinodeCovering n s p) (k : Fin s) :
    StrictMono (C.stencilNodes k) := C.strictMono_nodes.comp (C.strictMono_stencil k)

/-- The local node map of each stencil `k` is injective. -/
theorem injective_stencilNodes (C : MultinodeCovering n s p) (k : Fin s) :
    Injective (C.stencilNodes k) := (C.strictMono_stencilNodes k).injective

/-- Finite set of global node indices $F_k = \{k_0, \dots, k_{p-1}\}$ belonging to stencil `k`. -/
@[expose] def stencilSet (C : MultinodeCovering n s p) (k : Fin s) : Finset (Fin n) :=
  Finset.univ.image (C.stencil k)

theorem stencilSet_def (C : MultinodeCovering n s p) (k : Fin s) :
    C.stencilSet k = Finset.univ.image (C.stencil k) := rfl

@[simp, grind =]
theorem mem_stencilSet_iff (C : MultinodeCovering n s p) {k : Fin s} {i : Fin n} :
    i ∈ C.stencilSet k ↔ ∃ r : Fin p, C.stencil k r = i := by simp [stencilSet]

/-- Every local node index `C.stencil k r` belongs to `C.stencilSet k`. -/
theorem stencil_mem_stencilSet (C : MultinodeCovering n s p) (k : Fin s) (r : Fin p) :
    C.stencil k r ∈ C.stencilSet k := C.mem_stencilSet_iff.mpr ⟨r, rfl⟩

/-- Every stencil set $F_k$ has exact cardinality `p`. -/
@[simp, grind =]
theorem card_stencilSet (C : MultinodeCovering n s p) (k : Fin s) : (C.stencilSet k).card = p := by
  rw [stencilSet, Finset.card_image_of_injective _ (C.injective_stencil k), Finset.card_fin]

/-- Active stencil index set $\mathcal{K}_i = \{k : i \in F_k\}$ of stencils containing node `i`. -/
@[expose] def activeStencils (C : MultinodeCovering n s p) (i : Fin n) : Finset (Fin s) :=
  Finset.univ.filter fun k ↦ i ∈ C.stencilSet k

theorem activeStencils_def (C : MultinodeCovering n s p) (i : Fin n) :
    C.activeStencils i = Finset.univ.filter fun k ↦ i ∈ C.stencilSet k := rfl

@[simp, grind =]
theorem mem_activeStencils_iff (C : MultinodeCovering n s p) {k : Fin s} {i : Fin n} :
    k ∈ C.activeStencils i ↔ i ∈ C.stencilSet k := by simp [activeStencils_def C i]

/-- Every stencil `k` is active at each of its own stencil nodes `C.stencil k r`. -/
theorem stencil_mem_activeStencils (C : MultinodeCovering n s p) (k : Fin s) (r : Fin p) :
    k ∈ C.activeStencils (C.stencil k r) :=
  C.mem_activeStencils_iff.mpr (C.stencil_mem_stencilSet k r)

/-- Every global node `i` belongs to at least one active stencil ($\mathcal{K}_i \ne \emptyset$). -/
theorem activeStencils_nonempty (C : MultinodeCovering n s p) (i : Fin n) :
    (C.activeStencils i).Nonempty := by
  obtain ⟨k, r, hkr⟩ := C.covered i
  exact ⟨k, C.mem_activeStencils_iff.mpr (C.mem_stencilSet_iff.mpr ⟨r, hkr⟩)⟩

/-- When `1 ≤ n`, there is at least one stencil (`1 ≤ s`). -/
theorem one_le_stencils_of_pos (C : MultinodeCovering n s p) (hn : 1 ≤ n) : 1 ≤ s := by
  obtain ⟨k, _, _⟩ := C.covered ⟨0, hn⟩; have := k.isLt; omega

/-- When `1 ≤ n`, each stencil has size `1 ≤ p`. -/
theorem one_le_stencilSize_of_pos (C : MultinodeCovering n s p) (hn : 1 ≤ n) : 1 ≤ p := by
  obtain ⟨_, r, _⟩ := C.covered ⟨0, hn⟩; have := r.isLt; omega

/-- Whenever `1 ≤ s`, the stencil size satisfies `p ≤ n`. -/
theorem stencilSize_le_nodes_of_stencils_pos (C : MultinodeCovering n s p) (hs : 1 ≤ s) :
    p ≤ n := by
  simpa using Fintype.card_le_of_injective (C.stencil ⟨0, hs⟩) (C.injective_stencil ⟨0, hs⟩)

/-- When `1 ≤ n`, the stencil size satisfies `p ≤ n`. -/
theorem stencilSize_le_nodes (C : MultinodeCovering n s p) (hn : 1 ≤ n) : p ≤ n :=
  C.stencilSize_le_nodes_of_stencils_pos (C.one_le_stencils_of_pos hn)

end CoveringAPI

/-! ### 2. Real-Power Smoothness Helpers and Multinode Basis Functions -/

private lemma hasDerivAt_posPart_rpow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ α) (α * (max t 0) ^ (α - 1)) t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, Real.zero_rpow hα1.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun u hu ↦ by
        dsimp; rw [max_eq_right hu.le, Real.zero_rpow hα0.ne'])
  · rw [max_self, Real.zero_rpow hα1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun u : ℝ ↦ (max u 0) ^ α / u) (𝓝[≠] 0) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hlim : Tendsto (fun u : ℝ ↦ u ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα1.ne'] using ((continuousAt_id (x := (0 : ℝ))).rpow_const
          (Or.inr hα1.le)).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ0),
        self_mem_nhdsWithin] with u hu hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      rcases lt_or_gt_of_ne hne with hu0 | hu0
      · simp [max_eq_right hu0.le, Real.zero_rpow hα0.ne', hε]
      · have hlt := hδ hu0 (by simpa [abs_of_pos hu0] using hu)
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hu0 _)] at hlt
        have hdiv : (max u 0) ^ α / u = u ^ (α - 1) := by
          rw [max_eq_left hu0.le, Real.rpow_sub hu0, Real.rpow_one]
        rwa [Real.dist_eq, sub_zero, hdiv, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    exact ht0.congr' (Eventually.mono self_mem_nhdsWithin fun u _ ↦ by
      simp [Real.zero_rpow hα0.ne', div_eq_inv_mul])
  · rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun u hu ↦ by dsimp; rw [max_eq_left hu.le])

private lemma contDiff_and_iteratedDeriv_posPart_rpow :
    ∀ m : ℕ, ∀ α : ℝ, (m : ℝ) < α →
      ContDiff ℝ m (fun t : ℝ ↦ (max t 0) ^ α) ∧
        ∀ r ≤ m, iteratedDeriv r (fun t : ℝ ↦ (max t 0) ^ α) 0 = 0
  | 0, α, hα => by
    have hα0 : 0 < α := by simpa using hα
    refine ⟨contDiff_zero.mpr
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0.le), fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr; simp [Real.zero_rpow hα0.ne']
  | k + 1, α, hα => by
    have hα1 : 1 < α := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos k) hα
    have hα0 : 0 < α := zero_lt_one.trans hα1
    have ih := contDiff_and_iteratedDeriv_posPart_rpow k (α - 1) (by push_cast at hα; linarith)
    have hderiv : deriv (fun t : ℝ ↦ (max t 0) ^ α) = fun t : ℝ ↦ α * (max t 0) ^ (α - 1) :=
      funext fun t ↦ (hasDerivAt_posPart_rpow hα1 t).deriv
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun t ↦ (hasDerivAt_posPart_rpow hα1 t).differentiableAt, by simp,
        hderiv ▸ contDiff_const.mul ih.1⟩
    · cases r with
      | zero => simp [Real.zero_rpow hα0.ne']
      | succ r' =>
        rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
          ih.2 r' (Nat.le_of_succ_le_succ hr), mul_zero]

private lemma abs_rpow_eq_posPart_add {α : ℝ} (hα : 0 < α) (t : ℝ) :
    |t| ^ α = (max t 0) ^ α + (max (-t) 0) ^ α := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht),
      Real.zero_rpow hα.ne', add_zero]
  · rw [abs_of_neg ht, max_eq_right ht.le, max_eq_left (neg_nonneg.mpr ht.le),
      Real.zero_rpow hα.ne', zero_add]

private lemma contDiff_abs_rpow_of_lt {m : ℕ} {α : ℝ} (hm : (m : ℝ) < α) :
    ContDiff ℝ m (fun t : ℝ ↦ |t| ^ α) := by
  have hα : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  have hp := (contDiff_and_iteratedDeriv_posPart_rpow m α hm).1
  rw [show (fun t : ℝ ↦ |t| ^ α) = fun t ↦ (max t 0) ^ α + (max (-t) 0) ^ α from
    funext (abs_rpow_eq_posPart_add hα)]
  exact hp.add (hp.comp contDiff_neg)

private lemma iteratedDeriv_abs_rpow_zero {m r : ℕ} {α : ℝ} (hm : (m : ℝ) < α) (hrm : r ≤ m) :
    iteratedDeriv r (fun t : ℝ ↦ |t| ^ α) 0 = 0 := by
  have hα : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  have hp := contDiff_and_iteratedDeriv_posPart_rpow m α hm
  have hcd : ContDiff ℝ r (fun t : ℝ ↦ (max t 0) ^ α) := hp.1.of_le (by exact_mod_cast hrm)
  have hcd_neg : ContDiff ℝ r (fun t : ℝ ↦ (max (-t) 0) ^ α) := hcd.comp contDiff_neg
  rw [show (fun t : ℝ ↦ |t| ^ α) = fun t ↦ (max t 0) ^ α + (max (-t) 0) ^ α from
    funext (abs_rpow_eq_posPart_add hα)]
  rw [iteratedDeriv_fun_add hcd.contDiffAt hcd_neg.contDiffAt,
    iteratedDeriv_comp_neg r (fun u : ℝ ↦ (max u 0) ^ α) 0, neg_zero, hp.2 r hrm, smul_zero,
    add_zero]

section BasisFunctions

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Limiting unnormalized multinode weight at global node `i`:
$\prod_{j \in F_k \setminus \{i\}} |x_i - x_j|^{-\mu}$ if $i \in F_k$, else $0$. -/
@[expose] noncomputable def multinodeNodalWeight (μ : ℝ) (k : Fin s) (i : Fin n) : ℝ :=
  if i ∈ C.stencilSet k then ∏ j ∈ (C.stencilSet k).erase i, |C.nodes i - C.nodes j| ^ (-μ) else 0

theorem multinodeNodalWeight_def (μ : ℝ) (k : Fin s) (i : Fin n) :
    C.multinodeNodalWeight μ k i =
      if i ∈ C.stencilSet k then ∏ j ∈ (C.stencilSet k).erase i, |C.nodes i - C.nodes j| ^ (-μ)
      else 0 := rfl

@[simp]
theorem multinodeNodalWeight_of_not_mem (μ : ℝ) {k : Fin s} {i : Fin n}
    (hi : i ∉ C.stencilSet k) : C.multinodeNodalWeight μ k i = 0 := by
  simp [multinodeNodalWeight, hi]

/-- Evaluation of `MultinodeCovering.multinodeNodalWeight` when $i \in F_k$. -/
theorem multinodeNodalWeight_of_mem (μ : ℝ) {k : Fin s} {i : Fin n} (hi : i ∈ C.stencilSet k) :
    C.multinodeNodalWeight μ k i =
      ∏ j ∈ (C.stencilSet k).erase i, |C.nodes i - C.nodes j| ^ (-μ) := by
  simp [multinodeNodalWeight, hi]

/-- Nonnegativity of `MultinodeCovering.multinodeNodalWeight`. -/
theorem multinodeNodalWeight_nonneg (μ : ℝ) (k : Fin s) (i : Fin n) :
    0 ≤ C.multinodeNodalWeight μ k i := by
  rw [multinodeNodalWeight_def]; split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  · exact le_rfl

/-- Strict positivity of `MultinodeCovering.multinodeNodalWeight` when $i \in F_k$. -/
theorem multinodeNodalWeight_pos_of_mem (μ : ℝ) {k : Fin s} {i : Fin n}
    (hi : i ∈ C.stencilSet k) : 0 < C.multinodeNodalWeight μ k i := by
  rw [C.multinodeNodalWeight_of_mem μ hi]
  refine Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ?_)) _
  exact fun h ↦ (Finset.mem_erase.mp hj).1 (C.injective_nodes h).symm

/-- Univariate multinode Shepard basis function $B_{\mu, k}(x)$ associated with stencil `k` of
covering `C`, given off the nodes by the inverse-distance product ratio and extended at each
node $x_i$ by its continuous nodal limit ratio. -/
@[expose] noncomputable def multinodeBasis (μ : ℝ) (k : Fin s) (x : ℝ) : ℝ :=
  by classical exact
    if hx : (∃ i : Fin n, x = C.nodes i) then
      C.multinodeNodalWeight μ k hx.choose / ∑ l : Fin s, C.multinodeNodalWeight μ l hx.choose
    else
      (∏ r : Fin p, |x - C.nodes (C.stencil k r)| ^ (-μ)) /
        ∑ l : Fin s, ∏ r : Fin p, |x - C.nodes (C.stencil l r)| ^ (-μ)

theorem multinodeBasis_def (μ : ℝ) (k : Fin s) (x : ℝ) :
    C.multinodeBasis μ k x = (by
      classical
      exact if hx : (∃ i : Fin n, x = C.nodes i) then
        C.multinodeNodalWeight μ k hx.choose / ∑ l : Fin s, C.multinodeNodalWeight μ l hx.choose
      else
        (∏ r : Fin p, |x - C.nodes (C.stencil k r)| ^ (-μ)) /
          ∑ l : Fin s, ∏ r : Fin p, |x - C.nodes (C.stencil l r)| ^ (-μ)) := rfl

/-- Off-node evaluation of `MultinodeCovering.multinodeBasis` as the exact inverse-distance
product ratio. -/
theorem multinodeBasis_of_ne_nodes (μ : ℝ) (k : Fin s) {x : ℝ}
    (hx : ∀ i : Fin n, x ≠ C.nodes i) :
    C.multinodeBasis μ k x =
      (∏ r : Fin p, |x - C.nodes (C.stencil k r)| ^ (-μ)) /
        ∑ l : Fin s, ∏ r : Fin p, |x - C.nodes (C.stencil l r)| ^ (-μ) := by
  classical
  rw [multinodeBasis_def]; split_ifs with hex
  · obtain ⟨i, hi⟩ := hex; exact (hx i hi).elim
  · rfl

/-- Nodal evaluation of `MultinodeCovering.multinodeBasis` at a global node $x_i$. -/
theorem multinodeBasis_node (μ : ℝ) (k : Fin s) (i : Fin n) :
    C.multinodeBasis μ k (C.nodes i) =
      C.multinodeNodalWeight μ k i / ∑ l : Fin s, C.multinodeNodalWeight μ l i := by
  classical
  rw [multinodeBasis_def]; split_ifs with hex
  · rw [C.injective_nodes hex.choose_spec.symm]
  · exact (hex ⟨i, rfl⟩).elim

/-- Every multinode Shepard basis function is everywhere nonnegative: $B_{\mu, k}(x) \ge 0$. -/
theorem multinodeBasis_nonneg (μ : ℝ) (k : Fin s) (x : ℝ) : 0 ≤ C.multinodeBasis μ k x := by
  classical
  rw [multinodeBasis_def]; split_ifs with hx
  · exact div_nonneg (C.multinodeNodalWeight_nonneg μ k hx.choose)
      (Finset.sum_nonneg fun l _ ↦ C.multinodeNodalWeight_nonneg μ l hx.choose)
  · exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private lemma prod_stencil_eq_prod_stencilSet (f : Fin n → ℝ) (l : Fin s) :
    ∏ r : Fin p, f (C.stencil l r) = ∏ j ∈ C.stencilSet l, f j := by
  rw [stencilSet, Finset.prod_image fun _ _ _ _ h ↦ C.injective_stencil l h]

/-- Globally cleared positive-exponent representation of `MultinodeCovering.multinodeBasis` for
$\mu > 0$. -/
theorem multinodeBasis_eq_cleared {μ : ℝ} (hμ : 0 < μ) (k : Fin s) (x : ℝ) :
    C.multinodeBasis μ k x =
      (∏ j ∈ Finset.univ \ C.stencilSet k, |x - C.nodes j| ^ μ) /
        ∑ l : Fin s, ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ := by
  have hcancel : ∀ (U V : Finset (Fin n)), U ⊆ V → (∀ j ∈ V, x ≠ C.nodes j) →
      (∏ j ∈ V, |x - C.nodes j| ^ μ) * (∏ j ∈ U, |x - C.nodes j| ^ (-μ)) =
        ∏ j ∈ V \ U, |x - C.nodes j| ^ μ := by
    intro U V hUV hne
    have hsplit : (∏ j ∈ U, |x - C.nodes j| ^ μ) * ∏ j ∈ V \ U, |x - C.nodes j| ^ μ =
        ∏ j ∈ V, |x - C.nodes j| ^ μ := by rw [mul_comm]; exact Finset.prod_sdiff hUV
    have hinv : (∏ j ∈ U, |x - C.nodes j| ^ μ) * ∏ j ∈ U, |x - C.nodes j| ^ (-μ) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr (hne j (hUV hj)))),
        add_neg_cancel, Real.rpow_zero]
    calc (∏ j ∈ V, |x - C.nodes j| ^ μ) * (∏ j ∈ U, |x - C.nodes j| ^ (-μ))
        = ((∏ j ∈ U, |x - C.nodes j| ^ μ) * ∏ j ∈ U, |x - C.nodes j| ^ (-μ)) *
            ∏ j ∈ V \ U, |x - C.nodes j| ^ μ := by rw [← hsplit]; ring
      _ = ∏ j ∈ V \ U, |x - C.nodes j| ^ μ := by rw [hinv, one_mul]
  by_cases hx : ∃ i : Fin n, x = C.nodes i
  · obtain ⟨i, rfl⟩ := hx
    rw [C.multinodeBasis_node μ k i]
    let Q : ℝ := ∏ j ∈ Finset.univ.erase i, |C.nodes i - C.nodes j| ^ μ
    have hQpos : 0 < Q := Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hj).1 (C.injective_nodes h).symm)) μ
    have hterm : ∀ l : Fin s, Q * C.multinodeNodalWeight μ l i =
        ∏ j ∈ Finset.univ \ C.stencilSet l, |C.nodes i - C.nodes j| ^ μ := by
      intro l; by_cases hil : i ∈ C.stencilSet l
      · rw [C.multinodeNodalWeight_of_mem μ hil]
        have hsdiff : (Finset.univ.erase i) \ ((C.stencilSet l).erase i) =
            Finset.univ \ C.stencilSet l := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and]
          have : j = i → j ∈ C.stencilSet l := fun h ↦ h ▸ hil; tauto
        rw [← hsdiff]
        exact hcancel ((C.stencilSet l).erase i) (Finset.univ.erase i)
          (Finset.erase_subset_erase i (Finset.subset_univ _))
          fun j hj h ↦ (Finset.mem_erase.mp hj).1 (C.injective_nodes h).symm
      · rw [C.multinodeNodalWeight_of_not_mem μ hil, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hil⟩)
          (by simp [Real.zero_rpow hμ.ne'])).symm
    rw [← hterm k]; simp_rw [← hterm]; rw [← Finset.mul_sum, mul_div_mul_left _ _ hQpos.ne']
  · have hnx : ∀ i : Fin n, x ≠ C.nodes i := fun i hi ↦ hx ⟨i, hi⟩
    rw [C.multinodeBasis_of_ne_nodes μ k hnx]
    simp_rw [C.prod_stencil_eq_prod_stencilSet (fun j ↦ |x - C.nodes j| ^ (-μ))]
    let P : ℝ := ∏ j : Fin n, |x - C.nodes j| ^ μ
    have hPpos : 0 < P := Finset.prod_pos fun j _ ↦
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hnx j))) μ
    have hterm : ∀ l : Fin s, P * (∏ j ∈ C.stencilSet l, |x - C.nodes j| ^ (-μ)) =
        ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ :=
      fun l ↦ hcancel (C.stencilSet l) Finset.univ (Finset.subset_univ _) fun j _ ↦ hnx j
    rw [← hterm k]; simp_rw [← hterm]; rw [← Finset.mul_sum, mul_div_mul_left _ _ hPpos.ne']

/-- Whenever `1 ≤ s`, the cleared denominator $\sum_\ell \prod_{j \notin F_\ell} |x - x_j|^\mu$
is strictly positive everywhere on $\mathbb{R}$. -/
theorem multinodeBasis_cleared_denom_pos (hs : 1 ≤ s) (μ : ℝ) (x : ℝ) :
    0 < ∑ l : Fin s, ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ := by
  have hle : ∀ k₀ : Fin s, (0 < ∏ j ∈ Finset.univ \ C.stencilSet k₀, |x - C.nodes j| ^ μ) →
      0 < ∑ l : Fin s, ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ := fun k₀ hk₀ ↦
    lt_of_lt_of_le hk₀ (Finset.single_le_sum
      (f := fun l ↦ ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ)
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.mem_univ k₀))
  by_cases hx : ∃ i : Fin n, x = C.nodes i
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨k₀, hk₀⟩ := C.activeStencils_nonempty i
    rw [C.mem_activeStencils_iff] at hk₀
    refine hle k₀ (Finset.prod_pos fun j hj ↦
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ?_)) μ)
    exact fun h ↦ (Finset.mem_sdiff.mp hj).2 ((C.injective_nodes h) ▸ hk₀)
  · refine hle ⟨0, hs⟩ (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr ?_) μ)
    exact sub_ne_zero.mpr fun h ↦ hx ⟨j, h⟩

/-- Partition of unity for `MultinodeCovering.multinodeBasis` whenever `1 ≤ s` and `0 < μ`. -/
theorem sum_multinodeBasis_eq_one_of_stencils_pos (hs : 1 ≤ s) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ∑ k : Fin s, C.multinodeBasis μ k x = 1 := by
  simp_rw [C.multinodeBasis_eq_cleared hμ _ x, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (C.multinodeBasis_cleared_denom_pos hs μ x).ne'

/-- Partition of unity for `MultinodeCovering.multinodeBasis`: when `1 ≤ n` and `0 < μ`,
$\sum_{k=1}^s B_{\mu, k}(x) = 1$ for every $x \in \mathbb{R}$. -/
theorem sum_multinodeBasis_eq_one (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ∑ k : Fin s, C.multinodeBasis μ k x = 1 :=
  C.sum_multinodeBasis_eq_one_of_stencils_pos (C.one_le_stencils_of_pos hn) hμ x

/-- Every multinode Shepard basis value is bounded above by `1` for `0 < μ`. -/
theorem multinodeBasis_le_one {μ : ℝ} (hμ : 0 < μ) (k : Fin s) (x : ℝ) :
    C.multinodeBasis μ k x ≤ 1 := by
  have hs : 1 ≤ s := by have := k.isLt; omega
  rw [← C.sum_multinodeBasis_eq_one_of_stencils_pos hs hμ x]
  exact Finset.single_le_sum (fun l _ ↦ C.multinodeBasis_nonneg μ l x) (Finset.mem_univ k)

/-- Globally smooth polynomial cleared weight
$\widetilde{C}_\ell(x) = \prod_{j \notin F_\ell} (x - x_j)^{2q}$ for even parameter $\mu = 2q$. -/
@[expose] def polyClearedFactor (q : ℕ) (l : Fin s) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ \ C.stencilSet l, (x - C.nodes j) ^ (2 * q)

theorem polyClearedFactor_def (q : ℕ) (l : Fin s) (x : ℝ) :
    C.polyClearedFactor q l x =
      ∏ j ∈ Finset.univ \ C.stencilSet l, (x - C.nodes j) ^ (2 * q) := rfl

/-- Agreement of `polyClearedFactor` with the cleared absolute-power numerator for $\mu = 2q$. -/
theorem polyClearedFactor_eq_cleared (q : ℕ) (l : Fin s) (x : ℝ) :
    C.polyClearedFactor q l x =
      ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ ((2 * q : ℕ) : ℝ) := by
  rw [polyClearedFactor_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]

/-- Whenever `1 ≤ s`, $\sum_{\ell=1}^s \widetilde{C}_\ell(x) > 0$ for all $x \in \mathbb{R}$. -/
theorem polyClearedFactor_sum_pos (hs : 1 ≤ s) (q : ℕ) (x : ℝ) :
    0 < ∑ l : Fin s, C.polyClearedFactor q l x := by
  simp_rw [C.polyClearedFactor_eq_cleared]
  exact C.multinodeBasis_cleared_denom_pos hs ((2 * q : ℕ) : ℝ) x

/-- Rational polynomial representation of $B_{2q, k}(x)$ for even $\mu = 2q$ ($q \ge 1$). -/
theorem multinodeBasis_even_eq_polyClearedFactor_div {q : ℕ} (hq : 1 ≤ q) (k : Fin s) (x : ℝ) :
    C.multinodeBasis ((2 * q : ℕ) : ℝ) k x =
      C.polyClearedFactor q k x / ∑ l : Fin s, C.polyClearedFactor q l x := by
  have hμ : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hq
  rw [C.multinodeBasis_eq_cleared hμ k x]; simp_rw [← C.polyClearedFactor_eq_cleared]

/-- Smoothness of `MultinodeCovering.multinodeBasis`: whenever `(m : ℝ) < μ`, $B_{\mu, k}$ is
$C^m$ smooth on $\mathbb{R}$. -/
theorem contDiff_multinodeBasis_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ) (k : Fin s) :
    ContDiff ℝ m (C.multinodeBasis μ k) := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  have hs : 1 ≤ s := by have := k.isLt; omega
  have hprod : ∀ A : Finset (Fin n), ContDiff ℝ m (fun x : ℝ ↦ ∏ j ∈ A, |x - C.nodes j| ^ μ) :=
    fun A ↦ contDiff_prod fun j _ ↦
      (contDiff_abs_rpow_of_lt hm).comp (contDiff_id.sub contDiff_const)
  rw [show C.multinodeBasis μ k = fun x ↦
      (∏ j ∈ Finset.univ \ C.stencilSet k, |x - C.nodes j| ^ μ) /
        ∑ l : Fin s, ∏ j ∈ Finset.univ \ C.stencilSet l, |x - C.nodes j| ^ μ from
    funext (C.multinodeBasis_eq_cleared hμ k)]
  exact (hprod _).div (ContDiff.sum fun l _ ↦ hprod _)
    fun x ↦ (C.multinodeBasis_cleared_denom_pos hs μ x).ne'

/-- Continuity of `MultinodeCovering.multinodeBasis` on $\mathbb{R}$ for every $\mu > 0$. -/
theorem continuous_multinodeBasis {μ : ℝ} (hμ : 0 < μ) (k : Fin s) :
    Continuous (C.multinodeBasis μ k) :=
  contDiff_zero.mp (C.contDiff_multinodeBasis_of_lt (by simpa using hμ) k)

/-- Smoothness ($C^\infty$) of `MultinodeCovering.multinodeBasis` for even $\mu = 2q \ge 2$. -/
theorem contDiff_multinodeBasis_even {q : ℕ} (hq : 1 ≤ q) (k : Fin s) :
    ContDiff ℝ ∞ (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) := by
  have hs : 1 ≤ s := by have := k.isLt; omega
  have hpoly : ∀ l : Fin s, ContDiff ℝ ∞ (C.polyClearedFactor q l) := fun l ↦
    contDiff_prod fun j _ ↦ (contDiff_id.sub contDiff_const).pow (2 * q)
  rw [show C.multinodeBasis ((2 * q : ℕ) : ℝ) k = fun x ↦
      C.polyClearedFactor q k x / ∑ l : Fin s, C.polyClearedFactor q l x from
    funext (C.multinodeBasis_even_eq_polyClearedFactor_div hq k)]
  exact (hpoly k).div (ContDiff.sum fun l _ ↦ hpoly l)
    fun x ↦ (C.polyClearedFactor_sum_pos hs q x).ne'

/-- Nodal vanishing property: if $j \notin F_k$, then $B_{\mu, k}(x_j) = 0$. -/
theorem multinodeBasis_node_of_not_mem {μ : ℝ} {k : Fin s} {j : Fin n}
    (hj : j ∉ C.stencilSet k) : C.multinodeBasis μ k (C.nodes j) = 0 := by
  rw [C.multinodeBasis_node, C.multinodeNodalWeight_of_not_mem μ hj, zero_div]

/-- Strict positivity at member nodes: if $j \in F_k$, then $B_{\mu, k}(x_j) > 0$. -/
theorem multinodeBasis_node_pos_of_mem (μ : ℝ) {k : Fin s} {j : Fin n}
    (hj : j ∈ C.stencilSet k) : 0 < C.multinodeBasis μ k (C.nodes j) := by
  rw [C.multinodeBasis_node]
  have hnum : 0 < C.multinodeNodalWeight μ k j := C.multinodeNodalWeight_pos_of_mem μ hj
  exact div_pos hnum (lt_of_lt_of_le hnum
    (Finset.single_le_sum (fun l _ ↦ C.multinodeNodalWeight_nonneg μ l j) (Finset.mem_univ k)))

/-- Active-stencil nodal partition of unity: for $\mu > 0$,
$\sum_{k \in \mathcal{K}_i} B_{\mu, k}(x_i) = 1$. -/
theorem sum_activeStencils_multinodeBasis_node {μ : ℝ} (hμ : 0 < μ) (i : Fin n) :
    ∑ k ∈ C.activeStencils i, C.multinodeBasis μ k (C.nodes i) = 1 := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [← C.sum_multinodeBasis_eq_one hn hμ (C.nodes i), activeStencils_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin s ↦ i ∈ C.stencilSet k)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin s ↦ ¬ i ∈ C.stencilSet k),
      C.multinodeBasis μ k (C.nodes i) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ C.multinodeBasis_node_of_not_mem (Finset.mem_filter.mp hk).2
  rw [hzero, add_zero]

/-- Vanishing of higher derivatives at non-member nodes: for $(m : \mathbb{R}) < \mu$ and
$j \notin F_k$, $B_{\mu, k}^{(m)}(x_j) = 0$. -/
theorem iteratedDeriv_multinodeBasis_node_of_not_mem {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    {k : Fin s} {j : Fin n} (hj : j ∉ C.stencilSet k) :
    iteratedDeriv m (C.multinodeBasis μ k) (C.nodes j) = 0 := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  have hs : 1 ≤ s := by have := k.isLt; omega
  have hjs : j ∈ Finset.univ \ C.stencilSet k := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  let g : ℝ → ℝ := fun x ↦ |x - C.nodes j| ^ μ
  let H : ℝ → ℝ := fun x ↦
    (∏ i ∈ (Finset.univ \ C.stencilSet k).erase j, |x - C.nodes i| ^ μ) /
      ∑ l : Fin s, ∏ i ∈ Finset.univ \ C.stencilSet l, |x - C.nodes i| ^ μ
  have hfac : C.multinodeBasis μ k = fun x ↦ g x * H x := funext fun x ↦ by
    rw [C.multinodeBasis_eq_cleared hμ k x,
      ← Finset.mul_prod_erase (Finset.univ \ C.stencilSet k) (fun i ↦ |x - C.nodes i| ^ μ) hjs,
      mul_div_assoc]
  have hg_cd : ContDiff ℝ m g := (contDiff_abs_rpow_of_lt hm).comp (contDiff_id.sub contDiff_const)
  have hprod_cd : ∀ A : Finset (Fin n), ContDiff ℝ m (fun x : ℝ ↦ ∏ i ∈ A, |x - C.nodes i| ^ μ) :=
    fun A ↦ contDiff_prod fun i _ ↦
      (contDiff_abs_rpow_of_lt hm).comp (contDiff_id.sub contDiff_const)
  have hH_cd : ContDiff ℝ m H := (hprod_cd _).div (ContDiff.sum fun l _ ↦ hprod_cd _)
    fun x ↦ (C.multinodeBasis_cleared_denom_pos hs μ x).ne'
  rw [hfac, iteratedDeriv_fun_mul hg_cd.contDiffAt hH_cd.contDiffAt]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hg0 : iteratedDeriv r g (C.nodes j) = 0 := by
    have hsh := congr_fun (iteratedDeriv_comp_sub_const r (fun t : ℝ ↦ |t| ^ μ) (C.nodes j))
      (C.nodes j)
    simpa [g, sub_self, iteratedDeriv_abs_rpow_zero hm hrm] using hsh
  rw [hg0, mul_zero, zero_mul]

/-- The $m$-th derivatives of all multinode basis functions sum to zero everywhere whenever
`1 ≤ n`, `1 ≤ m`, and `(m : ℝ) < μ`. -/
theorem sum_iteratedDeriv_multinodeBasis_eq_zero (hn : 1 ≤ n) {μ : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) < μ) (x : ℝ) :
    ∑ k : Fin s, iteratedDeriv m (C.multinodeBasis μ k) x = 0 := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  rw [← iteratedDeriv_fun_sum fun k _ ↦ (C.contDiff_multinodeBasis_of_lt hm k).contDiffAt,
    show (fun y ↦ ∑ k : Fin s, C.multinodeBasis μ k y) = fun _ : ℝ ↦ (1 : ℝ) from
      funext (C.sum_multinodeBasis_eq_one hn hμ)]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
  simp [iteratedDeriv_succ']

/-- Active-stencil nodal derivative sum vanishing: for `1 ≤ m`, `(m : ℝ) < μ`, and every global
node `i`, $\sum_{k \in \mathcal{K}_i} B_{\mu, k}^{(m)}(x_i) = 0$. -/
theorem sum_activeStencils_iteratedDeriv_multinodeBasis_node {μ : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) < μ) (i : Fin n) :
    ∑ k ∈ C.activeStencils i, iteratedDeriv m (C.multinodeBasis μ k) (C.nodes i) = 0 := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have htot := C.sum_iteratedDeriv_multinodeBasis_eq_zero hn hm1 hm (C.nodes i)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin s ↦ i ∈ C.stencilSet k)]
    at htot
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin s ↦ ¬ i ∈ C.stencilSet k),
      iteratedDeriv m (C.multinodeBasis μ k) (C.nodes i) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      C.iteratedDeriv_multinodeBasis_node_of_not_mem hm (Finset.mem_filter.mp hk).2
  rw [hzero, add_zero, ← activeStencils_def] at htot
  exact htot

end BasisFunctions

/-! ### 3. First, Second, and General $r$-th Order Derivatives of `multinodeBasis` -/

private lemma hasDerivAt_abs_sub_rpow_neg (μ a : ℝ) {x : ℝ} (hxa : x ≠ a) :
    HasDerivAt (fun y : ℝ ↦ |y - a| ^ (-μ)) (-μ * |x - a| ^ (-μ) * (1 / (x - a))) x := by
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · have hpos : 0 < a - x := sub_pos.mpr hlt
    have hsub : HasDerivAt (fun y : ℝ ↦ a - y) (-1) x :=
      (((hasDerivAt_const x a).sub (hasDerivAt_id x)).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun y ↦ by simp))).congr_deriv (by ring)
    have hd := hsub.rpow_const (p := -μ) (Or.inl hpos.ne')
    have heq : (fun y : ℝ ↦ |y - a| ^ (-μ)) =ᶠ[𝓝 x] fun y : ℝ ↦ (a - y) ^ (-μ) :=
      (eventually_lt_nhds hlt).mono fun y hy ↦ by
        dsimp; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_sub_comm, abs_of_pos hpos, sub_eq_add_neg (-μ) 1, Real.rpow_add hpos,
      Real.rpow_neg_one]
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hane : a - x ≠ 0 := hpos.ne'
    field_simp [hne, hane]; ring
  · have hpos : 0 < x - a := sub_pos.mpr hgt
    have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x a)).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun y ↦ by simp))).congr_deriv (by ring)
    have hd := hsub.rpow_const (p := -μ) (Or.inl hpos.ne')
    have heq : (fun y : ℝ ↦ |y - a| ^ (-μ)) =ᶠ[𝓝 x] fun y : ℝ ↦ (y - a) ^ (-μ) :=
      (eventually_gt_nhds hgt).mono fun y hy ↦ by dsimp; rw [abs_of_pos (sub_pos.mpr hy)]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hpos, sub_eq_add_neg (-μ) 1, Real.rpow_add hpos, Real.rpow_neg_one]
    have hne : x - a ≠ 0 := hpos.ne'
    field_simp [hne]

private lemma hasDerivAt_inv_sub (a : ℝ) {x : ℝ} (hxa : x ≠ a) :
    HasDerivAt (fun y : ℝ ↦ 1 / (y - a)) (-(1 / (x - a) ^ 2)) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x :=
    (((hasDerivAt_id x).sub (hasDerivAt_const x a)).congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun y ↦ by simp))).congr_deriv (by ring)
  have hd := hsub.inv (sub_ne_zero.mpr hxa)
  exact (hd.congr_of_eventuallyEq (EventuallyEq.of_eq
    (funext fun y ↦ by simp [one_div]))).congr_deriv (by ring)

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (u : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ u, f i y)
      (∑ i ∈ u, f' i * ∏ j ∈ u.erase i, f j x) x := by
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a u ha ih =>
    have hfa := hf a (Finset.mem_insert_self a u)
    have hfu := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfu
    refine (hmul.congr_of_eventuallyEq (EventuallyEq.of_eq
      (funext fun y ↦ by simp [Pi.mul_apply, Finset.prod_insert ha]))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_right_inj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    have hna : a ∉ u.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hna]
    ring

private lemma contDiffAt_finset_prod {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ u, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y ↦ ∏ i ∈ u, f i y) x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | insert a u ha ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a u, f i y) = fun y ↦ f a y * ∏ i ∈ u, f i y from
      funext fun y ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_quotient_leibniz {s : ℕ} {B N : ℝ → ℝ} {F : Fin s → ℝ → ℝ}
    (r : ℕ) {x : ℝ} (hB : ContDiffAt ℝ r B x)
    (hF : ∀ (m : ℕ) (l : Fin s), ContDiffAt ℝ m (F l) x)
    (hpos : ∑ l : Fin s, F l x ≠ 0)
    (hmul : (fun y ↦ B y * ∑ l : Fin s, F l y) =ᶠ[𝓝 x] N) :
    iteratedDeriv r B x =
      iteratedDeriv r N x / (∑ l : Fin s, F l x) -
        ∑ i ∈ Finset.range r, (r.choose i : ℝ) *
          (((∑ l : Fin s, iteratedDeriv (r - i) (F l) x) / (∑ l : Fin s, F l x)) *
            iteratedDeriv i B x) := by
  let D : ℝ → ℝ := fun y ↦ ∑ l : Fin s, F l y
  have hD_cd : ContDiffAt ℝ r D x := ContDiffAt.sum fun l _ ↦ hF r l
  have hleib : iteratedDeriv r N x =
      ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * iteratedDeriv i B x *
        iteratedDeriv (r - i) D x := by
    rw [← hmul.iteratedDeriv_eq r]; exact iteratedDeriv_fun_mul hB hD_cd
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    iteratedDeriv_zero] at hleib
  have hDsum : ∀ i ∈ Finset.range r,
      iteratedDeriv (r - i) D x = ∑ l : Fin s, iteratedDeriv (r - i) (F l) x :=
    fun i _ ↦ iteratedDeriv_fun_sum fun l _ ↦ hF (r - i) l
  have hsum_eq : ∑ i ∈ Finset.range r, (r.choose i : ℝ) *
      ((∑ l : Fin s, iteratedDeriv (r - i) (F l) x) / D x * iteratedDeriv i B x) =
      (∑ i ∈ Finset.range r, (r.choose i : ℝ) * iteratedDeriv i B x *
        iteratedDeriv (r - i) D x) / D x := by
    symm; rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hDsum i hi, div_eq_mul_inv]; ring
  change iteratedDeriv r B x = iteratedDeriv r N x / D x -
    ∑ i ∈ Finset.range r, (r.choose i : ℝ) *
      ((∑ l : Fin s, iteratedDeriv (r - i) (F l) x) / D x * iteratedDeriv i B x)
  rw [hsum_eq, hleib, add_div, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos]

section Derivatives

variable {n s p : ℕ} (C : MultinodeCovering n s p)

private lemma isOpen_offNodes : IsOpen {x : ℝ | ∀ j : Fin n, x ≠ C.nodes j} := by
  rw [show {x : ℝ | ∀ j : Fin n, x ≠ C.nodes j} = ⋂ j : Fin n, {x : ℝ | x ≠ C.nodes j} by
    ext x; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne

private lemma hasDerivAt_unnormOffNode (μ : ℝ) (l : Fin s) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    HasDerivAt (fun y : ℝ ↦ ∏ r : Fin p, |y - C.nodes (C.stencil l r)| ^ (-μ))
      (-μ * (∏ r : Fin p, |x - C.nodes (C.stencil l r)| ^ (-μ)) *
        ∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) x := by
  let f : Fin p → ℝ → ℝ := fun r y ↦ |y - C.nodes (C.stencil l r)| ^ (-μ)
  have hf : ∀ r ∈ (Finset.univ : Finset (Fin p)),
      HasDerivAt (f r) (-μ * f r x * (1 / (x - C.nodes (C.stencil l r)))) x :=
    fun r _ ↦ hasDerivAt_abs_sub_rpow_neg μ _ (hx (C.stencil l r))
  refine (hasDerivAt_finset_prod Finset.univ hf).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul := Finset.mul_prod_erase Finset.univ (fun r' ↦ f r' x) (Finset.mem_univ r)
  calc (-μ * f r x * (1 / (x - C.nodes (C.stencil l r)))) *
          ∏ r' ∈ Finset.univ.erase r, f r' x
      = -μ * (f r x * ∏ r' ∈ Finset.univ.erase r, f r' x) *
          (1 / (x - C.nodes (C.stencil l r))) := by ring
    _ = -μ * (∏ r' : Fin p, f r' x) * (1 / (x - C.nodes (C.stencil l r))) := by rw [hmul]

/-- Off-node `HasDerivAt` formula for `MultinodeCovering.multinodeBasis`. -/
theorem hasDerivAt_multinodeBasis_of_ne_nodes (μ : ℝ) (k : Fin s) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    HasDerivAt (C.multinodeBasis μ k)
      (μ * C.multinodeBasis μ k x *
        (∑ l : Fin s, C.multinodeBasis μ l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r)))) x := by
  let W : Fin s → ℝ → ℝ := fun l y ↦ ∏ r : Fin p, |y - C.nodes (C.stencil l r)| ^ (-μ)
  let S : Fin s → ℝ := fun l ↦ ∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))
  have hWpos : ∀ l : Fin s, 0 < W l x := fun l ↦ Finset.prod_pos fun r _ ↦
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx (C.stencil l r)))) (-μ)
  have hsum_pos : 0 < ∑ l : Fin s, W l x := lt_of_lt_of_le (hWpos k)
    (Finset.single_le_sum (fun l _ ↦ (hWpos l).le) (Finset.mem_univ k))
  have hWderiv : ∀ l : Fin s, HasDerivAt (W l) (-μ * W l x * S l) x :=
    fun l ↦ C.hasDerivAt_unnormOffNode μ l hx
  have hWsum : HasDerivAt (fun y : ℝ ↦ ∑ l : Fin s, W l y)
      (∑ l : Fin s, (-μ * W l x * S l)) x :=
    (HasDerivAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin s))) ↦
      hWderiv l).congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun y ↦ (Finset.sum_apply y Finset.univ W).symm))
  have hdiv := (hWderiv k).div hWsum hsum_pos.ne'
  have heq : C.multinodeBasis μ k =ᶠ[𝓝 x] fun y : ℝ ↦ W k y / ∑ l : Fin s, W l y :=
    Filter.eventually_of_mem (C.isOpen_offNodes.mem_nhds hx)
      fun y hy ↦ C.multinodeBasis_of_ne_nodes μ k hy
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  have hB : ∀ l : Fin s, C.multinodeBasis μ l x = W l x / ∑ m : Fin s, W m x :=
    fun l ↦ C.multinodeBasis_of_ne_nodes μ l hx
  simp_rw [hB]
  let D : ℝ := ∑ l : Fin s, W l x
  have hDne : D ≠ 0 := hsum_pos.ne'
  have hsum1 : ∑ l : Fin s, W l x / D * S l = (∑ l : Fin s, W l x * S l) / D := by
    symm; rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv]; ring
  have hsum2 : ∑ l : Fin s, -μ * W l x * S l = -μ * ∑ l : Fin s, W l x * S l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  change (-μ * W k x * S k * D - W k x * ∑ l : Fin s, (-μ * W l x * S l)) / D ^ 2 =
    μ * (W k x / D) * ((∑ l : Fin s, W l x / D * S l) - S k)
  rw [hsum1, hsum2]; field_simp [hDne]; ring

/-- First-order derivative formula for `MultinodeCovering.multinodeBasis` at any off-node point
$x \notin X$:
$$B'_{\mu, k}(x) = \mu B_{\mu, k}(x) \left(\sum_{\ell=1}^s B_{\mu, \ell}(x)
\sum_{r=1}^p \frac{1}{x - x_{\ell_r}} - \sum_{r=1}^p \frac{1}{x - x_{k_r}}\right).$$ -/
theorem deriv_multinodeBasis_of_ne_nodes (μ : ℝ) (k : Fin s) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    deriv (C.multinodeBasis μ k) x =
      μ * C.multinodeBasis μ k x *
        (∑ l : Fin s, C.multinodeBasis μ l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r))) :=
  (C.hasDerivAt_multinodeBasis_of_ne_nodes μ k hx).deriv

/-- Specialization of `deriv_multinodeBasis_of_ne_nodes` to even integers $\mu = 2q$ at off-node
points $x \notin X$ (in particular covering $\mu > 1$ even, i.e. $q \ge 1$). -/
theorem deriv_multinodeBasis_even_of_ne_nodes (q : ℕ) (k : Fin s) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    deriv (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x =
      ((2 * q : ℕ) : ℝ) * C.multinodeBasis ((2 * q : ℕ) : ℝ) k x *
        (∑ l : Fin s, C.multinodeBasis ((2 * q : ℕ) : ℝ) l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r))) :=
  C.deriv_multinodeBasis_of_ne_nodes ((2 * q : ℕ) : ℝ) k hx

/-- Second-order derivative formula for `MultinodeCovering.multinodeBasis` at any off-node point
$x \notin X$. -/
theorem iteratedDeriv_two_multinodeBasis_of_ne_nodes (μ : ℝ) (k : Fin s) {x : ℝ}
    (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    iteratedDeriv 2 (C.multinodeBasis μ k) x =
      -μ * C.multinodeBasis μ k x *
        (∑ l : Fin s, C.multinodeBasis μ l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)) ^ 2) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r)) ^ 2) +
      μ * C.multinodeBasis μ k x *
        (∑ l : Fin s, deriv (C.multinodeBasis μ l) x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)))) +
      μ * deriv (C.multinodeBasis μ k) x *
        (∑ l : Fin s, C.multinodeBasis μ l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r))) := by
  let S : Fin s → ℝ → ℝ := fun l y ↦ ∑ r : Fin p, 1 / (y - C.nodes (C.stencil l r))
  let Q : Fin s → ℝ := fun l ↦ ∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)) ^ 2
  have hB : ∀ l : Fin s, HasDerivAt (C.multinodeBasis μ l) (deriv (C.multinodeBasis μ l) x) x :=
    fun l ↦ (C.hasDerivAt_multinodeBasis_of_ne_nodes μ l hx).differentiableAt.hasDerivAt
  have hS : ∀ l : Fin s, HasDerivAt (S l) (-Q l) x := fun l ↦ by
    have hd := HasDerivAt.sum fun r (_ : r ∈ (Finset.univ : Finset (Fin p))) ↦
      hasDerivAt_inv_sub (C.nodes (C.stencil l r)) (hx (C.stencil l r))
    refine (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
      (funext fun y ↦ by simp [S, Finset.sum_apply]))).congr_deriv ?_
    simp [Q, Finset.sum_neg_distrib]
  let G : ℝ → ℝ := fun y ↦ μ * C.multinodeBasis μ k y *
    ((∑ l : Fin s, C.multinodeBasis μ l y * S l y) - S k y)
  have hG_eq : deriv (C.multinodeBasis μ k) =ᶠ[𝓝 x] G :=
    Filter.eventually_of_mem (C.isOpen_offNodes.mem_nhds hx)
      fun y hy ↦ C.deriv_multinodeBasis_of_ne_nodes μ k hy
  have hsum_deriv : HasDerivAt (fun y : ℝ ↦ ∑ l : Fin s, C.multinodeBasis μ l y * S l y)
      (∑ l : Fin s, (deriv (C.multinodeBasis μ l) x * S l x +
        C.multinodeBasis μ l x * (-Q l))) x := by
    have hd := HasDerivAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin s))) ↦ (hB l).mul (hS l)
    exact hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
      (funext fun y ↦ by simp [Finset.sum_apply]))
  have hG_deriv : HasDerivAt G
      ((0 * C.multinodeBasis μ k x + μ * deriv (C.multinodeBasis μ k) x) *
        ((∑ l : Fin s, C.multinodeBasis μ l x * S l x) - S k x) +
      μ * C.multinodeBasis μ k x *
        ((∑ l : Fin s, (deriv (C.multinodeBasis μ l) x * S l x +
          C.multinodeBasis μ l x * (-Q l))) - (-Q k))) x :=
    ((hasDerivAt_const x μ).mul (hB k)).mul (hsum_deriv.sub (hS k))
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hG_deriv.congr_of_eventuallyEq hG_eq).deriv]
  simp only [S, Q]; rw [Finset.sum_add_distrib]
  have hneg_sum : ∑ l : Fin s, C.multinodeBasis μ l x * (-∑ r : Fin p,
      1 / (x - C.nodes (C.stencil l r)) ^ 2) =
      -∑ l : Fin s, C.multinodeBasis μ l x *
        ∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)) ^ 2 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hneg_sum]; ring

/-- Specialization of `iteratedDeriv_two_multinodeBasis_of_ne_nodes` to even integers $\mu = 2q$
at off-node points $x \notin X$ (in particular covering $\mu > 2$ even, i.e. $q \ge 2$). -/
theorem iteratedDeriv_two_multinodeBasis_even_of_ne_nodes (q : ℕ) (k : Fin s)
    {x : ℝ} (hx : ∀ j : Fin n, x ≠ C.nodes j) :
    iteratedDeriv 2 (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x =
      -((2 * q : ℕ) : ℝ) * C.multinodeBasis ((2 * q : ℕ) : ℝ) k x *
        (∑ l : Fin s, C.multinodeBasis ((2 * q : ℕ) : ℝ) l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)) ^ 2) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r)) ^ 2) +
      ((2 * q : ℕ) : ℝ) * C.multinodeBasis ((2 * q : ℕ) : ℝ) k x *
        (∑ l : Fin s, deriv (C.multinodeBasis ((2 * q : ℕ) : ℝ) l) x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r)))) +
      ((2 * q : ℕ) : ℝ) * deriv (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x *
        (∑ l : Fin s, C.multinodeBasis ((2 * q : ℕ) : ℝ) l x *
          (∑ r : Fin p, 1 / (x - C.nodes (C.stencil l r))) -
          ∑ r : Fin p, 1 / (x - C.nodes (C.stencil k r))) :=
  C.iteratedDeriv_two_multinodeBasis_of_ne_nodes ((2 * q : ℕ) : ℝ) k hx

/-- Reference-node cleared factor
$C_\ell(x) = (x - x_j)^{2q} \prod_{r=1}^p (x - x_{\ell_r})^{-2q}$ for even parameter $\mu = 2q$. -/
@[expose] noncomputable def clearedFactor (q : ℕ) (j : Fin n) (l : Fin s) (x : ℝ) : ℝ :=
  (x - C.nodes j) ^ (2 * q) * ∏ r : Fin p, (x - C.nodes (C.stencil l r)) ^ (-(2 * q : ℤ))

theorem clearedFactor_def (q : ℕ) (j : Fin n) (l : Fin s) (x : ℝ) :
    C.clearedFactor q j l x =
      (x - C.nodes j) ^ (2 * q) * ∏ r : Fin p, (x - C.nodes (C.stencil l r)) ^ (-(2 * q : ℤ)) :=
  rfl

private lemma abs_rpow_neg_even_eq_zpow (q : ℕ) (z : ℝ) :
    |z| ^ (-((2 * q : ℕ) : ℝ)) = z ^ (-(2 * q : ℤ)) := by
  have hsq : |z| ^ (2 * q) = z ^ (2 * q) := by rw [pow_mul, pow_mul, sq_abs]
  rw [Real.rpow_neg (abs_nonneg z), Real.rpow_natCast, hsq,
    show -(2 * q : ℤ) = -(((2 * q : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Off-node strict positivity of `MultinodeCovering.clearedFactor`. -/
theorem clearedFactor_pos_of_ne_nodes (q : ℕ) (j : Fin n) (l : Fin s) {x : ℝ}
    (hx : ∀ m : Fin n, x ≠ C.nodes m) : 0 < C.clearedFactor q j l x := by
  rw [clearedFactor_def]
  have hj : 0 < (x - C.nodes j) ^ (2 * q) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx j))) q
  refine mul_pos hj (Finset.prod_pos fun r _ ↦ ?_)
  rw [← abs_rpow_neg_even_eq_zpow q]
  exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx (C.stencil l r)))) _

/-- Off-node strict positivity of $\sum_{\ell=1}^s C_\ell(x)$ whenever `1 ≤ s`. -/
theorem clearedFactor_sum_pos_of_ne_nodes (hs : 1 ≤ s) (q : ℕ) (j : Fin n) {x : ℝ}
    (hx : ∀ m : Fin n, x ≠ C.nodes m) : 0 < ∑ l : Fin s, C.clearedFactor q j l x := by
  let k₀ : Fin s := ⟨0, hs⟩
  exact lt_of_lt_of_le (C.clearedFactor_pos_of_ne_nodes q j k₀ hx)
    (Finset.single_le_sum (fun l _ ↦ (C.clearedFactor_pos_of_ne_nodes q j l hx).le)
      (Finset.mem_univ k₀))

/-- Off-node quotient relation $B_{2q, k}(x) \sum_{\ell=1}^s C_\ell(x) = C_k(x)$. -/
theorem multinodeBasis_even_mul_sum_clearedFactor (q : ℕ) (j : Fin n) (k : Fin s) {x : ℝ}
    (hx : ∀ m : Fin n, x ≠ C.nodes m) :
    C.multinodeBasis ((2 * q : ℕ) : ℝ) k x * (∑ l : Fin s, C.clearedFactor q j l x) =
      C.clearedFactor q j k x := by
  rw [C.multinodeBasis_of_ne_nodes ((2 * q : ℕ) : ℝ) k hx]
  have hprod : ∀ l : Fin s, ∏ r : Fin p, |x - C.nodes (C.stencil l r)| ^ (-((2 * q : ℕ) : ℝ)) =
      ∏ r : Fin p, (x - C.nodes (C.stencil l r)) ^ (-(2 * q : ℤ)) :=
    fun l ↦ Finset.prod_congr rfl fun r _ ↦ abs_rpow_neg_even_eq_zpow q _
  simp_rw [hprod, clearedFactor_def, ← Finset.mul_sum]
  have hden : ∑ l : Fin s, ∏ r : Fin p, (x - C.nodes (C.stencil l r)) ^ (-(2 * q : ℤ)) ≠ 0 := by
    have hkpos : 0 < ∏ r : Fin p, (x - C.nodes (C.stencil k r)) ^ (-(2 * q : ℤ)) := by
      rw [← hprod k]
      exact Finset.prod_pos fun r _ ↦
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx (C.stencil k r)))) _
    refine (lt_of_lt_of_le hkpos (Finset.single_le_sum
      (f := fun l ↦ ∏ r : Fin p, (x - C.nodes (C.stencil l r)) ^ (-(2 * q : ℤ)))
      (fun l _ ↦ ?_) (Finset.mem_univ k))).ne'
    rw [← hprod l]
    exact Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  field_simp [hden]

private lemma contDiffAt_clearedFactor_of_ne_nodes (q : ℕ) (j : Fin n) (l : Fin s) {x : ℝ}
    (hx : ∀ m : Fin n, x ≠ C.nodes m) :
    ContDiffAt ℝ ∞ (C.clearedFactor q j l) x := by
  have heq : C.clearedFactor q j l = fun y : ℝ ↦
      (y - C.nodes j) ^ (2 * q) *
        ∏ r : Fin p, ((y - C.nodes (C.stencil l r)) ^ (2 * q))⁻¹ := funext fun y ↦ by
    rw [clearedFactor_def]; congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [show -(2 * q : ℤ) = -(((2 * q : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [heq]
  refine ((contDiffAt_id.sub contDiffAt_const).pow (2 * q)).mul ?_
  exact contDiffAt_finset_prod Finset.univ fun r _ ↦
    ((contDiffAt_id.sub contDiffAt_const).pow (2 * q)).inv
      (pow_ne_zero (2 * q) (sub_ne_zero.mpr (hx (C.stencil l r))))

/-- Repaired $r$-th order Leibniz quotient recursion for $B_{2q, k}^{(r)}(x)$ ($q \ge 1$) at any
off-node point $x \notin X$, with upper summation index $r - 1$ (`i ∈ Finset.range r`). -/
theorem iteratedDeriv_multinodeBasis_even_clearedFactor {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (j : Fin n)
    (k : Fin s) {x : ℝ} (hx : ∀ m : Fin n, x ≠ C.nodes m) :
    iteratedDeriv r (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x =
      iteratedDeriv r (C.clearedFactor q j k) x / (∑ l : Fin s, C.clearedFactor q j l x) -
        ∑ i ∈ Finset.range r, (r.choose i : ℝ) *
          (((∑ l : Fin s, iteratedDeriv (r - i) (C.clearedFactor q j l) x) /
            (∑ l : Fin s, C.clearedFactor q j l x)) *
            iteratedDeriv i (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x) := by
  have hs : 1 ≤ s := by have := k.isLt; omega
  exact iteratedDeriv_quotient_leibniz r
    ((C.contDiff_multinodeBasis_even hq k).contDiffAt.of_le (by simp))
    (fun m l ↦ (C.contDiffAt_clearedFactor_of_ne_nodes q j l hx).of_le (by simp))
    (C.clearedFactor_sum_pos_of_ne_nodes hs q j hx).ne'
    (Filter.eventually_of_mem (C.isOpen_offNodes.mem_nhds hx)
      fun y hy ↦ C.multinodeBasis_even_mul_sum_clearedFactor q j k hy)

/-- Global polynomial-cleared $r$-th order Leibniz quotient recursion for $B_{2q, k}^{(r)}(x)$
($q \ge 1$), valid at every $x \in \mathbb{R}$ including the interpolation nodes $X$. -/
theorem iteratedDeriv_multinodeBasis_even_polyClearedFactor {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (k : Fin s) (x : ℝ) :
    iteratedDeriv r (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x =
      iteratedDeriv r (C.polyClearedFactor q k) x / (∑ l : Fin s, C.polyClearedFactor q l x) -
        ∑ i ∈ Finset.range r, (r.choose i : ℝ) *
          (((∑ l : Fin s, iteratedDeriv (r - i) (C.polyClearedFactor q l) x) /
            (∑ l : Fin s, C.polyClearedFactor q l x)) *
            iteratedDeriv i (C.multinodeBasis ((2 * q : ℕ) : ℝ) k) x) := by
  have hs : 1 ≤ s := by have := k.isLt; omega
  have hP_cd : ∀ (m : ℕ) (l : Fin s), ContDiffAt ℝ m (C.polyClearedFactor q l) x := fun m l ↦
    ((contDiff_prod fun j _ ↦ (contDiff_id.sub contDiff_const).pow (2 * q) :
      ContDiff ℝ ∞ (C.polyClearedFactor q l)).contDiffAt.of_le (by simp))
  refine iteratedDeriv_quotient_leibniz r
    ((C.contDiff_multinodeBasis_even hq k).contDiffAt.of_le (by simp))
    hP_cd (C.polyClearedFactor_sum_pos hs q x).ne' (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))
  rw [C.multinodeBasis_even_eq_polyClearedFactor_div hq k y]
  exact div_mul_cancel₀ _ (C.polyClearedFactor_sum_pos hs q y).ne'

end Derivatives

end MultinodeCovering

end Papers.arxiv_2508_08067
