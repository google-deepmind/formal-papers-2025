module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Butler, Guanchao Feng, Petar Djuric,
   "Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological
   Signal Processing", arXiv:2510.06165 (v2), https://arxiv.org/abs/2510.06165, DOI:
   https://doi.org/10.1109/ICASSP55912.2026.11461829. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06165.SecondOrder
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Higher-Order Feature Attributions and Topological Signal Processing

Arbitrary-order linearity, permutation symmetry, marginalization, completeness, order-`L` tensor
contraction, second-order interaction graphs, and third-order simplicial signal aggregation.

## Main declarations

- `Papers.arxiv_2510_06165.iteratedAttribution_perm`: Permutation invariance of `L`-th order
  attribution operators `A_{i_1} ∘ ⋯ ∘ A_{i_L}` on `C^L` functions.
- `Papers.arxiv_2510_06165.iteratedAttribution_marginalize_last` and
  `Papers.arxiv_2510_06165.attributionTensor_completeness`: General `L`-th order
  marginalization and completeness.
- `Papers.arxiv_2510_06165.thirdOrderAttribution_marginalize_third` and
  `Papers.arxiv_2510_06165.thirdOrderAttribution_completeness`: Third-order marginalization
  and completeness (`F(x) - F(xBase) = ∑ i, ∑ j, ∑ k, a_{ijk}`).
- `Papers.arxiv_2510_06165.attributionTensor` and
  `Papers.arxiv_2510_06165.attributionTensor_contract_last`: Order-`L` tensor representation
  and tensor contraction identity.
- `Papers.arxiv_2510_06165.interactionGraph` and
  `Papers.arxiv_2510_06165.nodeSignal_eq_selfLoop_add_sum_neighbors`: Second-order interaction
  graph and node-edge signal aggregation identity.
- `Papers.arxiv_2510_06165.thirdOrderEdgeSignal` and
  `Papers.arxiv_2510_06165.secondOrderAttribution_eq_thirdOrderEdgeSignal_add_simplices`:
  Third-order simplicial edge aggregation `a_{iij} + a_{ijj}` preserving lower-order sums.

## Source correspondence

Formalizes Section 3 (higher-order paragraph, line 197), Subsection 3.1 (`Connections to
topological signal processing`), and Figure 1 (`fig:overview`) of Kurt Butler, Guanchao Feng, and
Petar M. Djurić, *Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and
Topological Signal Processing* (`arXiv:2510.06165v2`).
-/

public section

namespace Papers.arxiv_2510_06165

open PaperLib.Curvilinear MeasureTheory intervalIntegral

/-- Homogeneity of `L`-th order iterated attribution operators under scalar multiplication. -/
theorem iteratedAttribution_const_mul {D : ℕ} (α : List (Fin D))
    (xBase : EuclideanSpace ℝ (Fin D)) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution α xBase (fun y ↦ c * f y) x =
      c * iteratedAttribution α xBase f x := by
  induction α generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hinner : iteratedAttribution is xBase (fun y ↦ c * f y) =
        fun y ↦ c * iteratedAttribution is xBase f y :=
      funext fun y ↦ ih y
    rw [iteratedAttribution_cons, hinner, igAttribution_const_mul, iteratedAttribution_cons]

/-- Negation under `L`-th order iterated attribution operators. -/
theorem iteratedAttribution_neg {D : ℕ} (α : List (Fin D))
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution α xBase (fun y ↦ -f y) x =
      -iteratedAttribution α xBase f x := by
  induction α generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hinner : iteratedAttribution is xBase (fun y ↦ -f y) =
        fun y ↦ -iteratedAttribution is xBase f y :=
      funext fun y ↦ ih y
    rw [iteratedAttribution_cons, hinner, igAttribution_neg, iteratedAttribution_cons]

/-- Additivity of `L`-th order iterated attribution operators on `C^{|α|}` functions. -/
theorem iteratedAttribution_add {D : ℕ} (α : List (Fin D))
    (xBase : EuclideanSpace ℝ (Fin D)) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ (α.length : ℕ) f) (hg : ContDiff ℝ (α.length : ℕ) g)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution α xBase (fun y ↦ f y + g y) x =
      iteratedAttribution α xBase f x + iteratedAttribution α xBase g x := by
  induction α generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hf' : ContDiff ℝ (1 + is.length : ℕ) f := by
      have hlen : 1 + is.length = (i :: is).length := by simp; omega
      rwa [hlen]
    have hg' : ContDiff ℝ (1 + is.length : ℕ) g := by
      have hlen : 1 + is.length = (i :: is).length := by simp; omega
      rwa [hlen]
    have hinner : iteratedAttribution is xBase (fun y ↦ f y + g y) =
        fun y ↦ iteratedAttribution is xBase f y + iteratedAttribution is xBase g y :=
      funext fun y ↦ ih (hf'.of_le (by simp)) (hg'.of_le (by simp)) y
    rw [iteratedAttribution_cons, hinner,
      igAttribution_add i xBase (contDiff_iteratedAttribution is hf' xBase)
        (contDiff_iteratedAttribution is hg' xBase) x,
      iteratedAttribution_cons, iteratedAttribution_cons]

/-- Swapping two adjacent attribution operators in an iterated composition preserves values on
`C^{|α| + |β| + 2}` functions. -/
theorem iteratedAttribution_swap_adjacent {D : ℕ} (α β : List (Fin D)) (i j : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ ((α ++ i :: j :: β).length : ℕ) f)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution (α ++ i :: j :: β) xBase f x =
      iteratedAttribution (α ++ j :: i :: β) xBase f x := by
  have hlen : ((α ++ i :: j :: β).length : ℕ) = (α.length + 2) + β.length := by
    simp
    omega
  rw [hlen] at hf
  have hβ : ContDiff ℝ (α.length + 2 : ℕ) (iteratedAttribution β xBase f) :=
    contDiff_iteratedAttribution β hf xBase
  have hβ2 : ContDiff ℝ 2 (iteratedAttribution β xBase f) :=
    hβ.of_le (by exact_mod_cast Nat.le_add_left 2 α.length)
  have hmid : iteratedAttribution (i :: j :: β) xBase f =
      iteratedAttribution (j :: i :: β) xBase f := by
    ext y
    exact secondOrderAttribution_comm hβ2 i j xBase y
  have hsplit1 : α ++ i :: j :: β = α ++ (i :: j :: β) := rfl
  have hsplit2 : α ++ j :: i :: β = α ++ (j :: i :: β) := rfl
  rw [hsplit1, hsplit2, iteratedAttribution_append, iteratedAttribution_append, hmid]

/-- **Permutation symmetry of arbitrary-order attributions**: if `α` and `β` are permutations of
each other and `f` is `C^{|α|}`, then
`iteratedAttribution α xBase f x = iteratedAttribution β xBase f x`. -/
theorem iteratedAttribution_perm {D : ℕ} {α β : List (Fin D)} (hperm : α.Perm β)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (α.length : ℕ) f)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution α xBase f x = iteratedAttribution β xBase f x := by
  induction hperm generalizing x with
  | nil => rfl
  | @cons a l₁ l₂ hp ih =>
    have hf' : ContDiff ℝ (1 + l₁.length : ℕ) f := by
      have hlen : 1 + l₁.length = (a :: l₁).length := by simp; omega
      rwa [hlen]
    have hinner : iteratedAttribution l₁ xBase f = iteratedAttribution l₂ xBase f :=
      funext fun y ↦ ih (hf'.of_le (by simp)) y
    rw [iteratedAttribution_cons, iteratedAttribution_cons, hinner]
  | swap a b l =>
    simpa using iteratedAttribution_swap_adjacent [] l b a (by simpa using hf) xBase x
  | @trans l₁ l₂ l₃ hp1 _ ih1 ih2 =>
    have hf2 : ContDiff ℝ (l₂.length : ℕ) f := by
      rwa [← hp1.length_eq]
    exact (ih1 hf x).trans (ih2 hf2 x)

/-- **Third-order permutation symmetries** (`a_{ijk} = a_{jik} = a_{ikj} = ...`) for `C^3`
functions. -/
theorem thirdOrderAttribution_perm_12 {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (i j k : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    thirdOrderAttribution i j k xBase f x = thirdOrderAttribution j i k xBase f x := by
  simp only [← iteratedAttribution_triple]
  exact iteratedAttribution_swap_adjacent [] [k] i j hf xBase x

/-- Swapping the second and third indices of a third-order attribution on `C^3` functions. -/
theorem thirdOrderAttribution_perm_23 {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (i j k : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    thirdOrderAttribution i j k xBase f x = thirdOrderAttribution i k j xBase f x := by
  simp only [← iteratedAttribution_triple]
  exact iteratedAttribution_swap_adjacent [i] [] j k hf xBase x

/-- Swapping the first and third indices of a third-order attribution on `C^3` functions. -/
theorem thirdOrderAttribution_perm_13 {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (i j k : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    thirdOrderAttribution i j k xBase f x = thirdOrderAttribution k j i xBase f x := by
  rw [thirdOrderAttribution_perm_12 hf i j k xBase x,
    thirdOrderAttribution_perm_23 hf j i k xBase x,
    thirdOrderAttribution_perm_12 hf j k i xBase x]

/-- Every positive-order iterated attribution vanishes when evaluated at `xBase`. -/
@[simp]
theorem iteratedAttribution_at_base_of_ne_nil {D : ℕ} {α : List (Fin D)} (hα : α ≠ [])
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    iteratedAttribution α xBase f xBase = 0 := by
  cases α with
  | nil => exact absurd rfl hα
  | cons i is => exact igAttribution_at_base i xBase _

/-- **General `L`-th order last-index marginalization**: for any nonempty index tuple `α`,
summing `iteratedAttribution (α ++ [j])` over `j` recovers `iteratedAttribution α` for
`C^{|α| + 1}` functions. -/
theorem iteratedAttribution_marginalize_last {D : ℕ} {α : List (Fin D)} (hα : α ≠ [])
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (α.length + 1 : ℕ) f)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ j : Fin D, iteratedAttribution (α ++ [j]) xBase f x =
      iteratedAttribution α xBase f x := by
  have hperm : ∀ j : Fin D,
      iteratedAttribution (α ++ [j]) xBase f x =
        igAttribution j xBase (iteratedAttribution α xBase f) x := by
    intro j
    have hp : (α ++ [j]).Perm (j :: α) := List.perm_append_singleton j α
    have hlen : ((α ++ [j]).length : ℕ) = α.length + 1 := by simp
    rw [iteratedAttribution_perm hp (by rwa [hlen]) xBase x, iteratedAttribution_cons]
  simp_rw [hperm]
  have hf' : ContDiff ℝ (1 + α.length : ℕ) f := by
    rwa [add_comm]
  rw [igAttribution_completeness (contDiff_iteratedAttribution α hf' xBase) x xBase,
    iteratedAttribution_at_base_of_ne_nil hα, sub_zero]

/-- **Third-order marginalization to second order**: `∑ k, A_i A_j A_k f x = A_i A_j f x`. -/
theorem thirdOrderAttribution_marginalize_third {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (i j : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ k : Fin D, thirdOrderAttribution i j k xBase f x =
      secondOrderAttribution i j xBase f x := by
  have h := iteratedAttribution_marginalize_last (α := [i, j]) (by simp) hf xBase x
  have h1 : ∀ k : Fin D,
      iteratedAttribution ([i, j] ++ [k]) xBase f x = thirdOrderAttribution i j k xBase f x :=
    fun _ ↦ rfl
  simp_rw [h1] at h
  exact h

/-- **Third-order marginalization to first order**: `∑ j, ∑ k, A_i A_j A_k f x = A_i f x`. -/
theorem thirdOrderAttribution_marginalize_second_third {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 3 f) (i : Fin D)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ j : Fin D, ∑ k : Fin D, thirdOrderAttribution i j k xBase f x =
      igAttribution i xBase f x := by
  simp_rw [thirdOrderAttribution_marginalize_third hf i _ xBase x]
  exact secondOrderAttribution_marginalize_right (hf.of_le (by norm_num)) i xBase x

/-- **Third-order completeness** (Figure 1):
`∑ i, ∑ j, ∑ k, A_i A_j A_k f x = f x - f xBase` for `C^3` functions. -/
theorem thirdOrderAttribution_completeness {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, thirdOrderAttribution i j k xBase f x =
      f x - f xBase := by
  simp_rw [thirdOrderAttribution_marginalize_second_third hf _ xBase x]
  exact igAttribution_completeness (hf.of_le (by norm_num)) x xBase

/-- **Order-`L` attribution tensor** (Subsection 3.1, `Tensor representation`): records all `L`-th
order attributions `A_{α_0} ⋯ A_{α_{L-1}} f x` indexed by tuples `α : Fin L → Fin D`. -/
noncomputable def attributionTensor {D : ℕ} (L : ℕ) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    (α : Fin L → Fin D) : ℝ :=
  iteratedAttribution (List.ofFn α) xBase f x

/-- Definitional unfolding of `attributionTensor`. -/
theorem attributionTensor_def {D : ℕ} (L : ℕ) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    (α : Fin L → Fin D) :
    attributionTensor L xBase f x α = iteratedAttribution (List.ofFn α) xBase f x := by
  rfl

private lemma list_ofFn_snoc {D L : ℕ} (α : Fin L → Fin D) (j : Fin D) :
    List.ofFn (Fin.snoc α j) = List.ofFn α ++ [j] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
  split_ifs with hlt
  · exact Fin.snoc_castSucc (α := fun _ : Fin (L + 1) ↦ Fin D) j α ⟨i, hlt⟩
  · have hi_eq : i = L := by
      simp only [List.length_ofFn] at hi1
      omega
    subst hi_eq
    exact Fin.snoc_last (α := fun _ : Fin (i + 1) ↦ Fin D) j α

/-- **Tensor contraction identity** (Subsection 3.1, `Tensor representation`): for any positive
order `L + 1`, contracting the order-`(L + 2)` attribution tensor along its last index recovers
the order-`(L + 1)` attribution tensor. -/
theorem attributionTensor_contract_last {D : ℕ} (L : ℕ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (L + 2 : ℕ) f)
    (xBase x : EuclideanSpace ℝ (Fin D)) (α : Fin (L + 1) → Fin D) :
    ∑ j : Fin D, attributionTensor (L + 2) xBase f x (Fin.snoc α j) =
      attributionTensor (L + 1) xBase f x α := by
  simp only [attributionTensor_def, list_ofFn_snoc]
  have hne : List.ofFn α ≠ [] := by simp
  have hf' : ContDiff ℝ ((List.ofFn α).length + 1 : ℕ) f := by
    have hlen : (List.ofFn α).length + 1 = L + 2 := by simp
    rwa [hlen]
  exact iteratedAttribution_marginalize_last hne hf' xBase x

/-- **General `L`-th order completeness** (`L ≥ 1`): summing `attributionTensor (L + 1)` over
all `(L + 1)`-tuples of features equals `f x - f xBase` for `C^{L+1}` functions. -/
theorem attributionTensor_completeness {D : ℕ} (L : ℕ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (L + 1 : ℕ) f)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ α : Fin (L + 1) → Fin D, attributionTensor (L + 1) xBase f x α = f x - f xBase := by
  induction L with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin D)).symm.sum_comp
      (fun α ↦ attributionTensor 1 xBase f x α)]
    have hterm : ∀ j : Fin D,
        attributionTensor 1 xBase f x ((Equiv.funUnique (Fin 1) (Fin D)).symm j) =
          igAttribution j xBase f x := by
      intro j
      simp only [attributionTensor_def, List.ofFn_succ,
        Equiv.funUnique_symm_apply, List.ofFn_zero, iteratedAttribution_singleton]
      rfl
    simp_rw [hterm]
    exact igAttribution_completeness (hf.of_le (by norm_num)) x xBase
  | succ L ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (L + 2) ↦ Fin D)).sum_comp
      (fun α ↦ attributionTensor (L + 2) xBase f x α)]
    rw [Fintype.sum_prod_type]
    have hsnoc : ∀ (p : Fin (L + 1) → Fin D) (j : Fin D),
        attributionTensor (L + 2) xBase f x (Fin.snocEquiv (fun _ : Fin (L + 2) ↦ Fin D) (j, p)) =
          attributionTensor (L + 2) xBase f x (Fin.snoc p j) :=
      fun _ _ ↦ rfl
    simp_rw [hsnoc]
    rw [Finset.sum_comm]
    simp_rw [attributionTensor_contract_last L hf xBase x]
    exact ih (hf.of_le (by exact_mod_cast Nat.le_succ (L + 1)))

/-- **Second-order interaction graph** `𝒢` (Subsection 3.1, `Topological representation`):
undirected graph on features `Fin D` where distinct features `i ≠ j` are adjacent iff they have a
nonzero pairwise interaction attribution. -/
noncomputable def interactionGraph {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    SimpleGraph (Fin D) where
  Adj i j := i ≠ j ∧
    (secondOrderAttribution i j xBase f x ≠ 0 ∨ secondOrderAttribution j i xBase f x ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency relation of `interactionGraph`. -/
@[simp]
theorem interactionGraph_adj {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    (interactionGraph xBase f x).Adj i j ↔
      i ≠ j ∧
        (secondOrderAttribution i j xBase f x ≠ 0 ∨
          secondOrderAttribution j i xBase f x ≠ 0) := by
  rfl

/-- On `C^2` functions, adjacency in `interactionGraph` holds iff `i ≠ j` and
`secondOrderAttribution i j xBase f x ≠ 0`. -/
theorem interactionGraph_adj_iff {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (xBase x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    (interactionGraph xBase f x).Adj i j ↔
      i ≠ j ∧ secondOrderAttribution i j xBase f x ≠ 0 := by
  simp [secondOrderAttribution_comm hf i j xBase x]

/-- **Node-edge signal aggregation identity** (Subsection 3.1, `Topological representation`, and
Figure 1): for any `C^2` function `f`, the first-order node signal `A_i f x` equals the
self-loop signal `A_i A_i f x` plus the sum of edge signals `A_i A_j f x` over neighbors `j` of
`i` in `interactionGraph`. -/
theorem nodeSignal_eq_selfLoop_add_sum_neighbors {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (xBase x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    igAttribution i xBase f x =
      secondOrderAttribution i i xBase f x +
        ∑ j ∈ (Set.toFinite ((interactionGraph xBase f x).neighborSet i)).toFinset,
          secondOrderAttribution i j xBase f x := by
  rw [← secondOrderAttribution_marginalize_right hf i xBase x,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, interactionGraph_adj_iff hf] at hj
    exact Finset.mem_erase.mpr ⟨hj.1.symm, Finset.mem_univ j⟩
  · intro j hj hnot
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, interactionGraph_adj_iff hf] at hnot
    push Not at hnot
    exact hnot (Finset.ne_of_mem_erase hj).symm

/-- **Third-order aggregated edge signal** (Subsection 3.1, line 213, and Figure 1):
aggregates the third-order attributions supported on edge `(i, j)` into `a_{iij} + a_{ijj}`. -/
noncomputable def thirdOrderEdgeSignal {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) : ℝ :=
  thirdOrderAttribution i i j xBase f x + thirdOrderAttribution i j j xBase f x

/-- Definitional unfolding of `thirdOrderEdgeSignal`. -/
theorem thirdOrderEdgeSignal_def {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    thirdOrderEdgeSignal xBase f x i j =
      thirdOrderAttribution i i j xBase f x + thirdOrderAttribution i j j xBase f x := by
  rfl

/-- Symmetry of the third-order aggregated edge signal `a_{iij} + a_{ijj}` on `C^3` functions. -/
theorem thirdOrderEdgeSignal_symm {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 3 f) (xBase x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    thirdOrderEdgeSignal xBase f x i j = thirdOrderEdgeSignal xBase f x j i := by
  simp only [thirdOrderEdgeSignal]
  rw [thirdOrderAttribution_perm_13 hf i i j xBase x,
    thirdOrderAttribution_perm_13 hf i j j xBase x, add_comm]

/-- **Third-order simplicial edge aggregation identity** (Subsection 3.1, line 213, and Figure 1):
for `i ≠ j` and any `C^3` function `f`, the second-order edge attribution `a_{ij}` decomposes into
the aggregated edge signal `a_{iij} + a_{ijj}` plus the sum of 2-simplex attributions `a_{ijk}`
over all third vertices `k ∉ {i, j}`. -/
theorem secondOrderAttribution_eq_thirdOrderEdgeSignal_add_simplices {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 3 f)
    (xBase x : EuclideanSpace ℝ (Fin D)) {i j : Fin D} (hij : i ≠ j) :
    secondOrderAttribution i j xBase f x =
      thirdOrderEdgeSignal xBase f x i j +
        ∑ k ∈ (Finset.univ.erase i).erase j, thirdOrderAttribution i j k xBase f x := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← thirdOrderAttribution_marginalize_third hf i j xBase x,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  simp only [thirdOrderEdgeSignal]
  rw [thirdOrderAttribution_perm_23 hf i j i xBase x]
  ring

end Papers.arxiv_2510_06165
