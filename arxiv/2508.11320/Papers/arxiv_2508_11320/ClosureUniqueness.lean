module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Papers.arxiv_2508_11320.Defs

import Mathlib.Algebra.Order.Group.Synonym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `rc`-Closure, Sequentiality, Lexicographic Plane, and Limit Uniqueness

First part of Section 3 ("The theory of $\mathbb{rc}$-convergence") of Abdullah Aydın, Mehmet
Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces* (`arXiv:2508.11320v1`),
proved under standard Lean axioms: `rc`-closure, sequentiality characterizations in locally solid
spaces, the lexicographic `ℝ ×ₗ ℝ` example, uniqueness of `rc`-limits, and order closedness.

## Main declarations

- `Papers.arxiv_2508_11320.roughClosure`, `Papers.arxiv_2508_11320.HasUniqueRoughLimits`
- `Papers.arxiv_2508_11320.rough_sequential_imp_seqClosure`,
  `Papers.arxiv_2508_11320.rough_sequential_imp_sublattice_seqClosure`,
  `Papers.arxiv_2508_11320.roughConverges_topological_iff_posPart_tendsto`,
  `Papers.arxiv_2508_11320.rough_isSequentialConvergence_iff_seqClosure`,
  `Papers.arxiv_2508_11320.roughConverges_not_eventually_mem_nhds`,
  `Papers.arxiv_2508_11320.rough_subspace_seqClosure_not_imp_isSequentialConvergence`
- `Papers.arxiv_2508_11320.lexReal_not_roughConverges`,
  `Papers.arxiv_2508_11320.lexReal_roughConverges_not_tendstoDown`
- `Papers.arxiv_2508_11320.rough_unique_iff_const_unique`,
  `Papers.arxiv_2508_11320.rough_unique_tfae`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 3, Definition (lines 171–174): `roughClosure`
  - Section 3, Proposition 3.1 (lines 175–189):
    `rough_sequential_imp_seqClosure`, `rough_sequential_imp_sublattice_seqClosure`,
    `roughConverges_topological_iff_posPart_tendsto`,
    `rough_isSequentialConvergence_iff_seqClosure`, `roughConverges_not_eventually_mem_nhds`,
    `rough_subspace_seqClosure_not_imp_isSequentialConvergence`
  - Section 3, Example (lines 192–203): `lexReal_not_roughConverges`,
    `lexReal_roughConverges_not_tendstoDown`
  - Section 3, Proposition 3.4 (lines 227–237) & Proposition 3.5 (lines 240–256):
    `HasUniqueRoughLimits`, `rough_unique_iff_const_unique`, `rough_unique_tfae`

## Formalization Notes

See `README.md#formalization-notes` for Proposition 3.1
(lines 175–189).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology PaperLib

universe u w

/-! ### `rc`-Closure and Sequentiality -/

/-- The `rc`-closure of `F : Set E` consists of all `x : E` admitting a net in `F` that
`rc`-converges to `x`. -/
def roughClosure {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E) (F : Set E) : Set E :=
  {x : E | ∃ (A : Type u) (_ : Preorder A) (_ : Nonempty A) (_ : IsDirectedOrder A)
    (u : A → E), (∀ α : A, u α ∈ F) ∧ RoughConverges c r u x}

lemma roughClosure_def {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E) (F : Set E) :
    roughClosure c r F = {x : E | ∃ (A : Type u) (_ : Preorder A) (_ : Nonempty A)
      (_ : IsDirectedOrder A) (u : A → E), (∀ α : A, u α ∈ F) ∧ RoughConverges c r u x} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma mem_roughClosure_iff {E : Type w} [AddCommGroup E] [Lattice E]
    {c : NetConvergence.{u} E} {r : E} {F : Set E} {x : E} :
    x ∈ roughClosure c r F ↔ ∃ (A : Type u) (_ : Preorder A) (_ : Nonempty A)
      (_ : IsDirectedOrder A) (u : A → E), (∀ α : A, u α ∈ F) ∧ RoughConverges c r u x :=
  ⟨fun h ↦ h, fun h ↦ h⟩

section Sequentiality

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- If `rc`-convergence is sequential (`0 ≤ r`), every `x ∈ roughClosure c r F` is the `rc`-limit
of a `ULift ℕ`-indexed sequence in `F`. -/
theorem rough_sequential_imp_seqClosure {c : NetConvergence.{u} E} {r : E} (hr : 0 ≤ r)
    (hseq : IsSequentialConvergence (NetConvergence.rough c hr))
    (F : Set E) {x : E} (hx : x ∈ roughClosure c r F) :
    ∃ u : ULift.{u} ℕ → E, (∀ n, u n ∈ F) ∧ RoughConverges c r u x := by
  obtain ⟨A, _, _, _, net, hnetF, hnetx⟩ := mem_roughClosure_iff.mp hx
  have hsrc := ((isSequentialConvergence_iff.mp hseq) net x).mpr
    ((NetConvergence.rough_converges_iff hr).mpr hnetx)
  obtain ⟨ψ, hψ⟩ := (sConverges_iff.mp hsrc) net id (isSubnet_id net)
  exact ⟨fun n ↦ net (ψ n), fun n ↦ hnetF (ψ n), (NetConvergence.rough_converges_iff hr).mp hψ⟩

/-- For a Riesz subspace `F` of `E`, sequentiality of `rc`-convergence (`0 ≤ r`) implies every
`x ∈ roughClosure c r (F : Set E)` admits a sequence `u : ULift ℕ → F` whose coercion `rc`-converges
to `x` and whose sublattice modulus `|u n| : F` `rc`-converges to `|x|`. -/
theorem rough_sequential_imp_sublattice_seqClosure [Module ℝ E] {c : NetConvergence.{u} E}
    {r : E} (hr : 0 ≤ r) (hseq : IsSequentialConvergence (NetConvergence.rough c hr))
    (F : Submodule ℝ E) [VectorLattice.IsVectorSublattice F]
    {x : E} (hx : x ∈ roughClosure c r (F : Set E)) :
    ∃ u : ULift.{u} ℕ → F, RoughConverges c r (fun n ↦ (u n : E)) x ∧
      RoughConverges c r (fun n ↦ ((|u n| : F) : E)) |x| := by
  obtain ⟨v, hv_mem, hv_conv⟩ := rough_sequential_imp_seqClosure hr hseq (F : Set E) hx
  refine ⟨fun n ↦ ⟨v n, hv_mem n⟩, hv_conv, ?_⟩
  simpa only [VectorLattice.coe_abs] using RoughConverges.isLatticeConvergence c r hv_conv

/-- In a locally solid topological lattice-ordered group `E`, a net `x` is topologically
`rc`-convergent to `a` if and only if `(|x α - a| - r)⁺` converges topologically to `0`. -/
theorem roughConverges_topological_iff_posPart_tendsto [TopologicalSpace E] [hLS : IsLocallySolid E]
    {r : E} {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E} :
    RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r x a ↔
      Tendsto (fun α : A ↦ (|x α - a| - r)⁺) atTop (𝓝 0) := by
  rw [roughConverges_iff]
  refine ⟨?_, fun ht ↦ ⟨_, NetConvergence.ofTopologicalSpace_converges_iff.mpr ht,
    fun α ↦ sub_le_iff_le_add.mp (le_posPart (|x α - a| - r))⟩⟩
  rintro ⟨y, hy, hxy⟩
  rw [NetConvergence.ofTopologicalSpace_converges_iff, Filter.tendsto_def] at hy
  rw [Filter.tendsto_def]; intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := hLS.exists_isSolid_nhds_zero hU
  filter_upwards [hy V hV] with α hα
  have hpos : (|x α - a| - r)⁺ ≤ |y α| :=
    sup_le ((sub_le_iff_le_add.mpr (hxy α)).trans (le_abs_self (y α))) (abs_nonneg (y α))
  exact hVU (hVs hα (by rwa [abs_of_nonneg (posPart_nonneg _)]))

/-- In a locally solid topological lattice-ordered group `E` (`0 ≤ r`), topological `rc`-convergence
is sequential if and only if for every subset `F : Set E`, every element in `roughClosure` is the
`rc`-limit of a sequence in `F`. -/
theorem rough_isSequentialConvergence_iff_seqClosure [TopologicalSpace E] [IsLocallySolid E]
    {r : E} (hr : 0 ≤ r) :
    IsSequentialConvergence
        (NetConvergence.rough (NetConvergence.ofTopologicalSpace.{u} E) hr) ↔
      ∀ (F : Set E) (x : E), x ∈ roughClosure (NetConvergence.ofTopologicalSpace.{u} E) r F →
        ∃ u : ULift.{u} ℕ → E,
          (∀ n, u n ∈ F) ∧ RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r u x := by
  let c := NetConvergence.ofTopologicalSpace.{u} E
  refine ⟨fun hseq F x hx ↦ rough_sequential_imp_seqClosure hr hseq F hx, fun hclos ↦ ?_⟩
  rw [isSequentialConvergence_iff]; intro A _ _ _ x a; constructor
  · intro hsrc; by_contra hnot
    have hnot_tend : ¬ Tendsto (fun α : A ↦ (|x α - a| - r)⁺) atTop (𝓝 0) := fun ht ↦
      hnot ((NetConvergence.rough_converges_iff hr).mpr
        (roughConverges_topological_iff_posPart_tendsto.mpr ht))
    rw [Filter.tendsto_def] at hnot_tend; push Not at hnot_tend
    obtain ⟨U, hU, hnot_ev⟩ := hnot_tend
    have hcof : ∀ α : A, ∃ β : A, α ≤ β ∧ (|x β - a| - r)⁺ ∉ U := fun α ↦ by
      by_contra hall; push Not at hall; exact hnot_ev (Filter.eventually_atTop.mpr ⟨α, hall⟩)
    let B : Type u := {β : A // (|x β - a| - r)⁺ ∉ U}
    have : Nonempty B := let ⟨β, _, hβ⟩ := hcof (Classical.arbitrary A); ⟨⟨β, hβ⟩⟩
    have : IsDirectedOrder B := ⟨fun b₁ b₂ ↦ by
      obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) b₁.1 b₂.1
      obtain ⟨β, hγβ, hβ⟩ := hcof γ; exact ⟨⟨β, hβ⟩, h₁.trans hγβ, h₂.trans hγβ⟩⟩
    have hsub : IsSubnet (fun b : B ↦ x b.1) x Subtype.val := isSubnet_iff.mpr
      ⟨fun _ ↦ rfl, fun α ↦ let ⟨β, hαβ, hβ⟩ := hcof α; ⟨⟨β, hβ⟩, fun _ hb ↦ hαβ.trans hb⟩⟩
    obtain ⟨ψ, hψ⟩ := (sConverges_iff.mp hsrc) (fun b : B ↦ x b.1) Subtype.val hsub
    have hψ_tend := roughConverges_topological_iff_posPart_tendsto.mp
      ((NetConvergence.rough_converges_iff hr).mp hψ)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hψ_tend.eventually_mem hU)
    exact (ψ n₀).2 (hn₀ n₀ le_rfl)
  · intro hx; rw [sConverges_iff]; intro B _ _ _ y φ hy
    have hy_conv := (NetConvergence.rough_converges_iff hr).mp
      ((NetConvergence.rough c hr).converges_subnet hx hy)
    obtain ⟨u, hu_mem, hu_conv⟩ := hclos (Set.range y) a (mem_roughClosure_iff.mpr
      ⟨B, inferInstance, inferInstance, inferInstance, y, fun β ↦ ⟨β, rfl⟩, hy_conv⟩)
    choose ψ hψ using hu_mem
    exact ⟨ψ, (NetConvergence.rough_converges_iff hr).mpr (by rwa [funext hψ])⟩

end Sequentiality

/-- On `ℝ` with the standard topology and roughness `r = 1`, the constant sequence `u n = 1`
`rc`-converges to `0`, yet no term lies in `Metric.ball 0 (1 / 2)`. -/
theorem roughConverges_not_eventually_mem_nhds :
    let u : ℕ → ℝ := fun _ ↦ 1
    RoughConverges (NetConvergence.ofTopologicalSpace.{0} ℝ) 1 u 0 ∧
      ∀ n : ℕ, u n ∉ Metric.ball (0 : ℝ) (1 / 2) := by
  intro u
  refine ⟨roughConverges_iff.mpr ⟨fun _ ↦ 0,
    NetConvergence.ofTopologicalSpace_converges_iff.mpr tendsto_const_nhds,
    fun _ ↦ by norm_num [u]⟩, fun n ↦ ?_⟩
  simp only [u, Metric.mem_ball, Real.dist_eq, sub_zero]; norm_num

private lemma finsupp_weighted_sum_subset (w : ℕ → ℝ) (x : ℕ →₀ ℝ) {S : Finset ℕ}
    (hS : x.support ⊆ S) :
    (∑ n ∈ x.support, |w n| * |x n|) = ∑ n ∈ S, |w n| * |x n| :=
  Finset.sum_subset hS fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]

private noncomputable def finsuppSolidSeminorm : SeminormFamily ℝ (ℕ →₀ ℝ) (ℕ → ℝ) := fun w ↦
  { toFun := fun x ↦ ∑ n ∈ x.support, |w n| * |x n|
    map_zero' := by simp
    add_le' := fun x y ↦ by
      classical
      let S := x.support ∪ y.support
      rw [finsupp_weighted_sum_subset w (x + y) (Finsupp.support_add.trans subset_rfl),
        finsupp_weighted_sum_subset w x Finset.subset_union_left,
        finsupp_weighted_sum_subset w y Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [Finsupp.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    neg' := fun x ↦ by
      rw [Finsupp.support_neg]
      exact Finset.sum_congr rfl fun n _ ↦ by simp
    smul' := fun r x ↦ by
      rw [finsupp_weighted_sum_subset w (r • x) Finsupp.support_smul, Real.norm_eq_abs,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]; ring }

@[simp]
private lemma finsuppSolidSeminorm_apply (w : ℕ → ℝ) (x : ℕ →₀ ℝ) :
    finsuppSolidSeminorm w x = ∑ n ∈ x.support, |w n| * |x n| := rfl

private lemma finsuppSolidSeminorm_isSolid (w : ℕ → ℝ) : (finsuppSolidSeminorm w).IsSolid := by
  rw [Seminorm.isSolid_iff]; intro x y hxy
  classical
  let S := x.support ∪ y.support
  rw [finsuppSolidSeminorm_apply, finsuppSolidSeminorm_apply,
    finsupp_weighted_sum_subset w x Finset.subset_union_left,
    finsupp_weighted_sum_subset w y Finset.subset_union_right]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hn : |x n| ≤ |y n| := hxy n
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

/-- On `ℕ →₀ ℝ` equipped with the Hausdorff locally solid vector topology generated by all weighted
`ℓ^1` seminorms `p_w(x) = ∑ |w_n| |x_n|` and `r = 0`, every linear subspace (hence every Riesz
subspace) `F` satisfies sequential `roughClosure` extraction, whereas topological `rc`-convergence
is not sequential. -/
theorem rough_subspace_seqClosure_not_imp_isSequentialConvergence :
    ∃ τ : TopologicalSpace (ℕ →₀ ℝ),
      @IsTopologicalAddGroup (ℕ →₀ ℝ) τ _ ∧ @ContinuousSMul ℝ (ℕ →₀ ℝ) _ _ τ ∧
        @IsLocallySolid (ℕ →₀ ℝ) _ _ τ ∧ @T2Space (ℕ →₀ ℝ) τ ∧
        (∀ F : Submodule ℝ (ℕ →₀ ℝ), ∀ x : ℕ →₀ ℝ,
          x ∈ roughClosure (@NetConvergence.ofTopologicalSpace.{0} (ℕ →₀ ℝ) τ) 0
              (F : Set (ℕ →₀ ℝ)) →
            ∃ u : ULift.{0} ℕ → ℕ →₀ ℝ, (∀ n, u n ∈ (F : Set (ℕ →₀ ℝ))) ∧
              RoughConverges (@NetConvergence.ofTopologicalSpace.{0} (ℕ →₀ ℝ) τ) 0 u x) ∧
        ¬ IsSequentialConvergence
          ((@NetConvergence.ofTopologicalSpace.{0} (ℕ →₀ ℝ) τ).rough (le_refl (0 : ℕ →₀ ℝ))) := by
  classical
  let B := finsuppSolidSeminorm.moduleFilterBasis
  let τ : TopologicalSpace (ℕ →₀ ℝ) := B.topology
  let _ : TopologicalSpace (ℕ →₀ ℝ) := τ
  have haddG : IsTopologicalAddGroup (ℕ →₀ ℝ) := B.toAddGroupFilterBasis.isTopologicalAddGroup
  have hsmulG : ContinuousSMul ℝ (ℕ →₀ ℝ) := B.continuousSMul
  have hp : WithSeminorms finsuppSolidSeminorm :=
    finsuppSolidSeminorm.withSeminorms_of_nhds B.toAddGroupFilterBasis.nhds_zero_eq
  have hLS : IsLocallySolid (ℕ →₀ ℝ) :=
    finsuppSolidSeminorm.isLocallySolid hp finsuppSolidSeminorm_isSolid
  have hT2 : T2Space (ℕ →₀ ℝ) := (WithSeminorms.t2Space_iff_separating hp).mpr fun x hx ↦ by
    obtain ⟨n, hn⟩ := Finsupp.ne_iff.mp hx
    refine ⟨fun k ↦ if k = n then 1 else 0, ?_⟩
    have hmem : n ∈ x.support := Finsupp.mem_support_iff.mpr hn
    have hpos : 0 < |(if n = n then (1 : ℝ) else 0)| * |x n| := by simp [abs_pos.mpr hn]
    have hle : |(if n = n then (1 : ℝ) else 0)| * |x n| ≤ finsuppSolidSeminorm
        (fun k ↦ if k = n then 1 else 0) x := by
      rw [finsuppSolidSeminorm_apply]
      exact Finset.single_le_sum (f := fun k ↦ |(if k = n then (1 : ℝ) else 0)| * |x k|)
        (fun k _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    linarith
  let c := NetConvergence.ofTopologicalSpace.{0} (ℕ →₀ ℝ)
  refine ⟨τ, haddG, hsmulG, hLS, hT2, fun F x hx ↦ ?_, fun hseq ↦ ?_⟩
  · have hxF : x ∈ F := by
      by_contra hxnot
      obtain ⟨f, hfx, hfF⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxnot inferInstance
      obtain ⟨A, _, _, _, u, huF, hux⟩ := mem_roughClosure_iff.mp hx
      have htend := roughConverges_topological_iff_posPart_tendsto.mp hux
      let w : ℕ → ℝ := fun n ↦ f (Finsupp.single n 1)
      have hpw := (hp.tendsto_nhds (fun α : A ↦ (|u α - x| - 0)⁺) 0).mp htend w |f x|
        (abs_pos.mpr hfx)
      obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp hpw
      have hpos_eq : (|u α₀ - x| - 0)⁺ - 0 = |u α₀ - x| := by
        rw [sub_zero, sub_zero, posPart_eq_self.mpr (abs_nonneg _)]
      have hlt : finsuppSolidSeminorm w |u α₀ - x| < |f x| := by
        simpa only [hpos_eq] using hα₀ α₀ le_rfl
      have hfu : f (u α₀) = 0 := by
        have hm : f (u α₀) ∈ Submodule.map f F := ⟨u α₀, huF α₀, rfl⟩
        rwa [hfF, Submodule.mem_bot] at hm
      have hfx_le : |f x| ≤ finsuppSolidSeminorm w |u α₀ - x| := by
        set d := u α₀ - x
        have hfd : |f d| = |f x| := by rw [map_sub, hfu, zero_sub, abs_neg]
        rw [← hfd, finsuppSolidSeminorm_apply]
        have hd_eq : d = ∑ n ∈ d.support, Finsupp.single n (d n) := d.sum_single.symm
        have hmap : f d = ∑ n ∈ d.support, d n * w n := by
          conv_lhs => rw [hd_eq]
          rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finsupp.smul_single_one n (d n), map_smul, smul_eq_mul]
        rw [hmap]
        have hsupp : d.support = |d|.support := by
          ext n
          rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
          change d n ≠ 0 ↔ |d n| ≠ 0
          exact abs_ne_zero.symm
        rw [hsupp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        have habs_apply : |d| n = |d n| := rfl
        rw [abs_mul, mul_comm, habs_apply, abs_abs]
      linarith
    exact ⟨fun _ ↦ x, fun _ ↦ hxF, roughConverges_iff.mpr
      ⟨fun _ ↦ 0, c.converges_const 0, fun _ ↦ by simp⟩⟩
  · let A := Finset (ℕ → ℝ) × ℕ
    let mOf : A → ℕ := fun p ↦ Nat.ceil ((2 * ((p.2 : ℝ) + 1)) * (∑ w ∈ p.1, |w 0|))
    let kOf : A → ℕ := fun p ↦ Nat.ceil ((2 * ((p.2 : ℝ) + 1)) * (∑ w ∈ p.1, |w (mOf p + 1)|))
    let net : A → ℕ →₀ ℝ := fun p ↦
      (1 / ((mOf p : ℝ) + 1)) • Finsupp.single 0 1 +
        (1 / ((kOf p : ℝ) + 1)) • Finsupp.single (mOf p + 1) 1
    have hnet_conv : RoughConverges c 0 net 0 := by
      refine roughConverges_topological_iff_posPart_tendsto.mpr ((hp.tendsto_nhds _ 0).mpr ?_)
      intro w ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.mpr ⟨({w}, N₀), fun p hp_ge ↦ ?_⟩
      have hw_mem : w ∈ p.1 := hp_ge.1 (Finset.mem_singleton_self w)
      have hN_le : (N₀ : ℝ) + 1 ≤ (p.2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hp_ge.2 1
      have hpos_eq : (|net p - 0| - 0)⁺ - 0 = net p := by
        have hnonneg : 0 ≤ net p := add_nonneg
          (smul_nonneg (by positivity) (Finsupp.single_nonneg.mpr zero_le_one))
          (smul_nonneg (by positivity) (Finsupp.single_nonneg.mpr zero_le_one))
        rw [sub_zero, sub_zero, sub_zero, abs_of_nonneg hnonneg, posPart_eq_self.mpr hnonneg]
      rw [hpos_eq]
      have hp_le : finsuppSolidSeminorm w (net p) ≤
          (1 / ((mOf p : ℝ) + 1)) * |w 0| + (1 / ((kOf p : ℝ) + 1)) * |w (mOf p + 1)| := by
        calc finsuppSolidSeminorm w (net p)
            ≤ finsuppSolidSeminorm w ((1 / ((mOf p : ℝ) + 1)) • Finsupp.single 0 1) +
                finsuppSolidSeminorm w ((1 / ((kOf p : ℝ) + 1)) • Finsupp.single (mOf p + 1) 1) :=
              map_add_le_add (finsuppSolidSeminorm w) _ _
          _ ≤ (1 / ((mOf p : ℝ) + 1)) * |w 0| + (1 / ((kOf p : ℝ) + 1)) * |w (mOf p + 1)| := by
              rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (by positivity), abs_of_pos (by positivity)]
              have hs1 : finsuppSolidSeminorm w (Finsupp.single 0 1) ≤ |w 0| := by
                change (∑ n ∈ (Finsupp.single 0 (1 : ℝ)).support, _) ≤ |w 0|
                rw [finsupp_weighted_sum_subset w _ Finsupp.support_single_subset]; simp
              have hs2 : finsuppSolidSeminorm w (Finsupp.single (mOf p + 1) 1) ≤
                  |w (mOf p + 1)| := by
                change (∑ n ∈ (Finsupp.single (mOf p + 1) (1 : ℝ)).support, _) ≤ |w (mOf p + 1)|
                rw [finsupp_weighted_sum_subset w _ Finsupp.support_single_subset]; simp
              gcongr
      have hW0 : |w 0| ≤ ∑ u ∈ p.1, |u 0| :=
        Finset.single_le_sum (f := fun u : ℕ → ℝ ↦ |u 0|) (fun _ _ ↦ abs_nonneg _) hw_mem
      have hW1 : |w (mOf p + 1)| ≤ ∑ u ∈ p.1, |u (mOf p + 1)| :=
        Finset.single_le_sum (f := fun u : ℕ → ℝ ↦ |u (mOf p + 1)|) (fun _ _ ↦ abs_nonneg _) hw_mem
      have hm_bd : (1 / ((mOf p : ℝ) + 1)) * |w 0| < 1 / (2 * ((p.2 : ℝ) + 1)) := by
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hceil := Nat.le_ceil ((2 * ((p.2 : ℝ) + 1)) * (∑ u ∈ p.1, |u 0|))
        have h1 : 2 * ((p.2 : ℝ) + 1) * |w 0| ≤ mOf p :=
          (mul_le_mul_of_nonneg_left hW0 (by positivity)).trans hceil
        linarith [abs_nonneg (w 0)]
      have hk_bd : (1 / ((kOf p : ℝ) + 1)) * |w (mOf p + 1)| < 1 / (2 * ((p.2 : ℝ) + 1)) := by
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hceil := Nat.le_ceil ((2 * ((p.2 : ℝ) + 1)) * (∑ u ∈ p.1, |u (mOf p + 1)|))
        have h1 : 2 * ((p.2 : ℝ) + 1) * |w (mOf p + 1)| ≤ kOf p :=
          (mul_le_mul_of_nonneg_left hW1 (by positivity)).trans hceil
        linarith [abs_nonneg (w (mOf p + 1))]
      have hN_inv : 1 / ((p.2 : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hN_le
      have hhalf : 1 / (2 * ((p.2 : ℝ) + 1)) + 1 / (2 * ((p.2 : ℝ) + 1)) = 1 / ((p.2 : ℝ) + 1) := by
        field_simp; ring
      linarith
    have hsrc := ((isSequentialConvergence_iff.mp hseq) net 0).mpr
      ((NetConvergence.rough_converges_iff (le_refl (0 : ℕ →₀ ℝ))).mpr hnet_conv)
    obtain ⟨ψ, hψ⟩ := (sConverges_iff.mp hsrc) net id (isSubnet_id net)
    have hup : Tendsto (ULift.up : ℕ → ULift.{0} ℕ) atTop atTop :=
      Filter.tendsto_atTop.mpr fun ⟨k⟩ ↦ Filter.eventually_atTop.mpr ⟨k, fun _ hn ↦ hn⟩
    have hψ_tend : Tendsto (fun n : ℕ ↦ (|net (ψ ⟨n⟩) - 0| - 0)⁺) atTop (𝓝 0) :=
      (roughConverges_topological_iff_posPart_tendsto.mp
        ((NetConvergence.rough_converges_iff (le_refl (0 : ℕ →₀ ℝ))).mp hψ)).comp hup
    have hnet_eq : ∀ n : ℕ, (|net (ψ ⟨n⟩) - 0| - 0)⁺ - 0 = net (ψ ⟨n⟩) := fun n ↦ by
      have hnonneg : 0 ≤ net (ψ ⟨n⟩) := add_nonneg
        (smul_nonneg (by positivity) (Finsupp.single_nonneg.mpr zero_le_one))
        (smul_nonneg (by positivity) (Finsupp.single_nonneg.mpr zero_le_one))
      rw [sub_zero, sub_zero, sub_zero, abs_of_nonneg hnonneg, posPart_eq_self.mpr hnonneg]
    have hm_unbdd : ∀ M : ℕ, ∃ n : ℕ, M < mOf (ψ ⟨n⟩) := fun M ↦ by
      let w₀ : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
        ((hp.tendsto_nhds _ 0).mp hψ_tend w₀ (1 / ((M : ℝ) + 1)) (by positivity))
      refine ⟨n₀, ?_⟩
      have hlt := hn₀ n₀ le_rfl
      rw [hnet_eq n₀] at hlt
      have h0val : net (ψ ⟨n₀⟩) 0 = 1 / ((mOf (ψ ⟨n₀⟩) : ℝ) + 1) := by
        simp [net]
      have hge : 1 / ((mOf (ψ ⟨n₀⟩) : ℝ) + 1) ≤ finsuppSolidSeminorm w₀ (net (ψ ⟨n₀⟩)) := by
        rw [finsuppSolidSeminorm_apply]
        have hmem : 0 ∈ (net (ψ ⟨n₀⟩)).support := by
          rw [Finsupp.mem_support_iff, h0val]; positivity
        have hs := Finset.single_le_sum (f := fun i ↦ |w₀ i| * |net (ψ ⟨n₀⟩) i|)
          (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
        have hterm : |w₀ 0| * |net (ψ ⟨n₀⟩) 0| = 1 / ((mOf (ψ ⟨n₀⟩) : ℝ) + 1) := by
          have hw0 : w₀ 0 = 1 := rfl
          rw [hw0, h0val, abs_one, one_mul, abs_of_pos (by positivity)]
        linarith
      have hdiv : 1 / ((mOf (ψ ⟨n₀⟩) : ℝ) + 1) < 1 / ((M : ℝ) + 1) := hge.trans_lt hlt
      have hreal : (M : ℝ) + 1 < (mOf (ψ ⟨n₀⟩) : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp hdiv
      exact_mod_cast (by linarith : (M : ℝ) < mOf (ψ ⟨n₀⟩))
    let wStar : ℕ → ℝ := fun j ↦
      if h : ∃ n : ℕ, mOf (ψ ⟨n⟩) + 1 = j then (kOf (ψ ⟨Nat.find h⟩) : ℝ) + 1 else 0
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((hp.tendsto_nhds _ 0).mp hψ_tend wStar 1 zero_lt_one)
    let M₁ : ℕ := (Finset.range (N₁ + 1)).sup fun n ↦ mOf (ψ ⟨n⟩)
    obtain ⟨n₁, hn₁⟩ := hm_unbdd M₁
    have hex : ∃ n : ℕ, mOf (ψ ⟨n⟩) + 1 = mOf (ψ ⟨n₁⟩) + 1 := ⟨n₁, rfl⟩
    set n' := Nat.find hex
    have hn'_eq : mOf (ψ ⟨n'⟩) + 1 = mOf (ψ ⟨n₁⟩) + 1 := Nat.find_spec hex
    have hn'_ge : N₁ ≤ n' := by
      by_contra! hlt'
      have hmem : n' ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt')
      have hle : mOf (ψ ⟨n'⟩) ≤ M₁ := Finset.le_sup (f := fun n ↦ mOf (ψ ⟨n⟩)) hmem
      omega
    have hlt1 := hN₁ n' hn'_ge
    rw [hnet_eq n'] at hlt1
    have hjval : net (ψ ⟨n'⟩) (mOf (ψ ⟨n'⟩) + 1) = 1 / ((kOf (ψ ⟨n'⟩) : ℝ) + 1) := by
      simp [net]
    have hwval : wStar (mOf (ψ ⟨n'⟩) + 1) = (kOf (ψ ⟨n'⟩) : ℝ) + 1 := by
      have hex' : ∃ n : ℕ, mOf (ψ ⟨n⟩) + 1 = mOf (ψ ⟨n'⟩) + 1 := ⟨n', rfl⟩
      have hfind_eq : Nat.find hex' = n' := by
        have h1 : Nat.find hex' ≤ n' := Nat.find_min' hex' rfl
        have h2 : n' ≤ Nat.find hex' :=
          Nat.find_min' hex ((Nat.find_spec hex').trans hn'_eq)
        omega
      simp only [wStar, hex', ↓reduceDIte, hfind_eq]
    have hge1 : 1 ≤ finsuppSolidSeminorm wStar (net (ψ ⟨n'⟩)) := by
      rw [finsuppSolidSeminorm_apply]
      have hmem : mOf (ψ ⟨n'⟩) + 1 ∈ (net (ψ ⟨n'⟩)).support := by
        rw [Finsupp.mem_support_iff, hjval]; positivity
      have hs := Finset.single_le_sum (f := fun i ↦ |wStar i| * |net (ψ ⟨n'⟩) i|)
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
      have hterm : |wStar (mOf (ψ ⟨n'⟩) + 1)| * |net (ψ ⟨n'⟩) (mOf (ψ ⟨n'⟩) + 1)| = 1 := by
        rw [hwval, hjval, abs_of_pos (by positivity), abs_of_pos (by positivity)]
        field_simp
      linarith
    linarith

/-! ### Lexicographic `ℝ ×ₗ ℝ` Example -/

/-- In the lexicographically ordered plane `ℝ ×ₗ ℝ` equipped with decreasing convergence
`VectorLattice.TendstoDown`, the sequence `(-n, n)` is not `rc`-convergent for any `r : ℝ ×ₗ ℝ`. -/
theorem lexReal_not_roughConverges (r : ℝ ×ₗ ℝ) :
    ¬ ∃ (x : ℝ ×ₗ ℝ) (y : ℕ → ℝ ×ₗ ℝ),
      VectorLattice.TendstoDown y 0 ∧ ∀ n : ℕ, |toLex (-(n : ℝ), (n : ℝ)) - x| ≤ y n + r := by
  rintro ⟨x, y, hy, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex (y 0)).1 + (ofLex r).1 - (ofLex x).1)
  have hy1_le : (ofLex (y n)).1 ≤ (ofLex (y 0)).1 :=
    (Prod.Lex.toLex_le_toLex.mp (hy.antitone (Nat.zero_le n))).elim le_of_lt fun h ↦ h.1.le
  have h1 : -(toLex (-(n : ℝ), (n : ℝ)) - x) ≤ y n + r := (neg_le_abs _).trans (hbound n)
  have hL : -(toLex (-(n : ℝ), (n : ℝ)) - x) =
      toLex ((n : ℝ) + (ofLex x).1, -(n : ℝ) + (ofLex x).2) := by
    have hx : x = toLex ((ofLex x).1, (ofLex x).2) := rfl
    nth_rw 1 [hx, ← toLex_sub, ← toLex_neg]; congr 1; ext <;> dsimp <;> ring
  have hR : y n + r = toLex ((ofLex (y n)).1 + (ofLex r).1, (ofLex (y n)).2 + (ofLex r).2) := rfl
  rw [hL, hR, Prod.Lex.toLex_le_toLex] at h1
  rcases h1 with hlt | ⟨heq, _⟩ <;> linarith

/-- In `ℝ ×ₗ ℝ`, `x n = (1/(n+1), 1/(n+1))` is antitone and `rc`-convergent to `(0, 0)` with
respect to `VectorLattice.TendstoDown` and `r = (1, 0)` (via `y n = (0, 2/(n+1))`), yet does not
converge decreasingly to `(0, 0)`. -/
theorem lexReal_roughConverges_not_tendstoDown :
    let x : ℕ → ℝ ×ₗ ℝ := fun n ↦ toLex (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1))
    (∃ y : ℕ → ℝ ×ₗ ℝ, VectorLattice.TendstoDown y 0 ∧ ∀ n : ℕ, |x n - 0| ≤ y n + toLex (1, 0)) ∧
      Antitone x ∧ ¬ VectorLattice.TendstoDown x 0 := by
  intro x
  refine ⟨⟨fun n ↦ toLex (0, 2 / ((n : ℝ) + 1)), ?_, ?_⟩, ?_, ?_⟩
  · rw [VectorLattice.tendstoDown_iff]
    refine ⟨fun m n hmn ↦ Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, by dsimp only; gcongr⟩), ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; rw [← toLex_zero]
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, by positivity⟩)
    · intro b hb
      have hb0 : toLex (ofLex b) ≤ toLex ((0 : ℝ), 2 / ((0 : ℝ) + 1)) := by
        simpa using hb ⟨0, rfl⟩
      rw [Prod.Lex.toLex_le_toLex] at hb0
      rw [← toLex_zero]; change toLex ((ofLex b).1, (ofLex b).2) ≤ toLex ((0 : ℝ), (0 : ℝ))
      rw [Prod.Lex.toLex_le_toLex]
      rcases hb0 with hb1_lt | ⟨hb1_eq, _⟩
      · exact Or.inl hb1_lt
      · refine Or.inr ⟨hb1_eq, ?_⟩; by_contra! hb2_pos
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / (ofLex b).2)
        have hbn : toLex ((ofLex b).1, (ofLex b).2) ≤ toLex (0, 2 / ((n : ℝ) + 1)) := hb ⟨n, rfl⟩
        rw [hb1_eq, Prod.Lex.toLex_le_toLex] at hbn
        rcases hbn with hlt | ⟨_, hle⟩
        · exact lt_irrefl _ hlt
        · have h1 : 2 < (ofLex b).2 * ((n : ℝ) + 1) := by
            have := (div_lt_iff₀ hb2_pos).mp hn; nlinarith
          linarith [(le_div_iff₀ (by positivity)).mp hle]
  · intro n
    have hpos : (0 : ℝ ×ₗ ℝ) ≤ x n := by
      rw [← toLex_zero]; exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by positivity))
    rw [sub_zero, abs_of_nonneg hpos, ← toLex_add]; dsimp only [x]; rw [Prod.Lex.toLex_le_toLex]
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · left; change 1 / ((n : ℝ) + 1) < 0 + 1; rw [zero_add, div_lt_one (by positivity)]
      linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hn0)]
  · intro m n hmn; dsimp only [x]; rw [Prod.Lex.toLex_le_toLex]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (one_div_lt_one_div_of_lt (by positivity)
        (by exact_mod_cast Nat.add_lt_add_right hlt 1))
  · intro htd
    have hle : toLex ((0 : ℝ), (1 : ℝ)) ≤ 0 :=
      htd.isGLB.2 fun _ ⟨n, h⟩ ↦ h ▸ Prod.Lex.toLex_le_toLex.mpr (Or.inl (by positivity))
    rw [← toLex_zero, Prod.Lex.toLex_le_toLex] at hle
    rcases hle with hlt | ⟨_, h1⟩
    · exact lt_irrefl _ hlt
    · norm_num at h1

/-! ### Uniqueness of `rc`-Limits and Order Closedness -/

/-- Predicate asserting that every net in `E` has at most one `rc`-limit. -/
def HasUniqueRoughLimits {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a b : E),
    RoughConverges c r x a → RoughConverges c r x b → a = b

lemma hasUniqueRoughLimits_def {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E) : HasUniqueRoughLimits c r =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a b : E),
        RoughConverges c r x a → RoughConverges c r x b → a = b) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma hasUniqueRoughLimits_iff {E : Type w} [AddCommGroup E] [Lattice E]
    {c : NetConvergence.{u} E} {r : E} : HasUniqueRoughLimits c r ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a b : E),
        RoughConverges c r x a → RoughConverges c r x b → a = b :=
  ⟨fun h ↦ h, fun h ↦ h⟩

section OrderedProperties

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- When `rc`-convergence is additive (`0 ≤ r`), `rc`-limits are unique for all nets if and only
if every constant net has a unique `rc`-limit. -/
theorem rough_unique_iff_const_unique {c : NetConvergence.{u} E} {r : E} (hr : 0 ≤ r)
    (hadd : IsAdditiveConvergence (NetConvergence.rough c hr)) :
    HasUniqueRoughLimits c r ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x₀ a b : E),
        RoughConverges c r (fun _ : A ↦ x₀) a → RoughConverges c r (fun _ : A ↦ x₀) b → a = b := by
  rw [hasUniqueRoughLimits_iff]
  refine ⟨fun h _ _ _ _ x₀ a b ha hb ↦ h _ a b ha hb, fun hconst A _ _ _ x a b ha hb ↦ ?_⟩
  have hdiag := hadd.sub_converges_same ((NetConvergence.rough_converges_iff hr).mpr ha)
    ((NetConvergence.rough_converges_iff hr).mpr hb)
  simp only [sub_self] at hdiag
  have h0 := (NetConvergence.rough_converges_iff hr).mp
    ((NetConvergence.rough c hr).converges_const (A := A) 0)
  exact sub_eq_zero.mp
    (hconst 0 0 (a - b) h0 ((NetConvergence.rough_converges_iff hr).mp hdiag)).symm

/-- When `rc`-convergence is additive (`0 ≤ r`), uniqueness of `rc`-limits, preservation of order
inequalities under `rc`-limits, and `rc`-closedness of `{x : E | 0 ≤ x}` are equivalent. -/
theorem rough_unique_tfae {c : NetConvergence.{u} E} {r : E} (hr : 0 ≤ r)
    (hadd : IsAdditiveConvergence (NetConvergence.rough c hr)) :
    List.TFAE [HasUniqueRoughLimits c r,
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x z : A → E) (a b : E),
        RoughConverges c r x a → RoughConverges c r z b → (∀ α, z α ≤ x α) → b ≤ a,
      IsCClosed (NetConvergence.rough c hr) {x : E | 0 ≤ x}] := by
  tfae_have 1 → 2 := by
    intro huniq A _ _ _ x z a b hx hz hle
    have hsub' := hadd.sub_converges_same ((NetConvergence.rough_converges_iff hr).mpr hz)
      ((NetConvergence.rough_converges_iff hr).mpr hx)
    have hsum' := hadd.add_converges_same hsub'
      ((isLatticeConvergence_iff.mp (isLatticeConvergence_rough c hr)) hsub')
    have hzero : (fun α : A ↦ (z α - x α) + |z α - x α|) = fun _ ↦ 0 :=
      funext fun α ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (hle α)), add_neg_cancel]
    rw [hzero] at hsum'
    have h0 := (NetConvergence.rough_converges_iff hr).mp
      ((NetConvergence.rough c hr).converges_const (A := A) 0)
    have heq : 0 = (b - a) + |b - a| := (hasUniqueRoughLimits_iff.mp huniq) _ 0 _ h0
      ((NetConvergence.rough_converges_iff hr).mp hsum')
    have htwo : (b - a)⁺ + (b - a)⁺ = 0 := by
      rw [← two_nsmul, ← abs_add_eq_two_nsmul_posPart, add_comm, ← heq]
    exact sub_nonpos.mp ((le_posPart (b - a)).trans
      ((le_add_of_nonneg_right (posPart_nonneg _)).trans_eq htwo))
  tfae_have 2 → 3 := by
    intro hord; rw [isCClosed_iff]; intro A _ _ _ x a hx hxa
    exact hord x (fun _ ↦ 0) a 0 ((NetConvergence.rough_converges_iff hr).mp hxa)
      ((NetConvergence.rough_converges_iff hr).mp ((NetConvergence.rough c hr).converges_const 0))
      hx
  tfae_have 3 → 2 := by
    intro hclosed A _ _ _ x z a b hx hz hle
    exact sub_nonneg.mp ((isCClosed_iff.mp hclosed) (fun α ↦ x α - z α) (a - b)
      (fun α ↦ sub_nonneg.mpr (hle α)) (hadd.sub_converges_same
        ((NetConvergence.rough_converges_iff hr).mpr hx)
        ((NetConvergence.rough_converges_iff hr).mpr hz)))
  tfae_have 2 → 1 := by
    intro hord; rw [hasUniqueRoughLimits_iff]; intro A _ _ _ x a b ha hb
    exact le_antisymm (hord x x b a hb ha fun _ ↦ le_rfl) (hord x x a b ha hb fun _ ↦ le_rfl)
  tfae_finish

end OrderedProperties

end Papers.arxiv_2508_11320
