module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman G. Aksoy, Qidi Peng, "On a theorem
   of Nikol'skii", arXiv:2509.16344, https://arxiv.org/abs/2509.16344. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Analysis.Normed.JamesReflexivity
public import Papers.arxiv_2509_16344.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James

/-!
# Hirschfeld's Theorem, Nikol'skii's Theorem, and Property `(B)` Reflexivity

This module formalizes the reflexivity characterizations in Aksoy and Peng,
*"On a theorem of Nikol'skii"*, proved strictly under standard Lean axioms:

* Hirschfeld's characterization of Banach space reflexivity via Property `(E)`
  (`hirschfeld_theorem`) together with reflexive and non-reflexive witnesses
  (`hasPropertyE_euclideanSpace`, `not_hasPropertyE_zeroAtInfty_nat`).
* Nikol'skii's characterization of reflexivity via Property `(B_f)` (`nikolskii_theorem`) and
  its positive-index variant (`nikolskii_theorem_from_one`).
* Reflexivity implications from Property `(B)` (`surjective_of_hasPropertyB`), dense-union
  Property `(B)` in separable Banach spaces (`surjective_of_hasPropertyBDense`), and the
  two-subspace unit-distance property (`forall_isNormAttaining_of_hasPropertyBPair`,
  `surjective_of_hasPropertyBPair`).
* Obstruction showing that no strictly increasing chain of subspaces can have a continuous
  linear functional's kernel as its first positive term (`no_strictMono_chain_with_ker`).
-/

public section

namespace Papers.arxiv_2509_16344

open scoped ZeroAtInfty

section Hirschfeld

/-- **Hirschfeld's theorem**: a real or complex Banach space `X` has Property `(E)` (every closed
linear subspace is proximinal) if and only if `X` is reflexive. -/
theorem hirschfeld_theorem {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    HasPropertyE 𝕜 X ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  rw [hasPropertyE_iff]
  exact NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal

/-- Non-vacuity witness: `EuclideanSpace ℝ (Fin 2)` satisfies Property `(E)`. -/
theorem hasPropertyE_euclideanSpace :
    HasPropertyE ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (hasPropertyE_iff ℝ _).mpr NormedSpace.forall_isClosed_isProximinal_euclideanSpace

/-- Non-reflexive witness: `C₀(ℕ, ℝ)` fails Property `(E)`. -/
theorem not_hasPropertyE_zeroAtInfty_nat :
    ¬ HasPropertyE ℝ C₀(ℕ, ℝ) := fun h ↦
  NormedSpace.not_surjective_inclusionInDoubleDual_zeroAtInfty_nat (hirschfeld_theorem.mp h)

end Hirschfeld

section NonReflexiveTools

/-- Adding a one-dimensional subspace to a closed subspace preserves closedness. -/
private theorem isClosed_sup_span_singleton {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} (hM : IsClosed (M : Set X)) (w : X) :
    IsClosed ((M ⊔ Submodule.span 𝕜 {w} : Submodule 𝕜 X) : Set X) := by
  by_cases hw : w ∈ M
  · have hsup : M ⊔ Submodule.span 𝕜 {w} = M :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    rw [hsup]
    exact hM
  · have hw_not_cl : w ∉ closure (M : Set X) := by
      rwa [hM.closure_eq]
    have hd : 0 < Metric.infDist w (M : Set X) :=
      (infDist_submodule_pos_iff w M).mpr hw_not_cl
    obtain ⟨f, hfM, _, hfw⟩ := Submodule.exists_dual_eq_infDist M w
    have hfw_ne : f w ≠ 0 := by
      rw [hfw]
      exact RCLike.ofReal_ne_zero.mpr hd.ne'
    let ψ : StrongDual 𝕜 X := (f w)⁻¹ • f
    have hψM : ∀ y ∈ M, ψ y = 0 := fun y hy ↦ by
      simp [ψ, hfM y hy]
    have hψw : ψ w = 1 := by
      simp [ψ, inv_mul_cancel₀ hfw_ne]
    have hset : ((M ⊔ Submodule.span 𝕜 {w} : Submodule 𝕜 X) : Set X) =
        (fun u : X ↦ u - ψ u • w) ⁻¹' (M : Set X) := by
      ext u
      simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_sup,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨m, hm, _, ⟨c, rfl⟩, rfl⟩
        have hψu : ψ (m + c • w) = c := by
          simp [map_add, map_smul, hψM m hm, hψw]
        simpa [hψu] using hm
      · intro hu
        exact ⟨u - ψ u • w, hu, ψ u • w, ⟨ψ u, rfl⟩, sub_add_cancel u (ψ u • w)⟩
    rw [hset]
    exact hM.preimage (continuous_id.sub (ψ.continuous.smul continuous_const))

/-- Core Nikol'skii contradiction: if `y₀` has positive distance `ρ₀` to `Y₁` and admits no best
approximation in `Y₁`, then no `x ∈ Y₁ ⊔ span {y₀}` satisfies `‖x‖ = infDist x Y₁ = ρ₀`. -/
private theorem nikolskii_contradiction {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y₁ : Submodule 𝕜 X} {y₀ : X}
    (hy₀_pos : 0 < Metric.infDist y₀ (Y₁ : Set X))
    (hy₀_no : NormedSpace.metricProjSet (Y₁ : Set X) y₀ = ∅)
    {x : X} (hx_mem : x ∈ Y₁ ⊔ Submodule.span 𝕜 {y₀})
    (hx_norm : ‖x‖ = Metric.infDist y₀ (Y₁ : Set X))
    (hx_dist : Metric.infDist x (Y₁ : Set X) = Metric.infDist y₀ (Y₁ : Set X)) : False := by
  rw [Submodule.mem_sup] at hx_mem
  rcases hx_mem with ⟨y₁, hy₁, _, hy₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hy₂
  rcases hy₂ with ⟨c, rfl⟩
  have hdist_eq : Metric.infDist (y₁ + c • y₀) (Y₁ : Set X) =
      ‖c‖ * Metric.infDist y₀ (Y₁ : Set X) := by
    rw [add_comm y₁ (c • y₀), infDist_submodule_add_mem (c • y₀) hy₁, infDist_submodule_smul]
  have hmul : ‖c‖ * Metric.infDist y₀ (Y₁ : Set X) = 1 * Metric.infDist y₀ (Y₁ : Set X) := by
    rw [one_mul, ← hdist_eq, hx_dist]
  have hc_norm : ‖c‖ = 1 := mul_right_cancel₀ hy₀_pos.ne' hmul
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, norm_zero] at hc_norm
    norm_num at hc_norm
  let v : X := (-c⁻¹) • y₁
  have hv_mem : v ∈ Y₁ := Y₁.smul_mem (-c⁻¹) hy₁
  have hsub : y₀ - v = c⁻¹ • (y₁ + c • y₀) := by
    simp only [v, smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, neg_smul, sub_neg_eq_add,
      add_comm]
  have hnorm_sub : ‖y₀ - v‖ = Metric.infDist y₀ (Y₁ : Set X) := by
    rw [hsub, norm_smul, norm_inv, hc_norm, inv_one, one_mul, hx_norm]
  have hv_proj : v ∈ NormedSpace.metricProjSet (Y₁ : Set X) y₀ :=
    NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mpr ⟨hv_mem, hnorm_sub⟩
  rw [hy₀_no] at hv_proj
  exact hv_proj

/-- In a non-reflexive Banach space `X`, James's triangular sequence yields a closed non-reflexive
subspace `Y` of infinite codimension, a closed subspace `Y₁ ≤ Y` and `y₀ ∈ Y` with no best
approximation in `Y₁`, and a biorthogonal sequence `(u, g)` vanishing on `Y`. -/
private theorem exists_nonreflexive_subspace_and_biorthogonal {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    ∃ (Y Y₁ : Submodule 𝕜 X) (y₀ : X) (θ : ℝ) (u : ℕ → X) (g : ℕ → StrongDual 𝕜 X),
      IsClosed (Y : Set X) ∧ IsClosed (Y₁ : Set X) ∧ Y₁ ≤ Y ∧ y₀ ∈ Y ∧
      0 < Metric.infDist y₀ (Y₁ : Set X) ∧
      NormedSpace.metricProjSet (Y₁ : Set X) y₀ = ∅ ∧
      0 < θ ∧ (∀ k, ∀ y ∈ Y, g k y = 0) ∧
      (∀ k m, g k (u m) = if k = m then (θ : 𝕜) else 0) := by
  obtain ⟨θ, x, f, hθ, hx_norm, hf_norm, hdiag, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hX
  let Y₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun n : ℕ ↦ x (2 * n))
  let Y : Submodule 𝕜 X := Y₀.topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := Y₀.isClosed_topologicalClosure
  have : CompleteSpace Y := hY_closed.completeSpace_coe
  have hθ_ne : (θ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hθ.ne'
  let xY : ℕ → Y := fun n ↦
    ⟨x (2 * n), Submodule.le_topologicalClosure Y₀ (Submodule.subset_span ⟨n, rfl⟩)⟩
  let fY : ℕ → StrongDual 𝕜 Y := fun n ↦ (f (2 * n)).comp Y.subtypeL
  have hY_not_refl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y) := by
    refine TauCeti.not_surjective_inclusionInDoubleDual_of_exists_seq_dual_triangular hθ_ne
      (x := xY) (f := fY) ⟨1, fun n ↦ hx_norm (2 * n)⟩ ⟨1, fun n ↦ ?_⟩ ?_ ?_
    · calc
        ‖fY n‖ ≤ ‖f (2 * n)‖ * ‖Y.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hf_norm (2 * n)) Y.norm_subtypeL_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · intro i j hij
      exact hdiag (2 * i) (2 * j) (by omega)
    · intro i j hij
      exact hzero (2 * i) (2 * j) (by omega)
  have hY_not_E : ¬ HasPropertyE 𝕜 Y := fun hE ↦ hY_not_refl (hirschfeld_theorem.mp hE)
  rw [hasPropertyE_iff] at hY_not_E
  push Not at hY_not_E
  obtain ⟨M₁, hM₁_closed, hM₁_not_prox⟩ := hY_not_E
  rw [NormedSpace.isProximinal_def] at hM₁_not_prox
  push Not at hM₁_not_prox
  obtain ⟨u₀, hu₀_empty⟩ := hM₁_not_prox
  let Y₁ : Submodule 𝕜 X := M₁.map Y.subtype
  let y₀ : X := u₀.1
  have hY₁_set : (Y₁ : Set X) = Subtype.val '' (M₁ : Set Y) := rfl
  have hY₁_closed : IsClosed (Y₁ : Set X) := by
    rw [hY₁_set]
    exact hY_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hM₁_closed
  have hY₁_le : Y₁ ≤ Y := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hy₀_mem : y₀ ∈ Y := u₀.2
  have hy₀_no : NormedSpace.metricProjSet (Y₁ : Set X) y₀ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨0, Y₁.zero_mem⟩] at hv
    rcases hv with ⟨⟨v₀, hv₀M₁, rfl⟩, hv_min⟩
    have hv₀_proj : v₀ ∈ NormedSpace.metricProjSet (M₁ : Set Y) u₀ := by
      rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨0, M₁.zero_mem⟩]
      exact ⟨hv₀M₁, fun w₀ hw₀ ↦ hv_min w₀.1 ⟨w₀, hw₀, rfl⟩⟩
    rw [hu₀_empty] at hv₀_proj
    exact hv₀_proj
  have hy₀_pos : 0 < Metric.infDist y₀ (Y₁ : Set X) := by
    rw [infDist_submodule_pos_iff, hY₁_closed.closure_eq]
    intro hy₀Y₁
    have hself := NormedSpace.self_mem_metricProjSet (s := (Y₁ : Set X)) hy₀Y₁
    rw [hy₀_no] at hself
    exact hself
  let u : ℕ → X := fun m ↦ x (2 * m + 1)
  let g : ℕ → StrongDual 𝕜 X := fun k ↦ f (2 * k + 1) - f (2 * k + 2)
  have hg_Y : ∀ k, ∀ y ∈ Y, g k y = 0 := by
    intro k
    have hspan : Y₀ ≤ LinearMap.ker (g k).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      change f (2 * k + 1) (x (2 * n)) - f (2 * k + 2) (x (2 * n)) = 0
      by_cases hkn : k < n
      · rw [hdiag (2 * k + 1) (2 * n) (by omega), hdiag (2 * k + 2) (2 * n) (by omega), sub_self]
      · rw [hzero (2 * k + 1) (2 * n) (by omega), hzero (2 * k + 2) (2 * n) (by omega), sub_self]
    have hker : (Y : Set X) ⊆ (LinearMap.ker (g k).toLinearMap : Set X) := by
      rw [show (Y : Set X) = closure (Y₀ : Set X) from Y₀.topologicalClosure_coe]
      exact closure_minimal hspan (g k).isClosed_ker
    exact fun y hy ↦ hker hy
  have hg_u : ∀ k m, g k (u m) = if k = m then (θ : 𝕜) else 0 := by
    intro k m
    change f (2 * k + 1) (x (2 * m + 1)) - f (2 * k + 2) (x (2 * m + 1)) = _
    split_ifs with hkm
    · subst hkm
      rw [hdiag (2 * k + 1) (2 * k + 1) le_rfl,
        hzero (2 * k + 2) (2 * k + 1) (by omega), sub_zero]
    · rcases lt_or_gt_of_ne hkm with hlt | hgt
      · rw [hdiag (2 * k + 1) (2 * m + 1) (by omega),
          hdiag (2 * k + 2) (2 * m + 1) (by omega), sub_self]
      · rw [hzero (2 * k + 1) (2 * m + 1) (by omega),
          hzero (2 * k + 2) (2 * m + 1) (by omega), sub_self]
  exact ⟨Y, Y₁, y₀, θ, u, g, hY_closed, hY₁_closed, hY₁_le, hy₀_mem, hy₀_pos, hy₀_no, hθ, hg_Y,
    hg_u⟩

/-- Inductive extension of a subspace `Y₂` by a sequence of vectors `u`. -/
private def extChain {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y₂ : Submodule 𝕜 X) (u : ℕ → X) : ℕ → Submodule 𝕜 X
  | 0 => Y₂
  | n + 1 => extChain Y₂ u n ⊔ Submodule.span 𝕜 {u n}

private theorem isClosed_extChain {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y₂ : Submodule 𝕜 X} (hY₂ : IsClosed (Y₂ : Set X)) (u : ℕ → X) (n : ℕ) :
    IsClosed (extChain Y₂ u n : Set X) := by
  induction n with
  | zero => exact hY₂
  | succ n ih => exact isClosed_sup_span_singleton ih (u n)

private theorem dual_eq_zero_on_extChain {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y₂ : Submodule 𝕜 X} {θ : ℝ} {u : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0)
    (hgu : ∀ k m, g k (u m) = if k = m then (θ : 𝕜) else 0) :
    ∀ n k, n ≤ k → ∀ z ∈ extChain Y₂ u n, g k z = 0 := by
  intro n
  induction n with
  | zero =>
    intro k _ z hz
    exact hgY₂ k z hz
  | succ n ih =>
    intro k hnk z hz
    rw [extChain, Submodule.mem_sup] at hz
    rcases hz with ⟨a, ha, _, hb, rfl⟩
    rw [Submodule.mem_span_singleton] at hb
    rcases hb with ⟨c, rfl⟩
    have hga : g k a = 0 := ih k (by omega) a ha
    have hgu_n : g k (u n) = 0 := by
      rw [hgu k n, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp [map_add, map_smul, hga, hgu_n]

private theorem strictMono_extChain {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y₂ : Submodule 𝕜 X} {θ : ℝ} {u : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (hθ : 0 < θ) (hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0)
    (hgu : ∀ k m, g k (u m) = if k = m then (θ : 𝕜) else 0) :
    StrictMono (extChain Y₂ u) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hun : u n ∈ extChain Y₂ u n := by
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have h0 : g n (u n) = 0 := dual_eq_zero_on_extChain hgY₂ hgu n n le_rfl (u n) hun
  rw [hgu n n, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h0
  exact RCLike.ofReal_ne_zero.mpr hθ.ne' h0

/-- A closed subspace `Y₁` admitting a vector with no best approximation cannot be
finite-dimensional. -/
private theorem not_finiteDimensional_of_metricProjSet_empty {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y₁ : Submodule 𝕜 X} {y₀ : X}
    (hy₀_no : NormedSpace.metricProjSet (Y₁ : Set X) y₀ = ∅) :
    ¬ FiniteDimensional 𝕜 Y₁ := by
  intro hfin
  have hprox : NormedSpace.IsProximinal (Y₁ : Set X) :=
    Submodule.isProximinal_of_finiteDimensional Y₁
  obtain ⟨v, hv⟩ := (NormedSpace.isProximinal_def (Y₁ : Set X)).mp hprox y₀
  rw [hy₀_no] at hv
  exact hv

private theorem ne_bot_of_metricProjSet_empty {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y₁ : Submodule 𝕜 X} {y₀ : X}
    (hy₀_no : NormedSpace.metricProjSet (Y₁ : Set X) y₀ = ∅) :
    Y₁ ≠ ⊥ := by
  intro hbot
  apply not_finiteDimensional_of_metricProjSet_empty hy₀_no
  rw [hbot]
  infer_instance

private theorem lt_sup_span_singleton_of_infDist_pos {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y₁ : Submodule 𝕜 X} {y₀ : X}
    (hy₀_pos : 0 < Metric.infDist y₀ (Y₁ : Set X)) :
    Y₁ < Y₁ ⊔ Submodule.span 𝕜 {y₀} := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hy₀Y₁ : y₀ ∈ Y₁ := by
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have h0 : Metric.infDist y₀ (Y₁ : Set X) = 0 := Metric.infDist_zero_of_mem hy₀Y₁
  linarith

end NonReflexiveTools

section Nikolskii

/-- Necessity in Nikol'skii's theorem: a non-reflexive Banach space fails Property `(B_f)`. -/
theorem not_hasPropertyBf_of_not_surjective {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    ¬ HasPropertyBf 𝕜 X := by
  intro hBf
  obtain ⟨Y, Y₁, y₀, θ, u, g, _, hY₁_closed, hY₁_le, hy₀_mem, hy₀_pos, hy₀_no, hθ, hgY, hgu⟩ :=
    exists_nonreflexive_subspace_and_biorthogonal hX
  let Y₂ : Submodule 𝕜 X := Y₁ ⊔ Submodule.span 𝕜 {y₀}
  have hY₂_closed : IsClosed (Y₂ : Set X) := isClosed_sup_span_singleton hY₁_closed y₀
  have hY₂_le : Y₂ ≤ Y :=
    sup_le hY₁_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₀_mem))
  have hY₁_ne_bot : Y₁ ≠ ⊥ := ne_bot_of_metricProjSet_empty hy₀_no
  have hY₁_lt_Y₂ : Y₁ < Y₂ := lt_sup_span_singleton_of_infDist_pos hy₀_pos
  have hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0 := fun k y hy ↦ hgY k y (hY₂_le hy)
  let Z : ℕ → Submodule 𝕜 X := fun n ↦
    match n with
    | 0 => ⊥
    | 1 => Y₁
    | n + 2 => extChain Y₂ u n
  have hZ0 : Z 0 = ⊥ := rfl
  have hZ_closed : ∀ n, IsClosed (Z n : Set X) := fun n ↦ by
    match n with
    | 0 => exact isClosed_singleton
    | 1 => exact hY₁_closed
    | n + 2 => exact isClosed_extChain hY₂_closed u n
  have hZ_mono : StrictMono Z := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    match n with
    | 0 => exact bot_lt_iff_ne_bot.mpr hY₁_ne_bot
    | 1 => exact hY₁_lt_Y₂
    | n + 2 => exact strictMono_extChain hθ hgY₂ hgu (Nat.lt_succ_self n)
  let ρ₀ : ℝ := Metric.infDist y₀ (Y₁ : Set X)
  let e : Fin 2 → ℝ := fun _ ↦ ρ₀
  have he_anti : Antitone e := fun _ _ _ ↦ le_rfl
  have he_nonneg : 0 ≤ e ⟨1, Nat.lt_succ_self 1⟩ := hy₀_pos.le
  obtain ⟨x, hx_eq, hx_zero⟩ :=
    (hasPropertyBf_iff 𝕜 X).mp hBf Z hZ0 hZ_mono hZ_closed 1 e he_anti he_nonneg
  have hx_norm : ‖x‖ = ρ₀ := by
    have h0 := hx_eq ⟨0, by omega⟩
    simpa [Z, e, infDist_bot] using h0
  have hx_dist : Metric.infDist x (Y₁ : Set X) = ρ₀ := by
    have h1 := hx_eq ⟨1, by omega⟩
    simpa [Z, e] using h1
  have hx_mem : x ∈ Y₂ := by
    have h2 : Metric.infDist x (Y₂ : Set X) = 0 := hx_zero 2 (by omega)
    rw [infDist_submodule_eq_zero_iff, hY₂_closed.closure_eq] at h2
    exact h2
  exact nikolskii_contradiction hy₀_pos hy₀_no hx_mem hx_norm hx_dist

/-- Sufficiency in Nikol'skii's theorem: every reflexive space has Property `(B_f)`. -/
theorem hasPropertyBf_of_surjective {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    HasPropertyBf 𝕜 X := by
  rw [hasPropertyBf_iff]
  intro Y _ hY_mono hY_closed N e he_anti he_nonneg
  have hstep : ∀ m : ℕ, m ≤ N → ∃ x ∈ Y (N + 1),
      ∀ j : Fin (N + 1), N - m ≤ j.val → Metric.infDist x (Y j : Set X) = e j := by
    intro m
    induction m with
    | zero =>
      intro _
      have hlt : Y N < Y (N + 1) := hY_mono (Nat.lt_succ_self N)
      have hnotle : ¬ Y (N + 1) ≤ Y N := not_le_of_gt hlt
      rcases IsConcreteLE.not_le_iff_exists.mp hnotle with ⟨v, hv_mem, hv_not⟩
      have hv_not_cl : v ∉ closure (Y N : Set X) := by
        rwa [(hY_closed N).closure_eq]
      have hv_pos : 0 < Metric.infDist v (Y N : Set X) :=
        (infDist_submodule_pos_iff v (Y N)).mpr hv_not_cl
      let c : ℝ := e ⟨N, Nat.lt_succ_self N⟩ / Metric.infDist v (Y N : Set X)
      have hc_nonneg : 0 ≤ c := div_nonneg he_nonneg hv_pos.le
      refine ⟨(c : 𝕜) • v, (Y (N + 1)).smul_mem (c : 𝕜) hv_mem, fun j hj ↦ ?_⟩
      have hj_lt : j.val < N + 1 := j.isLt
      simp only [Nat.sub_zero] at hj
      have hjN : j = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp only; omega)
      subst hjN
      rw [infDist_submodule_real_smul, abs_of_nonneg hc_nonneg]
      exact div_mul_cancel₀ _ hv_pos.ne'
    | succ m ih =>
      intro hm
      obtain ⟨x, hx_mem, hx_eq⟩ := ih (by omega)
      let k : ℕ := N - (m + 1)
      have hk1 : k + 1 = N - m := by omega
      have hprox : NormedSpace.IsProximinal (Y (k + 1) : Set X) :=
        Submodule.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual
          (Y (k + 1)) (hY_closed (k + 1)) hX
      obtain ⟨y, hy_proj⟩ := (NormedSpace.isProximinal_def (Y (k + 1) : Set X)).mp hprox x
      rw [NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist] at hy_proj
      rcases hy_proj with ⟨hy_mem, hy_norm⟩
      have hx_k1 : Metric.infDist x (Y (k + 1) : Set X) = e ⟨k + 1, by omega⟩ :=
        hx_eq ⟨k + 1, by omega⟩ (by dsimp only; omega)
      have hle_ek : Metric.infDist (x - y) (Y k : Set X) ≤ e ⟨k, by omega⟩ := by
        calc
          Metric.infDist (x - y) (Y k : Set X) ≤ ‖x - y‖ := infDist_submodule_le_norm (x - y) (Y k)
          _ = e ⟨k + 1, by omega⟩ := by rw [hy_norm, hx_k1]
          _ ≤ e ⟨k, by omega⟩ := he_anti (show (⟨k, by omega⟩ : Fin (N + 1)) ≤ ⟨k + 1, by omega⟩
            from Nat.le_succ k)
      have hlt : Y k < Y (k + 1) := hY_mono (Nat.lt_succ_self k)
      have hnotle : ¬ Y (k + 1) ≤ Y k := not_le_of_gt hlt
      rcases IsConcreteLE.not_le_iff_exists.mp hnotle with ⟨v, hv_mem, hv_not⟩
      have hv_not_cl : v ∉ closure (Y k : Set X) := by
        rwa [(hY_closed k).closure_eq]
      obtain ⟨t, _, ht_eq⟩ := exists_infDist_add_smul_eq (x - y) hv_not_cl hle_ek
      let w : X := -y + (t : 𝕜) • v
      have hw_mem : w ∈ Y (k + 1) :=
        (Y (k + 1)).add_mem ((Y (k + 1)).neg_mem hy_mem) ((Y (k + 1)).smul_mem (t : 𝕜) hv_mem)
      have hx'_eq : (x - y) + (t : 𝕜) • v = x + w := by
        simp only [w]
        abel
      refine ⟨(x - y) + (t : 𝕜) • v, ?_, fun j hj ↦ ?_⟩
      · rw [hx'_eq]
        exact (Y (N + 1)).add_mem hx_mem (hY_mono.monotone (show k + 1 ≤ N + 1 by omega) hw_mem)
      · by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
          rw [hj_eq]
          exact ht_eq
        · have hkj : k + 1 ≤ j.val := by omega
          have hw_j : w ∈ Y j.val := hY_mono.monotone hkj hw_mem
          rw [hx'_eq, infDist_submodule_add_mem x hw_j]
          exact hx_eq j (by omega)
  obtain ⟨x, hx_mem, hx_eq⟩ := hstep N le_rfl
  refine ⟨x, fun k ↦ hx_eq k (by omega), fun n hn ↦ ?_⟩
  have hxn : x ∈ Y n := hY_mono.monotone (show N + 1 ≤ n by omega) hx_mem
  exact Metric.infDist_zero_of_mem hxn

/-- **Nikol'skii's theorem (1963)**: a real or complex Banach space `X` has Property `(B_f)` if
and only if `X` is reflexive. -/
theorem nikolskii_theorem {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    HasPropertyBf 𝕜 X ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
  ⟨fun h ↦ by_contra fun hnot ↦ not_hasPropertyBf_of_not_surjective hnot h,
    hasPropertyBf_of_surjective⟩

/-- Positive-index variant of Nikol'skii's theorem: `HasPropertyBfFromOne 𝕜 X` also characterizes
reflexivity of a Banach space `X`. -/
theorem nikolskii_theorem_from_one {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] :
    HasPropertyBfFromOne 𝕜 X ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  constructor
  · intro hBf1
    by_contra hnot
    obtain ⟨Y, Y₁, y₀, θ, u, g, _, hY₁_closed, hY₁_le, hy₀_mem, hy₀_pos, hy₀_no, hθ, hgY, hgu⟩ :=
      exists_nonreflexive_subspace_and_biorthogonal hnot
    let Y₂ : Submodule 𝕜 X := Y₁ ⊔ Submodule.span 𝕜 {y₀}
    have hY₂_closed : IsClosed (Y₂ : Set X) := isClosed_sup_span_singleton hY₁_closed y₀
    have hY₂_le : Y₂ ≤ Y :=
      sup_le hY₁_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₀_mem))
    have hY₁_ne_bot : Y₁ ≠ ⊥ := ne_bot_of_metricProjSet_empty hy₀_no
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY₁_ne_bot
    let V₁ : Submodule 𝕜 X := Submodule.span 𝕜 {v₁}
    have hV₁_fin : FiniteDimensional 𝕜 V₁ :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton v₁)
    have hV₁_closed : IsClosed (V₁ : Set X) := by
      have hbot : (⊥ : Submodule 𝕜 X) ⊔ V₁ = V₁ := bot_sup_eq V₁
      rw [← hbot]
      exact isClosed_sup_span_singleton isClosed_singleton v₁
    have hbot_lt_V₁ : (⊥ : Submodule 𝕜 X) < V₁ := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      have hv₁_in : v₁ ∈ (⊥ : Submodule 𝕜 X) := by
        rw [← hbot]
        exact Submodule.subset_span (Set.mem_singleton v₁)
      exact hv₁_ne hv₁_in
    have hV₁_le_Y₁ : V₁ ≤ Y₁ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem)
    have hV₁_lt_Y₁ : V₁ < Y₁ := by
      refine lt_of_le_of_ne hV₁_le_Y₁ ?_
      intro heq
      apply not_finiteDimensional_of_metricProjSet_empty hy₀_no
      rw [← heq]
      exact hV₁_fin
    have hY₁_lt_Y₂ : Y₁ < Y₂ := lt_sup_span_singleton_of_infDist_pos hy₀_pos
    have hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0 := fun k y hy ↦ hgY k y (hY₂_le hy)
    let W : ℕ → Submodule 𝕜 X := fun n ↦
      match n with
      | 0 => ⊥
      | 1 => V₁
      | 2 => Y₁
      | n + 3 => extChain Y₂ u n
    have hW0 : W 0 = ⊥ := rfl
    have hW_closed : ∀ n, IsClosed (W n : Set X) := fun n ↦ by
      match n with
      | 0 => exact isClosed_singleton
      | 1 => exact hV₁_closed
      | 2 => exact hY₁_closed
      | n + 3 => exact isClosed_extChain hY₂_closed u n
    have hW_mono : StrictMono W := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      match n with
      | 0 => exact hbot_lt_V₁
      | 1 => exact hV₁_lt_Y₁
      | 2 => exact hY₁_lt_Y₂
      | n + 3 => exact strictMono_extChain hθ hgY₂ hgu (Nat.lt_succ_self n)
    let ρ₀ : ℝ := Metric.infDist y₀ (Y₁ : Set X)
    let e : Fin 3 → ℝ := fun _ ↦ ρ₀
    have he_anti : Antitone e := fun _ _ _ ↦ le_rfl
    have he_nonneg : 0 ≤ e ⟨2, Nat.lt_succ_self 2⟩ := hy₀_pos.le
    obtain ⟨z, hz_eq, hz_zero⟩ :=
      (hasPropertyBfFromOne_iff 𝕜 X).mp hBf1 W hW0 hW_mono hW_closed 2 e he_anti he_nonneg
    have hz_V₁ : Metric.infDist z (V₁ : Set X) = ρ₀ := by
      have h1 := hz_eq ⟨1, by omega⟩ Nat.zero_lt_one
      simpa [W, e] using h1
    have hz_Y₁ : Metric.infDist z (Y₁ : Set X) = ρ₀ := by
      have h2 := hz_eq ⟨2, by omega⟩ (by decide)
      simpa [W, e] using h2
    have hz_mem : z ∈ Y₂ := by
      have h3 : Metric.infDist z (Y₂ : Set X) = 0 := hz_zero 3 (by omega)
      rw [infDist_submodule_eq_zero_iff, hY₂_closed.closure_eq] at h3
      exact h3
    have hV₁_prox : NormedSpace.IsProximinal (V₁ : Set X) :=
      Submodule.isProximinal_of_finiteDimensional V₁
    obtain ⟨w₁, hw₁_proj⟩ := (NormedSpace.isProximinal_def (V₁ : Set X)).mp hV₁_prox z
    rw [NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist] at hw₁_proj
    rcases hw₁_proj with ⟨hw₁_V₁, hw₁_norm⟩
    have hw₁_Y₁ : w₁ ∈ Y₁ := hV₁_le_Y₁ hw₁_V₁
    have hz'_mem : z - w₁ ∈ Y₂ := Y₂.sub_mem hz_mem (Submodule.mem_sup_left hw₁_Y₁)
    have hz'_norm : ‖z - w₁‖ = ρ₀ := hw₁_norm.trans hz_V₁
    have hz'_dist : Metric.infDist (z - w₁) (Y₁ : Set X) = ρ₀ := by
      rw [infDist_submodule_sub_mem z hw₁_Y₁, hz_Y₁]
    exact nikolskii_contradiction hy₀_pos hy₀_no hz'_mem hz'_norm hz'_dist
  · intro hX
    have hBf := hasPropertyBf_of_surjective hX
    rw [hasPropertyBfFromOne_iff]
    intro Y hY0 hY_mono hY_closed N e he_anti he_nonneg
    obtain ⟨x, hx_eq, hx_zero⟩ :=
      (hasPropertyBf_iff 𝕜 X).mp hBf Y hY0 hY_mono hY_closed N e he_anti he_nonneg
    exact ⟨x, fun k _ ↦ hx_eq k, hx_zero⟩

end Nikolskii

section PropertyB

open PaperLib.ContinuousLinearMap (IsNormAttaining isNormAttaining_iff isNormAttaining_zero)

/-- Property `(B)` implies Nikol'skii's finite-step Property `(B_f)`. -/
theorem hasPropertyBf_of_hasPropertyB {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hB : HasPropertyB 𝕜 X) : HasPropertyBf 𝕜 X := by
  rw [hasPropertyBf_iff]
  intro Y _ hY_mono hY_closed N e he_anti he_nonneg
  let d : ℕ → ℝ := fun n ↦ if h : n < N + 1 then e ⟨n, h⟩ else 0
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ by
    dsimp only [d]
    split_ifs with hn
    · exact he_nonneg.trans (he_anti (show (⟨n, hn⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩
        by exact Nat.le_of_lt_succ hn))
    · exact le_rfl
  have hd_anti : Antitone d := by
    intro m n hmn
    dsimp only [d]
    split_ifs with hn hm hm
    · exact he_anti hmn
    · omega
    · exact he_nonneg.trans (he_anti (show (⟨m, hm⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩
        by exact Nat.le_of_lt_succ hm))
    · exact le_rfl
  have hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
    dsimp only [d]
    split_ifs with hlt
    · omega
    · rfl
  obtain ⟨x, hx⟩ := (hasPropertyB_iff 𝕜 X).mp hB Y hY_mono hY_closed d hd_anti hd_nonneg hd_tendsto
  refine ⟨x, fun k ↦ ?_, fun n hn ↦ ?_⟩
  · have hk := hx k.val
    dsimp only [d] at hk
    split_ifs at hk with hlt
    · exact hk
    · exact (hlt k.isLt).elim
  · have hn' := hx n
    dsimp only [d] at hn'
    split_ifs at hn' with hlt
    · omega
    · exact hn'

/-- Every Banach space with Property `(B)` is reflexive. -/
theorem surjective_of_hasPropertyB {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (hB : HasPropertyB 𝕜 X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
  nikolskii_theorem.mp (hasPropertyBf_of_hasPropertyB hB)

/-- Adding any finite-dimensional subspace to `Y₂` cannot exhaust `X` when a biorthogonal
sequence vanishes on `Y₂`. -/
private theorem sup_finiteDimensional_ne_top {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y₂ F : Submodule 𝕜 X} [FiniteDimensional 𝕜 F]
    {θ : ℝ} {u : ℕ → X} {g : ℕ → StrongDual 𝕜 X} (hθ : 0 < θ)
    (hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0)
    (hgu : ∀ k m, g k (u m) = if k = m then (θ : 𝕜) else 0) :
    Y₂ ⊔ F ≠ ⊤ := by
  intro htop
  let r : ℕ := Module.finrank 𝕜 F
  let T : X →ₗ[𝕜] (Fin (r + 1) → 𝕜) :=
    { toFun := fun z i ↦ g i.val z
      map_add' := fun z₁ z₂ ↦ by ext i; exact map_add (g i.val) z₁ z₂
      map_smul' := fun c z ↦ by ext i; exact map_smul (g i.val) c z }
  have hT_Y₂ : Submodule.map T Y₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨y, hy, rfl⟩
    ext i
    exact hgY₂ i.val y hy
  have hT_surj : Function.Surjective T := by
    intro v
    have hθ_ne : (θ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hθ.ne'
    refine ⟨∑ j : Fin (r + 1), ((θ : 𝕜)⁻¹ * v j) • u j.val, ?_⟩
    ext i
    change g i.val (∑ j : Fin (r + 1), ((θ : 𝕜)⁻¹ * v j) • u j.val) = v i
    rw [map_sum]
    have hterm : ∀ j : Fin (r + 1),
        g i.val (((θ : 𝕜)⁻¹ * v j) • u j.val) = if j = i then v i else 0 := fun j ↦ by
      rw [map_smul, smul_eq_mul, hgu i.val j.val]
      split_ifs with hij hji hji
      · rw [mul_comm ((θ : 𝕜)⁻¹), mul_assoc, inv_mul_cancel₀ hθ_ne, mul_one, hji]
      · exact (hji (Fin.ext hij.symm)).elim
      · exact (hij (congrArg Fin.val hji.symm)).elim
      · rw [mul_zero]
    simp [hterm]
  have hmap_top : Submodule.map T F = ⊤ := by
    have h1 : Submodule.map T (Y₂ ⊔ F) = ⊤ := by
      rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr hT_surj]
    rw [Submodule.map_sup, hT_Y₂, bot_sup_eq] at h1
    exact h1
  have hle : Module.finrank 𝕜 (Submodule.map T F) ≤ Module.finrank 𝕜 F :=
    Submodule.finrank_map_le T F
  rw [hmap_top, finrank_top, Module.finrank_fin_fun] at hle
  omega

/-- Exhaustive chain generated by greedily adjoining the first element of `w` outside the current
subspace. -/
private noncomputable def denseExtChain {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (Y₂ : Submodule 𝕜 X) (w : ℕ → X) : ℕ → Submodule 𝕜 X
  | 0 => Y₂
  | n + 1 =>
    denseExtChain Y₂ w n ⊔ Submodule.span 𝕜 {w (sInf {m : ℕ | w m ∉ denseExtChain Y₂ w n})}

/-- Every separable Banach space with dense-union Property `(B)` is reflexive. -/
theorem surjective_of_hasPropertyBDense {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hBD : HasPropertyBDense 𝕜 X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  by_contra hnot
  obtain ⟨Y, Y₁, y₀, θ, u, g, _, hY₁_closed, hY₁_le, hy₀_mem, hy₀_pos, hy₀_no, hθ, hgY, hgu⟩ :=
    exists_nonreflexive_subspace_and_biorthogonal hnot
  let Y₂ : Submodule 𝕜 X := Y₁ ⊔ Submodule.span 𝕜 {y₀}
  have hY₂_closed : IsClosed (Y₂ : Set X) := isClosed_sup_span_singleton hY₁_closed y₀
  have hY₂_le : Y₂ ≤ Y :=
    sup_le hY₁_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₀_mem))
  have hgY₂ : ∀ k, ∀ y ∈ Y₂, g k y = 0 := fun k y hy ↦ hgY k y (hY₂_le hy)
  have hY₁_ne_bot : Y₁ ≠ ⊥ := ne_bot_of_metricProjSet_empty hy₀_no
  have hY₁_lt_Y₂ : Y₁ < Y₂ := lt_sup_span_singleton_of_infDist_pos hy₀_pos
  obtain ⟨w, hw_dense⟩ := TopologicalSpace.exists_dense_seq X
  let E : ℕ → Submodule 𝕜 X := denseExtChain Y₂ w
  have hE_props : ∀ n, IsClosed (E n : Set X) ∧
      ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ E n = Y₂ ⊔ F := by
    intro n
    induction n with
    | zero =>
      exact ⟨hY₂_closed, ⊥, inferInstance, (sup_bot_eq Y₂).symm⟩
    | succ n ih =>
      rcases ih with ⟨hEn_closed, F, hF_fin, hEn_eq⟩
      let m₀ : ℕ := sInf {m : ℕ | w m ∉ E n}
      have hstep : E (n + 1) = E n ⊔ Submodule.span 𝕜 {w m₀} := rfl
      refine ⟨?_, F ⊔ Submodule.span 𝕜 {w m₀}, ?_, ?_⟩
      · rw [hstep]
        exact isClosed_sup_span_singleton hEn_closed (w m₀)
      · have hspan_fin : FiniteDimensional 𝕜 (Submodule.span 𝕜 {w m₀}) :=
          FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _)
        exact Submodule.finiteDimensional_sup F (Submodule.span 𝕜 {w m₀})
      · rw [hstep, hEn_eq, sup_assoc]
  have hE_closed : ∀ n, IsClosed (E n : Set X) := fun n ↦ (hE_props n).1
  have hE_ex : ∀ n, {m : ℕ | w m ∉ E n}.Nonempty := fun n ↦ by
    rcases hE_props n with ⟨hEn_closed, F, hF_fin, hEn_eq⟩
    have hEn_ne_top : E n ≠ ⊤ := hEn_eq ▸ sup_finiteDimensional_ne_top hθ hgY₂ hgu
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hEn_ne_top
    rw [Submodule.eq_top_iff']
    intro z
    have hsub : Set.range w ⊆ (E n : Set X) := by
      rintro _ ⟨m, rfl⟩
      by_contra hnotm
      have hm : m ∈ ({k : ℕ | w k ∉ E n} : Set ℕ) := hnotm
      rw [hempty] at hm
      exact hm
    have hcl : closure (Set.range w) ⊆ (E n : Set X) := closure_minimal hsub hEn_closed
    rw [hw_dense.closure_eq] at hcl
    exact hcl (Set.mem_univ z)
  have hE_mono : StrictMono E := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let m₀ : ℕ := sInf {m : ℕ | w m ∉ E n}
    have hm₀_not : w m₀ ∉ E n := Nat.sInf_mem (hE_ex n)
    refine lt_of_le_of_ne (show E n ≤ E n ⊔ Submodule.span 𝕜 {w m₀} from le_sup_left) ?_
    intro heq
    have hmem : w m₀ ∈ E (n + 1) :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    rw [← heq] at hmem
    exact hm₀_not hmem
  have hw_covered : ∀ m : ℕ, ∃ N : ℕ, ∀ j < m, w j ∈ E N := by
    intro m
    induction m with
    | zero => exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    | succ m ih =>
      rcases ih with ⟨N, hN⟩
      by_cases hwm : w m ∈ E N
      · refine ⟨N, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hN j hlt
        · exact hwm
      · have hsInf : sInf {k : ℕ | w k ∉ E N} = m := by
          refine le_antisymm (Nat.sInf_le hwm) ?_
          by_contra hlt
          push Not at hlt
          exact Nat.sInf_mem (hE_ex N) (hN _ hlt)
        refine ⟨N + 1, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hE_mono.monotone (Nat.le_succ N) (hN j hlt)
        · change w j ∈ E N ⊔ Submodule.span 𝕜 {w (sInf {k : ℕ | w k ∉ E N})}
          rw [hsInf]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  let D : ℕ → Submodule 𝕜 X := fun n ↦
    match n with
    | 0 => ⊥
    | 1 => Y₁
    | n + 2 => E n
  have hD_closed : ∀ n, IsClosed (D n : Set X) := fun n ↦ by
    match n with
    | 0 => exact isClosed_singleton
    | 1 => exact hY₁_closed
    | n + 2 => exact hE_closed n
  have hD_mono : StrictMono D := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    match n with
    | 0 => exact bot_lt_iff_ne_bot.mpr hY₁_ne_bot
    | 1 => exact hY₁_lt_Y₂
    | n + 2 => exact hE_mono (Nat.lt_succ_self n)
  have hD_dense : Dense (⋃ n : ℕ, (D n : Set X)) := by
    refine hw_dense.mono ?_
    rintro _ ⟨m, rfl⟩
    obtain ⟨N, hN⟩ := hw_covered (m + 1)
    exact Set.mem_iUnion.mpr ⟨N + 2, hN m (Nat.lt_succ_self m)⟩
  let ρ₀ : ℝ := Metric.infDist y₀ (Y₁ : Set X)
  let d : ℕ → ℝ := fun n ↦ if n ≤ 1 then ρ₀ else 0
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ by
    dsimp only [d]
    split_ifs
    · exact hy₀_pos.le
    · exact le_rfl
  have hd_anti : Antitone d := by
    intro m n hmn
    dsimp only [d]
    split_ifs <;> first | exact le_rfl | exact hy₀_pos.le | omega
  have hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    dsimp only [d]
    split_ifs with hle
    · omega
    · rfl
  obtain ⟨z, hz⟩ :=
    (hasPropertyBDense_iff 𝕜 X).mp hBD D hD_mono hD_closed hD_dense d hd_anti hd_nonneg hd_tendsto
  have hz_norm : ‖z‖ = ρ₀ := by
    simpa [D, d, infDist_bot] using hz 0
  have hz_dist : Metric.infDist z (Y₁ : Set X) = ρ₀ := by
    simpa [D, d] using hz 1
  have hz_mem : z ∈ Y₂ := by
    have h2 : Metric.infDist z (Y₂ : Set X) = 0 := by
      simpa [D, E, denseExtChain, d] using hz 2
    rw [infDist_submodule_eq_zero_iff, hY₂_closed.closure_eq] at h2
    exact h2
  exact nikolskii_contradiction hy₀_pos hy₀_no hz_mem hz_norm hz_dist

/-- If `X` satisfies the two-subspace unit-distance prescription property `HasPropertyBPair`,
then every continuous linear functional on `X` attains its operator norm. -/
theorem forall_isNormAttaining_of_hasPropertyBPair {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hBP : HasPropertyBPair 𝕜 X) (f : StrongDual 𝕜 X) :
    IsNormAttaining f := by
  by_cases hf : f = 0
  · subst hf
    exact isNormAttaining_zero
  · let Y : Submodule 𝕜 X := LinearMap.ker f.toLinearMap
    have hY_closed : IsClosed (Y : Set X) := f.isClosed_ker
    have hex : ∃ u : X, f u ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ContinuousLinearMap.ext h)
    obtain ⟨u, hfu⟩ := hex
    have hY_ne_top : Y ≠ ⊤ := by
      intro htop
      have huY : u ∈ Y := htop ▸ Submodule.mem_top
      exact hfu huY
    by_cases hY_bot : Y = ⊥
    · have hu_ne : u ≠ 0 := fun h0 ↦ hfu (by simp [h0])
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let x : X := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
      have hx_norm : ‖x‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_cancel₀ hu_pos.ne']
      have hfx_norm : ‖f x‖ = ‖f u‖ / ‖u‖ := by
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_eq_div]
      have hf_le : ‖f‖ ≤ ‖f x‖ := by
        refine f.opNorm_le_bound (norm_nonneg (f x)) fun z ↦ ?_
        have hker : z - (f z / f u) • u ∈ Y := by
          change f (z - (f z / f u) • u) = 0
          simp [map_sub, map_smul, div_mul_cancel₀ _ hfu]
        rw [hY_bot, Submodule.mem_bot, sub_eq_zero] at hker
        have hz_norm : ‖z‖ = (‖f z‖ / ‖f u‖) * ‖u‖ := by
          conv_lhs => rw [hker]
          rw [norm_smul, norm_div]
        have hfu_pos : 0 < ‖f u‖ := norm_pos_iff.mpr hfu
        rw [hfx_norm, hz_norm]
        have heq : ‖f u‖ / ‖u‖ * (‖f z‖ / ‖f u‖ * ‖u‖) = ‖f z‖ := by
          field_simp [hu_pos.ne', hfu_pos.ne']
        exact heq.symm.le
      have hfx_eq : ‖f x‖ = ‖f‖ :=
        le_antisymm (by simpa [hx_norm] using f.le_opNorm x) hf_le
      exact (isNormAttaining_iff f).mpr ⟨x, hx_norm.le, hfx_eq⟩
    · obtain ⟨x, hx_norm, hx_dist⟩ :=
        (hasPropertyBPair_iff 𝕜 X).mp hBP Y hY_closed hY_bot hY_ne_top
      have hdiv : ‖f x‖ / ‖f‖ = 1 := by
        rw [← StrongDual.infDist_ker_eq_norm_div f hf x, hx_dist]
      have hf_norm_ne : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hfx_eq : ‖f x‖ = ‖f‖ := by
        rwa [div_eq_one_iff_eq hf_norm_ne] at hdiv
      exact (isNormAttaining_iff f).mpr ⟨x, hx_norm.le, hfx_eq⟩

/-- Every separable Banach space satisfying `HasPropertyBPair` is reflexive, via James's
separable reflexivity theorem. -/
theorem surjective_of_hasPropertyBPair {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hBP : HasPropertyBPair 𝕜 X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
  NormedSpace.surjective_inclusionInDoubleDual_of_forall_isNormAttaining_of_separableSpace
    (forall_isNormAttaining_of_hasPropertyBPair hBP)

/-- Obstruction showing that `ker f` cannot appear as the second term `Y 1` of a strictly
increasing infinite chain of subspaces: a closed hyperplane has codimension `1`, so any strictly
larger subspace equals `⊤` and leaves no room for `Y 3`. -/
theorem no_strictMono_chain_with_ker {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (f : StrongDual 𝕜 X) (Y : ℕ → Submodule 𝕜 X) :
    ¬ (StrictMono Y ∧ Y 1 = LinearMap.ker f.toLinearMap) := by
  rintro ⟨hmono, hker⟩
  have h12 : Y 1 < Y 2 := hmono (by omega : 1 < 2)
  have hnotle : ¬ Y 2 ≤ Y 1 := not_le_of_gt h12
  rcases IsConcreteLE.not_le_iff_exists.mp hnotle with ⟨u, hu2, hu1⟩
  have hfu : f u ≠ 0 := by
    intro h0
    apply hu1
    rw [hker]
    exact h0
  have hY2_top : Y 2 = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    have hsub_mem : z - (f z / f u) • u ∈ Y 1 := by
      rw [hker]
      change f (z - (f z / f u) • u) = 0
      simp [map_sub, map_smul, div_mul_cancel₀ _ hfu]
    have hsub2 : z - (f z / f u) • u ∈ Y 2 := h12.le hsub_mem
    have hadd := (Y 2).add_mem hsub2 ((Y 2).smul_mem (f z / f u) hu2)
    simpa [sub_add_cancel] using hadd
  have h23 : Y 2 < Y 3 := hmono (by omega : 2 < 3)
  rw [hY2_top] at h23
  exact not_lt_of_ge le_top h23

end PropertyB

section BorodinCounterexamples

/-- Counterexample in the non-reflexive Banach space `C₀(ℕ, ℝ)` showing that Borodin's
sequence-condition lethargy theorem fails without strict decrease on positive prefix terms:
there exist a strictly increasing sequence of closed subspaces `Y`, a nonnegative antitone null
sequence `d`, and an index `n₀ > 0` satisfying `SatisfiesBorodinCondition d n₀` such that no
`x : C₀(ℕ, ℝ)` realizes `Metric.infDist x (Y n) = d n` for all `n`. -/
theorem borodin_theorem_one_counterexample_non_strict :
    ∃ (Y : ℕ → Submodule ℝ C₀(ℕ, ℝ)) (d : ℕ → ℝ) (n₀ : ℕ),
      0 < n₀ ∧ StrictMono Y ∧ (∀ n, IsClosed (Y n : Set C₀(ℕ, ℝ))) ∧
      (∀ n, 0 ≤ d n) ∧ Antitone d ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
      SatisfiesBorodinCondition d n₀ ∧
      ¬ ∃ x : C₀(ℕ, ℝ), ∀ n : ℕ, Metric.infDist x (Y n : Set C₀(ℕ, ℝ)) = d n := by
  have hnot : ¬ HasPropertyBf ℝ C₀(ℕ, ℝ) :=
    not_hasPropertyBf_of_not_surjective
      NormedSpace.not_surjective_inclusionInDoubleDual_zeroAtInfty_nat
  rw [hasPropertyBf_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨Y, _, hY_mono, hY_closed, N, e, he_anti, he_nonneg, hno⟩
  let d : ℕ → ℝ := fun n ↦ if h : n < N + 1 then e ⟨n, h⟩ else 0
  refine ⟨Y, d, N + 1, Nat.succ_pos N, hY_mono, hY_closed, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [d]
    split_ifs with h
    · exact le_trans he_nonneg (he_anti (show (⟨n, h⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩
        from Nat.lt_succ_iff.mp h))
    · exact le_rfl
  · intro a b hab
    dsimp only [d]
    split_ifs with hb ha ha
    · exact he_anti hab
    · omega
    · exact le_trans he_nonneg (he_anti (show (⟨a, ha⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩
        from Nat.lt_succ_iff.mp ha))
    · exact le_rfl
  · refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
    dsimp only [d]
    split_ifs with h
    · omega
    · rfl
  · rw [satisfiesBorodinCondition_iff]
    refine ⟨summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ ?_,
      fun n hn hpos ↦ ?_⟩
    · dsimp only [d]
      split_ifs with h
      · exact False.elim (hn (Finset.mem_range.mpr h))
      · rfl
    · dsimp only [d] at hpos
      split_ifs at hpos with h
      · omega
      · exact False.elim (lt_irrefl (0 : ℝ) hpos)
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn, hne⟩ := hno x fun k ↦ by
      have hk := hx k.val
      dsimp only [d] at hk
      rwa [dite_eq_left k.isLt] at hk
    have hxn := hx n
    dsimp only [d] at hxn
    rw [dite_eq_right (by omega)] at hxn
    exact hne hxn

/-- Concrete counterexample in `C₀(ℕ, ℝ)` showing that Borodin's sequence-condition lethargy
theorem fails without antitonicity of the prescribed distances on the prefix `n < n₀`:
there exist a strictly increasing sequence of closed subspaces `Y` and a nonnegative null sequence
`d` satisfying `SatisfiesBorodinCondition d 2` with `d 0 < d 1` that cannot be realized. -/
theorem borodin_theorem_one_counterexample_nonmonotone_witness :
    ∃ (Y : ℕ → Submodule ℝ C₀(ℕ, ℝ)) (d : ℕ → ℝ) (n₀ : ℕ),
      0 < n₀ ∧ d 0 < d 1 ∧ StrictMono Y ∧ (∀ n, IsClosed (Y n : Set C₀(ℕ, ℝ))) ∧
      (∀ n, 0 ≤ d n) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
      SatisfiesBorodinCondition d n₀ ∧
      ¬ ∃ x : C₀(ℕ, ℝ), ∀ n : ℕ, Metric.infDist x (Y n : Set C₀(ℕ, ℝ)) = d n := by
  rcases borodin_theorem_one_counterexample_non_strict with ⟨Y, _, _, _, hY_mono, hY_closed, _⟩
  let d : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  refine ⟨Y, d, 2, by decide, by norm_num [d], hY_mono, hY_closed, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [d]
    split_ifs <;> norm_num
  · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    dsimp only [d]
    split_ifs with h
    · omega
    · rfl
  · rw [satisfiesBorodinCondition_iff]
    refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_, fun n hn hpos ↦ ?_⟩
    · dsimp only [d]
      split_ifs with h
      · exact False.elim (hn (Finset.mem_singleton.mpr h))
      · rfl
    · dsimp only [d] at hpos
      split_ifs at hpos with h
      · omega
      · exact False.elim (lt_irrefl (0 : ℝ) hpos)
  · rintro ⟨x, hx⟩
    have hle : Metric.infDist x (Y 1 : Set C₀(ℕ, ℝ)) ≤ Metric.infDist x (Y 0 : Set C₀(ℕ, ℝ)) :=
      infDist_submodule_anti (hY_mono.monotone (Nat.zero_le 1)) x
    rw [hx 1, hx 0] at hle
    norm_num [d] at hle

end BorodinCounterexamples

section HilbertWitnesses

open scoped ENNReal

/-- **Tyuriemskih's theorem (1965)**: every real Hilbert space satisfies Property `(B)`. -/
theorem hasPropertyB_of_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    HasPropertyB ℝ H := by
  rw [hasPropertyB_iff]
  intro Y hY_mono hY_closed d hd_anti hd_nonneg hd_tendsto
  have hex : ∀ n : ℕ, ∃ e : H, ‖e‖ = 1 ∧ e ∈ Y (n + 1) ∧ e ∈ (Y n)ᗮ := by
    intro n
    have : CompleteSpace (Y n) := (hY_closed n).isComplete.completeSpace_coe
    have hsup : Y n ⊔ (Y n)ᗮ ⊓ Y (n + 1) = Y (n + 1) :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
        (hY_mono (Nat.lt_succ_self n)).le
    have hne : (Y n)ᗮ ⊓ Y (n + 1) ≠ ⊥ := by
      intro hbot
      rw [hbot, sup_bot_eq] at hsup
      exact (hY_mono (Nat.lt_succ_self n)).ne hsup
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, ?_, (Y (n + 1)).smul_mem _ hw_mem.2,
      (Y n).orthogonal.smul_mem _ hw_mem.1⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  choose e he_norm he_mem he_orth using hex
  have he_ortho : Orthonormal ℝ e := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij.ne, ↓reduceIte]
      have hi_mem : e i ∈ Y j := hY_mono.monotone (Nat.succ_le_of_lt hij) (he_mem i)
      exact (Submodule.mem_orthogonal (Y j) (e j)).mp (he_orth j) (e i) hi_mem
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, he_norm, one_pow]
    · simp only [hij.ne', ↓reduceIte]
      have hj_mem : e j ∈ Y i := hY_mono.monotone (Nat.succ_le_of_lt hij) (he_mem j)
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (Y i) (e i)).mp (he_orth i) (e j) hj_mem
  let c : ℕ → ℝ := fun n ↦ Real.sqrt (d n ^ 2 - d (n + 1) ^ 2)
  have hc_nonneg : ∀ n, 0 ≤ d n ^ 2 - d (n + 1) ^ 2 := fun n ↦ by
    have hle : d (n + 1) ≤ d n := hd_anti (Nat.le_succ n)
    nlinarith [hd_nonneg n, hd_nonneg (n + 1)]
  have hc_sq : ∀ n, c n ^ 2 = d n ^ 2 - d (n + 1) ^ 2 := fun n ↦
    Real.sq_sqrt (hc_nonneg n)
  have hsum_sq_range : ∀ m N : ℕ,
      ∑ k ∈ Finset.range N, c (m + k) ^ 2 = d m ^ 2 - d (m + N) ^ 2 := by
    intro m N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hc_sq (m + N)]
      have hidx : m + N + 1 = m + (N + 1) := by omega
      rw [hidx]
      ring
  have hmemℓp_shift : ∀ m : ℕ, Memℓp (fun k : ℕ ↦ c (m + k)) 2 := by
    intro m
    refine memℓp_gen ?_
    have hsumm : Summable (fun k : ℕ ↦ c (m + k) ^ 2) := by
      refine summable_of_sum_range_le (fun k ↦ sq_nonneg (c (m + k))) (c := d m ^ 2) fun N ↦ ?_
      rw [hsum_sq_range m N]
      linarith [sq_nonneg (d (m + N))]
    simpa [Real.norm_eq_abs, sq_abs] using hsumm
  have hsumm_H : ∀ m : ℕ, Summable (fun k : ℕ ↦ c (m + k) • e (m + k)) := by
    intro m
    have horth_shift : Orthonormal ℝ (fun k ↦ e (m + k)) :=
      he_ortho.comp (fun k ↦ m + k) (add_right_injective m)
    let Vm : ℕ → ℝ →ₗᵢ[ℝ] H := fun k ↦ LinearIsometry.toSpanSingleton ℝ H (horth_shift.1 k)
    have hVm : OrthogonalFamily ℝ (fun _ : ℕ ↦ ℝ) Vm := horth_shift.orthogonalFamily
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ c (m + k), hmemℓp_shift m⟩
    simpa [Vm, LinearIsometry.toSpanSingleton_apply] using hVm.summable_of_lp f
  have hnorm_tail : ∀ m : ℕ, ‖∑' k : ℕ, c (m + k) • e (m + k)‖ = d m := by
    intro m
    have horth_shift : Orthonormal ℝ (fun k ↦ e (m + k)) :=
      he_ortho.comp (fun k ↦ m + k) (add_right_injective m)
    let Vm : ℕ → ℝ →ₗᵢ[ℝ] H := fun k ↦ LinearIsometry.toSpanSingleton ℝ H (horth_shift.1 k)
    have hVm : OrthogonalFamily ℝ (fun _ : ℕ ↦ ℝ) Vm := horth_shift.orthogonalFamily
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ c (m + k), hmemℓp_shift m⟩
    have hnorm_eq : ‖∑' k : ℕ, c (m + k) • e (m + k)‖ = ‖f‖ := by
      simpa [Vm, LinearIsometry.toSpanSingleton_apply, OrthogonalFamily.linearIsometry_apply] using
        hVm.linearIsometry.norm_map f
    have hhasSum_sq : HasSum (fun k : ℕ ↦ c (m + k) ^ 2) (d m ^ 2) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sq_nonneg _) _).mpr ?_
      have ht :
          Filter.Tendsto (fun N ↦ d (N + m) ^ 2) Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
        (hd_tendsto.comp (Filter.tendsto_add_atTop_nat m)).pow 2
      have ht2 :
          Filter.Tendsto (fun N ↦ d m ^ 2 - d (m + N) ^ 2) Filter.atTop
            (nhds (d m ^ 2 - 0 ^ 2)) := by
        refine Filter.Tendsto.sub tendsto_const_nhds ?_
        simpa [add_comm] using ht
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at ht2
      exact ht2.congr' (Filter.Eventually.of_forall fun N ↦ (hsum_sq_range m N).symm)
    have hnorm_f_sq : ‖f‖ ^ 2 = d m ^ 2 := by
      have H0 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hhas : HasSum (fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
        lp.hasSum_norm H0 f
      have hhas' : HasSum (fun k : ℕ ↦ c (m + k) ^ 2) (‖f‖ ^ 2) := by
        simpa [f, Real.norm_eq_abs, sq_abs] using hhas
      exact hhas'.unique hhasSum_sq
    have hsq_eq : ‖∑' k : ℕ, c (m + k) • e (m + k)‖ ^ 2 = d m ^ 2 := by
      rw [hnorm_eq, hnorm_f_sq]
    nlinarith [norm_nonneg (∑' k : ℕ, c (m + k) • e (m + k)), hd_nonneg m]
  let x : H := ∑' k : ℕ, c (0 + k) • e (0 + k)
  refine ⟨x, fun m ↦ ?_⟩
  let p : H := ∑ k ∈ Finset.range m, c k • e k
  let r : H := ∑' k : ℕ, c (m + k) • e (m + k)
  have hx_split : x = p + r := by
    have hsp := ((hsumm_H 0).sum_add_tsum_nat_add m).symm
    simpa [x, p, r, add_comm] using hsp
  have hp_mem : p ∈ Y m := by
    refine Submodule.sum_mem (Y m) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (Y m).smul_mem _ (hY_mono.monotone (Nat.succ_le_of_lt hk) (he_mem k))
  have hr_orth : r ∈ (Y m)ᗮ := by
    have hcl : IsClosed (((Y m)ᗮ : Submodule ℝ H) : Set H) := (Y m).isClosed_orthogonal
    refine hcl.mem_of_tendsto (hsumm_H m).hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem (Y m)ᗮ fun k _ ↦ (Y m).orthogonal.smul_mem _ ?_
    exact Submodule.orthogonal_le (hY_mono.monotone (Nat.le_add_right m k)) (he_orth (m + k))
  have hle : ∀ y ∈ Y m, ‖r‖ ≤ dist x y := by
    intro y hy
    have hpy : p - y ∈ Y m := (Y m).sub_mem hp_mem hy
    have hinner : inner ℝ (p - y) r = 0 :=
      (Submodule.mem_orthogonal (Y m) r).mp hr_orth (p - y) hpy
    have hsq : ‖(p - y) + r‖ ^ 2 = ‖p - y‖ ^ 2 + ‖r‖ ^ 2 := by
      rw [norm_add_sq_real, hinner]
      ring
    have heq : x - y = (p - y) + r := by rw [hx_split]; abel
    rw [dist_eq_norm, heq]
    have hsq_le : ‖r‖ ^ 2 ≤ ‖(p - y) + r‖ ^ 2 := by linarith [sq_nonneg ‖p - y‖]
    nlinarith [norm_nonneg r, norm_nonneg ((p - y) + r)]
  have heq_p : dist x p = ‖r‖ := by
    rw [dist_eq_norm, hx_split, add_sub_cancel_left]
  have hinf : Metric.infDist x (Y m : Set H) = ‖r‖ :=
    le_antisymm (heq_p ▸ Metric.infDist_le_dist_of_mem hp_mem)
      ((Metric.le_infDist ⟨0, (Y m).zero_mem⟩).mpr hle)
  rw [hinf, hnorm_tail m]

/-- Non-vacuity witness: the real Hilbert space `ℓ²(ℕ, ℝ)` satisfies Property `(B)`. -/
theorem hasPropertyB_l2_nat : HasPropertyB ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  hasPropertyB_of_innerProductSpace

/-- Non-vacuity witness: `ℓ²(ℕ, ℝ)` satisfies dense-union Property `(B)`. -/
theorem hasPropertyBDense_l2_nat : HasPropertyBDense ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [hasPropertyBDense_iff]
  intro Y hY_mono hY_closed _ d hd_anti hd_nonneg hd_tendsto
  exact (hasPropertyB_iff ℝ _).mp hasPropertyB_l2_nat Y hY_mono hY_closed d hd_anti hd_nonneg
    hd_tendsto

/-- Non-vacuity witness: `ℓ²(ℕ, ℝ)` satisfies Property `(B_f)`. -/
theorem hasPropertyBf_l2_nat : HasPropertyBf ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  hasPropertyBf_of_hasPropertyB hasPropertyB_l2_nat

/-- Non-vacuity witness: `ℓ²(ℕ, ℝ)` satisfies positive-index Property `(B_f)`. -/
theorem hasPropertyBfFromOne_l2_nat : HasPropertyBfFromOne ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [hasPropertyBfFromOne_iff]
  intro Y hY0 hY_mono hY_closed N e he_anti he_nonneg
  obtain ⟨x, hx_eq, hx_zero⟩ :=
    (hasPropertyBf_iff ℝ _).mp hasPropertyBf_l2_nat Y hY0 hY_mono hY_closed N e he_anti he_nonneg
  exact ⟨x, fun k _ ↦ hx_eq k, hx_zero⟩

/-- Non-vacuity witness: `ℓ²(ℕ, ℝ)` satisfies the two-subspace unit-distance property
`HasPropertyBPair`. -/
theorem hasPropertyBPair_l2_nat : HasPropertyBPair ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [hasPropertyBPair_iff]
  intro Y hY_closed _ hY_ne_top
  have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
  have hsup : Y ⊔ Yᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hne : Yᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, sup_bot_eq] at hsup
    exact hY_ne_top hsup
  obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ‖w‖⁻¹ • w
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hx_orth : x ∈ Yᗮ := Y.orthogonal.smul_mem _ hw_orth
  refine ⟨x, hx_norm, le_antisymm ?_ ?_⟩
  · simpa [dist_zero_right, hx_norm] using Metric.infDist_le_dist_of_mem (x := x) Y.zero_mem
  · refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y hy ↦ ?_
    have hinner : inner ℝ (-y) x = 0 :=
      (Submodule.mem_orthogonal Y x).mp hx_orth (-y) (Y.neg_mem hy)
    have hsq : ‖-y + x‖ ^ 2 = ‖-y‖ ^ 2 + ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, hinner]
      ring
    have heq : x - y = -y + x := by abel
    rw [dist_eq_norm, heq]
    have hsq_le : ‖x‖ ^ 2 ≤ ‖-y + x‖ ^ 2 := by linarith [sq_nonneg ‖-y‖]
    have hle_norm : ‖x‖ ≤ ‖-y + x‖ := by nlinarith [norm_nonneg x, norm_nonneg (-y + x)]
    simpa [hx_norm] using hle_norm

/-- Non-vacuity of the subspace quantifiers on `ℓ²(ℕ, ℝ)`: `ℓ²(ℕ, ℝ)` admits a strictly
increasing sequence of closed subspaces starting at `⊥` with dense union. -/
theorem exists_strictMono_closed_dense_l2_nat :
    ∃ Y : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      Y 0 = ⊥ ∧ StrictMono Y ∧ (∀ n, IsClosed (Y n : Set (lp (fun _ : ℕ ↦ ℝ) 2))) ∧
        Dense (⋃ n : ℕ, (Y n : Set (lp (fun _ : ℕ ↦ ℝ) 2))) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  let Y : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦
    Submodule.span ℝ ((Finset.range n : Set ℕ).image b)
  refine ⟨Y, by simp [Y], strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · refine lt_of_le_of_ne (Submodule.span_mono ?_) ?_
    · exact Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n)))
    · intro heq
      have hmem : b n ∈ Y n := by
        rw [heq]
        exact Submodule.subset_span
          ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self n)), rfl⟩
      have hperp : b n ∈ (Y n)ᗮ := by
        refine (Submodule.mem_orthogonal (Y n) (b n)).mpr fun y hy ↦ ?_
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨k, hk, rfl⟩
          rw [Finset.mem_coe, Finset.mem_range] at hk
          have hne : k ≠ n := hk.ne
          simpa [hne] using (orthonormal_iff_ite.mp b.orthonormal) k n
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
        | smul a _ _ ih => rw [inner_smul_left, ih, mul_zero]
      have h0 : inner ℝ (b n) (b n) = 0 :=
        (Submodule.mem_orthogonal (Y n) (b n)).mp hperp (b n) hmem
      have h1 : inner ℝ (b n) (b n) = 1 := by
        simpa using (orthonormal_iff_ite.mp b.orthonormal) n n
      linarith
  · have : FiniteDimensional ℝ (Y n) :=
      FiniteDimensional.span_of_finite ℝ (Set.Finite.image b (Finset.range n).finite_toSet)
    exact Submodule.isClosed_of_finiteDimensional (Y n)
  · have hdense : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
    rw [Dense]
    intro x
    have hx : x ∈ closure (Submodule.span ℝ (Set.range b) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
      rw [← Submodule.topologicalClosure_coe, hdense]
      exact Submodule.mem_top
    refine closure_mono ?_ hx
    intro z hz
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz
    rcases hz with ⟨c, rfl⟩
    have hsub : ∀ i ∈ c.support, b i ∈ Y (c.support.sup id + 1) := by
      intro i hi
      exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))), rfl⟩
    have hmem : c.sum (fun i a ↦ a • b i) ∈ Y (c.support.sup id + 1) :=
      Submodule.sum_mem _ fun i hi ↦ (Y _).smul_mem _ (hsub i hi)
    exact Set.mem_iUnion.mpr ⟨c.support.sup id + 1, hmem⟩

end HilbertWitnesses

end Papers.arxiv_2509_16344
