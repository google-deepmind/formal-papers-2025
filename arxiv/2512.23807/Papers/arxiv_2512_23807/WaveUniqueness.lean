module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveInitVelocity

import PaperLib.Analysis.InnerProductSpace.HilbertTensorProduct
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unconditional Uniqueness for the Wave Equation in $H^1_{0;0,}(Q;\square)$

This module proves the unconditional Lions–Magenes time-integrated uniqueness theorem for
homogeneous elements $v \in H^1(Q)$ with zero lateral Dirichlet trace, zero initial trace
$v(\cdot, 0) = 0$, and zero initial velocity $\partial_t v(\cdot, 0) = 0$ (i.e. $\square v = 0$
with `HasZeroInitVelocity v 0`), without assuming $d > 0$, boundedness or nonemptiness of
$\Omega$, or $T > 0$.

## Main declarations

* Unconditional uniqueness for homogeneous elements in $H^1_{0;0,}(Q;\square)$:
`Papers.«arxiv-2512.23807».eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero`

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 3, definiteness of $\|\square v\|_{L^2(Q)}$ on $H^1_{0;0,}(Q;\square)$ (lines 156–168)
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section WaveUniqueness

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma eq_zero_of_cylVal_eq_zero {v : H1Cylinder Omega T} (hv : cylVal v = 0) :
    v = 0 := by
  apply W1p.ext_value
  rw [← cylVal_def, hv, ← W1p.valueL_apply, map_zero]

private lemma eq_zero_of_not_pos (hT : ¬ 0 < T) (v : H1Cylinder Omega T) : v = 0 := by
  apply eq_zero_of_cylVal_eq_zero
  refine Lp.ext ((ae_restrict_iff' (spaceTimeCylinder Omega T).isOpen.measurableSet).2 ?_)
  refine Eventually.of_forall fun p hp ↦ ?_
  have htp := ((mem_spaceTimeCylinder_iff Omega T p).1 hp).2
  exact ((not_lt.1 hT).not_gt (htp.1.trans htp.2)).elim

/-! ### Abstract Hilbert-Basis Partial Sum and Exhaustion Helpers -/

section HilbertBasisAux

private lemma norm_hilbertBasis_partialSum_le {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bH : HilbertBasis ι ℝ E) (s : Finset ι) (u : E) :
    ‖∑ k ∈ s, ⟪bH k, u⟫_ℝ • bH k‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, sum_inner]
  have hsum : ∑ k ∈ s, ⟪⟪bH k, u⟫_ℝ • bH k, ∑ j ∈ s, ⟪bH j, u⟫_ℝ • bH j⟫_ℝ =
      ∑ k ∈ s, (⟪bH k, u⟫_ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, bH.orthonormal.1 k, one_pow, mul_one, ← sq]
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, bH.orthonormal.inner_eq_zero hjk.symm,
        mul_zero, mul_zero]
    · intro hnot; exact (hnot hk).elim
  rw [hsum]
  have hc_sq : ∀ k : ι, (⟪bH k, u⟫_ℝ) ^ 2 = ⟪u, bH k⟫_ℝ * ⟪bH k, u⟫_ℝ := fun k ↦ by
    rw [sq]
    conv_lhs => arg 1; rw [real_inner_comm]
  simp_rw [hc_sq]
  have hhs := bH.summable_inner_mul_inner u u
  have htsum := bH.tsum_inner_mul_inner u u
  rw [real_inner_self_eq_norm_sq] at htsum
  calc ∑ k ∈ s, ⟪u, bH k⟫_ℝ * ⟪bH k, u⟫_ℝ
      ≤ ∑' k : ι, ⟪u, bH k⟫_ℝ * ⟪bH k, u⟫_ℝ :=
        hhs.sum_le_tsum s fun k _ ↦ by
          rw [real_inner_comm (bH k) u]; exact mul_self_nonneg _
    _ = ‖u‖ ^ 2 := htsum

private lemma tendsto_hilbertBasis_exhaustion {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    (bH : HilbertBasis ι ℝ E) (e : ℕ → ι) (he : Function.Surjective e) (u : E) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ (Finset.range n).image e, ⟪bH k, u⟫_ℝ • bH k) atTop (nhds u) := by
  have hsum : HasSum (fun k : ι ↦ ⟪bH k, u⟫_ℝ • bH k) u := by
    simpa only [bH.repr_apply_apply] using bH.hasSum_repr u
  have hF : Tendsto (fun n : ℕ ↦ (Finset.range n).image e) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    choose idx hidx using he
    let N : ℕ := s.sup idx + 1
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [Finset.mem_image]
    refine ⟨idx k, Finset.mem_range.2 ?_, hidx k⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup hk)) hn
  exact hsum.comp hF

private lemma exists_countable_hilbertBasis_exhaustion {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ (s₁ : Type) (_ : Countable s₁) (bH : HilbertBasis s₁ ℝ E) (F : ℕ → Finset s₁),
      ∀ u : E, Tendsto (fun n : ℕ ↦ ∑ k ∈ F n, ⟪bH k, u⟫_ℝ • bH k) atTop (nhds u) := by
  classical
  obtain ⟨s₁, bH, _⟩ := exists_hilbertBasis ℝ E
  have hc₁ : Countable s₁ := HilbertBasis.countable_of_separableSpace bH
  let _ : Countable ↑s₁ := hc₁
  rcases isEmpty_or_nonempty ↑s₁ with h_empty | h_nonempty
  · refine ⟨↑s₁, hc₁, bH, fun _ ↦ ∅, fun u ↦ ?_⟩
    have : IsEmpty ↑s₁ := h_empty
    have : Fintype ↑s₁ := Fintype.ofIsEmpty
    have hz : HasSum (fun i : ↑s₁ ↦ bH.repr u i • bH i) 0 := by
      have h0 := hasSum_fintype (fun i : ↑s₁ ↦ bH.repr u i • bH i)
      rwa [Fintype.sum_empty] at h0
    have hu0 : u = 0 := (bH.hasSum_repr u).unique hz
    simp only [Finset.sum_empty, hu0, tendsto_const_nhds]
  · have : Nonempty ↑s₁ := h_nonempty
    obtain ⟨eₙ, heₙ⟩ := exists_surjective_nat ↑s₁
    exact ⟨↑s₁, hc₁, bH, fun n ↦ (Finset.range n).image eₙ,
      tendsto_hilbertBasis_exhaustion bH eₙ heₙ⟩

end HilbertBasisAux

/-! ### Countable $H^1_0(\Omega)$ Hilbert-Basis Exhaustion -/

private lemma norm_add_energy_of_jet_add (x y z : H10Spatial Omega)
    (hz : (z : Sobolev1JetLp volume Omega 2) =
      (x : Sobolev1JetLp volume Omega 2) + (y : Sobolev1JetLp volume Omega 2)) :
    dirichletL2NormSq z + dirichletEnergy z =
      (dirichletL2NormSq x + dirichletEnergy x) +
      (dirichletL2NormSq y + dirichletEnergy y) +
      2 * (dirichletL2Inner x y + dirichletBilin x y) := by
  have hxy : z = x + y := Subtype.ext (Subtype.ext hz)
  subst hxy
  have hL2 : dirichletL2NormSq (x + y) =
      dirichletL2NormSq x + 2 * dirichletL2Inner x y + dirichletL2NormSq y := by
    rw [← dirichletL2Inner_self, dirichletL2Inner_add_left, dirichletL2Inner_add_right,
      dirichletL2Inner_add_right, dirichletL2Inner_comm y x, dirichletL2Inner_self,
      dirichletL2Inner_self]
    ring
  have hEn : dirichletEnergy (x + y) =
      dirichletEnergy x + 2 * dirichletBilin x y + dirichletEnergy y := by
    rw [← dirichletBilin_self, dirichletBilin_add_left, dirichletBilin_add_right,
      dirichletBilin_add_right, dirichletBilin_comm y x, dirichletBilin_self,
      dirichletBilin_self]
    ring
  linarith

section W1p0HilbertStructure

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma h10Spatial_coe_isometry :
    Isometry (fun u : H10Spatial Omega ↦ (u : W1p volume Omega 2)) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, Submodule.norm_coe]

private lemma w1p0_secondCountableTopology_local :
    SecondCountableTopology (H10Spatial Omega) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hsc : SecondCountableTopology (W1p volume Omega 2) :=
    TauCeti.W1p.secondCountableTopology (by simp)
  exact (Isometry.isEmbedding (h10Spatial_coe_isometry (Omega := Omega))).isInducing
    |>.secondCountableTopology

private lemma inner_w1p0_eq_l2_add_dirichlet (u w : H10Spatial Omega) :
    ⟪u, w⟫_ℝ = dirichletL2Inner u w + dirichletBilin u w := by
  have hnorm : ∀ z : H10Spatial Omega, ‖z‖ ^ 2 = dirichletL2NormSq z + dirichletEnergy z := by
    intro z
    rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← dirichletL2NormSq_def, ← dirichletEnergy_def]
  have hn := norm_add_sq_real u w
  rw [hnorm (u + w), hnorm u, hnorm w] at hn
  have hadd := norm_add_energy_of_jet_add u w (u + w) rfl
  linarith

private lemma h10_coe_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → H10Spatial Omega) :
    ((∑ k ∈ s, c k • g k : H10Spatial Omega) : W1p volume Omega 2) =
      ∑ k ∈ s, c k • (g k : W1p volume Omega 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk, Submodule.coe_add, Submodule.coe_smul, ih]

private lemma h10_value_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → H10Spatial Omega) :
    ∑ k ∈ s, c k • W1p.value (g k : W1p volume Omega 2) =
      W1p.value ((∑ k ∈ s, c k • g k : H10Spatial Omega) : W1p volume Omega 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by simp⟩
  rw [h10_coe_sum, ← W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, W1p.valueL_apply]

private lemma h10_gradient_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → H10Spatial Omega) :
    ∑ k ∈ s, c k • W1p.gradient (g k : W1p volume Omega 2) =
      W1p.gradient ((∑ k ∈ s, c k • g k : H10Spatial Omega) : W1p volume Omega 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by simp⟩
  rw [h10_coe_sum, ← W1p.gradientL_apply (mu := volume) (Omega := Omega) (p := 2), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, W1p.gradientL_apply]

private lemma h10_partialSum_norm_sq_le {ι : Type*} (s : Finset ι)
    (bH : HilbertBasis ι ℝ (H10Spatial Omega)) (u : H10Spatial Omega) :
    ‖∑ k ∈ s, ⟪bH k, u⟫_ℝ • W1p.value (bH k : W1p volume Omega 2)‖ ^ 2 +
      ‖∑ k ∈ s, ⟪bH k, u⟫_ℝ • W1p.gradient (bH k : W1p volume Omega 2)‖ ^ 2 ≤
      ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 +
      ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by
  let P : H10Spatial Omega := ∑ k ∈ s, ⟪bH k, u⟫_ℝ • bH k
  have hv : ∑ k ∈ s, ⟪bH k, u⟫_ℝ • W1p.value (bH k : W1p volume Omega 2) =
      W1p.value (P : W1p volume Omega 2) :=
    h10_value_sum s (fun k ↦ ⟪bH k, u⟫_ℝ) (fun k ↦ bH k)
  have hg : ∑ k ∈ s, ⟪bH k, u⟫_ℝ • W1p.gradient (bH k : W1p volume Omega 2) =
      W1p.gradient (P : W1p volume Omega 2) :=
    h10_gradient_sum s (fun k ↦ ⟪bH k, u⟫_ℝ) (fun k ↦ bH k)
  rw [hv, hg]
  have hp := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (P : W1p volume Omega 2)
  have hu := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p volume Omega 2)
  rw [Submodule.norm_coe] at hp hu
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    (norm_hilbertBasis_partialSum_le bH s u)
  change ‖P‖ ^ 2 ≤ ‖u‖ ^ 2 at hle
  linarith

private lemma h10_value_tendsto_of_hilbertBasis {ι : Type*}
    (bH : HilbertBasis ι ℝ (H10Spatial Omega)) {F : ℕ → Finset ι}
    (hF : ∀ u : H10Spatial Omega,
      Tendsto (fun n ↦ ∑ k ∈ F n, ⟪bH k, u⟫_ℝ • bH k) atTop (nhds u))
    (u : H10Spatial Omega) :
    Tendsto (fun n ↦ ∑ k ∈ F n, ⟪bH k, u⟫_ℝ • W1p.value (bH k : W1p volume Omega 2))
      atTop (nhds (W1p.value (u : W1p volume Omega 2))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by simp⟩
  have hcont : Continuous (fun z : H10Spatial Omega ↦ W1p.value (z : W1p volume Omega 2)) := by
    have hv : Continuous (W1p.valueL (mu := volume) (Omega := Omega) (p := 2)) :=
      (W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous
    simpa only [Function.comp_def, W1p.valueL_apply] using
      hv.comp (h10Spatial_coe_isometry (Omega := Omega)).continuous
  exact (hcont.continuousAt.tendsto.comp (hF u)).congr fun n ↦
    (h10_value_sum _ (fun k ↦ ⟪bH k, u⟫_ℝ) (fun k ↦ bH k)).symm

private lemma h10_gradient_tendsto_of_hilbertBasis {ι : Type*}
    (bH : HilbertBasis ι ℝ (H10Spatial Omega)) {F : ℕ → Finset ι}
    (hF : ∀ u : H10Spatial Omega,
      Tendsto (fun n ↦ ∑ k ∈ F n, ⟪bH k, u⟫_ℝ • bH k) atTop (nhds u))
    (u : H10Spatial Omega) :
    Tendsto (fun n ↦ ∑ k ∈ F n, ⟪bH k, u⟫_ℝ • W1p.gradient (bH k : W1p volume Omega 2))
      atTop (nhds (W1p.gradient (u : W1p volume Omega 2))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by simp⟩
  have hcont : Continuous (fun z : H10Spatial Omega ↦ W1p.gradient (z : W1p volume Omega 2)) := by
    have hg : Continuous (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)) :=
      (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)).continuous
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      hg.comp (h10Spatial_coe_isometry (Omega := Omega)).continuous
  exact (hcont.continuousAt.tendsto.comp (hF u)).congr fun n ↦
    (h10_gradient_sum _ (fun k ↦ ⟪bH k, u⟫_ℝ) (fun k ↦ bH k)).symm

private lemma exists_countable_h10_exhaustion (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ (w₁ : Type) (_ : Countable w₁) (e : w₁ → H10Spatial Omega)
      (coord : w₁ → H10Spatial Omega → ℝ) (F : ℕ → Finset w₁),
      (∀ k u, coord k u = dirichletL2Inner (e k) u + dirichletBilin (e k) u) ∧
      (∀ (s : Finset w₁) (u : H10Spatial Omega),
        ‖∑ k ∈ s, coord k u • W1p.value (e k : W1p volume Omega 2)‖ ^ 2 +
          ‖∑ k ∈ s, coord k u • W1p.gradient (e k : W1p volume Omega 2)‖ ^ 2 ≤
          ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 +
          ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2) ∧
      (∀ u : H10Spatial Omega,
        Tendsto (fun n ↦ ∑ k ∈ F n, coord k u • W1p.value (e k : W1p volume Omega 2))
          atTop (nhds (W1p.value (u : W1p volume Omega 2)))) ∧
      (∀ u : H10Spatial Omega,
        Tendsto (fun n ↦ ∑ k ∈ F n, coord k u • W1p.gradient (e k : W1p volume Omega 2))
          atTop (nhds (W1p.gradient (u : W1p volume Omega 2)))) := by
  have hsc : SecondCountableTopology (H10Spatial Omega) := w1p0_secondCountableTopology_local
  have hsep : TopologicalSpace.SeparableSpace (H10Spatial Omega) := inferInstance
  obtain ⟨s₁, hc₁, bH, F, hF⟩ :=
    exists_countable_hilbertBasis_exhaustion (E := H10Spatial Omega)
  refine ⟨s₁, hc₁, fun k ↦ bH k, fun k u ↦ ⟪bH k, u⟫_ℝ, F, ?_, ?_, ?_, ?_⟩
  · exact fun k u ↦ inner_w1p0_eq_l2_add_dirichlet (bH k) u
  · exact fun s u ↦ h10_partialSum_norm_sq_le s bH u
  · exact h10_value_tendsto_of_hilbertBasis bH hF
  · exact h10_gradient_tendsto_of_hilbertBasis bH hF

end W1p0HilbertStructure

/-! ### Modular Slice Helpers and Unconditional Uniqueness Proof -/

private lemma memLp_cylCoord_of_L2Cylinder (f : L2Cylinder Omega T) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2)) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  refine ((Lp.memLp f).comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun q ↦ ?_)
  simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]

private lemma memLp_cylCoord_grad_of_H1Cylinder (v : H1Cylinder Omega T) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylGradX v (cylCoord q.1 q.2)) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  refine ((Lp.memLp (cylGradX v)).comp_measurePreserving hmp).ae_eq
    (Eventually.of_forall fun q ↦ ?_)
  simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]

private lemma ae_memLp_slice_of_memLp_prod {E : Type*} [NormedAddCommGroup E]
    {μΩ : Measure (EuclideanSpace ℝ (Fin d))} {μT : Measure ℝ}
    [SFinite μΩ] [SFinite μT]
    {F : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hF : MemLp F 2 (μΩ.prod μT)) :
    ∀ᵐ t ∂μT, MemLp (fun x ↦ F (x, t)) 2 μΩ := by
  filter_upwards [(MemLp.aestronglyMeasurable hF).prodMk_right,
    hF.norm.integrable_sq.prod_left_ae] with t hmt hit
  rwa [memLp_two_iff_integrable_sq_norm hmt]

section Slices

private def cylValSlice (v : H1Cylinder Omega T) (t : ℝ) : L2Spatial Omega :=
  let _ := Classical.propDecidable
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  if h : MemLp (fun x ↦ cylVal v (cylCoord x t)) 2 μΩ then h.toLp _ else 0

private lemma cylValSlice_eq (v : H1Cylinder Omega T) {t : ℝ}
    (ht : MemLp (fun x ↦ cylVal v (cylCoord x t)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    cylValSlice v t = ht.toLp _ := by
  classical
  exact dite_eq_left ht

private def cylGradSlice (v : H1Cylinder Omega T) (t : ℝ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
  let _ := Classical.propDecidable
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  if h : MemLp (fun x ↦ cylGradX v (cylCoord x t)) 2 μΩ then h.toLp _ else 0

private lemma cylGradSlice_eq (v : H1Cylinder Omega T) {t : ℝ}
    (ht : MemLp (fun x ↦ cylGradX v (cylCoord x t)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    cylGradSlice v t = ht.toLp _ := by
  classical
  exact dite_eq_left ht

private def cylDtSlice (v : H1Cylinder Omega T) (t : ℝ) : L2Spatial Omega :=
  let _ := Classical.propDecidable
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  if h : MemLp (fun x ↦ cylDt v (cylCoord x t)) 2 μΩ then h.toLp _ else 0

private lemma cylDtSlice_eq (v : H1Cylinder Omega T) {t : ℝ}
    (ht : MemLp (fun x ↦ cylDt v (cylCoord x t)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    cylDtSlice v t = ht.toLp _ := by
  classical
  exact dite_eq_left ht

private def cylLatH10 (v : H1Cylinder Omega T) (t : ℝ) : H10Spatial Omega :=
  let _ := Classical.propDecidable
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  if h : ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal v (cylCoord x t)) =ᵐ[μΩ] (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX v (cylCoord x t)) =ᵐ[μΩ] (W1p.gradient (ψ : W1p volume Omega 2))
  then Classical.choose h else 0

private lemma cylLatH10_spec {v : H1Cylinder Omega T} {t : ℝ}
    (hlat : ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal v (cylCoord x t))
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX v (cylCoord x t))
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.gradient (ψ : W1p volume Omega 2))) :
    (fun x ↦ cylVal v (cylCoord x t))
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (cylLatH10 v t : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX v (cylCoord x t))
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.gradient (cylLatH10 v t : W1p volume Omega 2)) := by
  classical
  dsimp only [cylLatH10]
  rw [dite_eq_left hlat]
  exact Classical.choose_spec hlat

end Slices

private lemma integrable_norm_sq_slice {E : Type*} [NormedAddCommGroup E]
    {μT : Measure ℝ} [SFinite μT]
    {F : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hF : MemLp F 2 ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod μT))
    (slice : ℝ → Lp E 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hslice_def : ∀ t (ht : MemLp (fun x ↦ F (x, t)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))), slice t = ht.toLp _) :
    Integrable (fun t ↦ ‖slice t‖ ^ 2) μT := by
  have hmem := ae_memLp_slice_of_memLp_prod hF
  refine (hF.norm.integrable_sq.integral_prod_right).congr ?_
  filter_upwards [hmem] with t hmt
  rw [hslice_def t hmt, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (hmt.coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma memLp_norm_slice {E : Type*} [NormedAddCommGroup E]
    {μT : Measure ℝ} [SFinite μT]
    {F : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hF : MemLp F 2 ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod μT))
    (slice : ℝ → Lp E 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hslice_def : ∀ t (ht : MemLp (fun x ↦ F (x, t)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))), slice t = ht.toLp _) :
    MemLp (fun t ↦ ‖slice t‖) 2 μT := by
  have hmem := ae_memLp_slice_of_memLp_prod hF
  have hint_sq := integrable_norm_sq_slice hF slice hslice_def
  have hm : AEStronglyMeasurable (fun t ↦ ‖slice t‖) μT := by
    have h1 : AEStronglyMeasurable
        (fun t ↦ Real.sqrt (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖F (x, t)‖ ^ 2))
        μT :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (hF.norm.integrable_sq.integral_prod_right).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [hmem] with t hmt
    rw [hslice_def t hmt, ← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    have heq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖(hmt.toLp (fun x ↦ F (x, t))) x‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖F (x, t)‖ ^ 2 :=
      integral_congr_ae (hmt.coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq]
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [Real.norm_eq_abs, sq_abs] using hint_sq

private lemma memLp_latNorm_slice (v : H1Cylinder Omega T) :
    MemLp (fun t ↦ Real.sqrt (‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2)) 2
      (volume.restrict (Ioo 0 T)) := by
  let μT := volume.restrict (Ioo 0 T)
  have hv_mem := memLp_cylCoord_of_L2Cylinder (T := T) (cylVal v)
  have hg_mem := memLp_cylCoord_grad_of_H1Cylinder v
  have hmv := ae_memLp_slice_of_memLp_prod hv_mem
  have hmg := ae_memLp_slice_of_memLp_prod hg_mem
  have hm : AEStronglyMeasurable
      (fun t ↦ Real.sqrt (‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2)) μT := by
    have h1 : AEStronglyMeasurable (fun t ↦ Real.sqrt
        ((∫ x in (Omega : Set _), ‖cylVal v (cylCoord x t)‖ ^ 2) +
          (∫ x in (Omega : Set _), ‖cylGradX v (cylCoord x t)‖ ^ 2))) μT :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hv_mem.norm.integrable_sq.integral_prod_right).add
          (hg_mem.norm.integrable_sq.integral_prod_right)).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [hmv, hmg] with t hvt hgt
    have h1' : ∫ x in (Omega : Set _), ‖cylVal v (cylCoord x t)‖ ^ 2 = ‖cylValSlice v t‖ ^ 2 := by
      rw [cylValSlice_eq v hvt, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hvt.coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    have h2' : ∫ x in (Omega : Set _), ‖cylGradX v (cylCoord x t)‖ ^ 2 =
        ‖cylGradSlice v t‖ ^ 2 := by
      rw [cylGradSlice_eq v hgt, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hgt.coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [h1', h2']
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hsq : (fun t ↦ ‖Real.sqrt (‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2)‖ ^ 2) =
      fun t ↦ ‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2 := by
    ext t
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hsq]
  exact (integrable_norm_sq_slice hv_mem (cylValSlice v) fun _ ht ↦ cylValSlice_eq v ht).add
    (integrable_norm_sq_slice hg_mem (cylGradSlice v) fun _ ht ↦ cylGradSlice_eq v ht)

private lemma cylSlices_good {w₁ : Type} (e : w₁ → H10Spatial Omega)
    (coord : w₁ → H10Spatial Omega → ℝ)
    (hcoord_eq : ∀ k u, coord k u = dirichletL2Inner (e k) u + dirichletBilin (e k) u)
    {v : H1Cylinder Omega T} (hv_lat : HasZeroLateralTrace v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (W1p.value (cylLatH10 v t : W1p volume Omega 2) = cylValSlice v t) ∧
      (W1p.gradient (cylLatH10 v t : W1p volume Omega 2) = cylGradSlice v t) ∧
      (∀ k : w₁, cylTimeCoeff (cylVal v) (W1p.value (e k : W1p volume Omega 2)) t +
        gradSlice v (e k) t = coord k (cylLatH10 v t)) ∧
      (∀ φ : L2Spatial Omega, cylTimeCoeff (cylVal v) φ t = ⟪cylValSlice v t, φ⟫_ℝ) ∧
      (∀ φ : L2Spatial Omega, cylTimeCoeff (cylDt v) φ t = ⟪cylDtSlice v t, φ⟫_ℝ) ∧
      (∀ ψ : H10Spatial Omega,
        gradSlice v ψ t = ⟪cylGradSlice v t, W1p.gradient (ψ : W1p volume Omega 2)⟫_ℝ) := by
  have hv_mem := ae_memLp_slice_of_memLp_prod (memLp_cylCoord_of_L2Cylinder (T := T) (cylVal v))
  have hg_mem := ae_memLp_slice_of_memLp_prod (memLp_cylCoord_grad_of_H1Cylinder v)
  have hd_mem := ae_memLp_slice_of_memLp_prod (memLp_cylCoord_of_L2Cylinder (T := T) (cylDt v))
  filter_upwards [(hasZeroLateralTrace_iff v).1 hv_lat, hv_mem, hg_mem, hd_mem]
    with t hlat hmv hmg hmd
  have hlat' := cylLatH10_spec hlat
  have hval_eq : W1p.value (cylLatH10 v t : W1p volume Omega 2) = cylValSlice v t := by
    rw [cylValSlice_eq v hmv, Lp.ext_iff]
    exact hlat'.1.symm.trans hmv.coeFn_toLp.symm
  have hgrad_eq : W1p.gradient (cylLatH10 v t : W1p volume Omega 2) = cylGradSlice v t := by
    rw [cylGradSlice_eq v hmg, Lp.ext_iff]
    exact hlat'.2.symm.trans hmg.coeFn_toLp.symm
  have hcoeff_v : ∀ φ : L2Spatial Omega,
      cylTimeCoeff (cylVal v) φ t = ⟪cylValSlice v t, φ⟫_ℝ := fun φ ↦ by
    rw [cylValSlice_eq v hmv, cylTimeCoeff_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmv.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcoeff_dt : ∀ φ : L2Spatial Omega,
      cylTimeCoeff (cylDt v) φ t = ⟪cylDtSlice v t, φ⟫_ℝ := fun φ ↦ by
    rw [cylDtSlice_eq v hmd, cylTimeCoeff_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmd.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hgs : ∀ ψ : H10Spatial Omega,
      gradSlice v ψ t = ⟪cylGradSlice v t, W1p.gradient (ψ : W1p volume Omega 2)⟫_ℝ := fun ψ ↦ by
    rw [cylGradSlice_eq v hmg, gradSlice_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmg.coeFn_toLp] with x hx
    rw [hx]
  have hcoeffH : ∀ k : w₁,
      cylTimeCoeff (cylVal v) (W1p.value (e k : W1p volume Omega 2)) t + gradSlice v (e k) t =
        coord k (cylLatH10 v t) := fun k ↦ by
    rw [hcoeff_v (W1p.value (e k : W1p volume Omega 2)), hgs (e k), ← hval_eq, ← hgrad_eq,
      hcoord_eq k (cylLatH10 v t), dirichletL2Inner_def, dirichletBilin_def]
    congr 1 <;> exact real_inner_comm _ _
  exact ⟨hval_eq, hgrad_eq, hcoeffH, hcoeff_v, hcoeff_dt, hgs⟩

private def cylCoeffH {w₁ : Type} (e : w₁ → H10Spatial Omega) (v : H1Cylinder Omega T)
    (k : w₁) (t : ℝ) : ℝ :=
  cylTimeCoeff (cylVal v) (W1p.value (e k : W1p volume Omega 2)) t + gradSlice v (e k) t

private lemma memLp_cylCoeffH {w₁ : Type} (e : w₁ → H10Spatial Omega) (v : H1Cylinder Omega T)
    (k : w₁) :
    MemLp (cylCoeffH e v k) 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_cylTimeCoeff_and_sq_le (cylVal v) (W1p.value (e k : W1p volume Omega 2))).1.add
    (memLp_gradSlice_and_sq_le v (e k)).1

private lemma lionsMagenes_partial_sum_eq_zero {w₁ : Type} (e : w₁ → H10Spatial Omega)
    {v : H1Cylinder Omega T} (hv_vel : HasZeroInitVelocity v 0) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (S : Finset w₁) :
    (∫ t in Ioo 0 T, ∑ k ∈ S, cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t *
        (Ioo 0 s).indicator (cylCoeffH e v k) t) +
      (∫ t in Ioo 0 T, ∑ k ∈ S, gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ) = 0 := by
  let μT := volume.restrict (Ioo 0 T)
  have hcoeff_mem : ∀ k : w₁, MemLp (cylCoeffH e v k) 2 μT := fun k ↦ memLp_cylCoeffH e v k
  let g_k : w₁ → Lp ℝ 2 μT := fun k ↦
    ((hcoeff_mem k).indicator measurableSet_Ioo.nullMeasurableSet).toLp
      ((Ioo 0 s).indicator (cylCoeffH e v k))
  have htail_eq : ∀ k : w₁, ∀ t ∈ Ioo 0 T,
      tailInt T (g_k k) t = ∫ τ in Ioo t s, cylCoeffH e v k τ := by
    intro k t ht
    have hres := Measure.restrict_mono (Ioo_subset_Ioo_left (b := T) ht.1.le) le_rfl (μ := volume)
    have hae : (g_k k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo t T)]
        (Ioo 0 s).indicator (cylCoeffH e v k) :=
      ae_mono hres ((hcoeff_mem k).indicator measurableSet_Ioo.nullMeasurableSet).coeFn_toLp
    rw [tailInt_def, integral_congr_ae hae, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    rw [Set.indicator_indicator]
    have hinter : Ioo t T ∩ Ioo 0 s = Ioo t s := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩,
        fun ⟨h1, h4⟩ ↦ ⟨⟨h1, h4.trans hs.2⟩, ⟨ht.1.trans h1, h4⟩⟩⟩
    rw [hinter]
  have h1 : ∫ t in Ioo 0 T,
      ∑ k ∈ S, cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t *
        (Ioo 0 s).indicator (cylCoeffH e v k) t =
      ∑ k ∈ S, ∫ t in Ioo 0 T,
        cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t * g_k k t := by
    rw [integral_finsetSum S (f := fun k t ↦
        cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t *
          (Ioo 0 s).indicator (cylCoeffH e v k) t) fun k _ ↦
      (memLp_cylTimeCoeff_and_sq_le (cylDt v)
        (W1p.value (e k : W1p volume Omega 2))).1.integrable_mul
        ((hcoeff_mem k).indicator measurableSet_Ioo.nullMeasurableSet)]
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards
      [((hcoeff_mem k).indicator measurableSet_Ioo.nullMeasurableSet).coeFn_toLp]
      with t ht
    rw [ht]
  have h2 : ∫ t in Ioo 0 T, ∑ k ∈ S, gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ =
      ∑ k ∈ S, ∫ t in Ioo 0 T, gradSlice v (e k) t * tailInt T (g_k k) t := by
    have hint : ∀ k : w₁,
        Integrable (fun t ↦ gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ) μT := by
      intro k
      refine (integrable_tailInt_mul (integrableOn_gradSlice v (e k)) (g_k k)).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      dsimp only; rw [htail_eq k t ht]
    rw [integral_finsetSum S (f := fun k t ↦
        gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ) fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
    dsimp only; rw [htail_eq k t ht]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ test_l2_of_hasZeroInitVelocity_zero hv_vel (e k) (g_k k)

private lemma tendsto_lionsMagenes_F1 {w₁ : Type} (e : w₁ → H10Spatial Omega)
    (coord : w₁ → H10Spatial Omega → ℝ) (F : ℕ → Finset w₁)
    (hcoord_eq : ∀ k u, coord k u = dirichletL2Inner (e k) u + dirichletBilin (e k) u)
    (hsum_bound : ∀ (S : Finset w₁) (u : H10Spatial Omega),
      ‖∑ k ∈ S, coord k u • W1p.value (e k : W1p volume Omega 2)‖ ^ 2 +
        ‖∑ k ∈ S, coord k u • W1p.gradient (e k : W1p volume Omega 2)‖ ^ 2 ≤
        ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2)
    (hV_lim_fn : ∀ u : H10Spatial Omega,
      Tendsto (fun n ↦ ∑ k ∈ F n, coord k u • W1p.value (e k : W1p volume Omega 2))
        atTop (nhds (W1p.value (u : W1p volume Omega 2))))
    {v : H1Cylinder Omega T} (hv_lat : HasZeroLateralTrace v) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    Tendsto (fun n ↦ ∫ t in Ioo 0 T,
      ∑ k ∈ F n, cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t *
        (Ioo 0 s).indicator (cylCoeffH e v k) t)
      atTop (nhds (∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ)) := by
  let μT := volume.restrict (Ioo 0 T)
  have hfin_μT : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hgood := cylSlices_good e coord hcoord_eq hv_lat
  let latNorm : ℝ → ℝ := fun t ↦ Real.sqrt (‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2)
  have hnorm_dt_mem : MemLp (fun t ↦ ‖cylDtSlice v t‖) 2 μT :=
    memLp_norm_slice (memLp_cylCoord_of_L2Cylinder (T := T) (cylDt v)) (cylDtSlice v)
      fun _ ht ↦ cylDtSlice_eq v ht
  have hnorm_lat_mem : MemLp latNorm 2 μT := memLp_latNorm_slice v
  let V : ℕ → ℝ → L2Spatial Omega := fun n t ↦
    ∑ k ∈ F n, cylCoeffH e v k t • W1p.value (e k : W1p volume Omega 2)
  have hV_lim : ∀ᵐ t ∂μT, Tendsto (fun n ↦ V n t) atTop (nhds (cylValSlice v t)) := by
    filter_upwards [hgood] with t hg
    have hc : ∀ k, cylCoeffH e v k t = coord k (cylLatH10 v t) := hg.2.2.1
    have heq : (fun n ↦ V n t) =
        fun n ↦ ∑ k ∈ F n, coord k (cylLatH10 v t) • W1p.value (e k : W1p volume Omega 2) := by
      funext n; dsimp only [V]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    rw [heq, ← hg.1]; exact hV_lim_fn (cylLatH10 v t)
  have hV_bound : ∀ᵐ t ∂μT, ∀ n : ℕ, ‖V n t‖ ≤ latNorm t := by
    filter_upwards [hgood] with t hg
    intro n
    have hc : ∀ k, cylCoeffH e v k t = coord k (cylLatH10 v t) := hg.2.2.1
    have hb := hsum_bound (F n) (cylLatH10 v t)
    have hV_eq : V n t =
        ∑ k ∈ F n, coord k (cylLatH10 v t) • W1p.value (e k : W1p volume Omega 2) := by
      dsimp only [V]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    rw [← hV_eq, hg.1, hg.2.1] at hb
    have hlat_sq : latNorm t ^ 2 = ‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2 := by
      dsimp only [latNorm]; exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← hlat_sq] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hb)
  let F₁ : ℕ → ℝ → ℝ := fun n t ↦
    ∑ k ∈ F n, cylTimeCoeff (cylDt v) (W1p.value (e k : W1p volume Omega 2)) t *
      (Ioo 0 s).indicator (cylCoeffH e v k) t
  have hF₁_asm : ∀ n : ℕ, AEStronglyMeasurable (F₁ n) μT := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (F n) fun k _ ↦
      ((memLp_cylTimeCoeff_and_sq_le (cylDt v)
        (W1p.value (e k : W1p volume Omega 2))).1.aestronglyMeasurable).mul
        ((memLp_cylCoeffH e v k).indicator measurableSet_Ioo.nullMeasurableSet).aestronglyMeasurable
  have hF₁_rewrite : ∀ᵐ t ∂μT, ∀ n : ℕ,
      F₁ n t = if t ∈ Ioo 0 s then ⟪cylDtSlice v t, V n t⟫_ℝ else 0 := by
    filter_upwards [hgood] with t hg
    intro n
    by_cases ht : t ∈ Ioo 0 s
    · simp only [ht, ↓reduceIte]
      dsimp only [F₁, V]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Set.indicator_of_mem ht, inner_smul_right,
        hg.2.2.2.2.1 (W1p.value (e k : W1p volume Omega 2))]
      dsimp only [cylCoeffH]; ring
    · simp only [ht, ↓reduceIte]
      dsimp only [F₁]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Set.indicator_of_notMem ht, mul_zero]
  let f₁ : ℝ → ℝ := fun t ↦ if t ∈ Ioo 0 s then ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ else 0
  have hbd_int : Integrable (fun t ↦ ‖cylDtSlice v t‖ * latNorm t) μT :=
    hnorm_dt_mem.integrable_mul hnorm_lat_mem
  have hbd : ∀ n : ℕ, ∀ᵐ t ∂μT, ‖F₁ n t‖ ≤ ‖cylDtSlice v t‖ * latNorm t := fun n ↦ by
    filter_upwards [hF₁_rewrite, hV_bound] with t hrew hb
    rw [hrew n]
    by_cases ht : t ∈ Ioo 0 s
    · simp only [ht, ↓reduceIte, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (cylDtSlice v t) (V n t)).trans
        (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    · simp only [ht, ↓reduceIte, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hlim : ∀ᵐ t ∂μT, Tendsto (fun n ↦ F₁ n t) atTop (nhds (f₁ t)) := by
    filter_upwards [hF₁_rewrite, hV_lim] with t hrew hVt
    have heq : (fun n ↦ F₁ n t) =
        fun n ↦ if t ∈ Ioo 0 s then ⟪cylDtSlice v t, V n t⟫_ℝ else 0 :=
      funext hrew
    rw [heq]
    dsimp only [f₁]
    by_cases ht : t ∈ Ioo 0 s
    · simp only [ht, ↓reduceIte]
      exact ((continuous_const.inner continuous_id).tendsto (cylValSlice v t)).comp hVt
    · simp only [ht, ↓reduceIte, tendsto_const_nhds]
  have hdom := tendsto_integral_of_dominated_convergence
    (fun t ↦ ‖cylDtSlice v t‖ * latNorm t) hF₁_asm hbd_int hbd hlim
  have hf₁_eq : ∫ t in Ioo 0 T, f₁ t = ∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ := by
    have heq : f₁ = (Ioo 0 s).indicator (fun t ↦ ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ) := by
      ext t; simp [f₁, Set.indicator_apply]
    rw [heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hs.2.le)]
  rwa [hf₁_eq] at hdom

private lemma tendsto_lionsMagenes_F2 {w₁ : Type} (e : w₁ → H10Spatial Omega)
    (coord : w₁ → H10Spatial Omega → ℝ) (F : ℕ → Finset w₁)
    (hcoord_eq : ∀ k u, coord k u = dirichletL2Inner (e k) u + dirichletBilin (e k) u)
    (hsum_bound : ∀ (S : Finset w₁) (u : H10Spatial Omega),
      ‖∑ k ∈ S, coord k u • W1p.value (e k : W1p volume Omega 2)‖ ^ 2 +
        ‖∑ k ∈ S, coord k u • W1p.gradient (e k : W1p volume Omega 2)‖ ^ 2 ≤
        ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2)
    (hG_lim_fn : ∀ u : H10Spatial Omega,
      Tendsto (fun n ↦ ∑ k ∈ F n, coord k u • W1p.gradient (e k : W1p volume Omega 2))
        atTop (nhds (W1p.gradient (u : W1p volume Omega 2))))
    {v : H1Cylinder Omega T} (hv_lat : HasZeroLateralTrace v) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    Tendsto (fun n ↦ ∫ t in Ioo 0 T,
      ∑ k ∈ F n, gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ)
      atTop (nhds (∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ)) := by
  let μT := volume.restrict (Ioo 0 T)
  have hfin_μT : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hgood := cylSlices_good e coord hcoord_eq hv_lat
  let latNorm : ℝ → ℝ := fun t ↦ Real.sqrt (‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2)
  have hnorm_lat_mem : MemLp latNorm 2 μT := memLp_latNorm_slice v
  have hnorm_grad_mem : MemLp (fun t ↦ ‖cylGradSlice v t‖) 2 μT :=
    memLp_norm_slice (memLp_cylCoord_grad_of_H1Cylinder v) (cylGradSlice v)
      fun _ ht ↦ cylGradSlice_eq v ht
  have hlatNorm_int : Integrable latNorm μT := hnorm_lat_mem.integrable one_le_two
  let G : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := fun n t ↦
    ∑ k ∈ F n, cylCoeffH e v k t • W1p.gradient (e k : W1p volume Omega 2)
  have hG_asm : ∀ n : ℕ, AEStronglyMeasurable (G n) μT := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (F n) fun k _ ↦
      (memLp_cylCoeffH e v k).aestronglyMeasurable.smul aestronglyMeasurable_const
  have hG_lim : ∀ᵐ t ∂μT, Tendsto (fun n ↦ G n t) atTop (nhds (cylGradSlice v t)) := by
    filter_upwards [hgood] with t hg
    have hc : ∀ k, cylCoeffH e v k t = coord k (cylLatH10 v t) := hg.2.2.1
    have heq : (fun n ↦ G n t) =
        fun n ↦ ∑ k ∈ F n, coord k (cylLatH10 v t) • W1p.gradient (e k : W1p volume Omega 2) := by
      funext n; dsimp only [G]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    rw [heq, ← hg.2.1]; exact hG_lim_fn (cylLatH10 v t)
  have hG_bound : ∀ᵐ t ∂μT, ∀ n : ℕ, ‖G n t‖ ≤ latNorm t := by
    filter_upwards [hgood] with t hg
    intro n
    have hc : ∀ k, cylCoeffH e v k t = coord k (cylLatH10 v t) := hg.2.2.1
    have hb := hsum_bound (F n) (cylLatH10 v t)
    have hG_eq : G n t =
        ∑ k ∈ F n, coord k (cylLatH10 v t) • W1p.gradient (e k : W1p volume Omega 2) := by
      dsimp only [G]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    rw [← hG_eq, hg.1, hg.2.1] at hb
    have hlat_sq : latNorm t ^ 2 = ‖cylValSlice v t‖ ^ 2 + ‖cylGradSlice v t‖ ^ 2 := by
      dsimp only [latNorm]; exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← hlat_sq] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hb)
  let g_k : w₁ → Lp ℝ 2 μT := fun k ↦
    ((memLp_cylCoeffH e v k).indicator measurableSet_Ioo.nullMeasurableSet).toLp
      ((Ioo 0 s).indicator (cylCoeffH e v k))
  have htail_eq : ∀ k : w₁, ∀ t ∈ Ioo 0 T,
      tailInt T (g_k k) t = ∫ τ in Ioo t s, cylCoeffH e v k τ := by
    intro k t ht
    have hres := Measure.restrict_mono (Ioo_subset_Ioo_left (b := T) ht.1.le) le_rfl (μ := volume)
    have hae : (g_k k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo t T)]
        (Ioo 0 s).indicator (cylCoeffH e v k) :=
      ae_mono hres
        ((memLp_cylCoeffH e v k).indicator measurableSet_Ioo.nullMeasurableSet).coeFn_toLp
    rw [tailInt_def, integral_congr_ae hae, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    rw [Set.indicator_indicator]
    have hinter : Ioo t T ∩ Ioo 0 s = Ioo t s := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩,
        fun ⟨h1, h4⟩ ↦ ⟨⟨h1, h4.trans hs.2⟩, ⟨ht.1.trans h1, h4⟩⟩⟩
    rw [hinter]
  let F₂ : ℕ → ℝ → ℝ := fun n t ↦
    ∑ k ∈ F n, gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ
  have hF₂_asm : ∀ n : ℕ, AEStronglyMeasurable (F₂ n) μT := fun n ↦ by
    refine Finset.aestronglyMeasurable_fun_sum (F n) fun k _ ↦ ?_
    refine ((integrable_tailInt_mul (integrableOn_gradSlice v (e k))
      (g_k k)).aestronglyMeasurable).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
    dsimp only; rw [htail_eq k t ht]
  have hF₂_inner : ∀ᵐ t ∂μT, ∀ n : ℕ,
      F₂ n t = ∫ τ in Ioo t s, ⟪cylGradSlice v t, G n τ⟫_ℝ := by
    filter_upwards [hgood, (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ht)] with t hg ht
    intro n
    have hsub_ts : Ioo t s ⊆ Ioo 0 T := Ioo_subset_Ioo ht.1.le hs.2.le
    have hres_ts : volume.restrict (Ioo t s) ≤ μT := Measure.restrict_mono hsub_ts le_rfl
    have hcoeff_int : ∀ k : w₁,
        Integrable (fun τ ↦
          cylCoeffH e v k τ * ⟪cylGradSlice v t, W1p.gradient (e k : W1p volume Omega 2)⟫_ℝ)
          (volume.restrict (Ioo t s)) := fun k ↦
      (((memLp_cylCoeffH e v k).integrable one_le_two).mono_measure hres_ts).mul_const _
    dsimp only [F₂]
    calc ∑ k ∈ F n, gradSlice v (e k) t * ∫ τ in Ioo t s, cylCoeffH e v k τ
        = ∑ k ∈ F n, ∫ τ in Ioo t s,
            cylCoeffH e v k τ * ⟪cylGradSlice v t, W1p.gradient (e k : W1p volume Omega 2)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hg.2.2.2.2.2 (e k), mul_comm, ← integral_mul_const]
      _ = ∫ τ in Ioo t s, ∑ k ∈ F n,
            cylCoeffH e v k τ * ⟪cylGradSlice v t, W1p.gradient (e k : W1p volume Omega 2)⟫_ℝ :=
          (integral_finsetSum (F n) (f := fun k τ ↦
            cylCoeffH e v k τ * ⟪cylGradSlice v t, W1p.gradient (e k : W1p volume Omega 2)⟫_ℝ)
            fun k _ ↦ hcoeff_int k).symm
      _ = ∫ τ in Ioo t s, ⟪cylGradSlice v t, G n τ⟫_ℝ := by
          refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
          dsimp only [G]
          rw [inner_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (inner_smul_right _ _ _).symm
  let C_lat : ℝ := ∫ τ in Ioo 0 T, latNorm τ
  let f₂ : ℝ → ℝ := fun t ↦ ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ
  have hbd_int : Integrable (fun t ↦ ‖cylGradSlice v t‖ * C_lat) μT :=
    (hnorm_grad_mem.integrable one_le_two).mul_const C_lat
  have hbd : ∀ n : ℕ, ∀ᵐ t ∂μT, ‖F₂ n t‖ ≤ ‖cylGradSlice v t‖ * C_lat := fun n ↦ by
    filter_upwards [hF₂_inner, (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ht)] with t hrew ht
    have hsub_ts : Ioo t s ⊆ Ioo 0 T := Ioo_subset_Ioo ht.1.le hs.2.le
    have hres_ts : volume.restrict (Ioo t s) ≤ μT := Measure.restrict_mono hsub_ts le_rfl
    have hG_asm_ts : AEStronglyMeasurable (fun τ ↦ ⟪cylGradSlice v t, G n τ⟫_ℝ)
        (volume.restrict (Ioo t s)) :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable
        ((hG_asm n).mono_measure hres_ts)
    have hlat_ts : Integrable (fun τ ↦ ‖cylGradSlice v t‖ * latNorm τ)
        (volume.restrict (Ioo t s)) :=
      (hlatNorm_int.mono_measure hres_ts).const_mul _
    have hpt_bd : ∀ᵐ τ ∂volume.restrict (Ioo t s),
        ‖⟪cylGradSlice v t, G n τ⟫_ℝ‖ ≤ ‖cylGradSlice v t‖ * latNorm τ := by
      filter_upwards [ae_mono hres_ts hG_bound] with τ hτ
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (cylGradSlice v t) (G n τ)).trans
        (mul_le_mul_of_nonneg_left (hτ n) (norm_nonneg _))
    have hint_n : Integrable (fun τ ↦ ⟪cylGradSlice v t, G n τ⟫_ℝ)
        (volume.restrict (Ioo t s)) :=
      hlat_ts.mono' hG_asm_ts hpt_bd
    rw [hrew n]
    calc ‖∫ τ in Ioo t s, ⟪cylGradSlice v t, G n τ⟫_ℝ‖
        ≤ ∫ τ in Ioo t s, ‖⟪cylGradSlice v t, G n τ⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioo t s, ‖cylGradSlice v t‖ * latNorm τ :=
          integral_mono_ae hint_n.norm hlat_ts hpt_bd
      _ = ‖cylGradSlice v t‖ * ∫ τ in Ioo t s, latNorm τ := integral_const_mul _ _
      _ ≤ ‖cylGradSlice v t‖ * ∫ τ in Ioo 0 T, latNorm τ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact setIntegral_mono_set hlatNorm_int
            (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hsub_ts.eventuallySubset
  have hlim : ∀ᵐ t ∂μT, Tendsto (fun n ↦ F₂ n t) atTop (nhds (f₂ t)) := by
    filter_upwards [hF₂_inner, (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ht)] with t hrew ht
    have hsub_ts : Ioo t s ⊆ Ioo 0 T := Ioo_subset_Ioo ht.1.le hs.2.le
    have hres_ts : volume.restrict (Ioo t s) ≤ μT := Measure.restrict_mono hsub_ts le_rfl
    have hheq : (fun n ↦ F₂ n t) = fun n ↦ ∫ τ in Ioo t s, ⟪cylGradSlice v t, G n τ⟫_ℝ :=
      funext hrew
    rw [hheq]
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ ‖cylGradSlice v t‖ * latNorm τ)
      (fun n ↦ (continuous_const.inner continuous_id).comp_aestronglyMeasurable
        ((hG_asm n).mono_measure hres_ts))
      ((hlatNorm_int.mono_measure hres_ts).const_mul _)
      (fun n ↦ by
        filter_upwards [ae_mono hres_ts hG_bound] with τ hτ
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (cylGradSlice v t) (G n τ)).trans
          (mul_le_mul_of_nonneg_left (hτ n) (norm_nonneg _)))
      ?_
    filter_upwards [ae_mono hres_ts hG_lim] with τ hτ
    exact ((continuous_const.inner continuous_id).tendsto (cylGradSlice v τ)).comp hτ
  have hdom := tendsto_integral_of_dominated_convergence
    (fun t ↦ ‖cylGradSlice v t‖ * C_lat) hF₂_asm hbd_int hbd hlim
  have hf₂_eq : ∫ t in Ioo 0 T, f₂ t =
      ∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext t
    by_cases ht : t ∈ Ioo 0 s
    · have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hs.2⟩
      rw [Set.indicator_of_mem htT, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_cases htT : t ∈ Ioo 0 T
      · rw [Set.indicator_of_mem htT]
        have hst : s ≤ t := not_lt.1 fun hlt ↦ ht ⟨htT.1, hlt⟩
        have hempty : Ioo t s = ∅ := Set.Ioo_eq_empty (not_lt.2 hst)
        dsimp only [f₂]; rw [hempty, setIntegral_empty]
      · rw [Set.indicator_of_notMem htT]
  rwa [hf₂_eq] at hdom

private lemma lionsMagenes_energy_identity {v : H1Cylinder Omega T}
    (hv_lat : HasZeroLateralTrace v) (hv_vel : HasZeroInitVelocity v 0)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    (∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ) +
      (∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ) = 0 := by
  classical
  obtain ⟨w₁, _, e, coord, F, hcoord_eq, hsum_bound, hV_lim_fn, hG_lim_fn⟩ :=
    exists_countable_h10_exhaustion Omega
  have hF₁_lim := tendsto_lionsMagenes_F1 e coord F hcoord_eq hsum_bound hV_lim_fn hv_lat hs
  have hF₂_lim := tendsto_lionsMagenes_F2 e coord F hcoord_eq hsum_bound hG_lim_fn hv_lat hs
  exact tendsto_nhds_unique (hF₁_lim.add hF₂_lim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
      (lionsMagenes_partial_sum_eq_zero e hv_vel hs (F n)).symm))

private lemma aestronglyMeasurable_cylGradSlice {v : H1Cylinder Omega T}
    (hv_lat : HasZeroLateralTrace v) :
    AEStronglyMeasurable (cylGradSlice v) (volume.restrict (Ioo 0 T)) := by
  classical
  let μT := volume.restrict (Ioo 0 T)
  obtain ⟨w₁, _, e, coord, F, hcoord_eq, _, _, hG_lim_fn⟩ :=
    exists_countable_h10_exhaustion Omega
  let G : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := fun n t ↦
    ∑ k ∈ F n, cylCoeffH e v k t • W1p.gradient (e k : W1p volume Omega 2)
  have hG_asm : ∀ n : ℕ, AEStronglyMeasurable (G n) μT := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (F n) fun k _ ↦
      (memLp_cylCoeffH e v k).aestronglyMeasurable.smul aestronglyMeasurable_const
  have hG_lim : ∀ᵐ t ∂μT, Tendsto (fun n ↦ G n t) atTop (nhds (cylGradSlice v t)) := by
    filter_upwards [cylSlices_good e coord hcoord_eq hv_lat] with t hg'
    have hc : ∀ k, cylCoeffH e v k t = coord k (cylLatH10 v t) := hg'.2.2.1
    have heq : (fun n ↦ G n t) =
        fun n ↦ ∑ k ∈ F n, coord k (cylLatH10 v t) • W1p.gradient (e k : W1p volume Omega 2) := by
      funext n; dsimp only [G]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    rw [heq, ← hg'.2.1]; exact hG_lim_fn (cylLatH10 v t)
  exact aestronglyMeasurable_of_tendsto_ae atTop hG_asm hG_lim

private theorem eq_zero_of_pos (hT : 0 < T) {v : H1Cylinder Omega T}
    (hv_lat : HasZeroLateralTrace v) (hv_init : HasZeroInitTrace v)
    (hv_vel : HasZeroInitVelocity v 0) : v = 0 := by
  classical
  let μT := volume.restrict (Ioo 0 T)
  have hfin_μT : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hgradSlice_mem : MemLp (cylGradSlice v) 2 μT := by
    have hg := memLp_cylCoord_grad_of_H1Cylinder v
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_cylGradSlice hv_lat)]
    exact integrable_norm_sq_slice hg (cylGradSlice v) fun _ ht ↦ cylGradSlice_eq v ht
  have hgradSlice_int : Integrable (cylGradSlice v) μT := hgradSlice_mem.integrable one_le_two
  have hs_vanish : ∀ s ∈ Ioo 0 T,
      (∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ) +
        (∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ) = 0 :=
    fun s hs ↦ lionsMagenes_energy_identity hv_lat hv_vel hs
  have hs_nonneg_grad : ∀ s ∈ Ioo 0 T,
      0 ≤ ∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪cylGradSlice v t, cylGradSlice v τ⟫_ℝ := by
    intro s hs
    have hgrad_s : Integrable (cylGradSlice v) (volume.restrict (Ioo 0 s)) :=
      hgradSlice_int.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2.le) le_rfl)
    have h2 := two_mul_integral_lt_inner_eq_norm_sq hs.1 hgrad_s
    nlinarith [sq_nonneg ‖∫ t in Ioo 0 s, cylGradSlice v t‖]
  have hgood : ∀ᵐ t ∂μT,
      (∀ φ : L2Spatial Omega, cylTimeCoeff (cylVal v) φ t = ⟪cylValSlice v t, φ⟫_ℝ) ∧
      (∀ φ : L2Spatial Omega, cylTimeCoeff (cylDt v) φ t = ⟪cylDtSlice v t, φ⟫_ℝ) := by
    have hv_mem := ae_memLp_slice_of_memLp_prod (memLp_cylCoord_of_L2Cylinder (T := T) (cylVal v))
    have hd_mem := ae_memLp_slice_of_memLp_prod (memLp_cylCoord_of_L2Cylinder (T := T) (cylDt v))
    filter_upwards [hv_mem, hd_mem] with t hmv hmd
    refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
    · rw [cylValSlice_eq v hmv, cylTimeCoeff_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmv.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    · rw [cylDtSlice_eq v hmd, cylTimeCoeff_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmd.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (L2Spatial Omega) := Lp.SecondCountableTopology
  obtain ⟨w₂, bL2, _⟩ := exists_hilbertBasis ℝ (L2Spatial Omega)
  have : Countable w₂ := HilbertBasis.countable_of_separableSpace bL2
  have hs_mode0 : ∀ s ∈ Ioo 0 T, ∀ m : w₂,
      ∫ t in Ioo 0 s, cylTimeCoeff (cylDt v) (bL2 m) t = 0 := by
    intro s hs
    let μs := volume.restrict (Ioo 0 s)
    have hres_s : μs ≤ μT := Measure.restrict_mono (Ioo_subset_Ioo_right hs.2.le) le_rfl
    let term : w₂ → ℝ → ℝ := fun m t ↦
      cylTimeCoeff (cylDt v) (bL2 m) t * cylTimeCoeff (cylVal v) (bL2 m) t
    have hterm_asm : ∀ m : w₂, AEStronglyMeasurable (term m) μs := fun m ↦
      ((memLp_cylTimeCoeff_and_sq_le (cylDt v) (bL2 m)).1.mono_measure
        hres_s).aestronglyMeasurable.mul
        ((memLp_cylTimeCoeff_and_sq_le (cylVal v) (bL2 m)).1.mono_measure
          hres_s).aestronglyMeasurable
    have hterm_int : ∀ m : w₂, Integrable (term m) μs := fun m ↦
      ((memLp_cylTimeCoeff_and_sq_le (cylDt v) (bL2 m)).1.mono_measure hres_s).integrable_mul
        ((memLp_cylTimeCoeff_and_sq_le (cylVal v) (bL2 m)).1.mono_measure hres_s)
    let bound : w₂ → ℝ := fun m ↦
      ((∫ t in Ioo 0 T, (cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2) +
        (∫ t in Ioo 0 T, (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2)) / 2
    have hbound_nn : ∀ m : w₂, 0 ≤ bound m := fun m ↦
      div_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num)
    have hbound_summ : Summable bound :=
      (((summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq bL2 (cylDt v)).1.add
        (summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq bL2 (cylVal v)).1).div_const 2)
    have hterm_bd : ∀ m : w₂, ∫⁻ t in Ioo 0 s, ‖term m t‖ₑ ∂volume ≤ ENNReal.ofReal (bound m) := by
      intro m
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int m)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_int : Integrable (fun t ↦ (cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2) μT := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_cylTimeCoeff_and_sq_le (cylDt v) (bL2 m)).1.norm.integrable_sq
      have hv_int : Integrable (fun t ↦ (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) μT := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_cylTimeCoeff_and_sq_le (cylVal v) (bL2 m)).1.norm.integrable_sq
      have havg_int : Integrable (fun t ↦ ((cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2 +
          (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) / 2) μT :=
        ((hd_int.add hv_int).div_const 2).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
      calc ∫ t in Ioo 0 s, ‖term m t‖
          ≤ ∫ t in Ioo 0 s,
              ((cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2 +
                (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) / 2 := by
            refine integral_mono_ae (hterm_int m).norm (havg_int.mono_measure hres_s)
              (Eventually.of_forall fun t ↦ ?_)
            dsimp only [term]
            rw [Real.norm_eq_abs, abs_mul]
            nlinarith [sq_nonneg (|cylTimeCoeff (cylDt v) (bL2 m) t| -
              |cylTimeCoeff (cylVal v) (bL2 m) t|), sq_abs (cylTimeCoeff (cylDt v) (bL2 m) t),
              sq_abs (cylTimeCoeff (cylVal v) (bL2 m) t)]
        _ ≤ ∫ t in Ioo 0 T,
              ((cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2 +
                (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) / 2 :=
            setIntegral_mono_set havg_int (Eventually.of_forall fun _ ↦ by positivity)
              (Ioo_subset_Ioo_right hs.2.le).eventuallySubset
        _ = bound m := by
            rw [integral_div, integral_add hd_int hv_int]
    have htsum_ne_top : ∑' m : w₂, ∫⁻ t in Ioo 0 s, ‖term m t‖ₑ ∂volume ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_bd)
      rw [← ENNReal.ofReal_tsum_of_nonneg hbound_nn hbound_summ]
      exact ENNReal.ofReal_ne_top
    have hT1_tsum : ∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ =
        ∑' m : w₂, ∫ t in Ioo 0 s, term m t := by
      have hae : (fun t ↦ ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ) =ᵐ[μs]
          fun t ↦ ∑' m : w₂, term m t := by
        filter_upwards [ae_mono hres_s hgood] with t hg
        have hparseval := bL2.tsum_inner_mul_inner (cylDtSlice v t) (cylValSlice v t)
        rw [← hparseval]
        refine tsum_congr fun m ↦ ?_
        dsimp only [term]
        rw [hg.1 (bL2 m), hg.2 (bL2 m), real_inner_comm (cylValSlice v t) (bL2 m)]
      rw [integral_congr_ae hae]
      exact integral_tsum hterm_asm htsum_ne_top
    have hterm_sq : ∀ m : w₂, ∫ t in Ioo 0 s, term m t =
        (1 / 2 : ℝ) * (∫ t in Ioo 0 s, cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2 := by
      intro m
      have hae_ftc := ae_mono hres_s
        (cylTimeCoeff_cylVal_ae_eq_integral_of_hasZeroInitTrace hT hv_init (bL2 m))
      have hae_m : term m =ᵐ[μs] fun t ↦
          cylTimeCoeff (cylDt v) (bL2 m) t *
            ∫ τ in (0 : ℝ)..t, cylTimeCoeff (cylDt v) (bL2 m) τ := by
        filter_upwards [hae_ftc] with t ht
        dsimp only [term]
        rw [ht]
      rw [integral_congr_ae hae_m]
      have hd_s : Integrable (cylTimeCoeff (cylDt v) (bL2 m)) μs :=
        ((memLp_cylTimeCoeff_and_sq_le (cylDt v) (bL2 m)).1.mono_measure hres_s).integrable
          one_le_two
      have h2 := two_mul_integral_mul_intervalIntegral_eq_sq hs.1 hd_s
      linarith
    have hT1_nn : 0 ≤ ∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ := by
      rw [hT1_tsum]
      refine tsum_nonneg fun m ↦ ?_
      rw [hterm_sq m]; positivity
    have hT1_zero : ∫ t in Ioo 0 s, ⟪cylDtSlice v t, cylValSlice v t⟫_ℝ = 0 :=
      le_antisymm (by linarith [hs_vanish s hs, hs_nonneg_grad s hs]) hT1_nn
    rw [hT1_tsum] at hT1_zero
    have hsumm_term : Summable (fun m : w₂ ↦ ∫ t in Ioo 0 s, term m t) :=
      Summable.of_nonneg_of_le (fun m ↦ by rw [hterm_sq m]; positivity)
        (fun m ↦ by
          have h1 : ∫ t in Ioo 0 s, term m t ≤ ∫ t in Ioo 0 s, ‖term m t‖ :=
            integral_mono (hterm_int m) (hterm_int m).norm fun t ↦ Real.le_norm_self _
          have h2 : ENNReal.ofReal (∫ t in Ioo 0 s, ‖term m t‖) ≤ ENNReal.ofReal (bound m) := by
            rw [ofReal_integral_norm_eq_lintegral_eNorm (hterm_int m)]
            exact hterm_bd m
          exact h1.trans ((ENNReal.ofReal_le_ofReal_iff (hbound_nn m)).1 h2))
        hbound_summ
    intro m
    have hm_le : ∫ t in Ioo 0 s, term m t ≤ ∑' k : w₂, ∫ t in Ioo 0 s, term k t :=
      hsumm_term.le_tsum m fun k _ ↦ by rw [hterm_sq k]; positivity
    have hm_nn : 0 ≤ ∫ t in Ioo 0 s, term m t := by rw [hterm_sq m]; positivity
    have hm_zero : ∫ t in Ioo 0 s, term m t = 0 := le_antisymm (hm_le.trans_eq hT1_zero) hm_nn
    rw [hterm_sq m] at hm_zero
    nlinarith [sq_eq_zero_iff.1
      (by linarith : (∫ t in Ioo 0 s, cylTimeCoeff (cylDt v) (bL2 m) t) ^ 2 = 0)]
  have hmode_val_zero : ∀ m : w₂, cylTimeCoeff (cylVal v) (bL2 m) =ᵐ[μT] 0 := by
    intro m
    filter_upwards [cylTimeCoeff_cylVal_ae_eq_integral_of_hasZeroInitTrace hT hv_init (bL2 m),
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ hs)] with s hs_eq hs
    rw [hs_eq, intervalIntegral.integral_of_le hs.1.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, hs_mode0 s hs m, Pi.zero_apply]
  obtain ⟨_, hparseval⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq bL2 (cylVal v)
  have htsum0 : ∑' m : w₂, ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2 = 0 := by
    have hzero_fn : (fun m : w₂ ↦ ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) =
        fun _ ↦ 0 := by
      ext m
      have hae : (fun t ↦ (cylTimeCoeff (cylVal v) (bL2 m) t) ^ 2) =ᵐ[μT] fun _ ↦ 0 :=
        (hmode_val_zero m).mono fun _ ht ↦ by
          dsimp only at ht ⊢; rw [ht, Pi.zero_apply, sq, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero_fn, tsum_zero]
  rw [htsum0, sq_eq_zero_iff, norm_eq_zero] at hparseval
  exact eq_zero_of_cylVal_eq_zero hparseval

/-- **Unconditional Lions–Magenes uniqueness in $H^1_{0;0,}(Q;\square)$ (`zank.tex`, lines
156–168).** Every $v \in H^1(Q)$ with homogeneous lateral trace, homogeneous initial trace
$v(\cdot, 0) = 0$, and homogeneous initial velocity $\partial_t v(\cdot, 0) = 0$ vanishes
identically, for arbitrary spatial dimension $d \in \mathbb{N}$, arbitrary open set
$\Omega \subseteq \mathbb{R}^d$, and arbitrary $T \in \mathbb{R}$. -/
theorem eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero
    {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ} {v : H1Cylinder Omega T}
    (hv_lat : HasZeroLateralTrace v) (hv_init : HasZeroInitTrace v)
    (hv_vel : HasZeroInitVelocity v 0) :
    v = 0 := by
  by_cases hT : 0 < T
  · exact eq_zero_of_pos hT hv_lat hv_init hv_vel
  · exact eq_zero_of_not_pos hT v

end WaveUniqueness

end Papers.arxiv_2512_23807

end
