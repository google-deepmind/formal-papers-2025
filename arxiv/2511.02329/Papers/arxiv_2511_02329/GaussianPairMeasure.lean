module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.GaussianComplexity

import Papers.arxiv_2511_02329.ExactRecovery
import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Measurability and Pairwise Probability Bounds for Gaussian Erdős–Rényi Sampling

This module provides the measurability and per-pair probabilistic concentration bounds needed in
`GaussianSampleComplexity.lean` to derive $\mu \ge c_\mu / \sqrt{\log n}$ directly from i.i.d.
standard 3D Gaussian camera locations $\mathbf{t}_i^* \sim \mathcal{N}(0, I_3)$ and the
Erdős–Rényi + independent edge-corruption model `erMeasure n p q`:

1. `measurable_pairOrthoBasis_apply`: measurability of the canonical orthonormal pair frame
   `pairOrthoBasis (tStar u) (tStar v)` as a function of `tStar`.
2. `pair_fixed_basis_prob_le`: conditioning on `(tStar i, tStar j)`, proves by multiplicative
   Chernoff concentration that more than `|K| / 4` vertices `k ∈ K` lie in the cylinder /
   anti-concentration region for a fixed $S^1$ net direction `φ`, with failure probability at most
   `exp (-|K| / 16)`.
3. `gaussian_collision_prob_zero`: shows `tStar i = tStar j` for distinct `i, j` has probability `0`
   under `gaussianCameraMeasure n`.
4. `gaussian_er_goodCommonNeighbors_lower_tail`: proves the lower tail bound
   `P(|G_{ij}| ≤ (n / 16) p^2) ≤ exp (-(n / 64) p^2)` under `erMeasure n p q` when `q ≤ 1 / 2`.
-/

public section

namespace Papers.arxiv_2511_02329

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### 1. Measurability of `pairOrthoBasis` and Fixed-Pair Anti-Concentration -/

private lemma continuous_euc3_cross :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.cross p.2) := by
  have hcoord : ∀ idx : Fin 3,
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        WithLp.ofLp (p.1.cross p.2) idx) := by
    intro idx
    simp_rw [EuclideanSpace.ofLp_cross, crossProduct]
    fin_cases idx <;> dsimp only <;> fun_prop
  have hof : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      WithLp.ofLp (p.1.cross p.2)) := continuous_pi hcoord
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hof

private lemma measurable_euc3_cross :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.cross p.2) :=
  continuous_euc3_cross.measurable

private lemma measurable_pairOrthoBasisVecs :
    Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).1) ∧
      Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).2) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hcross_x : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ e₁.cross x) :=
    measurable_euc3_cross.comp (measurable_id.prodMk measurable_const)
  have hset : MeasurableSet {e₁ : EuclideanSpace ℝ (Fin 3) | e₁.cross x = 0} :=
    hcross_x (measurableSet_singleton 0)
  have hw : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦
      if e₁.cross x = 0 then y else x) :=
    Measurable.ite hset measurable_const measurable_const
  have hcw : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦
      e₁.cross (if e₁.cross x = 0 then y else x)) :=
    measurable_euc3_cross.comp (measurable_id.prodMk hw)
  have he₂_raw : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦
      ‖e₁.cross (if e₁.cross x = 0 then y else x)‖⁻¹ •
        (e₁.cross (if e₁.cross x = 0 then y else x))) :=
    hcw.norm.inv.smul hcw
  have he₂_eq : (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).1) =
      fun e₁ ↦ ‖e₁.cross (if e₁.cross x = 0 then y else x)‖⁻¹ •
        (e₁.cross (if e₁.cross x = 0 then y else x)) :=
    funext fun e₁ ↦ by rw [pairOrthoBasisVecs_def]
  have he₂ : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).1) :=
    he₂_eq ▸ he₂_raw
  have he₃_raw : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦
      e₁.cross (pairOrthoBasisVecs e₁).1) :=
    measurable_euc3_cross.comp (measurable_id.prodMk he₂)
  have he₃_eq : (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).2) =
      fun e₁ ↦ e₁.cross (pairOrthoBasisVecs e₁).1 :=
    funext fun e₁ ↦ by rw [pairOrthoBasisVecs_def]
  have he₃ : Measurable (fun e₁ : EuclideanSpace ℝ (Fin 3) ↦ (pairOrthoBasisVecs e₁).2) :=
    he₃_eq ▸ he₃_raw
  exact ⟨he₂, he₃⟩

/-- Measurability of the `idx`-th vector of `pairOrthoBasis (tStar i) (tStar j)` as a function of
`tStar : Fin n → EuclideanSpace ℝ (Fin 3)`. -/
lemma measurable_pairOrthoBasis_apply {n : ℕ} (i j : Fin n) (idx : Fin 3) :
    Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
      pairOrthoBasis (tStar i) (tStar j) idx) := by
  have heq : (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
      pairOrthoBasis (tStar i) (tStar j) idx) =
      fun tStar ↦
        if tStar i = tStar j then EuclideanSpace.basisFun (Fin 3) ℝ idx
        else
          let e₁ := ‖tStar i - tStar j‖⁻¹ • (tStar i - tStar j)
          ![e₁, (pairOrthoBasisVecs e₁).1, (pairOrthoBasisVecs e₁).2] idx :=
    funext fun tStar ↦ pairOrthoBasis_apply (tStar i) (tStar j) idx
  rw [heq]
  have hdiff : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar i - tStar j) :=
    (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hset : MeasurableSet {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar i = tStar j} := by
    have hpre : (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar i - tStar j) ⁻¹' {0} =
        {tStar | tStar i = tStar j} := by
      ext tStar
      simp [sub_eq_zero]
    rw [← hpre]
    exact hdiff (measurableSet_singleton 0)
  have he₁ : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
      ‖tStar i - tStar j‖⁻¹ • (tStar i - tStar j)) :=
    hdiff.norm.inv.smul hdiff
  refine Measurable.ite hset measurable_const ?_
  fin_cases idx
  · exact he₁
  · exact measurable_pairOrthoBasisVecs.1.comp he₁
  · exact measurable_pairOrthoBasisVecs.2.comp he₁

private lemma exists_pi_split {ι : Type*} [Fintype ι]
    (μ : ι → Measure (EuclideanSpace ℝ (Fin 3))) [∀ i, IsProbabilityMeasure (μ i)]
    (P : ι → Prop) [DecidablePred P] :
    ∃ (μ₁ : Measure (Subtype P → EuclideanSpace ℝ (Fin 3)))
      (μ₂ : Measure ({i // ¬ P i} → EuclideanSpace ℝ (Fin 3))),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ EuclideanSpace ℝ (Fin 3)) P)
        (Measure.pi μ) (μ₁.prod μ₂) ∧
      (∀ (i : {i // ¬ P i}), MeasurePreserving (Function.eval i) μ₂ (μ i.1)) ∧
      (∀ U : {i // ¬ P i} → Set (EuclideanSpace ℝ (Fin 3)),
        μ₂ (Set.univ.pi U) = ∏ idx, μ idx.1 (U idx)) :=
  ⟨_, _, inferInstance, inferInstance, measurePreserving_piEquivPiSubtypeProd _ P,
    fun i ↦ measurePreserving_eval _ i, fun U ↦ Measure.pi_pi (fun i : {i // ¬ P i} ↦ μ i.1) U⟩

/-- Fixed-pair witness-concentration bound on `gaussianCameraMeasure n`: for distinct `i, j` and
any subset `K` disjoint from `{i, j}`, with probability at least `1 - exp (-|K| / 16)`, more than
`|K| / 4` vertices `k ∈ K` satisfy both the cylindrical bound
`√(⟪tStar k, b 1⟫^2 + ⟪tStar k, b 2⟫^2) ≤ 4` and the anti-concentration bound
`1 / 4 ≤ |⟪tStar k - tStar i, sin φ • b 1 - cos φ • b 2⟫|`, where `b = pairOrthoBasis (tStar i)
(tStar j)`. -/
lemma pair_fixed_basis_prob_le {n : ℕ} (K : Finset (Fin n)) (i j : Fin n)
    (hij : i ≠ j) (hiK : i ∉ K) (hjK : j ∉ K) (φ : ℝ) :
    (gaussianCameraMeasure n).real
      {tStar | tStar i ≠ tStar j ∧
        ((K.filter fun k ↦
          Real.sqrt (⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 1⟫_ℝ ^ 2 +
            ⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪tStar k - tStar i,
            Real.sin φ • pairOrthoBasis (tStar i) (tStar j) 1 -
              Real.cos φ • pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ|).card : ℝ) ≤
          (K.card : ℝ) / 4} ≤
      Real.exp (-(K.card : ℝ) / 16) := by
  let RSet : Finset (Fin n) := {i, j}
  let P : Fin n → Prop := fun k ↦ k ∈ RSet
  classical
  let Φ := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) P
  obtain ⟨μ₁, μ₂, hμ₁_prob, hμ₂_prob, hmp_pi, hev_sub, hpi_split⟩ :=
    exists_pi_split (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) P
  have hmp : MeasurePreserving Φ (gaussianCameraMeasure n) (μ₁.prod μ₂) := by
    rw [gaussianCameraMeasure_eq_pi]
    exact hmp_pi
  have hiP : P i := Finset.mem_insert_self i {j}
  have hjP : P j := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  let iR : {k : Fin n // P k} := ⟨i, hiP⟩
  let jR : {k : Fin n // P k} := ⟨j, hjP⟩
  have hk_notP : ∀ k ∈ K, ¬ P k := fun k hk hP ↦ by
    rcases Finset.mem_insert.mp hP with rfl | hmem
    · exact hiK hk
    · rw [Finset.mem_singleton.mp hmem] at hk
      exact hjK hk
  let KSub := {k : Fin n // k ∈ K}
  let toSub : KSub → {k : Fin n // ¬ P k} := fun k ↦ ⟨k.1, hk_notP k.1 k.2⟩
  have htoSub_inj : Function.Injective toSub := fun a b h ↦ by
    have h' : (toSub a).1 = (toSub b).1 := congrArg Subtype.val h
    exact Subtype.ext h'
  let PProd := ({k : Fin n // P k} → EuclideanSpace ℝ (Fin 3)) ×
    ({k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3))
  let A : Set PProd :=
    {p | p.1 iR ≠ p.1 jR ∧
      ((Finset.univ.filter fun k : KSub ↦
        Real.sqrt (⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ ^ 2 +
          ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ ^ 2) ≤ 4 ∧
        1 / 4 ≤ |⟪p.2 (toSub k) - p.1 iR,
          Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
            Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ|).card : ℝ) ≤
        (K.card : ℝ) / 4}
  let E_orig : Set (Fin n → EuclideanSpace ℝ (Fin 3)) :=
    {tStar | tStar i ≠ tStar j ∧
      ((K.filter fun k ↦
        Real.sqrt (⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 1⟫_ℝ ^ 2 +
          ⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ ^ 2) ≤ 4 ∧
        1 / 4 ≤ |⟪tStar k - tStar i,
          Real.sin φ • pairOrthoBasis (tStar i) (tStar j) 1 -
            Real.cos φ • pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ|).card : ℝ) ≤
        (K.card : ℝ) / 4}
  have hpre_eq : Φ ⁻¹' A = E_orig := by
    ext tStar
    have hcard : (Finset.univ.filter fun k : KSub ↦
        Real.sqrt (⟪tStar k.1, pairOrthoBasis (tStar i) (tStar j) 1⟫_ℝ ^ 2 +
          ⟪tStar k.1, pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ ^ 2) ≤ 4 ∧
        1 / 4 ≤ |⟪tStar k.1 - tStar i,
          Real.sin φ • pairOrthoBasis (tStar i) (tStar j) 1 -
            Real.cos φ • pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ|).card =
        (K.filter fun k ↦
          Real.sqrt (⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 1⟫_ℝ ^ 2 +
            ⟪tStar k, pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪tStar k - tStar i,
            Real.sin φ • pairOrthoBasis (tStar i) (tStar j) 1 -
              Real.cos φ • pairOrthoBasis (tStar i) (tStar j) 2⟫_ℝ|).card := by
      refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨k.2, hk⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro k hk
        simp only [Finset.mem_filter] at hk
        exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    dsimp only [A, E_orig, Φ]
    rw [Set.mem_preimage, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    dsimp only [toSub, iR, jR]
    rw [hcard]
  have hA_meas : MeasurableSet A := by
    have hm_ne : MeasurableSet {p : PProd | p.1 iR ≠ p.1 jR} := by
      have hdiff : Measurable (fun p : PProd ↦ p.1 iR - p.1 jR) :=
        ((measurable_pi_apply iR).comp measurable_fst).sub
          ((measurable_pi_apply jR).comp measurable_fst)
      have h0 : MeasurableSet ((fun p : PProd ↦ p.1 iR - p.1 jR) ⁻¹' {0}) :=
        hdiff (measurableSet_singleton 0)
      have hcompl : {p : PProd | p.1 iR ≠ p.1 jR} =
          ((fun p : PProd ↦ p.1 iR - p.1 jR) ⁻¹' {0})ᶜ := by
        ext p; simp [sub_eq_zero]
      rw [hcompl]
      exact h0.compl
    have hm_b : ∀ idx : Fin 3,
        Measurable (fun p : PProd ↦ pairOrthoBasis (p.1 iR) (p.1 jR) idx) := fun idx ↦ by
      let proj : PProd → (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
        fun p idx2 ↦ if idx2 = 0 then p.1 iR else p.1 jR
      have hproj : Measurable proj := by
        rw [measurable_pi_iff]
        intro idx2
        fin_cases idx2 <;> dsimp [proj]
        · exact (measurable_pi_apply iR).comp measurable_fst
        · exact (measurable_pi_apply jR).comp measurable_fst
      exact (measurable_pairOrthoBasis_apply (n := 2) 0 1 idx).comp hproj
    have hm_term : ∀ k : KSub, Measurable (fun p : PProd ↦
        if Real.sqrt (⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ ^ 2 +
              ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ ^ 2) ≤ 4 ∧
            1 / 4 ≤ |⟪p.2 (toSub k) - p.1 iR,
              Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
                Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ|
        then (1 : ℝ) else 0) := fun k ↦ by
      have hm_pk : Measurable (fun p : PProd ↦ p.2 (toSub k)) :=
        (measurable_pi_apply (toSub k)).comp measurable_snd
      have hm_pi : Measurable (fun p : PProd ↦ p.1 iR) :=
        (measurable_pi_apply iR).comp measurable_fst
      have hm_in1 : Measurable (fun p : PProd ↦
          ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ) :=
        continuous_inner.measurable.comp (hm_pk.prodMk (hm_b 1))
      have hm_in2 : Measurable (fun p : PProd ↦
          ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ) :=
        continuous_inner.measurable.comp (hm_pk.prodMk (hm_b 2))
      have hm_sqrt : MeasurableSet {p : PProd | Real.sqrt
          (⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ ^ 2 +
            ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ ^ 2) ≤ 4} :=
        measurableSet_le (((hm_in1.pow_const 2).add (hm_in2.pow_const 2)).sqrt) measurable_const
      have hm_uPerp : Measurable (fun p : PProd ↦
          Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
            Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2) :=
        ((hm_b 1).const_smul (Real.sin φ)).sub ((hm_b 2).const_smul (Real.cos φ))
      have hm_anti : MeasurableSet {p : PProd | (1 / 4 : ℝ) ≤ |⟪p.2 (toSub k) - p.1 iR,
          Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
            Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            (continuous_inner.measurable.comp ((hm_pk.sub hm_pi).prodMk hm_uPerp)))
      exact Measurable.ite (hm_sqrt.inter hm_anti) measurable_const measurable_const
    have hm_sum : Measurable (fun p : PProd ↦
        ∑ k : KSub,
          if Real.sqrt (⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ ^ 2 +
                ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ ^ 2) ≤ 4 ∧
              1 / 4 ≤ |⟪p.2 (toSub k) - p.1 iR,
                Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
                  Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ|
          then (1 : ℝ) else 0) :=
      Finset.measurable_sum Finset.univ fun k _ ↦ hm_term k
    have hA_eq : A =
        {p : PProd | p.1 iR ≠ p.1 jR} ∩
          {p : PProd | (∑ k : KSub,
            if Real.sqrt (⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 1⟫_ℝ ^ 2 +
                  ⟪p.2 (toSub k), pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ ^ 2) ≤ 4 ∧
                1 / 4 ≤ |⟪p.2 (toSub k) - p.1 iR,
                  Real.sin φ • pairOrthoBasis (p.1 iR) (p.1 jR) 1 -
                    Real.cos φ • pairOrthoBasis (p.1 iR) (p.1 jR) 2⟫_ℝ|
            then (1 : ℝ) else 0) ≤ (K.card : ℝ) / 4} := by
      ext p
      dsimp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      simp [Nat.cast_ite]
    rw [hA_eq]
    exact hm_ne.inter (measurableSet_le hm_sum measurable_const)
  have hslice : ∀ tR : {k : Fin n // P k} → EuclideanSpace ℝ (Fin 3),
      μ₂ (Prod.mk tR ⁻¹' A) ≤ ENNReal.ofReal (Real.exp (-(K.card : ℝ) / 16)) := by
    intro tR
    by_cases hij_val : tR iR = tR jR
    · have hempty : Prod.mk tR ⁻¹' A = ∅ := by
        ext tC
        dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hne, -⟩
        exact absurd hij_val hne
      rw [hempty, measure_empty]
      exact bot_le
    · let b := pairOrthoBasis (tR iR) (tR jR)
      let uPerp : EuclideanSpace ℝ (Fin 3) := Real.sin φ • b 1 - Real.cos φ • b 2
      let c : ℝ := ⟪tR iR, uPerp⟫_ℝ
      let GoodV : Set (EuclideanSpace ℝ (Fin 3)) :=
        {v | Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2) ≤ 4 ∧ 1 / 4 ≤ |⟪v, uPerp⟫_ℝ - c|}
      have hGoodV_meas : MeasurableSet GoodV :=
        (measurableSet_le (((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) ↦
          ⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2).sqrt)) measurable_const).inter
          (measurableSet_le measurable_const ((by fun_prop : Measurable fun v :
            EuclideanSpace ℝ (Fin 3) ↦ |⟪v, uPerp⟫_ℝ - c|)))
      let X : KSub → ({k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3)) → ℝ :=
        fun k tC ↦ if tC (toSub k) ∈ GoodV then 1 else 0
      have hX_meas : ∀ k : KSub, Measurable (X k) := fun k ↦
        Measurable.ite ((measurable_pi_apply (toSub k)) hGoodV_meas)
          measurable_const measurable_const
      have hX_indep : ProbabilityTheory.iIndepFun X μ₂ := by
        rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s S hS
        classical
        let U : {k : Fin n // ¬ P k} → Set (EuclideanSpace ℝ (Fin 3)) := fun idx ↦
          if h : ∃ k : KSub, k ∈ s ∧ toSub k = idx then
            let k := Classical.choose h
            (fun v : EuclideanSpace ℝ (Fin 3) ↦ if v ∈ GoodV then (1 : ℝ) else 0) ⁻¹' S k
          else Set.univ
        have hinter_pi : (⋂ k ∈ s, X k ⁻¹' S k) = Set.univ.pi U := by
          ext tC
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
          constructor
          · intro h idx
            by_cases hex : ∃ k : KSub, k ∈ s ∧ toSub k = idx
            · dsimp [U]
              simp only [hex, ↓reduceDIte]
              have hspec := Classical.choose_spec hex
              have h1 := h _ hspec.1
              dsimp [X] at h1
              rwa [hspec.2] at h1
            · dsimp [U]
              simp only [hex, ↓reduceDIte]
              exact Set.mem_univ _
          · intro h k hk
            have hex : ∃ k' : KSub, k' ∈ s ∧ toSub k' = toSub k := ⟨k, hk, rfl⟩
            have hidx := h (toSub k)
            dsimp [U] at hidx
            simp only [hex, ↓reduceDIte] at hidx
            have hspec := Classical.choose_spec hex
            have hkeq : Classical.choose hex = k := htoSub_inj hspec.2
            rw [hkeq] at hidx
            exact hidx
        have hpre_k : ∀ k ∈ s,
            μ₂ (X k ⁻¹' S k) = stdGaussian (EuclideanSpace ℝ (Fin 3))
              ((fun v : EuclideanSpace ℝ (Fin 3) ↦ if v ∈ GoodV then (1 : ℝ) else 0) ⁻¹' S k) := by
          intro k _
          have hev := hev_sub (toSub k)
          have hS_meas : MeasurableSet
              ((fun v : EuclideanSpace ℝ (Fin 3) ↦ if v ∈ GoodV then (1 : ℝ) else 0) ⁻¹' S k) :=
            (Measurable.ite hGoodV_meas measurable_const measurable_const) (hS k ‹_›)
          exact hev.measure_preimage hS_meas.nullMeasurableSet
        have hpi_meas : μ₂ (Set.univ.pi U) =
            ∏ idx : {k : Fin n // ¬ P k}, stdGaussian (EuclideanSpace ℝ (Fin 3)) (U idx) :=
          hpi_split U
        rw [hinter_pi, hpi_meas]
        have hU_ite : ∀ idx : {k : Fin n // ¬ P k},
            stdGaussian (EuclideanSpace ℝ (Fin 3)) (U idx) =
              if h : idx ∈ s.image toSub then
                stdGaussian (EuclideanSpace ℝ (Fin 3))
                  ((fun v : EuclideanSpace ℝ (Fin 3) ↦ if v ∈ GoodV then (1 : ℝ) else 0) ⁻¹'
                    S (Classical.choose (Finset.mem_image.mp h)))
              else 1 := by
          intro idx
          by_cases hmem : idx ∈ s.image toSub
          · have hex : ∃ k : KSub, k ∈ s ∧ toSub k = idx := Finset.mem_image.mp hmem
            dsimp [U]
            simp only [hex, ↓reduceDIte, hmem]
          · have hex : ¬ ∃ k : KSub, k ∈ s ∧ toSub k = idx := fun h ↦
              hmem (Finset.mem_image.mpr h)
            dsimp [U]
            simp only [hmem, hex, ↓reduceDIte, measure_univ]
        simp_rw [hU_ite, Finset.prod_dite, Finset.prod_const_one, mul_one]
        let Fidx := Finset.univ.filter fun x : {k : Fin n // ¬ P k} ↦ x ∈ s.image toSub
        have hFidx : ∀ k ∈ s, toSub k ∈ Fidx := fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem toSub hk⟩
        let e : s ≃ Fidx :=
          { toFun := fun k ↦ ⟨toSub k.1, hFidx k.1 k.2⟩
            invFun := fun x ↦
              let hx := Finset.mem_image.mp (Finset.mem_filter.mp x.2).2
              ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
            left_inv := fun k ↦ by
              apply Subtype.ext
              exact htoSub_inj (Classical.choose_spec
                (Finset.mem_image.mp (Finset.mem_filter.mp (hFidx k.1 k.2)).2)).2
            right_inv := fun x ↦ by
              apply Subtype.ext
              exact (Classical.choose_spec
                (Finset.mem_image.mp (Finset.mem_filter.mp x.2).2)).2 }
        rw [← (Finset.prod_coe_sort s fun k ↦ μ₂ (X k ⁻¹' S k))]
        refine (Fintype.prod_equiv e _ _ fun k ↦ ?_).symm
        dsimp [e]
        rw [hpre_k k.1 k.2]
        have hspec := Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_filter.mp (hFidx k.1 k.2)).2)
        rw [htoSub_inj hspec.2]
      have hX_mean : ∀ k : KSub, (1 / 2 : ℝ) ≤ μ₂[X k] := fun k ↦ by
        have hev := hev_sub (toSub k)
        have hX_eq : X k = ((fun tC : {k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3) ↦
            tC (toSub k)) ⁻¹' GoodV).indicator 1 := by
          ext tC
          simp [X, Set.indicator_apply]
        have hInt : μ₂[X k] = (stdGaussian (EuclideanSpace ℝ (Fin 3))).real GoodV := by
          rw [hX_eq, integral_indicator_one ((measurable_pi_apply (toSub k)) hGoodV_meas),
            measureReal_def, measureReal_def,
            hev.measure_preimage hGoodV_meas.nullMeasurableSet]
        let b_rot := rotatedOrthonormalBasis b φ
        have hrot1 : b_rot 1 = uPerp := (rotatedOrthonormalBasis_apply b φ).2.1
        have hcompl_sub : GoodVᶜ ⊆
            {v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} ∪
              {v | |⟪v, b_rot 1⟫_ℝ - c| < 1 / 4} := by
          intro v hv
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, GoodV, not_and_or, not_le,
            Set.mem_union] at hv ⊢
          rcases hv with h | h
          · exact Or.inl h
          · exact Or.inr (by rwa [hrot1])
        have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
            {v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} ≤ 1 / 12 :=
          stdGaussian_two_coord_norm_gt_le b
        have h2 : (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
            {v | |⟪v, b_rot 1⟫_ℝ - c| < 1 / 4} ≤ 1 / 4 :=
          stdGaussian_single_coord_abs_sub_lt_le b_rot 1 c (by norm_num)
        have hcompl_le : (stdGaussian (EuclideanSpace ℝ (Fin 3))).real GoodVᶜ ≤ 1 / 3 := by
          calc (stdGaussian (EuclideanSpace ℝ (Fin 3))).real GoodVᶜ
              ≤ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
                  ({v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} ∪
                    {v | |⟪v, b_rot 1⟫_ℝ - c| < 1 / 4}) := measureReal_mono hcompl_sub
            _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
                    {v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} +
                  (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
                    {v | |⟪v, b_rot 1⟫_ℝ - c| < 1 / 4} := measureReal_union_le _ _
            _ ≤ 1 / 12 + 1 / 4 := add_le_add h1 h2
            _ = 1 / 3 := by norm_num
        have hc := measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin 3)))
          (s := GoodV) hGoodV_meas
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hc
        rw [measureReal_def] at hcompl_le hInt
        linarith
      have hch := chernoff_half_lower_tail hX_indep (s := Finset.univ)
        (fun k _ ↦ (hX_meas k).aemeasurable)
        (fun k _ ↦ Filter.Eventually.of_forall fun tC ↦ by dsimp [X]; split_ifs <;> norm_num)
        (fun k _ ↦ hX_mean k)
      have hK_card : (Finset.univ : Finset KSub).card = K.card := by
        rw [Finset.card_univ, Fintype.card_coe]
      have hpre_sub : Prod.mk tR ⁻¹' A ⊆
          {tC | ∑ k : KSub, X k tC ≤ ((Finset.univ : Finset KSub).card : ℝ) / 4} := by
        intro tC htC
        dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, A] at htC
        simp only [Set.mem_ofPred_eq, hK_card]
        have hsum_eq : ∑ k : KSub, X k tC =
            ((Finset.univ.filter fun k : KSub ↦
              Real.sqrt (⟪tC (toSub k), b 1⟫_ℝ ^ 2 + ⟪tC (toSub k), b 2⟫_ℝ ^ 2) ≤ 4 ∧
              1 / 4 ≤ |⟪tC (toSub k) - tR iR, uPerp⟫_ℝ|).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [X, GoodV]
          have hsub_in : ⟪tC (toSub k) - tR iR, uPerp⟫_ℝ = ⟪tC (toSub k), uPerp⟫_ℝ - c := by
            dsimp [c]; exact inner_sub_left _ _ _
          rw [hsub_in]
          split_ifs <;> simp_all
        rw [hsum_eq]
        exact htC.2
      have hreal_le : μ₂.real (Prod.mk tR ⁻¹' A) ≤ Real.exp (-(K.card : ℝ) / 16) := by
        have h1 := (measureReal_mono hpre_sub).trans hch
        rwa [hK_card] at h1
      rw [Measure.real] at hreal_le
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
  have hprod_le : (μ₁.prod μ₂) A ≤ ENNReal.ofReal (Real.exp (-(K.card : ℝ) / 16)) := by
    rw [Measure.prod_apply hA_meas]
    calc ∫⁻ tR, μ₂ (Prod.mk tR ⁻¹' A) ∂μ₁
        ≤ ∫⁻ _tR, ENNReal.ofReal (Real.exp (-(K.card : ℝ) / 16)) ∂μ₁ :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (Real.exp (-(K.card : ℝ) / 16)) * μ₁ Set.univ := lintegral_const _
      _ = ENNReal.ofReal (Real.exp (-(K.card : ℝ) / 16)) := by rw [measure_univ, mul_one]
  have horig_eq : (gaussianCameraMeasure n) E_orig = (μ₁.prod μ₂) A := by
    rw [← hpre_eq, hmp.measure_preimage hA_meas.nullMeasurableSet]
  rw [measureReal_def, horig_eq]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hprod_le

/-! ### 2. Collision and Clean-Triangle Lower Tail Bounds -/

/-- Pairwise distinctness of i.i.d. standard 3D Gaussian camera locations holds with probability 1
(`gaussian_collision_prob_zero n`). -/
lemma gaussian_collision_prob_zero (n : ℕ) :
    (gaussianCameraMeasure n).real {tStar | ∃ i j : Fin n, i ≠ j ∧ tStar i = tStar j} = 0 := by
  have hsub :
      {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | ∃ i j : Fin n, i ≠ j ∧ tStar i = tStar j} ⊆
      ⋃ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        {tStar | tStar p.1 = tStar p.2} := by
    intro tStar ⟨i, j, hij, heq⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) heq
  have hpair_zero : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      (gaussianCameraMeasure n).real {tStar | tStar p.1 = tStar p.2} = 0 := by
    intro ⟨i, j⟩ hij
    let P : Fin n → Prop := fun k ↦ k = j
    classical
    let Φ := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) P
    obtain ⟨μ₁, μ₂, hμ₁_prob, hμ₂_prob, hmp_pi, hev_sub, _⟩ :=
      exists_pi_split (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) P
    have hmp : MeasurePreserving Φ (gaussianCameraMeasure n) (μ₁.prod μ₂) := by
      rw [gaussianCameraMeasure_eq_pi]
      exact hmp_pi
    let jSub : {k : Fin n // P k} := ⟨j, rfl⟩
    let iSub : {k : Fin n // ¬ P k} := ⟨i, hij⟩
    let A_eq : Set (({k : Fin n // P k} → EuclideanSpace ℝ (Fin 3)) ×
        ({k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3))) :=
      {p | p.2 iSub = p.1 jSub}
    have hpre : Φ ⁻¹' A_eq = {tStar | tStar i = tStar j} := by
      ext tStar
      simp [A_eq, Φ, MeasurableEquiv.piEquivPiSubtypeProd_apply, iSub, jSub]
    have hA_meas : MeasurableSet A_eq := by
      have hdiff : Measurable (fun p : (({k : Fin n // P k} → EuclideanSpace ℝ (Fin 3)) ×
          ({k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3))) ↦ p.2 iSub - p.1 jSub) :=
        ((measurable_pi_apply iSub).comp measurable_snd).sub
          ((measurable_pi_apply jSub).comp measurable_fst)
      have hpre0 : (fun p : (({k : Fin n // P k} → EuclideanSpace ℝ (Fin 3)) ×
          ({k : Fin n // ¬ P k} → EuclideanSpace ℝ (Fin 3))) ↦ p.2 iSub - p.1 jSub) ⁻¹' {0} =
          A_eq := by
        ext p; simp [A_eq, sub_eq_zero]
      rw [← hpre0]
      exact hdiff (measurableSet_singleton 0)
    have hle_δ : ∀ δ : ℝ, 0 < δ →
        (gaussianCameraMeasure n).real {tStar | tStar i = tStar j} ≤ δ := by
      intro δ hδ
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      have hslice : ∀ tR : {k : Fin n // P k} → EuclideanSpace ℝ (Fin 3),
          μ₂ (Prod.mk tR ⁻¹' A_eq) ≤ ENNReal.ofReal δ := fun tR ↦ by
        have hev := hev_sub iSub
        let S : Set (EuclideanSpace ℝ (Fin 3)) := {v | |⟪v, b 0⟫_ℝ - ⟪tR jSub, b 0⟫_ℝ| < δ}
        have hS_meas : MeasurableSet S :=
          measurableSet_lt ((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) ↦
            |⟪v, b 0⟫_ℝ - ⟪tR jSub, b 0⟫_ℝ|)) measurable_const
        have hsub_S : Prod.mk tR ⁻¹' A_eq ⊆ (fun tC ↦ tC iSub) ⁻¹' S := by
          intro tC htC
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_eq] at htC
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, htC, sub_self, abs_zero]
          exact hδ
        have hm1 : μ₂.real (Prod.mk tR ⁻¹' A_eq) ≤
            (stdGaussian (EuclideanSpace ℝ (Fin 3))).real S := by
          calc μ₂.real (Prod.mk tR ⁻¹' A_eq)
              ≤ μ₂.real ((fun tC ↦ tC iSub) ⁻¹' S) := measureReal_mono hsub_S
            _ = (stdGaussian (EuclideanSpace ℝ (Fin 3))).real S := by
                rw [measureReal_def, hev.measure_preimage hS_meas.nullMeasurableSet,
                  ← measureReal_def]
        have hm2 := hm1.trans (stdGaussian_single_coord_abs_sub_lt_le b 0 ⟪tR jSub, b 0⟫_ℝ hδ)
        rw [Measure.real] at hm2
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
        exact ENNReal.ofReal_le_ofReal hm2
      have hprod_le : (μ₁.prod μ₂) A_eq ≤ ENNReal.ofReal δ := by
        rw [Measure.prod_apply hA_meas]
        calc ∫⁻ tR, μ₂ (Prod.mk tR ⁻¹' A_eq) ∂μ₁
            ≤ ∫⁻ _tR, ENNReal.ofReal δ ∂μ₁ := lintegral_mono hslice
          _ = ENNReal.ofReal δ * μ₁ Set.univ := lintegral_const _
          _ = ENNReal.ofReal δ := by rw [measure_univ, mul_one]
      have heq_m : (gaussianCameraMeasure n) {tStar | tStar i = tStar j} = (μ₁.prod μ₂) A_eq := by
        rw [← hpre, hmp.measure_preimage hA_meas.nullMeasurableSet]
      rw [measureReal_def, heq_m]
      exact ENNReal.toReal_le_of_le_ofReal hδ.le hprod_le
    by_contra hnz
    have hpos : 0 < (gaussianCameraMeasure n).real {tStar | tStar i = tStar j} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)
    linarith [hle_δ ((gaussianCameraMeasure n).real {tStar | tStar i = tStar j} / 2) (by linarith)]
  have hle0 : (gaussianCameraMeasure n)
      {tStar | ∃ i j : Fin n, i ≠ j ∧ tStar i = tStar j} = 0 := by
    let P_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    refine le_antisymm ?_ bot_le
    calc (gaussianCameraMeasure n) {tStar | ∃ i j : Fin n, i ≠ j ∧ tStar i = tStar j}
        ≤ (gaussianCameraMeasure n) (⋃ p ∈ P_off, {tStar | tStar p.1 = tStar p.2}) :=
          measure_mono hsub
      _ ≤ ∑ p ∈ P_off, (gaussianCameraMeasure n) {tStar | tStar p.1 = tStar p.2} :=
          measure_biUnion_finset_le (μ := gaussianCameraMeasure n) P_off fun p ↦
            {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar p.1 = tStar p.2}
      _ = 0 := Finset.sum_eq_zero fun p hp ↦ by
          have hr := hpair_zero p (Finset.mem_filter.mp hp).2
          rw [measureReal_def] at hr
          exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
  rw [measureReal_def, hle0, ENNReal.toReal_zero]

/-- Lower tail bound for clean common-neighbor counts `|G_{ij}|` under `erMeasure n p q` when
`q ≤ 1 / 2`. -/
lemma gaussian_er_goodCommonNeighbors_lower_tail {n : ℕ} (hn : 4 ≤ n) (p q : unitInterval)
    (hq : (q : ℝ) ≤ 1 / 2) {i j : Fin n} (hij : i ≠ j) :
    (erMeasure n p q).real
        {ω | ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j).card : ℝ) ≤
          ((n : ℝ) / 16) * (p : ℝ) ^ 2} ≤
      Real.exp (-((n : ℝ) / 64) * (p : ℝ) ^ 2) := by
  let S₀ : Finset (Fin n) := (Finset.univ.erase i).erase j
  let SSub := {k : Fin n // k ∈ S₀}
  have hS0_card : S₀.card = n - 2 := by
    dsimp [S₀]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hSSub_card : (Finset.univ : Finset SSub).card = n - 2 := by
    rw [Finset.card_univ, Fintype.card_coe, hS0_card]
  have hab : ∀ k : SSub, s(i, k.1) ≠ s(j, k.1) := by
    intro k h
    have hkj : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
    rcases Sym2.eq_iff.mp h with ⟨hij', _⟩ | ⟨_, hkj'⟩
    · exact hij hij'
    · exact hkj hkj'
  have hpair_disj : Pairwise fun k₁ k₂ : SSub ↦
      s(i, k₁.1) ≠ s(i, k₂.1) ∧ s(i, k₁.1) ≠ s(j, k₂.1) ∧
      s(j, k₁.1) ≠ s(i, k₂.1) ∧ s(j, k₁.1) ≠ s(j, k₂.1) := by
    intro k₁ k₂ hne
    have hk1i : k₁.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp k₁.2).2).1
    have hk1j : k₁.1 ≠ j := (Finset.mem_erase.mp k₁.2).1
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1i⟩
      · exact hval h12
      · exact hk1i h1i
    · rcases Sym2.eq_iff.mp h with ⟨hij', _⟩ | ⟨_, h1j⟩
      · exact hij hij'
      · exact hk1j h1j
    · rcases Sym2.eq_iff.mp h with ⟨hji', _⟩ | ⟨_, h1i⟩
      · exact hij hji'.symm
      · exact hk1i h1i
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1j⟩
      · exact hval h12
      · exact hk1j h1j
  let E₁ : SSub → Set (Sym2 (Fin n) → Bool) :=
    fun k ↦ {g | g s(i, k.1) = true ∧ g s(j, k.1) = true}
  let E₂ : SSub → Set (Sym2 (Fin n) → Bool) :=
    fun k ↦ {h | h s(i, k.1) = false ∧ h s(j, k.1) = false}
  let E : SSub → Set (erOmega n) := fun k ↦ E₁ k ×ˢ E₂ k
  let Y : SSub → erOmega n → ℝ := fun k ω ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hE1_pi : ∀ t : Finset SSub,
      (⋂ k ∈ t, E₁ k) = Set.univ.pi (fun e : Sym2 (Fin n) ↦
        if e ∈ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n)))
        then ({true} : Set Bool) else Set.univ) := by
    intro t
    classical
    let S : Finset (Sym2 (Fin n)) := t.biUnion fun k ↦ {s(i, k.1), s(j, k.1)}
    ext g
    simp only [E₁, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h e
      by_cases he : e ∈ S
      · have he' : e ∈ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) := he
        simp only [he', ↓reduceIte, Set.mem_singleton_iff]
        rcases Finset.mem_biUnion.mp he with ⟨k, hk, hmem⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact (h k hk).1
        · rw [Finset.mem_singleton.mp hmem']; exact (h k hk).2
      · have he' : e ∉ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) := he
        simp only [he', ↓reduceIte]; exact Set.mem_univ _
    · intro h k hk
      have ha := h s(i, k.1)
      have hma : s(i, k.1) ∈
          t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_self _ _⟩
      simp only [hma, ↓reduceIte, Set.mem_singleton_iff] at ha
      have hb := h s(j, k.1)
      have hmb : s(j, k.1) ∈
          t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      simp only [hmb, ↓reduceIte, Set.mem_singleton_iff] at hb
      exact ⟨ha, hb⟩
  have hE2_pi : ∀ t : Finset SSub,
      (⋂ k ∈ t, E₂ k) = Set.univ.pi (fun e : Sym2 (Fin n) ↦
        if e ∈ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n)))
        then ({false} : Set Bool) else Set.univ) := by
    intro t
    classical
    let S : Finset (Sym2 (Fin n)) := t.biUnion fun k ↦ {s(i, k.1), s(j, k.1)}
    ext h
    simp only [E₂, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hh e
      by_cases he : e ∈ S
      · have he' : e ∈ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) := he
        simp only [he', ↓reduceIte, Set.mem_singleton_iff]
        rcases Finset.mem_biUnion.mp he with ⟨k, hk, hmem⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact (hh k hk).1
        · rw [Finset.mem_singleton.mp hmem']; exact (hh k hk).2
      · have he' : e ∉ t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) := he
        simp only [he', ↓reduceIte]; exact Set.mem_univ _
    · intro hh k hk
      have ha := hh s(i, k.1)
      have hma : s(i, k.1) ∈
          t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_self _ _⟩
      simp only [hma, ↓reduceIte, Set.mem_singleton_iff] at ha
      have hb := hh s(j, k.1)
      have hmb : s(j, k.1) ∈
          t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n))) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      simp only [hmb, ↓reduceIte, Set.mem_singleton_iff] at hb
      exact ⟨ha, hb⟩
  have hS_card : ∀ t : Finset SSub,
      (t.biUnion fun k ↦ ({s(i, k.1), s(j, k.1)} : Finset (Sym2 (Fin n)))).card = 2 * t.card := by
    intro t
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_pair (hab _), Finset.sum_const, smul_eq_mul, mul_comm t.card 2]
    · intro k₁ _ k₂ _ hne
      rcases hpair_disj hne with ⟨h11, h12, h21, h22⟩
      simp [Finset.disjoint_left, h11, h12, h21, h22]
  have hE1_meas : ∀ t : Finset SSub,
      (erMeasure n p q).fst (⋂ k ∈ t, E₁ k) = ∏ k ∈ t, (erMeasure n p q).fst (E₁ k) := by
    intro t
    rw [hE1_pi t, erMeasure_fst_pi_bool, hS_card t]
    simp only [↓reduceIte]
    have hterm : ∀ k : SSub,
        (erMeasure n p q).fst (E₁ k) = ENNReal.ofReal ((p : ℝ) ^ 2) := fun k ↦ by
      have hk := hE1_pi {k}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.singleton_biUnion] at hk
      rw [hk, erMeasure_fst_pi_bool, Finset.card_pair (hab k)]
      simp only [↓reduceIte]
    simp_rw [hterm, Finset.prod_const]
    rw [← ENNReal.ofReal_pow (sq_nonneg (p : ℝ)) t.card, ← pow_mul, mul_comm 2 t.card]
  have hE2_meas : ∀ t : Finset SSub,
      (erMeasure n p q).snd (⋂ k ∈ t, E₂ k) = ∏ k ∈ t, (erMeasure n p q).snd (E₂ k) := by
    intro t
    rw [hE2_pi t, erMeasure_snd_pi_bool, hS_card t]
    have hq_nn : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    have hterm : ∀ k : SSub,
        (erMeasure n p q).snd (E₂ k) = ENNReal.ofReal ((1 - (q : ℝ)) ^ 2) := fun k ↦ by
      have hk := hE2_pi {k}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.singleton_biUnion] at hk
      rw [hk, erMeasure_snd_pi_bool, Finset.card_pair (hab k)]
      rfl
    simp_rw [hterm, Finset.prod_const]
    rw [← ENNReal.ofReal_pow (sq_nonneg (1 - (q : ℝ))) t.card, ← pow_mul, mul_comm 2 t.card]
    rfl
  have hIndepSet : ProbabilityTheory.iIndepSet E (erMeasure n p q) := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSet.of_discrete)]
    intro t
    by_cases ht : t = ∅
    · subst ht; simp
    · have hinter_eq : (⋂ k ∈ t, E k) = (⋂ k ∈ t, E₁ k) ×ˢ (⋂ k ∈ t, E₂ k) := by
        ext ⟨g, h⟩
        simp only [Set.mem_iInter, Set.mem_prod, E]
        exact ⟨fun hh ↦ ⟨fun k hk ↦ (hh k hk).1, fun k hk ↦ (hh k hk).2⟩,
          fun ⟨h1, h2⟩ k hk ↦ ⟨h1 k hk, h2 k hk⟩⟩
      rw [hinter_eq, erMeasure_prod_set, hE1_meas t, hE2_meas t, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact (erMeasure_prod_set p q (E₁ k) (E₂ k)).symm
  have hY_indep : ProbabilityTheory.iIndepFun Y (erMeasure n p q) :=
    hIndepSet.iIndepFun_indicator
  have hY_sum : ∀ ω : erOmega n, ∑ k : SSub, Y k ω =
      ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j).card : ℝ) := by
    intro ω
    have hbij : (goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j).card =
        (Finset.univ.filter fun k : SSub ↦ ω ∈ E k).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k, by
          have hm := (mem_goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j k).mp hk
          exact Finset.mem_erase.mpr ⟨hm.2.1.ne.symm,
            Finset.mem_erase.mpr ⟨hm.1.ne.symm, Finset.mem_univ k⟩⟩⟩) ?_ ?_ ?_
      · intro k hk
        have hm := (mem_goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j k).mp hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, E₁, E₂, Set.mem_prod,
          Set.mem_ofPred_eq]
        have h1 := (erGraph_adj ω).mp hm.1
        have h2 := (erGraph_adj ω).mp hm.2.1
        have hg1 := ((mem_erGoodEdges ω).mp hm.2.2.1).2
        have hg2 := ((mem_erGoodEdges ω).mp hm.2.2.2).2
        exact ⟨⟨h1.2, h2.2⟩, ⟨hg1, hg2⟩⟩
      · intro a _ b _ h; injection h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, E₁, E₂, Set.mem_prod,
          Set.mem_ofPred_eq] at hk
        have hki : i ≠ k.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1.symm
        have hkj : j ≠ k.1 := (Finset.mem_erase.mp k.2).1.symm
        refine ⟨k.1, (mem_goodCommonNeighborsFinset _ _ _ _ _).mpr ?_, rfl⟩
        have hadj_ik : (erGraph ω).Adj i k.1 := (erGraph_adj ω).mpr ⟨hki, hk.1.1⟩
        have hadj_jk : (erGraph ω).Adj j k.1 := (erGraph_adj ω).mpr ⟨hkj, hk.1.2⟩
        refine ⟨hadj_ik, hadj_jk, ?_, ?_⟩
        · exact (mem_erGoodEdges ω).mpr ⟨(erGraph ω).mem_edgeFinset.mpr hadj_ik, hk.2.1⟩
        · exact (mem_erGoodEdges ω).mpr ⟨(erGraph ω).mem_edgeFinset.mpr hadj_jk, hk.2.2⟩
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Y, Set.indicator_apply]
  have hY_mean_term : ∀ k : SSub, (p : ℝ) ^ 2 / 4 ≤ (erMeasure n p q)[Y k] := by
    intro k
    dsimp [Y]
    have h1_fun : (fun _ : erOmega n ↦ (1 : ℝ)) = 1 := rfl
    rw [h1_fun, integral_indicator_one MeasurableSet.of_discrete]
    have hE1_p : (erMeasure n p q).fst (E₁ k) = ENNReal.ofReal ((p : ℝ) ^ 2) := by
      have hk := hE1_pi {k}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.singleton_biUnion] at hk
      rw [hk, erMeasure_fst_pi_bool, Finset.card_pair (hab k)]
      simp only [↓reduceIte]
    have hE2_q : (erMeasure n p q).snd (E₂ k) = ENNReal.ofReal ((1 - (q : ℝ)) ^ 2) := by
      have hk := hE2_pi {k}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.singleton_biUnion] at hk
      rw [hk, erMeasure_snd_pi_bool, Finset.card_pair (hab k)]
      rfl
    have hprod : (erMeasure n p q).real (E k) = (p : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 := by
      rw [measureReal_def, erMeasure_prod_set, hE1_p, hE2_q,
        ← ENNReal.ofReal_mul (sq_nonneg (p : ℝ)),
        ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg (p : ℝ)) (sq_nonneg (1 - (q : ℝ))))]
    rw [hprod]
    have h1q_sq : (1 / 4 : ℝ) ≤ (1 - (q : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (p : ℝ)]
  have hsum_ge : ((n : ℝ) / 8) * (p : ℝ) ^ 2 ≤ ∑ k : SSub, (erMeasure n p q)[Y k] := by
    have hm_half : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (n - 2) := by omega
      have h2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc ((n : ℝ) / 8) * (p : ℝ) ^ 2
        = ((n : ℝ) / 2) * ((p : ℝ) ^ 2 / 4) := by ring
      _ ≤ ((n - 2 : ℕ) : ℝ) * ((p : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hm_half (by positivity)
      _ = ∑ _k : SSub, ((p : ℝ) ^ 2 / 4) := by
          rw [Finset.sum_const, hSSub_card, nsmul_eq_mul]
      _ ≤ ∑ k : SSub, (erMeasure n p q)[Y k] := Finset.sum_le_sum fun k _ ↦ hY_mean_term k
  have hsub : {ω : erOmega n |
      ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) i j).card : ℝ) ≤
        ((n : ℝ) / 16) * (p : ℝ) ^ 2} ⊆
      {ω | ∑ k ∈ (Finset.univ : Finset SSub), Y k ω ≤
        (1 - (1 / 2 : ℝ)) * (∑ k ∈ (Finset.univ : Finset SSub), (erMeasure n p q)[Y k])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hY_sum ω]
    linarith
  have hch := hY_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun k _ ↦ (Measurable.of_discrete : Measurable _).aemeasurable)
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp [Y]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-(∑ k ∈ (Finset.univ : Finset SSub), (erMeasure n p q)[Y k]) *
      (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-((n : ℝ) / 64) * (p : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    linarith
  exact (measureReal_mono hsub).trans (hch.trans hexp_le)

end Papers.arxiv_2511_02329

end
