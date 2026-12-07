module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry D. Pfister, Oscar Sprumont, Gilles
   Zémor, "From Bit to Block: Decoding on Erasure Channels", arXiv:2501.05748 (v2),
   https://arxiv.org/abs/2501.05748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05748.Defs
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.GeneralizedHammingWeight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Literal Counterexamples and Non-Vacuity Witnesses (`arXiv:2501.05748v2`)

This module formalizes literal refutations of the intrinsic-threshold statements in *From Bit to
Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`) over canonical `TauCeti` and
`PaperLib` carriers under standard Lean axioms, together with standing-hypothesis non-vacuity
witnesses:

* `isMultiplyPretransitive_permutationAut_singleParityCheckCode`,
  `bernoulliHomMeasure_real_singleParityCheckCode_bitErasureEvent`: 2-transitivity and exact
  intrinsic bit-erasure probability `q * (1 - (1 - q) ^ (|ι| - 1))` for binary single-parity-check
  codes `TauCeti.singleParityCheckCode (ZMod 2) ι`.
* `exists_counterexample_bitcapacity_intrinsic` and `not_bitcapacity_intrinsic`: literal disproof
  of the intrinsic-threshold statement of Theorem 2 using
  `TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)` at `p = 1 / 4`.
* `finrank_le_finrank_erasureSubcode_add_count_false` and
  `one_sub_div_le_prob_blockErasureEvent`: rank-nullity lower bound on `C.erasureSubcode ω` and
  Markov lower bound on the block-erasure probability of high-rate codes.
* `exists_intrinsicBitThreshold_reedMuller` and `exists_standing_hypotheses_witness`: existence of
  intrinsic bit-erasure half-thresholds for binary Reed–Muller codes and joint non-vacuity
  witnesses for the standing hypotheses.
-/

public section

namespace Papers.arxiv_2501_05748

section SingleParityCheckBitErasure

/-- Every coordinate permutation preserves the binary single-parity-check code, so its permutation
automorphism group acts 2-transitively on `ι`. -/
theorem isMultiplyPretransitive_permutationAut_singleParityCheckCode
    (ι : Type*) [Fintype ι] :
    MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut
        (TauCeti.singleParityCheckCode (ZMod 2) ι).toAddSubgroup) ι 2 := by
  let C : TauCeti.LinearCode (ZMod 2) ι := TauCeti.singleParityCheckCode (ZMod 2) ι
  have haut : TauCeti.AdditiveCode.permutationAut C.toAddSubgroup = ⊤ := by
    rw [eq_top_iff]
    intro π _
    rw [TauCeti.AdditiveCode.mem_permutationAut]
    ext x
    simp only [C, TauCeti.AdditiveCode.mem_reindex, Submodule.mem_toAddSubgroup,
      TauCeti.mem_singleParityCheckCode, Equiv.symm_symm, Function.comp_apply, Equiv.sum_comp]
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  have hperm : MulAction.IsMultiplyPretransitive (Equiv.Perm ι) ι 2 :=
    Equiv.Perm.isMultiplyPretransitive ι 2
  obtain ⟨π, hπa, hπb⟩ := (MulAction.is_two_pretransitive_iff.mp hperm) hab hcd
  exact ⟨⟨π, haut ▸ Subgroup.mem_top π⟩, hπa, hπb⟩

/-- The extrinsic bit-erasure event at coordinate `i₀` for `singleParityCheckCode (ZMod 2) ι`
consists precisely of all complementary patterns with at least one erased coordinate. -/
theorem extrinsicBitErasureEvent_singleParityCheckCode
    {ι : Type*} [Fintype ι] (i₀ : ι) :
    TauCeti.LinearCode.extrinsicBitErasureEvent
        (TauCeti.singleParityCheckCode (ZMod 2) ι) i₀ =
      ({(fun _ : ({i₀}ᶜ : Set ι) ↦ false)} : Set (({i₀}ᶜ : Set ι) → Bool))ᶜ := by
  classical
  ext ω'
  rw [TauCeti.LinearCode.mem_extrinsicBitErasureEvent, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, hci₀, hsupp⟩ hfalse
    have hczero : ∀ j : ι, j ≠ i₀ → c j = 0 := fun j hj ↦ by
      by_contra hcj
      have ht := hsupp j hj hcj
      rw [hfalse] at ht
      exact Bool.false_ne_true ht
    have hsum : ∑ j : ι, c j = c i₀ := by
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)]
      have hzero_rest : ∑ j ∈ Finset.univ.erase i₀, c j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hczero j (Finset.ne_of_mem_erase hj)
      rw [hzero_rest, add_zero]
    rw [TauCeti.mem_singleParityCheckCode] at hc
    exact hci₀ (hsum.symm.trans hc)
  · intro hne
    have hex : ∃ k : ({i₀}ᶜ : Set ι), ω' k = true := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      exact Bool.eq_false_iff.mpr (hall k)
    rcases hex with ⟨⟨j, hj⟩, hjtrue⟩
    let c : ι → ZMod 2 := Pi.single i₀ 1 + Pi.single j 1
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [TauCeti.mem_singleParityCheckCode]
      simp only [c, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
      decide
    · have hji : j ≠ i₀ := hj
      simp [c, hji.symm]
    · intro k hk hck
      by_cases hkj : k = j
      · subst hkj
        exact hjtrue
      · exfalso
        apply hck
        simp [c, hk, hkj]

/-- Exact extrinsic bit-erasure probability for `singleParityCheckCode (ZMod 2) ι`. -/
theorem bernoulliHomMeasure_real_singleParityCheckCode_extrinsicBitErasureEvent
    {ι : Type*} [Fintype ι] (i₀ : ι) (q : unitInterval) :
    (ProbabilityTheory.bernoulliHomMeasure ({i₀}ᶜ : Set ι) q).real
        (TauCeti.LinearCode.extrinsicBitErasureEvent
          (TauCeti.singleParityCheckCode (ZMod 2) ι) i₀) =
      1 - (1 - (q : ℝ)) ^ (Fintype.card ι - 1) := by
  classical
  let _ : Fintype ({i₀}ᶜ : Set ι) := Fintype.ofFinite ({i₀}ᶜ : Set ι)
  let ω₀ : ({i₀}ᶜ : Set ι) → Bool := fun _ ↦ false
  have hm : MeasurableSet ({ω₀} : Set (({i₀}ᶜ : Set ι) → Bool)) := by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  rw [extrinsicBitErasureEvent_singleParityCheckCode]
  rw [MeasureTheory.measureReal_compl hm, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one]
  rw [ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  have hprod :
      (∏ _ : ({i₀}ᶜ : Set ι), if false then (q : ℝ) else 1 - (q : ℝ)) =
        (1 - (q : ℝ)) ^ Fintype.card ({i₀}ᶜ : Set ι) := by
    simp [Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    simp
  rw [hprod, hcard]

/-- Exact intrinsic bit-erasure probability for `singleParityCheckCode (ZMod 2) ι`:
`P_q(i₀ ∈ supp(C(ω))) = q * (1 - (1 - q) ^ (|ι| - 1))`. -/
theorem bernoulliHomMeasure_real_singleParityCheckCode_bitErasureEvent
    {ι : Type*} [Fintype ι] (i₀ : ι) (q : unitInterval) :
    (ProbabilityTheory.bernoulliHomMeasure ι q).real
        (TauCeti.LinearCode.bitErasureEvent (TauCeti.singleParityCheckCode (ZMod 2) ι) i₀) =
      (q : ℝ) * (1 - (1 - (q : ℝ)) ^ (Fintype.card ι - 1)) := by
  rw [TauCeti.LinearCode.bernoulliHomMeasure_real_bitErasureEvent,
    bernoulliHomMeasure_real_singleParityCheckCode_extrinsicBitErasureEvent]

/-- For `2 ≤ Fintype.card ι`, `singleParityCheckCode (ZMod 2) ι` admits an intrinsic bit-erasure
half-threshold `pStar` with `1 / 2 ≤ pStar`. -/
theorem exists_intrinsicBitThreshold_singleParityCheckCode
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) :
    ∃ pStar : unitInterval,
      IsIntrinsicBitHalfThreshold (TauCeti.singleParityCheckCode (ZMod 2) ι) i₀ pStar ∧
        (1 / 2 : ℝ) ≤ (pStar : ℝ) := by
  let m : ℕ := Fintype.card ι - 1
  have hm_pos : 1 ≤ m := by omega
  let f : ℝ → ℝ := fun q ↦ q * (1 - (1 - q) ^ m)
  have hcont : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by
    simp [f, zero_pow (Nat.ne_of_gt hm_pos)]
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    constructor <;> norm_num
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hhalf_mem
  let pStar : unitInterval := ⟨q, hq_mem.1, hq_mem.2⟩
  have hpStar : IsIntrinsicBitHalfThreshold
      (TauCeti.singleParityCheckCode (ZMod 2) ι) i₀ pStar := by
    rw [isIntrinsicBitHalfThreshold_def,
      bernoulliHomMeasure_real_singleParityCheckCode_bitErasureEvent (ι := ι) i₀ pStar]
    exact hq_eq
  exact ⟨pStar, hpStar, half_le_of_isIntrinsicBitHalfThreshold hpStar⟩

end SingleParityCheckBitErasure

section BitCapacityDisproof

/-- Explicit counterexample to the literal intrinsic-threshold bit-capacity statement
(Theorem 2) using `TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)` at erasure
probability `p = 1 / 4`. -/
theorem exists_counterexample_bitcapacity_intrinsic :
    ∃ (pStar p : unitInterval),
      10 ≤ Fintype.card (Fin 1024) ∧
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024) ≠ ⊥ ∧
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024) ≠ ⊤ ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)).toAddSubgroup)
        (Fin 1024) 2 ∧
      IsIntrinsicBitHalfThreshold
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)) 0 pStar ∧
      p ≤ pStar ∧
      (p : ℝ) = 1 / 4 ∧
      Real.exp (-((pStar : ℝ) - (p : ℝ)) *
          Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) <
        (ProbabilityTheory.bernoulliHomMeasure (Fin 1024) p).real
          (TauCeti.LinearCode.bitErasureEvent
            (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)) 0) := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 1024) :=
    TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)
  have hcard10 : 10 ≤ Fintype.card (Fin 1024) := by simp
  have hbot : C ≠ ⊥ := by
    intro h
    let w : Fin 1024 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1
    have hw_mem : w ∈ C := by
      rw [TauCeti.mem_singleParityCheckCode]
      simp only [w, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
      decide
    rw [h, Submodule.mem_bot] at hw_mem
    have h0 := congrFun hw_mem 0
    simp [w] at h0
  have htop : C ≠ ⊤ := by
    intro h
    have hmem : (Pi.single 0 (1 : ZMod 2) : Fin 1024 → ZMod 2) ∈ C := by
      rw [h]
      trivial
    rw [TauCeti.mem_singleParityCheckCode] at hmem
    simp at hmem
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 1024) 2 :=
    isMultiplyPretransitive_permutationAut_singleParityCheckCode (Fin 1024)
  obtain ⟨pStar, hpStar, hpStar_half⟩ :=
    exists_intrinsicBitThreshold_singleParityCheckCode (ι := Fin 1024) (by simp) 0
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp_coe : (p : ℝ) = 1 / 4 := rfl
  have hp_le : p ≤ pStar := by
    rw [← Subtype.coe_le_coe]
    calc
      (p : ℝ) = 1 / 4 := hp_coe
      _ ≤ 1 / 2 := by norm_num
      _ ≤ (pStar : ℝ) := hpStar_half
  have hdiff : (1 / 4 : ℝ) ≤ (pStar : ℝ) - (p : ℝ) := by
    rw [hp_coe]
    linarith [hpStar_half]
  have hdiff_nn : 0 ≤ (pStar : ℝ) - (p : ℝ) :=
    le_trans (by norm_num) hdiff
  have hlog : (9 : ℝ) ≤ Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) := by
    have hcard_sub : ((Fintype.card (Fin 1024) : ℝ) - 1) = 1023 := by norm_num
    rw [hcard_sub]
    have hpow : ((2 : ℝ) ^ (9 : ℕ)) ≤ 1023 := by norm_num
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have hexp_arg : -((pStar : ℝ) - (p : ℝ)) *
      Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) ≤ -2 := by
    have hmul : (9 / 4 : ℝ) ≤
        ((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) :=
      calc
        (9 / 4 : ℝ) = (1 / 4 : ℝ) * 9 := by norm_num
        _ ≤ ((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) :=
          mul_le_mul hdiff hlog (by norm_num) hdiff_nn
    rw [neg_mul]
    exact (neg_le_neg hmul).trans (by norm_num)
  have hrhs : Real.exp (-((pStar : ℝ) - (p : ℝ)) *
      Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) < 1 / 7 := by
    have hexp_le : Real.exp (-((pStar : ℝ) - (p : ℝ)) *
        Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr hexp_arg
    have he1 : (2.7 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      calc
        (7 : ℝ) < (2.7 : ℝ) * 2.7 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul'' he1 he1 (by norm_num) (by norm_num)
        _ = Real.exp 2 := hsq.symm
    have hinv : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg, show (1 / 7 : ℝ) = (7 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr he2
    exact lt_of_le_of_lt hexp_le hinv
  have hlhs : (1 / 7 : ℝ) < (ProbabilityTheory.bernoulliHomMeasure (Fin 1024) p).real
      (C.bitErasureEvent 0) := by
    rw [bernoulliHomMeasure_real_singleParityCheckCode_bitErasureEvent]
    have hcard_sub : Fintype.card (Fin 1024) - 1 = 1023 := by simp
    rw [hp_coe, hcard_sub]
    have hpow_le : (1 - (1 / 4 : ℝ)) ^ 1023 ≤ (1 - (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at hpow_le
    calc
      (1 / 7 : ℝ) < (1 / 4 : ℝ) * (1 - 81 / 256) := by norm_num
      _ ≤ (1 / 4 : ℝ) * (1 - (3 / 4 : ℝ) ^ 1023) := by gcongr
      _ = (1 / 4 : ℝ) * (1 - (1 - (1 / 4 : ℝ)) ^ 1023) := by norm_num
  exact ⟨pStar, p, hcard10, hbot, htop, h2trans, hpStar, hp_le, rfl, lt_trans hrhs hlhs⟩

/-- Full literal disproof of the intrinsic-threshold bit-capacity statement (Theorem 2)
under all standing and local hypotheses and standard Lean axioms only. -/
theorem not_bitcapacity_intrinsic :
    ¬ (∀ {ι : Type} [Fintype ι] [Nonempty ι] (C : TauCeti.LinearCode (ZMod 2) ι),
      10 ≤ Fintype.card ι → C ≠ ⊥ → C ≠ ⊤ →
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) ι 2 →
      ∀ (i₀ : ι) (pStar p : unitInterval),
        IsIntrinsicBitHalfThreshold C i₀ pStar →
        p ≤ pStar →
        (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i₀) ≤
          Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card ι : ℝ) - 1))) := by
  intro h
  obtain ⟨pStar, p, hcard10, hbot, htop, h2trans, hpStar, hp_le, _, hlt⟩ :=
    exists_counterexample_bitcapacity_intrinsic
  have hle := h (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024))
    hcard10 hbot htop h2trans 0 pStar p hpStar hp_le
  exact not_lt_of_ge hle hlt

end BitCapacityDisproof

section RankNullityAndMarkov

/-- Rank-nullity lower bound for erasure subcodes: erasing coordinates other than `ω` loses at
most the number of non-erased coordinates `#{i : ι | ω i = false}` in dimension. -/
theorem finrank_le_finrank_erasureSubcode_add_count_false
    {F ι : Type*} [Field F] [Fintype ι] (C : TauCeti.LinearCode F ι) (ω : ι → Bool) :
    Module.finrank F C ≤
      Module.finrank F (C.erasureSubcode ω) +
        (Finset.univ.filter fun i : ι ↦ ω i = false).card := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ ω i = false
  let φ : C →ₗ[F] (S → F) :=
    { toFun := fun c i ↦ (c : ι → F) i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_eq : (C.erasureSubcode ω) ≃ₗ[F] LinearMap.ker φ :=
    { toFun := fun c ↦
        ⟨⟨c.1, C.erasureSubcode_le ω c.2⟩, by
          rw [LinearMap.mem_ker]
          ext i
          have hmem := (TauCeti.LinearCode.mem_erasureSubcode.mp c.2).2 i.1
          by_contra hne
          have htrue := hmem hne
          have hfalse := (Finset.mem_filter.mp i.2).2
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue⟩
      invFun := fun c ↦
        ⟨c.1.1, by
          rw [TauCeti.LinearCode.mem_erasureSubcode]
          refine ⟨c.1.2, fun i hi ↦ ?_⟩
          have hker := LinearMap.mem_ker.mp c.2
          by_contra hnot
          have hfalse : ω i = false := Bool.eq_false_iff.mpr hnot
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfalse⟩
          exact hi (congrFun hker ⟨i, hiS⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_finrank : Module.finrank F (C.erasureSubcode ω) = Module.finrank F (LinearMap.ker φ) :=
    hker_eq.finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [← hker_finrank] at hrk
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤
      (Finset.univ.filter fun i : ι ↦ ω i = false).card := by
    calc
      Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (S → F) := Submodule.finrank_le _
      _ = Fintype.card S := Module.finrank_fintype_fun_eq_card F
      _ = S.card := Fintype.card_coe S
  omega

/-- If strictly fewer than `Module.finrank (ZMod 2) C` coordinates are un-erased (`false`), then
`ω` covers a nonzero codeword of `C`. -/
theorem mem_blockErasureEvent_of_count_false_lt_finrank
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) (ω : ι → Bool)
    (h : (Finset.univ.filter fun i : ι ↦ ω i = false).card < Module.finrank (ZMod 2) C) :
    ω ∈ blockErasureEvent C := by
  rw [blockErasureEvent_eq_erasureDimEvent_one, TauCeti.LinearCode.mem_erasureDimEvent]
  have hbound := finrank_le_finrank_erasureSubcode_add_count_false C ω
  omega

/-- Expected number of un-erased (`false`) coordinates under `bernoulliHomMeasure ι q` equals
`(1 - q) * |ι|`. -/
theorem integral_count_false_bernoulliHomMeasure
    (ι : Type*) [Fintype ι] (q : unitInterval) :
    ∫ ω, ((Finset.univ.filter fun i : ι ↦ ω i = false).card : ℝ)
        ∂(ProbabilityTheory.bernoulliHomMeasure ι q) =
      (1 - (q : ℝ)) * Fintype.card ι := by
  classical
  let f : ι → (ι → Bool) → ℝ := fun i ↦
    ({ω : ι → Bool | ω i = false}).indicator (fun _ ↦ (1 : ℝ))
  have hfun : (fun ω : ι → Bool ↦
      ((Finset.univ.filter fun i : ι ↦ ω i = false).card : ℝ)) =
      fun ω ↦ ∑ i : ι, f i ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hω : ω i = false <;> simp [f, hω]
  have hsum_int : ∀ s : Finset ι,
      ∫ ω, (∑ i ∈ s, f i ω) ∂(ProbabilityTheory.bernoulliHomMeasure ι q) =
        ∑ i ∈ s, ∫ ω, f i ω ∂(ProbabilityTheory.bernoulliHomMeasure ι q) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite, ih]
  rw [hfun, hsum_int Finset.univ]
  have hterm : ∀ i : ι,
      ∫ ω, f i ω ∂(ProbabilityTheory.bernoulliHomMeasure ι q) = 1 - (q : ℝ) := by
    intro i
    have hm : MeasurableSet {ω : ι → Bool | ω i = false} := by
      rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
      trivial
    rw [MeasureTheory.integral_indicator hm, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.bernoulliProdMeasure_real_eval_false]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Sharp Markov block-erasure lower bound: if `1 ≤ dim C`, then
`1 - (1 - q) * |ι| / dim C ≤ P_q(blockErasureEvent C)`. -/
theorem one_sub_mul_card_div_finrank_le_prob_blockErasureEvent
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) (q : unitInterval)
    (hdim : 1 ≤ Module.finrank (ZMod 2) C) :
    1 - (1 - (q : ℝ)) * (Fintype.card ι : ℝ) / (Module.finrank (ZMod 2) C : ℝ) ≤
      (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C) := by
  let c : ℝ := (Module.finrank (ZMod 2) C : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr hdim
  let U : (ι → Bool) → ℝ := fun ω ↦ ((Finset.univ.filter fun i : ι ↦ ω i = false).card : ℝ)
  have hle : ((blockErasureEvent C)ᶜ).indicator (fun _ ↦ c) ≤ U := by
    intro ω
    by_cases hω : ω ∈ (blockErasureEvent C)ᶜ
    · rw [Set.indicator_of_mem hω]
      have hnot : ω ∉ blockErasureEvent C := hω
      have hle_dim : Module.finrank (ZMod 2) C ≤
          (Finset.univ.filter fun i : ι ↦ ω i = false).card := by
        by_contra hlt
        push Not at hlt
        exact hnot (mem_blockErasureEvent_of_count_false_lt_finrank C ω hlt)
      exact Nat.cast_le.mpr hle_dim
    · rw [Set.indicator_of_notMem hω]
      exact Nat.cast_nonneg _
  have hint := MeasureTheory.integral_mono
    (MeasureTheory.Integrable.of_finite (μ := ProbabilityTheory.bernoulliHomMeasure ι q))
    (MeasureTheory.Integrable.of_finite (μ := ProbabilityTheory.bernoulliHomMeasure ι q)) hle
  have hm : MeasurableSet (blockErasureEvent C) := by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  have hind :
      ∫ ω, ((blockErasureEvent C)ᶜ).indicator (fun _ ↦ c) ω
          ∂(ProbabilityTheory.bernoulliHomMeasure ι q) =
        (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C)ᶜ * c := by
    rw [MeasureTheory.integral_indicator hm.compl, MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [hind, integral_count_false_bernoulliHomMeasure] at hint
  have hcompl_le :
      (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C)ᶜ ≤
        (1 - (q : ℝ)) * (Fintype.card ι : ℝ) / c :=
    (le_div_iff₀ hc_pos).mpr hint
  rw [MeasureTheory.measureReal_compl hm, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one] at hcompl_le
  linarith

/-- Markov block-erasure lower bound parameterized by rate lower bound `a`: if `1 ≤ |ι|` and
`a * |ι| ≤ dim C` (`0 < a`), then `1 - (1 - q) / a ≤ P_q(blockErasureEvent C)`. -/
theorem one_sub_div_le_prob_blockErasureEvent
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) (q : unitInterval)
    {a : ℝ} (ha : 0 < a) (hN : 1 ≤ Fintype.card ι)
    (hdim : a * (Fintype.card ι : ℝ) ≤ (Module.finrank (ZMod 2) C : ℝ)) :
    1 - (1 - (q : ℝ)) / a ≤
      (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hN
  have hdim_pos : 1 ≤ Module.finrank (ZMod 2) C := by
    by_contra h0
    have hfin0 : Module.finrank (ZMod 2) C = 0 := by omega
    have hmul_pos : 0 < a * (Fintype.card ι : ℝ) := mul_pos ha hN_pos
    rw [hfin0] at hdim
    simp only [Nat.cast_zero] at hdim
    linarith
  have hsharp := one_sub_mul_card_div_finrank_le_prob_blockErasureEvent C q hdim_pos
  have hdiv_le :
      (1 - (q : ℝ)) * (Fintype.card ι : ℝ) / (Module.finrank (ZMod 2) C : ℝ) ≤
        (1 - (q : ℝ)) / a := by
    have hnum_nn : 0 ≤ (1 - (q : ℝ)) * (Fintype.card ι : ℝ) :=
      mul_nonneg (sub_nonneg.mpr (unitInterval.le_one q)) (Nat.cast_nonneg _)
    have h1 := div_le_div_of_nonneg_left hnum_nn (mul_pos ha hN_pos) hdim
    have hsimp : (1 - (q : ℝ)) * (Fintype.card ι : ℝ) / (a * (Fintype.card ι : ℝ)) =
        (1 - (q : ℝ)) / a := by
      field_simp [hN_pos.ne', ha.ne']
    exact h1.trans_eq hsimp
  linarith

/-- Strict-dimension version of `one_sub_div_le_prob_blockErasureEvent` (`1 ≤ |ι|` is automatic). -/
theorem one_sub_div_le_prob_blockErasureEvent_of_lt
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) (q : unitInterval)
    {a : ℝ} (ha : 0 < a)
    (hdim : a * (Fintype.card ι : ℝ) < (Module.finrank (ZMod 2) C : ℝ)) :
    1 - (1 - (q : ℝ)) / a ≤
      (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C) := by
  have hN : 1 ≤ Fintype.card ι := by
    by_contra h0
    have hcard0 : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hCbot : C = ⊥ := Subsingleton.elim C ⊥
    have hfin0 : Module.finrank (ZMod 2) C = 0 := by
      rw [hCbot, finrank_bot]
    rw [hcard0, hfin0] at hdim
    simp at hdim
  exact one_sub_div_le_prob_blockErasureEvent C q ha hN hdim.le

/-- Concrete `1 / 7` block-erasure lower bound whenever `1 ≤ |ι|`, `7 / 8 * |ι| ≤ dim C`, and
`1 / 4 ≤ q`. -/
theorem one_seventh_le_prob_blockErasureEvent
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) {q : unitInterval}
    (hN : 1 ≤ Fintype.card ι)
    (hdim : (7 / 8 : ℝ) * (Fintype.card ι : ℝ) ≤ (Module.finrank (ZMod 2) C : ℝ))
    (hq : (1 / 4 : ℝ) ≤ (q : ℝ)) :
    (1 / 7 : ℝ) ≤ (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C) := by
  have hmarkov := one_sub_div_le_prob_blockErasureEvent C q (a := 7 / 8) (by norm_num) hN hdim
  linarith

end RankNullityAndMarkov

section ReedMullerIntrinsicThreshold

/-- Any binary linear code `C` on a finite coordinate set whose support contains `i₀` admits an
intrinsic bit-erasure half-threshold `pStar ∈ [1/2, 1]`. -/
theorem exists_intrinsicBitThreshold_of_mem_subcodeSupport
    {ι : Type*} [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι) {i₀ : ι}
    (hi₀ : i₀ ∈ TauCeti.subcodeSupport C) :
    ∃ pStar : unitInterval,
      IsIntrinsicBitHalfThreshold C i₀ pStar ∧ (1 / 2 : ℝ) ≤ (pStar : ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Set (ι → Bool) := C.bitErasureEvent i₀
  let f : ℝ → ℝ := fun s ↦ ProbabilityTheory.multilinearExt A (fun _ ↦ s)
  have hcont : Continuous f :=
    (ProbabilityTheory.contDiff_multilinearExt A).continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have h0_notMem : (fun _ : ι ↦ false) ∉ A := by
    intro hmem
    rw [TauCeti.LinearCode.mem_bitErasureEvent, TauCeti.LinearCode.erasureSubcode_const_false,
      TauCeti.subcodeSupport_bot] at hmem
    exact hmem
  have h1_mem : (fun _ : ι ↦ true) ∈ A := by
    rw [TauCeti.LinearCode.mem_bitErasureEvent, TauCeti.LinearCode.erasureSubcode_const_true]
    exact hi₀
  have hf0 : f 0 = 0 := by
    have heq := ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real
      (0 : unitInterval) A
    rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)] at heq
    simpa [f, h0_notMem] using heq
  have hf1 : f 1 = 1 := by
    have heq := ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real
      (1 : unitInterval) A
    rw [ProbabilityTheory.bernoulliHomMeasure_one, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)] at heq
    simpa [f, h1_mem] using heq
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    constructor <;> norm_num
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hhalf
  let pStar : unitInterval := ⟨s, hs_mem.1, hs_mem.2⟩
  have hpStar : IsIntrinsicBitHalfThreshold C i₀ pStar := by
    rw [isIntrinsicBitHalfThreshold_def]
    calc
      (ProbabilityTheory.bernoulliHomMeasure ι pStar).real (C.bitErasureEvent i₀) =
          f (pStar : ℝ) :=
        (ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real pStar A).symm
      _ = 1 / 2 := hs_eq
  exact ⟨pStar, hpStar, half_le_of_isIntrinsicBitHalfThreshold hpStar⟩

/-- Every binary Reed–Muller code `RM(n, d)` (`n d : ℕ`) admits an intrinsic bit-erasure
half-threshold `pStar` at coordinate `0` satisfying `1 / 2 ≤ pStar`. -/
theorem exists_intrinsicBitThreshold_reedMuller (n d : ℕ) :
    ∃ pStar : unitInterval,
      IsIntrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) 0 pStar ∧
        (1 / 2 : ℝ) ≤ (pStar : ℝ) := by
  have h1_mem : (1 : (Fin n → ZMod 2) → ZMod 2) ∈
      TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n := by
    rw [← TauCeti.monomialFun_zero (ZMod 2) (n := n)]
    exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
  have hsupp : (0 : Fin n → ZMod 2) ∈
      TauCeti.subcodeSupport (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) :=
    TauCeti.mem_subcodeSupport.mpr ⟨1, h1_mem, one_ne_zero⟩
  exact exists_intrinsicBitThreshold_of_mem_subcodeSupport _ hsupp

end ReedMullerIntrinsicThreshold

section StandingHypothesesWitness

/-- Standing-hypothesis non-vacuity witness showing that binary linear codes of length `≥ 10`,
nontrivial and proper, with 2-transitive permutation automorphism group, intrinsic half-threshold
`pStar`, `p ≤ pStar`, and dimension bound `N * exp(-(pStar - p)/2 * log₂(N - 1)) ≤ dim C` are
jointly inhabited on `singleParityCheckCode (ZMod 2) (Fin 1024)` and
`reedMullerCode (ZMod 2) 3 5`. -/
theorem exists_standing_hypotheses_witness :
    (∃ (pStar p : unitInterval),
      10 ≤ Fintype.card (Fin 1024) ∧
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024) ≠ ⊥ ∧
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024) ≠ ⊤ ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)).toAddSubgroup)
        (Fin 1024) 2 ∧
      IsIntrinsicBitHalfThreshold (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)) 0 pStar ∧
      p ≤ pStar ∧
      (Fintype.card (Fin 1024) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024))) ∧
    (∃ (pStar p : unitInterval),
      10 ≤ Fintype.card (Fin 5 → ZMod 2) ∧
      TauCeti.reedMullerCode (ZMod 2) 3 5 ≠ ⊥ ∧
      TauCeti.reedMullerCode (ZMod 2) 3 5 ≠ ⊤ ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut
          (TauCeti.reedMullerCode (ZMod 2) 3 5).toAddSubgroup)
        (Fin 5 → ZMod 2) 2 ∧
      IsIntrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) 3 5) 0 pStar ∧
      p ≤ pStar ∧
      (Fintype.card (Fin 5 → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 3 5)) := by
  classical
  constructor
  · obtain ⟨pStar, p, hcard10, hbot, htop, h2trans, hpStar, hp_le, hp_eq, _⟩ :=
      exists_counterexample_bitcapacity_intrinsic
    have hspc_dim : Module.finrank (ZMod 2)
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)) = 1023 := by
      rw [TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
    have hpStar_half := half_le_of_isIntrinsicBitHalfThreshold hpStar
    have hdiff : (1 / 4 : ℝ) ≤ (pStar : ℝ) - (p : ℝ) := by
      rw [hp_eq]
      linarith [hpStar_half]
    have hdiff_nn : 0 ≤ ((pStar : ℝ) - (p : ℝ)) / 2 := by
      linarith [hdiff]
    have hlog : (9 : ℝ) ≤ Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) := by
      have hcard_sub : ((Fintype.card (Fin 1024) : ℝ) - 1) = 1023 := by norm_num
      rw [hcard_sub]
      have hpow : ((2 : ℝ) ^ (9 : ℕ)) ≤ 1023 := by norm_num
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    have hdim_bound : (Fintype.card (Fin 1024) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)) := by
      have harg : -((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) ≤ -1 := by
        have hmul : (9 / 8 : ℝ) ≤
            ((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) :=
          calc
            (9 / 8 : ℝ) = (1 / 8 : ℝ) * 9 := by norm_num
            _ ≤ ((pStar : ℝ) - (p : ℝ)) / 2 *
                Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1) :=
              mul_le_mul (by linarith [hdiff]) hlog (by norm_num) hdiff_nn
        rw [neg_div, neg_mul]
        exact (neg_le_neg hmul).trans (by norm_num)
      have hexp_le := Real.exp_le_exp.mpr harg
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he1
      have hbound_real : (Fintype.card (Fin 1024) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) ≤ 1023 :=
        calc
          (Fintype.card (Fin 1024) : ℝ) *
              Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
                Real.logb 2 ((Fintype.card (Fin 1024) : ℝ) - 1)) ≤
              (Fintype.card (Fin 1024) : ℝ) * Real.exp (-1) :=
            mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ ≤ (Fintype.card (Fin 1024) : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hinv.le (Nat.cast_nonneg _)
          _ ≤ 1023 := by norm_num
      exact hbound_real.trans_eq (by rw [hspc_dim]; norm_num)
    exact ⟨pStar, p, hcard10, hbot, htop, h2trans, hpStar, hp_le, hdim_bound⟩
  · let C := TauCeti.reedMullerCode (ZMod 2) 3 5
    have hcard : Fintype.card (Fin 5 → ZMod 2) = 32 := by simp
    have hcard10 : 10 ≤ Fintype.card (Fin 5 → ZMod 2) := by omega
    have hdim_eq : Module.finrank (ZMod 2) C = 26 := by
      simpa [C] using (ReedMuller.finrank_reedMullerCode_zmod_two 5 3).trans (by decide)
    have hbot : C ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hdim_eq
      omega
    have htop : C ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hdim_eq
      omega
    have h2trans : MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 5 → ZMod 2) 2 :=
      ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) 3 5
    obtain ⟨pStar, hpStar, hpStar_half⟩ := exists_intrinsicBitThreshold_reedMuller 5 3
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    have hp_coe : (p : ℝ) = 1 / 4 := rfl
    have hp_le : p ≤ pStar := by
      rw [← Subtype.coe_le_coe]
      calc
        (p : ℝ) = 1 / 4 := hp_coe
        _ ≤ 1 / 2 := by norm_num
        _ ≤ (pStar : ℝ) := hpStar_half
    have hdiff : (1 / 4 : ℝ) ≤ (pStar : ℝ) - (p : ℝ) := by
      rw [hp_coe]
      linarith [hpStar_half]
    have hdiff_nn : 0 ≤ ((pStar : ℝ) - (p : ℝ)) / 2 := by
      linarith [hdiff]
    have hlog : (4 : ℝ) ≤ Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1) := by
      have hcard_sub : ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1) = 31 := by
        rw [hcard]; norm_num
      rw [hcard_sub]
      have hpow : ((2 : ℝ) ^ (4 : ℕ)) ≤ 31 := by norm_num
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    have hdim_bound : (Fintype.card (Fin 5 → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) C := by
      have harg : -((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1) ≤ -(1 / 2 : ℝ) := by
        have hmul : (1 / 2 : ℝ) ≤
            ((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1) :=
          calc
            (1 / 2 : ℝ) = (1 / 8 : ℝ) * 4 := by norm_num
            _ ≤ ((pStar : ℝ) - (p : ℝ)) / 2 *
                Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1) :=
              mul_le_mul (by linarith [hdiff]) hlog (by norm_num) hdiff_nn
        rw [neg_div, neg_mul]
        exact (neg_le_neg hmul).trans (by norm_num)
      have hexp_le := Real.exp_le_exp.mpr harg
      have h12 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have hinv : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
        rw [Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h12
      have hbound_real : (Fintype.card (Fin 5 → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1)) ≤ 26 :=
        calc
          (Fintype.card (Fin 5 → ZMod 2) : ℝ) *
              Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
                Real.logb 2 ((Fintype.card (Fin 5 → ZMod 2) : ℝ) - 1)) ≤
              (Fintype.card (Fin 5 → ZMod 2) : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ ≤ (Fintype.card (Fin 5 → ZMod 2) : ℝ) * (2 / 3) :=
            mul_le_mul_of_nonneg_left hinv.le (Nat.cast_nonneg _)
          _ ≤ 26 := by rw [hcard]; norm_num
      exact hbound_real.trans_eq (by rw [hdim_eq]; norm_num)
    exact ⟨pStar, p, hcard10, hbot, htop, h2trans, hpStar, hp_le, hdim_bound⟩

end StandingHypothesesWitness

end Papers.arxiv_2501_05748
