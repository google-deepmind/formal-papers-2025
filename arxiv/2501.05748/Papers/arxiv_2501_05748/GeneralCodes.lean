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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Bit-to-Block Threshold Bounds for General and Doubly Transitive Linear Codes

This module formalizes the general-code and doubly transitive erasure-threshold results from
*From Bit to Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`) over canonical `TauCeti`
and `PaperLib` carriers under standard Lean axioms:

* `bitcapacity_extrinsic`, `margulis_russo_lemma`, and `erasure_tillich_zemor`: paper-namespace
  wrappers for the doubly transitive bit-erasure decay bound (using the extrinsic half-threshold
  repair), the Margulis–Russo boundary derivative identity, and the Tillich–Zémor boundary-weight
  lower bound.
* `straightshot`: the inverse-threshold gap bound between `invThreshold C N₀` and
  `invThreshold C 1`.
* `finrank_le_ncard_subcodeSupport`, `one_add_log_le_logb_two`, `harmonic_le_logb_two`,
  `bittoblock`, and `bittoblock_of_lt_one`: the bit-to-block block-erasure probability bound for
  general binary linear codes.
* `one_le_floor_card_mul_exp` and `thm2transitive_extrinsic`: specialization of the bit-to-block
  bound to doubly transitive binary linear codes under the extrinsic half-threshold formulation.
* `exists_generalCodes_spc_witness`: non-degenerate concrete witness on the binary
  single-parity-check code of length `16` jointly inhabiting the main theorems.
-/

public section

namespace Papers.arxiv_2501_05748

section KnownResults

/-- Extrinsic doubly transitive bit-erasure exponential decay bound: if the permutation automorphism
group of `C` acts 2-transitively on `ι` and `pStar` is an extrinsic bit-erasure half-threshold at
coordinate `i₀`, then for all `p ≤ pStar` and every coordinate `i`, the bit-erasure probability is
at most `exp(-(pStar - p) * log₂(|ι| - 1))`. -/
theorem bitcapacity_extrinsic {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) ι 2)
    (i₀ : ι) {pStar p : unitInterval}
    (hpStar : IsExtrinsicBitHalfThreshold C i₀ pStar) (hp : p ≤ pStar) (i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) := by
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_isExtrinsicBitHalfThreshold hpStar
  rw [isExtrinsicBitHalfThreshold_def] at hpStar
  exact C.bitErasure_prob_le_of_isMultiplyPretransitive hcard h2trans i₀ hpStar hp i

/-- Margulis–Russo lemma for an increasing Boolean event `g`: `p * deriv ... = ∫ h_g dℙ_p` for all
`p : unitInterval`, and `deriv ... = (1 / p) * ∫ h_g dℙ_p` whenever `0 < (p : ℝ)`. -/
theorem margulis_russo_lemma {ι : Type*} [Fintype ι] {g : Set (ι → Bool)}
    (hg : IsUpperSet g) (p : unitInterval) :
    ((p : ℝ) *
        deriv (fun s : ℝ ↦ ProbabilityTheory.multilinearExt g (fun _ ↦ s)) (p : ℝ) =
      ∫ ω, (ProbabilityTheory.downBoundarySize g ω : ℝ)
        ∂(ProbabilityTheory.bernoulliHomMeasure ι p)) ∧
    (0 < (p : ℝ) →
      deriv (fun s : ℝ ↦ ProbabilityTheory.multilinearExt g (fun _ ↦ s)) (p : ℝ) =
        (1 / (p : ℝ)) * ∫ ω, (ProbabilityTheory.downBoundarySize g ω : ℝ)
          ∂(ProbabilityTheory.bernoulliHomMeasure ι p)) := by
  refine ⟨ProbabilityTheory.mul_deriv_multilinearExt_const_eq_integral_downBoundarySize hg p, ?_⟩
  intro hp
  rw [one_div]
  exact ProbabilityTheory.deriv_multilinearExt_const_eq_inv_mul_integral_downBoundarySize hg hp

/-- Tillich–Zémor downward-boundary bound and dimension-drop probability identity for the erasure
dimension events of a binary linear code `C`. -/
theorem erasure_tillich_zemor {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) :
    TauCeti.generalizedHammingWeight C r ≤
      ProbabilityTheory.minPosDownBoundarySize (C.erasureDimEvent r) ∧
    ∀ p : unitInterval,
      (ProbabilityTheory.bernoulliHomMeasure ι p).real
          {ω | ProbabilityTheory.downBoundarySize (C.erasureDimEvent r) ω ≠ 0} =
        erasureDimProb C r p - erasureDimProb C (r + 1) p := by
  refine ⟨C.tillichZemor_le_minPosDownBoundarySize hr1 hr, fun p ↦ ?_⟩
  rw [erasureDimProb_def, erasureDimProb_def]
  exact C.bernoulliHomMeasure_real_erasureDimEvent_sub_succ p hr1

end KnownResults

section StraightShot

private lemma continuous_invThreshold {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ Module.finrank (ZMod 2) C) :
    Continuous (invThreshold C k hk1 hk) := by
  have he : Continuous (C.erasureThresholdEquiv k hk1 hk) :=
    C.continuous_erasureThresholdEquiv k hk1 hk
  let h : unitInterval ≃ₜ unitInterval := Continuous.homeoOfEquivCompactToT2 he
  have hsymm : (h.symm : unitInterval → unitInterval) = invThreshold C k hk1 hk := by
    ext α
    rw [invThreshold_def]
    rfl
  simpa [hsymm] using h.continuous_symm

/-- Straight-shot inverse-threshold bound: for `1 ≤ N₀ ≤ dim C`, letting
`γ := √(∑ r ∈ Finset.Ico 1 N₀, 1 / d_r(C))`, every `α : unitInterval` with `α + γ ≤ 1` satisfies
`θ_{N₀}(α) - γ ≤ θ_1(α + γ)`. -/
theorem straightshot {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    {N₀ : ℕ} (hN₀_pos : 1 ≤ N₀) (hN₀_le : N₀ ≤ Module.finrank (ZMod 2) C)
    (α : unitInterval)
    (hαγ : (α : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 N₀,
      1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤ 1) :
    let γ : ℝ := Real.sqrt (∑ r ∈ Finset.Ico 1 N₀,
      1 / (TauCeti.generalizedHammingWeight C r : ℝ))
    ((invThreshold C N₀ hN₀_pos hN₀_le α : unitInterval) : ℝ) - γ ≤
      ((invThreshold C 1 (by omega) (hN₀_pos.trans hN₀_le)
        ⟨(α : ℝ) + γ, add_nonneg (unitInterval.nonneg α) (Real.sqrt_nonneg _), hαγ⟩ :
        unitInterval) : ℝ) := by
  dsimp only
  rcases eq_or_lt_of_le hN₀_pos with hN₀_eq | hN₀_gt
  · subst hN₀_eq
    have hγ0 : Real.sqrt (∑ r ∈ Finset.Ico 1 1,
        1 / (TauCeti.generalizedHammingWeight C r : ℝ)) = 0 := by simp
    have hα_eq : (⟨(α : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 1,
          1 / (TauCeti.generalizedHammingWeight C r : ℝ)),
        add_nonneg (unitInterval.nonneg α) (Real.sqrt_nonneg _), hαγ⟩ : unitInterval) = α := by
      ext
      simp
    rw [hα_eq]
    linarith
  · set γsq : ℝ := ∑ r ∈ Finset.Ico 1 N₀, 1 / (TauCeti.generalizedHammingWeight C r : ℝ)
    set γ : ℝ := Real.sqrt γsq
    have hγsq_pos : 0 < γsq := by
      refine Finset.sum_pos' (fun r _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
        ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN₀_gt⟩, ?_⟩
      have hd1 : 0 < (TauCeti.generalizedHammingWeight C 1 : ℝ) :=
        Nat.cast_pos.mpr (TauCeti.one_le_generalizedHammingWeight C le_rfl (hN₀_pos.trans hN₀_le))
      exact div_pos zero_lt_one hd1
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hγsq_pos
    have hγ_sq : γ ^ 2 = γsq := Real.sq_sqrt hγsq_pos.le
    let θ : ℕ → ℝ → ℝ := fun k t ↦
      if hk : 1 ≤ k ∧ k ≤ Module.finrank (ZMod 2) C then
        ((invThreshold C k hk.1 hk.2 (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ)
      else 0
    have hθ_eq : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank (ZMod 2) C) (t : ℝ),
        θ k t = ((invThreshold C k hk1 hk (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ) :=
      fun k hk1 hk t ↦ by simp [θ, hk1, hk]
    have hθ_cont : ∀ k : ℕ, Continuous (θ k) := fun k ↦ by
      by_cases hk : 1 ≤ k ∧ k ≤ Module.finrank (ZMod 2) C
      · have heq : θ k = fun t ↦
            ((invThreshold C k hk.1 hk.2 (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ) := by
          ext t
          exact hθ_eq k hk.1 hk.2 t
        rw [heq]
        exact continuous_subtype_val.comp
          ((continuous_invThreshold C k hk.1 hk.2).comp continuous_projIcc)
      · have heq : θ k = fun _ ↦ (0 : ℝ) := by
          ext t
          simp [θ, hk]
        rw [heq]
        exact continuous_const
    have hint_diff : ∀ r ∈ Finset.Ico 1 N₀,
        IntervalIntegrable (fun t ↦ θ (r + 1) t - θ r t) MeasureTheory.volume 0 1 := by
      intro r _
      exact ((hθ_cont (r + 1)).sub (hθ_cont r)).intervalIntegrable 0 1
    have hint_sum : ∫ t in (0 : ℝ)..1, (θ N₀ t - θ 1 t) ≤ γsq := by
      have htele : (fun t : ℝ ↦ θ N₀ t - θ 1 t) =
          fun t ↦ ∑ r ∈ Finset.Ico 1 N₀, (θ (r + 1) t - θ r t) := by
        ext t
        exact (Finset.sum_Ico_sub (fun r ↦ θ r t) hN₀_pos).symm
      rw [htele, intervalIntegral.integral_finsetSum hint_diff]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrN₀⟩
      have hsub_int : ∫ t in (0 : ℝ)..1, (θ (r + 1) t - θ r t) =
          ∫ t in (0 : ℝ)..1,
            (((C.erasureThresholdEquiv (r + 1) (by omega) (by omega)).symm
                (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ) -
              (((C.erasureThresholdEquiv r hr1 (by omega)).symm
                (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [hθ_eq (r + 1) (by omega) (by omega) t, hθ_eq r hr1 (by omega) t,
          invThreshold_def, invThreshold_def]
      rw [hsub_int]
      exact C.integral_erasureThresholdEquiv_symm_sub_le hr1 (by omega)
    have hnonneg : ∀ t : ℝ, 0 ≤ θ N₀ t - θ 1 t := fun t ↦ by
      rw [hθ_eq N₀ hN₀_pos hN₀_le t, hθ_eq 1 le_rfl (hN₀_pos.trans hN₀_le) t, sub_nonneg,
        Subtype.coe_le_coe]
      exact invThreshold_mono_r C hN₀_pos le_rfl hN₀_le (Set.projIcc 0 1 zero_le_one t)
    have hex_pt : ∃ t ∈ Set.Icc (α : ℝ) ((α : ℝ) + γ), θ N₀ t - θ 1 t ≤ γ := by
      by_contra hnone
      push Not at hnone
      have hlt_int : γ * γ < ∫ t in (α : ℝ)..((α : ℝ) + γ), (θ N₀ t - θ 1 t) := by
        have hconst : ∫ _ in (α : ℝ)..((α : ℝ) + γ), γ = γ * γ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
        rw [← hconst]
        refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (by linarith) continuousOn_const ((hθ_cont N₀).sub (hθ_cont 1)).continuousOn
          (fun t ht ↦ (hnone t ⟨ht.1.le, ht.2⟩).le) ?_
        exact ⟨(α : ℝ), ⟨le_rfl, by linarith⟩, hnone (α : ℝ) ⟨le_rfl, by linarith⟩⟩
      have hmono_int : ∫ t in (α : ℝ)..((α : ℝ) + γ), (θ N₀ t - θ 1 t) ≤
          ∫ t in (0 : ℝ)..1, (θ N₀ t - θ 1 t) := by
        refine intervalIntegral.integral_mono_interval (unitInterval.nonneg α)
          (by linarith) hαγ (Filter.Eventually.of_forall hnonneg)
          (((hθ_cont N₀).sub (hθ_cont 1)).intervalIntegrable 0 1)
      have hγ_sq' : γ * γ = γsq := by rw [← sq, hγ_sq]
      linarith
    rcases hex_pt with ⟨t, ht_mem, ht_le⟩
    have ht_unit : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(unitInterval.nonneg α).trans ht_mem.1, ht_mem.2.trans hαγ⟩
    let t' : unitInterval := ⟨t, ht_unit⟩
    have hproj : Set.projIcc 0 1 zero_le_one t = t' :=
      Set.projIcc_of_mem zero_le_one ht_unit
    rw [hθ_eq N₀ hN₀_pos hN₀_le t, hθ_eq 1 le_rfl (hN₀_pos.trans hN₀_le) t, hproj] at ht_le
    have h1 : invThreshold C N₀ hN₀_pos hN₀_le α ≤ invThreshold C N₀ hN₀_pos hN₀_le t' :=
      invThreshold_mono C N₀ hN₀_pos hN₀_le (Subtype.coe_le_coe.mp ht_mem.1)
    let β : unitInterval := ⟨(α : ℝ) + γ,
      add_nonneg (unitInterval.nonneg α) (Real.sqrt_nonneg _), hαγ⟩
    have h2 : invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) t' ≤
        invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β :=
      invThreshold_mono C 1 le_rfl (hN₀_pos.trans hN₀_le) (Subtype.coe_le_coe.mp ht_mem.2)
    have h1r : ((invThreshold C N₀ hN₀_pos hN₀_le α : unitInterval) : ℝ) ≤
        ((invThreshold C N₀ hN₀_pos hN₀_le t' : unitInterval) : ℝ) := h1
    have h2r : ((invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) t' : unitInterval) : ℝ) ≤
        ((invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β : unitInterval) : ℝ) := h2
    linarith

end StraightShot

section BitToBlock

/-- The dimension of any linear subcode `D` over a finite coordinate set is at most the size of
its coordinate support. -/
theorem finrank_le_ncard_subcodeSupport {F ι : Type*} [Field F] [Finite ι]
    (D : TauCeti.LinearCode F ι) :
    Module.finrank F D ≤ (TauCeti.subcodeSupport D).ncard := by
  simpa [TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport] using
    TauCeti.le_generalizedHammingWeight_self D le_rfl

/-- For `10 ≤ N`, `1 + ln N ≤ log₂ N`. -/
theorem one_add_log_le_logb_two {N : ℕ} (hN : 10 ≤ N) :
    1 + Real.log (N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
  have hlog_pow : Real.log ((2 : ℝ) ^ 33) < Real.log ((10 : ℝ) ^ 10) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  norm_num at hlog_pow
  have hlog10_N : Real.log 10 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h33 : (33 : ℝ) / 10 * Real.log 2 ≤ Real.log (N : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hmul := mul_le_mul_of_nonneg_left h33 (show 0 ≤ 1 - Real.log 2 by linarith)
  have hlow : Real.log 2 ≤ (1 - Real.log 2) * ((33 : ℝ) / 10 * Real.log 2) := by
    have hcoeff : (1 : ℝ) ≤ (1 - Real.log 2) * ((33 : ℝ) / 10) := by linarith
    calc
      Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ ≤ ((1 - Real.log 2) * ((33 : ℝ) / 10)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hcoeff hlog2_pos.le
      _ = (1 - Real.log 2) * ((33 : ℝ) / 10 * Real.log 2) := by ring
  rw [Real.logb]
  exact (le_div_iff₀' hlog2_pos).mpr (by linarith)

/-- Harmonic sum bound: for `1 ≤ M ≤ N` and `10 ≤ N`, `∑ r ∈ Icc 1 M, 1 / r ≤ log₂ N`. -/
theorem harmonic_le_logb_two {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hN : 10 ≤ N) :
    ∑ r ∈ Finset.Icc 1 M, (1 / (r : ℝ)) ≤ Real.logb 2 (N : ℝ) := by
  have hharm : ∑ r ∈ Finset.Icc 1 M, (1 / (r : ℝ)) = (harmonic M : ℝ) := by
    rw [harmonic, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ ↦ (i : ℚ)⁻¹) 0 M (c := 1),
      Finset.Ico_add_one_right_eq_Icc, Rat.cast_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [one_div]
  have h1 : (harmonic M : ℝ) ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMN_real : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
  have h2 : 1 + Real.log (M : ℝ) ≤ 1 + Real.log (N : ℝ) := by gcongr
  exact hharm.le.trans (h1.trans (h2.trans (one_add_log_le_logb_two hN)))

private lemma integral_finrank_erasureSubcode_le {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (p δ : unitInterval)
    (hbit : ∀ i : ι,
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤ (δ : ℝ)) :
    ∫ ω, (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ)
        ∂(ProbabilityTheory.bernoulliHomMeasure ι p) ≤
      (Fintype.card ι : ℝ) * (δ : ℝ) := by
  classical
  let μ := ProbabilityTheory.bernoulliHomMeasure ι p
  have hpt : ∀ ω : ι → Bool, (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ) ≤
      ∑ i : ι, (C.bitErasureEvent i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have hfin : (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ) ≤
        ((TauCeti.subcodeSupport (C.erasureSubcode ω)).ncard : ℝ) :=
      Nat.cast_le.mpr (finrank_le_ncard_subcodeSupport (C.erasureSubcode ω))
    have hcard : ((TauCeti.subcodeSupport (C.erasureSubcode ω)).ncard : ℝ) =
        ∑ i : ι, (C.bitErasureEvent i).indicator (fun _ ↦ (1 : ℝ)) ω := by
      rw [Set.ncard_eq_toFinset_card' (TauCeti.subcodeSupport (C.erasureSubcode ω)),
        show (TauCeti.subcodeSupport (C.erasureSubcode ω)).toFinset =
          Finset.univ.filter fun i : ι ↦ ω ∈ C.bitErasureEvent i by
            ext i; simp [TauCeti.LinearCode.mem_bitErasureEvent],
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω ∈ C.bitErasureEvent i <;> simp [hi]
    exact hfin.trans_eq hcard
  have hmono : ∫ ω, (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ) ∂μ ≤
      ∫ ω, ∑ i : ι, (C.bitErasureEvent i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite hpt
  have hsum_int : ∫ ω, ∑ i : ι, (C.bitErasureEvent i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ∑ i : ι, μ.real (C.bitErasureEvent i) := by
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : MeasurableSet (C.bitErasureEvent i) := by
      rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
      trivial
    rw [MeasureTheory.integral_indicator hm, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hsum_le : ∑ i : ι, μ.real (C.bitErasureEvent i) ≤ (Fintype.card ι : ℝ) * (δ : ℝ) := by
    calc
      ∑ i : ι, μ.real (C.bitErasureEvent i) ≤ ∑ _ : ι, (δ : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hbit i
      _ = (Fintype.card ι : ℝ) * (δ : ℝ) := by simp
  exact hmono.trans (hsum_int.le.trans hsum_le)

private lemma prob_blockErasureEvent_le_card_mul {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (p δ : unitInterval)
    (hbit : ∀ i : ι,
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤ (δ : ℝ)) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real (blockErasureEvent C) ≤
      (Fintype.card ι : ℝ) * (δ : ℝ) := by
  let μ := ProbabilityTheory.bernoulliHomMeasure ι p
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω ↦ (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    MeasureTheory.Integrable.of_finite 1
  rw [one_mul] at hmarkov
  have hsub : blockErasureEvent C ⊆
      {ω : ι → Bool | (1 : ℝ) ≤ (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ)} := by
    intro ω hω
    rw [blockErasureEvent_eq_erasureDimEvent_one, TauCeti.LinearCode.mem_erasureDimEvent] at hω
    exact_mod_cast hω
  exact (MeasureTheory.measureReal_mono hsub).trans
    (hmarkov.trans (integral_finrank_erasureSubcode_le C p δ hbit))

/-- Bit-to-block threshold bound for general binary linear codes when `1 ≤ ⌊√δ N⌋`. -/
theorem bittoblock {ι : Type*} [Fintype ι] (hN : 10 ≤ Fintype.card ι)
    (C : TauCeti.LinearCode (ZMod 2) ι) (p δ : unitInterval)
    (hdim : Real.sqrt (δ : ℝ) * Fintype.card ι ≤ Module.finrank (ZMod 2) C)
    (hbit : ∀ i : ι,
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤ (δ : ℝ))
    (hM : 1 ≤ Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι)) :
    let M := Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι)
    let Δ := minGhwRatio C M hM
    let shift := Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ)
    (ProbabilityTheory.bernoulliHomMeasure ι
        (shiftUnitInterval p (Real.sqrt_nonneg (Real.logb 2 (Fintype.card ι) / Δ)))).real
      (blockErasureEvent C) ≤
      Real.sqrt (δ : ℝ) + shift := by
  dsimp only
  set M : ℕ := Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι)
  set Δ : ℝ := minGhwRatio C M hM
  set shift : ℝ := Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ)
  by_cases htriv : 1 ≤ Real.sqrt (δ : ℝ) + shift
  · exact MeasureTheory.measureReal_le_one.trans htriv
  · push Not at htriv
    have hshift_nn : 0 ≤ shift := Real.sqrt_nonneg _
    have hsqrt_le_one : Real.sqrt (δ : ℝ) ≤ 1 := by linarith
    have hfl : (M : ℝ) ≤ Real.sqrt (δ : ℝ) * Fintype.card ι :=
      Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    have hM_le_dim : M ≤ Module.finrank (ZMod 2) C := by exact_mod_cast hfl.trans hdim
    have hMN : M ≤ Fintype.card ι := by
      have hle_N : Real.sqrt (δ : ℝ) * Fintype.card ι ≤ (Fintype.card ι : ℝ) := by
        nlinarith [unitInterval.nonneg δ, Real.sqrt_nonneg (δ : ℝ)]
      exact_mod_cast hfl.trans hle_N
    have hΔ_pos : 0 < Δ := minGhwRatio_pos C hM hM_le_dim
    have hε_pos : 0 < Real.sqrt (δ : ℝ) * Fintype.card ι := by
      have hM_pos : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hmarkov : ∀ N₀ : ℕ, Real.sqrt (δ : ℝ) * Fintype.card ι ≤ N₀ →
        erasureDimProb C N₀ p ≤ Real.sqrt (δ : ℝ) := by
      intro N₀ hN₀
      rw [erasureDimProb_def]
      have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := ProbabilityTheory.bernoulliHomMeasure ι p)
        (f := fun ω ↦ (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ))
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        MeasureTheory.Integrable.of_finite (Real.sqrt (δ : ℝ) * Fintype.card ι)
      have hsub : C.erasureDimEvent N₀ ⊆
          {ω : ι → Bool | Real.sqrt (δ : ℝ) * Fintype.card ι ≤
            (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ)} := fun ω hω ↦
        hN₀.trans (Nat.cast_le.mpr (TauCeti.LinearCode.mem_erasureDimEvent.mp hω))
      have hmul_le : (Real.sqrt (δ : ℝ) * Fintype.card ι) *
            (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent N₀) ≤
          (Real.sqrt (δ : ℝ) * Fintype.card ι) * Real.sqrt (δ : ℝ) := by
        calc
          (Real.sqrt (δ : ℝ) * Fintype.card ι) *
                (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent N₀) ≤
              (Real.sqrt (δ : ℝ) * Fintype.card ι) *
                (ProbabilityTheory.bernoulliHomMeasure ι p).real
                  {ω : ι → Bool | Real.sqrt (δ : ℝ) * Fintype.card ι ≤
                    (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ)} :=
            mul_le_mul_of_nonneg_left (MeasureTheory.measureReal_mono hsub) hε_pos.le
          _ ≤ ∫ ω, (Module.finrank (ZMod 2) (C.erasureSubcode ω) : ℝ)
              ∂(ProbabilityTheory.bernoulliHomMeasure ι p) := hmk
          _ ≤ (Fintype.card ι : ℝ) * (δ : ℝ) := integral_finrank_erasureSubcode_le C p δ hbit
          _ = (Real.sqrt (δ : ℝ) * Fintype.card ι) * Real.sqrt (δ : ℝ) := by
            conv_lhs => rw [← Real.mul_self_sqrt (unitInterval.nonneg δ)]
            ring
      exact le_of_mul_le_mul_left hmul_le hε_pos
    have hstep : ∀ {N₀ : ℕ} (hN₀_pos : 1 ≤ N₀) (hN₀_le : N₀ ≤ Module.finrank (ZMod 2) C),
        N₀ ≤ M + 1 → Real.sqrt (δ : ℝ) * Fintype.card ι ≤ N₀ →
        (ProbabilityTheory.bernoulliHomMeasure ι (shiftUnitInterval p hshift_nn)).real
            (blockErasureEvent C) ≤
          Real.sqrt (δ : ℝ) + shift := by
      intro N₀ hN₀_pos hN₀_le hN₀_M hε_N₀
      set γsq : ℝ := ∑ r ∈ Finset.Ico 1 N₀, 1 / (TauCeti.generalizedHammingWeight C r : ℝ)
      set γ : ℝ := Real.sqrt γsq
      have hγsq_le : γsq ≤ Real.logb 2 (Fintype.card ι) / Δ := by
        have hIco_sub : Finset.Ico 1 N₀ ⊆ Finset.Icc 1 M := fun r hr ↦ by
          rcases Finset.mem_Ico.mp hr with ⟨hr1, hrN₀⟩
          exact Finset.mem_Icc.mpr ⟨hr1, by omega⟩
        have h1 : γsq ≤ ∑ r ∈ Finset.Icc 1 M, 1 / (TauCeti.generalizedHammingWeight C r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)
        have h2 : ∑ r ∈ Finset.Icc 1 M, 1 / (TauCeti.generalizedHammingWeight C r : ℝ) ≤
            (1 / Δ) * ∑ r ∈ Finset.Icc 1 M, (1 / (r : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rcases Finset.mem_Icc.mp hr with ⟨hr1, hrM⟩
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
          have hmul : Δ * r ≤ (TauCeti.generalizedHammingWeight C r : ℝ) :=
            (le_div_iff₀ hr_pos).mp (minGhwRatio_le_div C hM hr1 hrM)
          rw [one_div, one_div, one_div, ← mul_inv]
          exact inv_anti₀ (mul_pos hΔ_pos hr_pos) hmul
        have h3 : (1 / Δ) * ∑ r ∈ Finset.Icc 1 M, (1 / (r : ℝ)) ≤
            (1 / Δ) * Real.logb 2 (Fintype.card ι) :=
          mul_le_mul_of_nonneg_left (harmonic_le_logb_two hM hMN hN) (one_div_nonneg.mpr hΔ_pos.le)
        calc
          γsq ≤ (1 / Δ) * Real.logb 2 (Fintype.card ι) := h1.trans (h2.trans h3)
          _ = Real.logb 2 (Fintype.card ι) / Δ := by ring
      have hγ_le : γ ≤ shift := Real.sqrt_le_sqrt hγsq_le
      have hαγ : Real.sqrt (δ : ℝ) + γ ≤ 1 := by linarith
      let α : unitInterval := ⟨Real.sqrt (δ : ℝ), Real.sqrt_nonneg _, hsqrt_le_one⟩
      let β_γ : unitInterval := ⟨(α : ℝ) + γ,
        add_nonneg (unitInterval.nonneg α) (Real.sqrt_nonneg _), hαγ⟩
      let β_s : unitInterval := ⟨Real.sqrt (δ : ℝ) + shift,
        add_nonneg (Real.sqrt_nonneg _) hshift_nn, htriv.le⟩
      have hp_le_inv : p ≤ invThreshold C N₀ hN₀_pos hN₀_le α :=
        (le_invThreshold_iff C N₀ hN₀_pos hN₀_le p α).mpr (hmarkov N₀ hε_N₀)
      have hss := straightshot C hN₀_pos hN₀_le α hαγ
      have hinv_mono := invThreshold_mono C 1 le_rfl (hN₀_pos.trans hN₀_le)
        (show β_γ ≤ β_s from Subtype.coe_le_coe.mp (by dsimp [β_γ, β_s, α]; linarith))
      have hp_shift_le : (p : ℝ) - shift ≤
          ((invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β_s : unitInterval) : ℝ) := by
        have hp_real : (p : ℝ) ≤ ((invThreshold C N₀ hN₀_pos hN₀_le α : unitInterval) : ℝ) :=
          hp_le_inv
        have hinv_real : ((invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β_γ : unitInterval) : ℝ) ≤
            ((invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β_s : unitInterval) : ℝ) := hinv_mono
        linarith
      by_cases hps : (p : ℝ) < shift
      · have h0 : shiftUnitInterval p hshift_nn = 0 :=
          Subtype.ext (coe_shiftUnitInterval_of_lt p hshift_nn hps)
        rw [h0, prob_blockErasureEvent_zero]
        exact add_nonneg (Real.sqrt_nonneg _) hshift_nn
      · push Not at hps
        have hshift_le : shiftUnitInterval p hshift_nn ≤
            invThreshold C 1 le_rfl (hN₀_pos.trans hN₀_le) β_s := by
          rw [← Subtype.coe_le_coe, coe_shiftUnitInterval_of_le p hshift_nn hps]
          exact hp_shift_le
        rw [← erasureDimProb_one_eq_blockErasure]
        exact (le_invThreshold_iff C 1 le_rfl (hN₀_pos.trans hN₀_le)
          (shiftUnitInterval p hshift_nn) β_s).mp hshift_le
    rcases lt_or_eq_of_le hM_le_dim with hM_lt | hM_eq
    · refine hstep (by omega) hM_lt le_rfl ?_
      exact_mod_cast (Nat.lt_floor_add_one (Real.sqrt (δ : ℝ) * Fintype.card ι)).le
    · have hdim_eq : (Module.finrank (ZMod 2) C : ℝ) = (M : ℝ) := by rw [hM_eq]
      exact hstep hM hM_eq.le (Nat.le_succ M) (by linarith)

/-- Bit-to-block bound in the small-`δ` regime `Real.sqrt (δ : ℝ) * Fintype.card ι < 1`. -/
theorem bittoblock_of_lt_one {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (p δ : unitInterval) (hlt : Real.sqrt (δ : ℝ) * Fintype.card ι < 1)
    (hbit : ∀ i : ι,
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤ (δ : ℝ))
    (Δ' : ℝ) :
    let shift := Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ')
    (ProbabilityTheory.bernoulliHomMeasure ι
        (shiftUnitInterval p (Real.sqrt_nonneg (Real.logb 2 (Fintype.card ι) / Δ')))).real
      (blockErasureEvent C) ≤
      Real.sqrt (δ : ℝ) + shift := by
  dsimp only
  have hs : 0 ≤ Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ') := Real.sqrt_nonneg _
  have hmono := prob_blockErasureEvent_mono C (shiftUnitInterval_le p hs)
  have hmk := prob_blockErasureEvent_le_card_mul C p δ hbit
  have hmul : (Fintype.card ι : ℝ) * (δ : ℝ) ≤ Real.sqrt (δ : ℝ) := by
    calc
      (Fintype.card ι : ℝ) * (δ : ℝ) =
          (Real.sqrt (δ : ℝ) * Fintype.card ι) * Real.sqrt (δ : ℝ) := by
        conv_lhs => rw [← Real.mul_self_sqrt (unitInterval.nonneg δ)]
        ring
      _ ≤ 1 * Real.sqrt (δ : ℝ) := mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg _)
      _ = Real.sqrt (δ : ℝ) := one_mul _
  exact (hmono.trans (hmk.trans hmul)).trans (le_add_of_nonneg_right hs)

end BitToBlock

section DoublyTransitive

/-- For `10 ≤ N` and `p, pStar ∈ [0, 1]`, `N * exp(-(pStar - p) / 2 * log₂(N - 1))` has floor
at least `1`. -/
theorem one_le_floor_card_mul_exp {N : ℕ} (hN : 10 ≤ N) (p pStar : unitInterval) :
    1 ≤ Nat.floor ((N : ℝ) *
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((N : ℝ) - 1))) := by
  refine (Nat.le_floor_iff (by positivity)).mpr ?_
  rw [Nat.cast_one]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog2_gt : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogb_le : Real.logb 2 ((N : ℝ) - 1) / 2 ≤ Real.log (N : ℝ) := by
    rw [Real.logb, show Real.log ((N : ℝ) - 1) / Real.log 2 / 2 =
        Real.log ((N : ℝ) - 1) / (2 * Real.log 2) by ring]
    exact (div_le_self (Real.log_nonneg hN1_ge) hlog2_gt.le).trans
      (Real.log_le_log (by linarith) (by linarith))
  have hp_sub : (pStar : ℝ) - (p : ℝ) ≤ 1 := by
    linarith [unitInterval.nonneg p, unitInterval.le_one pStar]
  have hlogb_nn : 0 ≤ Real.logb 2 ((N : ℝ) - 1) := Real.logb_nonneg (by norm_num) hN1_ge
  have hexp_ge : -Real.log (N : ℝ) ≤
      -((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((N : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_right (show ((pStar : ℝ) - (p : ℝ)) / 2 ≤ 1 / 2 by linarith)
      hlogb_nn
    linarith
  have hinv_le : (N : ℝ)⁻¹ ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((N : ℝ) - 1)) := by
    conv_lhs => rw [← Real.exp_log hN_pos]
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr hexp_ge
  calc
    (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
    _ ≤ (N : ℝ) * Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((N : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hinv_le hN_pos.le

private lemma minGhwRatio_congr {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    {M₁ M₂ : ℕ} (h : M₁ = M₂) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    minGhwRatio C M₁ hM₁ = minGhwRatio C M₂ hM₂ := by
  subst h
  rfl

/-- Doubly transitive bit-to-block threshold bound (extrinsic bit-erasure half-threshold
formulation): if `C` is a 2-transitive binary linear code of length `N ≥ 10`, `pStar` is an
extrinsic bit-erasure half-threshold at `i₀`, `p ≤ pStar`, and
`N * exp(-(pStar - p) / 2 * log₂(N - 1)) ≤ dim C`, then the block-erasure probability at
`max 0 (p - √(log₂ N / Δ))` is at most `√(log₂ N / Δ) + exp(-(pStar - p) / 2 * log₂(N - 1))`. -/
theorem thm2transitive_extrinsic {ι : Type*} [Fintype ι] (hN : 10 ≤ Fintype.card ι)
    (C : TauCeti.LinearCode (ZMod 2) ι)
    (h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) ι 2)
    (i₀ : ι) {pStar p : unitInterval}
    (hpStar : IsExtrinsicBitHalfThreshold C i₀ pStar) (hp : p ≤ pStar)
    (hdim : (Fintype.card ι : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) ≤
      Module.finrank (ZMod 2) C) :
    let M := Nat.floor ((Fintype.card ι : ℝ) *
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)))
    let Δ := minGhwRatio C M (one_le_floor_card_mul_exp hN p pStar)
    let shift := Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ)
    (ProbabilityTheory.bernoulliHomMeasure ι
        (shiftUnitInterval p (Real.sqrt_nonneg (Real.logb 2 (Fintype.card ι) / Δ)))).real
      (blockErasureEvent C) ≤
      shift + Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) := by
  dsimp only
  have hN1_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (10 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  have hlogb_nn : 0 ≤ Real.logb 2 ((Fintype.card ι : ℝ) - 1) :=
    Real.logb_nonneg (by norm_num) hN1_ge
  have hp_le : (p : ℝ) ≤ (pStar : ℝ) := Subtype.coe_le_coe.mpr hp
  have hexp_le : Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogb_nn)
  let δ : unitInterval :=
    ⟨Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card ι : ℝ) - 1)),
      (Real.exp_pos _).le, hexp_le⟩
  have hsqrt_eq : Real.sqrt (δ : ℝ) =
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) := by
    dsimp only [δ]
    have hadd : -((pStar : ℝ) - (p : ℝ)) * Real.logb 2 ((Fintype.card ι : ℝ) - 1) =
        (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) +
          (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) := by ring
    rw [hadd, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have hmul_eq : Real.sqrt (δ : ℝ) * Fintype.card ι =
      (Fintype.card ι : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1)) := by
    rw [hsqrt_eq, mul_comm]
  have hM_eq : Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι) =
      Nat.floor ((Fintype.card ι : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1))) := by
    rw [hmul_eq]
  have hM1 : 1 ≤ Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι) := by
    rw [hM_eq]
    exact one_le_floor_card_mul_exp hN p pStar
  have hbt := bittoblock hN C p δ (hmul_eq.symm ▸ hdim)
    (fun i ↦ bitcapacity_extrinsic C h2trans i₀ hpStar hp i) hM1
  have hΔ_eq : minGhwRatio C (Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card ι)) hM1 =
      minGhwRatio C (Nat.floor ((Fintype.card ι : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card ι : ℝ) - 1))))
        (one_le_floor_card_mul_exp hN p pStar) :=
    minGhwRatio_congr C hM_eq hM1 (one_le_floor_card_mul_exp hN p pStar)
  dsimp only at hbt
  rw [hΔ_eq, hsqrt_eq, add_comm] at hbt
  exact hbt

end DoublyTransitive

section Witness

/-- Concrete non-degenerate witness on the `[16, 15, 2]_2` single-parity-check code jointly
inhabiting `straightshot`, `thm2transitive_extrinsic`, and `erasure_tillich_zemor`. -/
theorem exists_generalCodes_spc_witness :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 16) :=
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 16)
    ∃ (pStar : unitInterval)
      (hdim2 : 2 ≤ Module.finrank (ZMod 2) C)
      (hαγ : (0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
        1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤ 1),
      10 ≤ Fintype.card (Fin 16) ∧
      Module.finrank (ZMod 2) C = 15 ∧
      TauCeti.generalizedHammingWeight C 1 = 2 ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 16) 2 ∧
      0 < (pStar : ℝ) ∧ (pStar : ℝ) < 1 ∧
      IsExtrinsicBitHalfThreshold C 0 pStar ∧
      TauCeti.generalizedHammingWeight C 1 ≤
        ProbabilityTheory.minPosDownBoundarySize (C.erasureDimEvent 1) ∧
      ((invThreshold C 2 (by omega) hdim2 0 : unitInterval) : ℝ) -
          Real.sqrt (∑ r ∈ Finset.Ico 1 2,
            1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤
        ((invThreshold C 1 le_rfl (by omega)
          ⟨(0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
            1 / (TauCeti.generalizedHammingWeight C r : ℝ)),
            add_nonneg (unitInterval.nonneg 0) (Real.sqrt_nonneg _), hαγ⟩ :
          unitInterval) : ℝ) ∧
      (ProbabilityTheory.bernoulliHomMeasure (Fin 16)
        (shiftUnitInterval 0 (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin 16)) /
          minGhwRatio C _ (one_le_floor_card_mul_exp
            (N := Fintype.card (Fin 16)) (by decide) 0 pStar))))).real
        (blockErasureEvent C) ≤
        Real.sqrt (Real.logb 2 (Fintype.card (Fin 16)) /
          minGhwRatio C _ (one_le_floor_card_mul_exp
            (N := Fintype.card (Fin 16)) (by decide) 0 pStar)) +
          Real.exp (-((pStar : ℝ) - (0 : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 16) : ℝ) - 1)) := by
  classical
  let C : TauCeti.LinearCode (ZMod 2) (Fin 16) :=
    TauCeti.singleParityCheckCode (ZMod 2) (Fin 16)
  have hdim : Module.finrank (ZMod 2) C = 15 := by simp [C, TauCeti.finrank_singleParityCheckCode]
  have hdim2 : 2 ≤ Module.finrank (ZMod 2) C := by omega
  have hmds : TauCeti.IsMDS C := TauCeti.isMDS_singleParityCheckCode (by decide)
  have hd1 : TauCeti.generalizedHammingWeight C 1 = 2 := by
    rw [TauCeti.generalizedHammingWeight_eq_of_isMDS hmds le_rfl (by omega), hdim, Fintype.card_fin]
  have hαγ : (0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
      1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤ 1 := by
    have hsum : ∑ r ∈ Finset.Ico 1 2, 1 / (TauCeti.generalizedHammingWeight C r : ℝ) = 1 / 2 := by
      simp [hd1]
    rw [zero_add, hsum, Real.sqrt_le_one]
    norm_num
  have haut : TauCeti.AdditiveCode.permutationAut C.toAddSubgroup = ⊤ := by
    rw [eq_top_iff]
    intro π _
    rw [TauCeti.AdditiveCode.mem_permutationAut]
    ext x
    simp only [C, TauCeti.AdditiveCode.mem_reindex, Submodule.mem_toAddSubgroup,
      TauCeti.mem_singleParityCheckCode, Equiv.symm_symm, Function.comp_apply, Equiv.sum_comp]
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 16) 2 := by
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨π, hπa, hπb⟩ :=
      (MulAction.is_two_pretransitive_iff.mp (Equiv.Perm.isMultiplyPretransitive (Fin 16) 2))
        hab hcd
    exact ⟨⟨π, haut ▸ Subgroup.mem_top π⟩, hπa, hπb⟩
  have hbot : C ≠ ⊥ := (TauCeti.isMDS_def C).mp hmds |>.1
  have htop : C ≠ ⊤ := fun h ↦ by
    have hdim_top : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 16 → ZMod 2)) = 15 :=
      h ▸ hdim
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_top
    omega
  have : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 16) 2 := h2trans
  have h1trans : MulAction.IsPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 16) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨pStar, hp0, hp1, hpStar⟩ :=
    TauCeti.LinearCode.exists_extrinsicBitThreshold_eq_half C hbot htop h1trans 0
  have hpStar_def : IsExtrinsicBitHalfThreshold C 0 pStar :=
    (isExtrinsicBitHalfThreshold_def C 0 pStar).mpr hpStar
  have hCompl : C.extrinsicBitErasureEvent 0 =
      ({(fun _ : ({(0 : Fin 16)}ᶜ : Set (Fin 16)) ↦ false)} :
        Set (({(0 : Fin 16)}ᶜ : Set (Fin 16)) → Bool))ᶜ := by
    ext ω'
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
      TauCeti.LinearCode.mem_extrinsicBitErasureEvent]
    constructor
    · rintro ⟨c, hc, hc0, hsupp⟩ hfalse
      have hcz : ∀ j : Fin 16, j ≠ 0 → c j = 0 := fun j hj ↦ by
        by_contra hcj
        have htr := hsupp j hj hcj
        rw [hfalse] at htr
        exact Bool.false_ne_true htr
      have hsum : ∑ j : Fin 16, c j = 0 := by
        simpa [C, TauCeti.mem_singleParityCheckCode] using hc
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ hcz j hj)
        (fun h ↦ False.elim (h (Finset.mem_univ 0)))] at hsum
      exact hc0 hsum
    · intro hne
      obtain ⟨j, hj⟩ : ∃ j : ({(0 : Fin 16)}ᶜ : Set (Fin 16)), ω' j ≠ false := by
        by_contra h
        push Not at h
        exact hne (funext h)
      let c : Fin 16 → ZMod 2 := Pi.single 0 1 + Pi.single j.1 1
      have hcC : c ∈ C := by
        rw [TauCeti.mem_singleParityCheckCode]
        simp only [c, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        decide
      have hj0 : (0 : Fin 16) ≠ j.1 := Ne.symm j.2
      refine ⟨c, hcC, by simp [c, hj0], fun k hk hck ↦ ?_⟩
      have hkj : k = j.1 := by
        by_contra hne_kj
        exact hck (by simp [c, hk, hne_kj])
      subst hkj
      exact Bool.eq_true_of_not_eq_false hj
  have hpow_half : (1 - (pStar : ℝ)) ^ 15 = 1 / 2 := by
    have h1 := C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq pStar 0
    rw [hpStar, hCompl] at h1
    let _ : Fintype ({(0 : Fin 16)}ᶜ : Set (Fin 16)) := Fintype.ofFinite _
    have hm : MeasurableSet
        ({(fun _ : ({(0 : Fin 16)}ᶜ : Set (Fin 16)) ↦ false)} :
          Set (({(0 : Fin 16)}ᶜ : Set (Fin 16)) → Bool)) := by
      rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
      trivial
    rw [MeasureTheory.measureReal_compl hm, MeasureTheory.probReal_univ,
      ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.bernoulliProdMeasure_real_singleton] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique] at h1
    linarith
  have hpStar_gt : (43 / 1000 : ℝ) < (pStar : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow_ge : (957 / 1000 : ℝ) ^ 15 ≤ (1 - (pStar : ℝ)) ^ 15 := by gcongr; linarith
    have hnum : (1 / 2 : ℝ) < (957 / 1000 : ℝ) ^ 15 := by norm_num
    linarith
  have hlogb15_gt : (39 / 10 : ℝ) < Real.logb 2 15 := by
    have hlog_pow : Real.log ((2 : ℝ) ^ 39) < Real.log ((15 : ℝ) ^ 10) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hdim_exp : (Fintype.card (Fin 16) : ℝ) *
      Real.exp (-((pStar : ℝ) - (0 : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin 16) : ℝ) - 1)) ≤ Module.finrank (ZMod 2) C := by
    rw [hdim, Fintype.card_fin]
    norm_num
    have hexp_ge : (16 / 15 : ℝ) ≤ Real.exp (((pStar : ℝ) / 2) * Real.logb 2 15) := by
      have hmul : (43 / 2000 : ℝ) * (39 / 10) ≤ ((pStar : ℝ) / 2) * Real.logb 2 15 := by
        have h1 : (43 / 2000 : ℝ) ≤ (pStar : ℝ) / 2 := by linarith
        have h2 : (39 / 10 : ℝ) ≤ Real.logb 2 15 := hlogb15_gt.le
        gcongr
      linarith [Real.add_one_le_exp (((pStar : ℝ) / 2) * Real.logb 2 15)]
    have hexp_le : Real.exp (-(pStar : ℝ) / 2 * Real.logb 2 15) ≤ 15 / 16 := by
      rw [show -(pStar : ℝ) / 2 * Real.logb 2 15 = -(((pStar : ℝ) / 2) * Real.logb 2 15) by ring,
        Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  refine ⟨pStar, hdim2, hαγ, by decide, hdim, hd1, h2trans, hp0, hp1, hpStar_def,
    (erasure_tillich_zemor C le_rfl (by omega)).1,
    straightshot C (by omega) hdim2 0 hαγ, ?_⟩
  exact thm2transitive_extrinsic (by decide) C h2trans 0 hpStar_def
    (Subtype.coe_le_coe.mp (unitInterval.nonneg pStar)) hdim_exp

end Witness

end Papers.arxiv_2501_05748
