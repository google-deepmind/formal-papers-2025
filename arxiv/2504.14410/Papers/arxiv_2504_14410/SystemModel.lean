module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "On the
   Redundancy of Function-Correcting Codes over Finite Fields", arXiv:2504.14410 (v4),
   https://arxiv.org/abs/2504.14410v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FunctionCorrecting
public import Mathlib.Algebra.Field.ZMod

import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.InformationTheory.Hamming

/-!
# Function-Correcting Codes: System Model and Binary Lower Bound

This module formalizes Section 2 of Hoang Ly and Emina
Soljanin, *On the Redundancy of Function-Correcting Codes over Finite Fields*
(`arXiv:2504.14410v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_14410.IsFCC`, `Papers.arxiv_2504_14410.optimalRedundancy`,
  `Papers.arxiv_2504_14410.minSystematicECCRedundancy`,
  `Papers.arxiv_2504_14410.minLinearSystematicECCRedundancy`: paper abbreviations for
  `(f, t)`-function-correcting codes, optimal FCC redundancy `r_f(k, t)`, systematic ECC
  redundancy, and linear systematic ECC redundancy `v(k, t)`.
* `Papers.arxiv_2504_14410.eq_of_add_error_of_hammingNorm_le`,
  `Papers.arxiv_2504_14410.exists_decoder_of_isFCC`: channel error model and existence of an
  unambiguous function decoder under at most `t` symbol errors.
* `Papers.arxiv_2504_14410.remark1_le_ecc`, `Papers.arxiv_2504_14410.remark1_le_linear_ecc`,
  `Papers.arxiv_2504_14410.remark1_bijective_eq_ecc`,
  `Papers.arxiv_2504_14410.remark1_constant_eq_zero`: comparisons between optimal FCC redundancy,
  systematic ECC redundancy, and zero redundancy for constant functions.
* `Papers.arxiv_2504_14410.multiOr`, `Papers.arxiv_2504_14410.multiOrEncoder`,
  `Papers.arxiv_2504_14410.isFCC_multiOrEncoder`,
  `Papers.arxiv_2504_14410.example1_or_optimalRedundancy`,
  `Papers.arxiv_2504_14410.example1_bijective_binary_gt`,
  `Papers.arxiv_2504_14410.example1_linear_ecc_binary_gt`: binary multi-input `OR` construction
  achieving `r_f(k, t) = 2 * t` and sphere-packing strict separation `r_f(k, t) > 2 * t` for
  bijective binary functions with `k ≥ 2` and `t ≥ 1`.
* `Papers.arxiv_2504_14410.proposition1_binary_lower_bound`: general binary lower bound
  `2 * t ≤ r_f(k, t)` for any nonconstant function `f : (Fin k → ZMod 2) → Y`.

## Source correspondence

* `ISTC.tex` (`arXiv:2504.14410v4`, Section 2):
  * Figure 1 & Section 2.2: `eq_of_add_error_of_hammingNorm_le`,
    `exists_decoder_of_isFCC`.
  * Definition 1: `IsFCC`.
  * Definition 2: `optimalRedundancy`.
  * Remark 1: `remark1_le_ecc`, `remark1_le_linear_ecc`,
    `remark1_bijective_eq_ecc`, `remark1_constant_eq_zero`.
  * Example 1: `multiOr`, `multiOr_eq_zero_iff`, `multiOr_eq_one_iff`,
    `multiOr_eq_one_iff_exists`, `multiOr_range_ncard`, `multiOrEncoder`, `isFCC_multiOrEncoder`,
    `example1_or_optimalRedundancy`, `example1_bijective_binary_gt`,
    `example1_linear_ecc_binary_gt`.
  * Proposition 1: `proposition1_binary_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14410

/-! ### System model, definitions, and channel recovery -/

section SystemModel

/-- An `(f, t)`-function-correcting code: a systematic encoder
`c : (Fin k → F) → (Fin (k + r) → F)` separating codewords with `f u₁ ≠ f u₂` by Hamming
distance at least `2 * t + 1`. -/
abbrev IsFCC := @TauCeti.IsFunctionCorrectingCode

/-- The optimal redundancy `r_f(k, t)` of an `(f, t)`-function-correcting code. -/
noncomputable abbrev optimalRedundancy := @TauCeti.optimalFCCRedundancy

/-- The minimum redundancy of a systematic `t`-error-correcting code of message length `k` over
`F`. -/
noncomputable abbrev minSystematicECCRedundancy := @TauCeti.minSystematicECCRedundancy

/-- The minimum redundancy `v(k, t)` of a linear systematic `t`-error-correcting code of message
length `k` over `F`. -/
noncomputable abbrev minLinearSystematicECCRedundancy :=
  @TauCeti.minLinearSystematicECCRedundancy

/-- **Channel ambiguity exclusion**: if `c` is an `(f, t)`-FCC and two transmitted codewords
corrupted by additive noise vectors `e₁, e₂` of Hamming weight at most `t` produce the same
received vector `c u₁ + e₁ = c u₂ + e₂`, then `f u₁ = f u₂`. -/
theorem eq_of_add_error_of_hammingNorm_le {F Y : Type*} [AddCommGroup F] [DecidableEq F]
    {k r : ℕ} {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFCC f t c) {u₁ u₂ : Fin k → F} {e₁ e₂ : Fin (k + r) → F}
    (hceq : c u₁ + e₁ = c u₂ + e₂) (he₁ : hammingNorm e₁ ≤ t) (he₂ : hammingNorm e₂ ≤ t) :
    f u₁ = f u₂ := by
  let y : Fin (k + r) → F := c u₁ + e₁
  have hdist₁ : hammingDist y (c u₁) ≤ t := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    simpa [y] using he₁
  have hdist₂ : hammingDist y (c u₂) ≤ t := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    have hy₂ : y = c u₂ + e₂ := hceq
    simpa [hy₂] using he₂
  exact hc.eq_of_hammingDist_le hdist₁ hdist₂

/-- **Existence of a channel function decoder**: for every `(f, t)`-FCC `c`, there exists a
decoding map `dec : (Fin (k + r) → F) → Y` recovering `f u` from `c u + e` whenever `e` has
Hamming weight at most `t`. -/
theorem exists_decoder_of_isFCC {F Y : Type*} [AddCommGroup F] [DecidableEq F]
    {k r : ℕ} {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFCC f t c) :
    ∃ dec : (Fin (k + r) → F) → Y,
      ∀ (u : Fin k → F) (e : Fin (k + r) → F), hammingNorm e ≤ t → dec (c u + e) = f u := by
  classical
  refine ⟨fun y ↦ if h : ∃ u : Fin k → F, hammingDist y (c u) ≤ t then
    f (Classical.choose h) else f (fun _ ↦ 0), fun u e he ↦ ?_⟩
  have hu : hammingDist (c u + e) (c u) ≤ t := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    simpa using he
  dsimp only
  split_ifs with hex
  · exact hc.eq_of_hammingDist_le (Classical.choose_spec hex) hu
  · exact False.elim (hex ⟨u, hu⟩)

end SystemModel

/-! ### Comparison with classical error-correcting codes and constant functions -/

section Remarks

/-- Optimal `(f, t)`-FCC redundancy is at most the minimum redundancy of a systematic `t`-ECC. -/
theorem remark1_le_ecc {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    optimalRedundancy f t ≤ minSystematicECCRedundancy F k t :=
  TauCeti.optimalFCCRedundancy_le_minSystematicECCRedundancy f t

/-- Optimal `(f, t)`-FCC redundancy is at most the minimum redundancy `v(k, t)` of a linear
systematic `t`-ECC. -/
theorem remark1_le_linear_ecc {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    optimalRedundancy f t ≤ minLinearSystematicECCRedundancy F k t :=
  TauCeti.optimalFCCRedundancy_le_minLinearSystematicECCRedundancy f t

/-- For a bijective function `f`, optimal `(f, t)`-FCC redundancy equals the minimum redundancy
of a systematic `t`-ECC. -/
theorem remark1_bijective_eq_ecc {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    {f : (Fin k → F) → Y} (hf : Function.Bijective f) (t : ℕ) :
    optimalRedundancy f t = minSystematicECCRedundancy F k t :=
  TauCeti.optimalFCCRedundancy_eq_minSystematicECCRedundancy_of_bijective hf t

/-- For a constant function `f` (with `(Set.range f).ncard = 1`), zero redundancy suffices. -/
theorem remark1_constant_eq_zero {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    {f : (Fin k → F) → Y} (hf : (Set.range f).ncard = 1) (t : ℕ) :
    optimalRedundancy f t = 0 :=
  TauCeti.optimalFCCRedundancy_eq_zero_of_ncard_range_eq_one hf t

end Remarks

/-! ### Binary multi-input OR example and sphere-packing separation -/

section BinaryOrExample

private local instance instFactPrimeTwoPaperSys : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The `k`-input binary `OR` function on `Fin k → ZMod 2`, evaluating to `0` on the all-zero
message and `1` otherwise. -/
def multiOr (k : ℕ) (u : Fin k → ZMod 2) : ZMod 2 :=
  if u = 0 then 0 else 1

/-- Definitional formula for `multiOr`. -/
theorem multiOr_def (k : ℕ) (u : Fin k → ZMod 2) :
    multiOr k u = if u = 0 then 0 else 1 :=
  (rfl)

/-- `multiOr k u = 0` if and only if `u = 0`. -/
@[simp]
theorem multiOr_eq_zero_iff (k : ℕ) (u : Fin k → ZMod 2) :
    multiOr k u = 0 ↔ u = 0 := by
  rw [multiOr_def]
  split_ifs with hu <;> simp [hu]

/-- `multiOr k u = 1` if and only if `u ≠ 0`. -/
@[simp]
theorem multiOr_eq_one_iff (k : ℕ) (u : Fin k → ZMod 2) :
    multiOr k u = 1 ↔ u ≠ 0 := by
  rw [multiOr_def]
  split_ifs with hu <;> simp [hu, zero_ne_one]

/-- `multiOr k u = 1` if and only if some coordinate of `u` equals `1`. -/
theorem multiOr_eq_one_iff_exists (k : ℕ) (u : Fin k → ZMod 2) :
    multiOr k u = 1 ↔ ∃ i : Fin k, u i = 1 := by
  simp only [multiOr_eq_one_iff, Function.ne_iff, Pi.zero_apply]
  refine exists_congr fun i ↦ ?_
  rcases zmod_two_eq_zero_or_one (u i) with h | h <;> simp [h]

/-- For `1 ≤ k`, the image of `multiOr k` has cardinality `2`. -/
theorem multiOr_range_ncard {k : ℕ} (hk : 1 ≤ k) :
    (Set.range (multiOr k)).ncard = 2 := by
  have hrange : Set.range (multiOr k) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun a ↦ ?_
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · exact ⟨0, (multiOr_eq_zero_iff k 0).mpr rfl⟩
    · refine ⟨fun _ ↦ 1, (multiOr_eq_one_iff k _).mpr ?_⟩
      intro hzero
      exact one_ne_zero (congrFun hzero ⟨0, hk⟩)
  rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

/-- Systematic `(multiOr k, t)`-FCC encoder appending `2 * t` copies of `multiOr k u`. -/
def multiOrEncoder (k t : ℕ) (u : Fin k → ZMod 2) : Fin (k + 2 * t) → ZMod 2 :=
  TauCeti.mkSystematicEncoder (fun v (_ : Fin (2 * t)) ↦ multiOr k v) u

/-- Definitional formula for `multiOrEncoder`. -/
theorem multiOrEncoder_def (k t : ℕ) (u : Fin k → ZMod 2) :
    multiOrEncoder k t u =
      TauCeti.mkSystematicEncoder (fun v (_ : Fin (2 * t)) ↦ multiOr k v) u :=
  (rfl)

/-- Evaluating `multiOrEncoder k t u` on a message coordinate `Fin.castAdd (2 * t) i` returns
`u i`. -/
@[simp]
theorem multiOrEncoder_castAdd (k t : ℕ) (u : Fin k → ZMod 2) (i : Fin k) :
    multiOrEncoder k t u (Fin.castAdd (2 * t) i) = u i := by
  simp [multiOrEncoder_def]

/-- Evaluating `multiOrEncoder k t u` on a redundancy coordinate `Fin.natAdd k j` returns
`multiOr k u`. -/
@[simp]
theorem multiOrEncoder_natAdd (k t : ℕ) (u : Fin k → ZMod 2) (j : Fin (2 * t)) :
    multiOrEncoder k t u (Fin.natAdd k j) = multiOr k u := by
  simp [multiOrEncoder_def]

/-- `multiOrEncoder k t` is a valid `(multiOr k, t)`-function-correcting code. -/
theorem isFCC_multiOrEncoder (k t : ℕ) :
    IsFCC (multiOr k) t (multiOrEncoder k t) := by
  dsimp only [IsFCC]
  rw [TauCeti.isFunctionCorrectingCode_iff]
  have hsys : TauCeti.IsSystematicEncoder (multiOrEncoder k t) :=
    TauCeti.isSystematicEncoder_mkSystematicEncoder _
  refine ⟨hsys, fun u₁ u₂ hfu ↦ ?_⟩
  have hu : u₁ ≠ u₂ := fun h ↦ hfu (congrArg (multiOr k) h)
  have hmsg : 1 ≤ hammingDist u₁ u₂ := hammingDist_pos.mpr hu
  have hred : hammingDist (TauCeti.redundancyPart (multiOrEncoder k t) u₁)
      (TauCeti.redundancyPart (multiOrEncoder k t) u₂) = 2 * t := by
    have h1 : TauCeti.redundancyPart (multiOrEncoder k t) u₁ =
        Function.const (Fin (2 * t)) (multiOr k u₁) := by
      ext j
      simp
    have h2 : TauCeti.redundancyPart (multiOrEncoder k t) u₂ =
        Function.const (Fin (2 * t)) (multiOr k u₂) := by
      ext j
      simp
    rw [h1, h2, TauCeti.hammingDist_eq_hammingNorm_sub]
    have hsub : Function.const (Fin (2 * t)) (multiOr k u₁) -
        Function.const (Fin (2 * t)) (multiOr k u₂) =
        Function.const (Fin (2 * t)) (multiOr k u₁ - multiOr k u₂) := rfl
    rw [hsub, TauCeti.hammingNorm_const, ite_eq_right (sub_ne_zero.mpr hfu), Fintype.card_fin]
  rw [hsys.hammingDist_eq u₁ u₂, hred]
  omega

/-- For `1 ≤ k`, the binary multi-input `OR` function has optimal FCC redundancy `2 * t`. -/
theorem example1_or_optimalRedundancy {k : ℕ} (t : ℕ) (hk : 1 ≤ k) :
    optimalRedundancy (multiOr k) t = 2 * t := by
  have hle : optimalRedundancy (multiOr k) t ≤ 2 * t :=
    TauCeti.optimalFCCRedundancy_le (isFCC_multiOrEncoder k t)
  have hge : 2 * t ≤ optimalRedundancy (multiOr k) t :=
    TauCeti.two_mul_le_optimalFCCRedundancy (multiOr k) t (by rw [multiOr_range_ncard hk])
  exact le_antisymm hle hge

private lemma two_pow_two_mul_lt_hammingBallVolume {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    2 ^ (2 * t) < TauCeti.hammingBallVolume 2 (k + 2 * t) t := by
  have hhalf : 2 * (∑ j ∈ Finset.range (t + 1), (2 * t + 1).choose j) =
      ∑ j ∈ Finset.range ((t + 1) + (t + 1)), (2 * t + 1).choose j := by
    conv_rhs => rw [Finset.sum_range_add]
    rw [two_mul]
    congr 1
    rw [← Finset.sum_range_reflect (fun j ↦ (2 * t + 1).choose (t + 1 + j)) (t + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : t + 1 + (t + 1 - 1 - j) = 2 * t + 1 - j := by omega
    rw [hidx, Nat.choose_symm (by omega)]
  have hpow : ∑ j ∈ Finset.range ((t + 1) + (t + 1)), (2 * t + 1).choose j = 2 ^ (2 * t + 1) := by
    have hvol := TauCeti.hammingBallVolume_self (by omega : 1 ≤ 2) (2 * t + 1)
    rw [TauCeti.hammingBallVolume_def] at hvol
    simpa [show 2 * t + 1 + 1 = (t + 1) + (t + 1) by omega] using hvol
  have hsum_eq : ∑ j ∈ Finset.range (t + 1), (2 * t + 1).choose j = 2 ^ (2 * t) := by
    have hmul : 2 * (∑ j ∈ Finset.range (t + 1), (2 * t + 1).choose j) = 2 * 2 ^ (2 * t) := by
      rw [hhalf, hpow, pow_succ']
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [← hsum_eq, TauCeti.hammingBallVolume_def]
  simp only [show 2 - 1 = 1 by decide, one_pow, mul_one]
  refine Finset.sum_lt_sum (fun j _ ↦ Nat.choose_le_choose j (by omega))
    ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [Nat.choose_one_right]
  omega

private lemma not_exists_binary_ecc_two_mul {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (c : (Fin k → ZMod 2) → (Fin (k + 2 * t) → ZMod 2))
    (hc : TauCeti.IsFunctionCorrectingCode (id : (Fin k → ZMod 2) → (Fin k → ZMod 2)) t c) :
    False := by
  let C : Set (Fin (k + 2 * t) → ZMod 2) := Set.range c
  have hpack_hyp : C.Subsingleton ∨ 2 * t + 1 ≤ C.hammingMinDist := by
    rcases C.subsingleton_or_nontrivial with hsub | hnt
    · exact Or.inl hsub
    · refine Or.inr ((Set.le_hammingMinDist_iff hnt).mpr ?_)
      rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne
      exact hc.dist_ge fun h ↦ hne (congrArg c h)
  have hpack := TauCeti.sphere_packing_bound hpack_hyp
  have hcardC : Nat.card C = 2 ^ k := by
    rw [Nat.card_range_of_injective hc.isSystematicEncoder.injective, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcardC, ZMod.card, Fintype.card_fin, pow_add] at hpack
  have hvol_le : TauCeti.hammingBallVolume 2 (k + 2 * t) t ≤ 2 ^ (2 * t) :=
    Nat.le_of_mul_le_mul_left hpack (by positivity)
  have hvol_gt := two_pow_two_mul_lt_hammingBallVolume hk ht
  omega

/-- For `k ≥ 2` and `t ≥ 1`, any bijective function `f : (Fin k → ZMod 2) → Y` has
`optimalRedundancy f t = minSystematicECCRedundancy (ZMod 2) k t` and strictly exceeds `2 * t`. -/
theorem example1_bijective_binary_gt {Y : Type*} {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {f : (Fin k → ZMod 2) → Y} (hf : Function.Bijective f) :
    optimalRedundancy f t = minSystematicECCRedundancy (ZMod 2) k t ∧
      2 * t < optimalRedundancy f t := by
  have heq : optimalRedundancy f t = minSystematicECCRedundancy (ZMod 2) k t :=
    remark1_bijective_eq_ecc hf t
  refine ⟨heq, ?_⟩
  rw [heq]
  dsimp only [minSystematicECCRedundancy]
  have hdom : 2 ≤ (Set.range (id : (Fin k → ZMod 2) → (Fin k → ZMod 2))).ncard := by
    rw [Set.range_id, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    calc 2 ≤ 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hle : 2 * t ≤ TauCeti.minSystematicECCRedundancy (ZMod 2) k t := by
    rw [TauCeti.minSystematicECCRedundancy_def]
    exact TauCeti.two_mul_le_optimalFCCRedundancy (id : (Fin k → ZMod 2) → (Fin k → ZMod 2)) t hdom
  by_contra hnot
  obtain ⟨c, hc⟩ := TauCeti.exists_isFunctionCorrectingCode_minSystematicECCRedundancy (ZMod 2) k t
  generalize TauCeti.minSystematicECCRedundancy (ZMod 2) k t = r at hle hnot c hc
  obtain rfl : r = 2 * t := by omega
  exact not_exists_binary_ecc_two_mul hk ht c hc

/-- For `k ≥ 2` and `t ≥ 1`, the minimum linear systematic `t`-ECC redundancy over `ZMod 2`
strictly exceeds `2 * t`. -/
theorem example1_linear_ecc_binary_gt {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    2 * t < minLinearSystematicECCRedundancy (ZMod 2) k t := by
  have hbi := (example1_bijective_binary_gt hk ht (Function.bijective_id :
    Function.Bijective (id : (Fin k → ZMod 2) → (Fin k → ZMod 2)))).2
  have hle : optimalRedundancy (id : (Fin k → ZMod 2) → (Fin k → ZMod 2)) t ≤
      minLinearSystematicECCRedundancy (ZMod 2) k t :=
    remark1_le_linear_ecc _ t
  omega

end BinaryOrExample

/-! ### General lower bound for binary function-correcting codes -/

section BinaryLowerBound

/-- Any function `f : (Fin k → ZMod 2) → Y` taking at least two distinct values
(`2 ≤ (Set.range f).ncard`) has optimal FCC redundancy at least `2 * t`. -/
theorem proposition1_binary_lower_bound {Y : Type*} {k : ℕ}
    (f : (Fin k → ZMod 2) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard) :
    2 * t ≤ optimalRedundancy f t :=
  TauCeti.two_mul_le_optimalFCCRedundancy f t hf

end BinaryLowerBound

end Papers.arxiv_2504_14410
