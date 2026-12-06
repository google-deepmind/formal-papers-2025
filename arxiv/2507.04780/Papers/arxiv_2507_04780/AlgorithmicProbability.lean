module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import Papers.arxiv_2507_04780.AlgorithmicRetrodiction
public import Papers.arxiv_2507_04780.OrbitsAndRank
public import Papers.arxiv_2507_04780.PrefixCodes
public import Papers.arxiv_2507_04780.IntervalMaps

/-!
# Rational Interval Map Bounds, Rank Collapse, Expected Rank, and Algorithmic Probability

Formalization of the rational tent and Bernoulli doubling complexity bounds, typical candidate
lower bounds, rank collapse with vanishing simpler-candidate fraction, expected rank formulas, and
algorithmic probability trajectory-complexity reduction from Sections IV.B, IV.C, IV.D, and IV.F
of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic Systems:
An Algorithmic Information Theory Approach*, `arXiv:2507.04780v2` (`main_PhysD_revision.tex`),
proved under standard Lean axioms.

## Main declarations

* Section IV.B (Rational tent and Bernoulli doubling complexity bounds):
  `Papers.arxiv_2507_04780.tentMapRat`,
  `Papers.arxiv_2507_04780.tentPreimageRat`,
  `Papers.arxiv_2507_04780.betaMapTwoRat`,
  `Papers.arxiv_2507_04780.bernoulliPreimageRat`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_iterate_tentMapRat_le`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_tentPreimageRat_le`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_iterate_betaMapTwoRat_le`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_bernoulliPreimageRat_le`.
* Section IV.B, IV.C & IV.D (Complexity lower bounds, rank collapse, expected rank, and vanishing
  simpler-candidate fraction):
  `Papers.arxiv_2507_04780.card_filter_prefixComplexity_le`,
  `Papers.arxiv_2507_04780.card_filter_prefixComplexity_lt`,
  `Papers.arxiv_2507_04780.fraction_ge_sub_prefixComplexity_gt`,
  `Papers.arxiv_2507_04780.strictRank_prefixComplexity_le`,
  `Papers.arxiv_2507_04780.tieBrokenRank_prefixComplexity_le`,
  `Papers.arxiv_2507_04780.expectedRank_uniform_Icc`,
  `Papers.arxiv_2507_04780.expectedRank_uniform_two_pow`,
  `Papers.arxiv_2507_04780.expectedRank_uniformFintype_tieBrokenRank_two_pow`,
  `Papers.arxiv_2507_04780.expectedRank_tieBrokenRank_prefixComplexity_le`,
  `Papers.arxiv_2507_04780.sub_prefixComplexity_le_rankBitsSaved`,
  `Papers.arxiv_2507_04780.survivalCodeLength_logSurv_tieBrokenRank_lt`,
  `Papers.arxiv_2507_04780.exists_isPrefixFreeCode_logSurv_tieBrokenRank_bound`,
  `Papers.arxiv_2507_04780.tendsto_fraction_lt_prefixComplexity_zero`,
  `Papers.arxiv_2507_04780.tendsto_rankBitsSaved_prefixComplexity_atTop`,
  `Papers.arxiv_2507_04780.tendsto_retrodictionCandidatesOn_fraction_lt_zero`,
  `Papers.arxiv_2507_04780.tendsto_tentPreimageRat_fraction_lt_zero`,
  `Papers.arxiv_2507_04780.tendsto_bernoulliPreimageRat_fraction_lt_zero`.
* Section IV.F (Algorithmic probability and conditional trajectory complexity):
  `Papers.arxiv_2507_04780.IsConsistentTrajectory`,
  `Papers.arxiv_2507_04780.IsDynamicalTrajectory`,
  `Papers.arxiv_2507_04780.isDynamicalTrajectory_range_iff`,
  `Papers.arxiv_2507_04780.minTrajectoryComplexityCond`,
  `Papers.arxiv_2507_04780.minTrajectoryComplexity`,
  `Papers.arxiv_2507_04780.minDynamicalTrajectoryComplexityCond`,
  `Papers.arxiv_2507_04780.minDynamicalTrajectoryComplexity`,
  `Papers.arxiv_2507_04780.prefixComplexityCondOf_pair_map_eq`,
  `Papers.arxiv_2507_04780.orbitList`,
  `Papers.arxiv_2507_04780.prefixComplexityCond_orbitList_given_nat_eq`,
  `Papers.arxiv_2507_04780.prefixComplexityCond_orbitList_given_pair_nat_eq`,
  `Papers.arxiv_2507_04780.minDynamicalTrajectoryComplexityCond_range_eq_sInf`,
  `Papers.arxiv_2507_04780.minDynamicalTrajectoryComplexityCond_range_given_target_eq_sInf`,
  `Papers.arxiv_2507_04780.prefixComplexityOf_orbitList_le`,
  `Papers.arxiv_2507_04780.algoPosteriorWeight`,
  `Papers.arxiv_2507_04780.sum_algoPosteriorWeight_le_one`,
  `Papers.arxiv_2507_04780.algoPosteriorWeight_minimizer_iff`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section IV.B (lines 338–379), Eqs. (10)–(16): explicit forward and preimage complexity upper
  bounds for the rational tent and Bernoulli doubling maps, typical candidate complexity lower
  bound $> 1 - 2^{-c}$, sublevel counting bound $< 2^{K(x_0)}$, rank collapse, and vanishing
  fraction $2^{K(x_0)} / m \to 0$.
* Section IV.C (lines 392–402): ranking candidates by complexity to bound log-rank and bits saved.
* Section IV.D (lines 404–423), Eqs. (17)–(18): expected rank under uniform guessing
  $\mathbb{E}[r] = (2^n + 1) / 2$ and under finite-complexity ranking
  $\mathbb{E}[r] \le 2^{K(x_0)}$.
* Section IV.F (lines 446–477), Eqs. (19)–(21): dynamically-constrained trajectory complexity
  minimization over unknown indices $U = \{0, \dots, n - 1\}$ reducing to
  $\min_{x_0 : f^n(x_0) = y} K(x_0 \mid y, g) + O(1)$, conditional and unconditional reductions
  $K(x, g(x) \mid y) =^+ K(x \mid y)$, $K(x_0, \dots, x_n \mid n) =^+ K(x_0 \mid n)$, and
  algorithmic posterior weighting $2^{-K(x \mid y)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

open Computability InformationTheory Filter Function Set
open Dynamics
open scoped KolmogorovComplexity BigOperators Topology

/-! ### Section 3: Rational Tent and Bernoulli Instantiations -/

section RationalMaps

/-- Computable rational tent map `if q ≤ 1 / 2 then 2 * q else 2 - 2 * q`. -/
@[nolint defsWithUnderscore] def tentMapRat (q : ℚ) : ℚ :=
  if q ≤ 1 / 2 then 2 * q else 2 - 2 * q

/-- Definitional unfolding of `tentMapRat`. -/
lemma tentMapRat_def (q : ℚ) :
    tentMapRat q = if q ≤ 1 / 2 then 2 * q else 2 - 2 * q := by rfl

/-- `tentMapRat` maps `[0, 1]` into `[0, 1]`. -/
lemma tentMapRat_mem_Icc {q : ℚ} (hq : q ∈ Icc (0 : ℚ) 1) : tentMapRat q ∈ Icc (0 : ℚ) 1 := by
  rw [tentMapRat_def]
  split_ifs with h
  · exact ⟨by linarith [hq.1], by linarith⟩
  · exact ⟨by linarith [hq.2], by linarith⟩

/-- Casting `tentMapRat q` to `ℝ` agrees with `Dynamics.tentMap (q : ℝ)`. -/
theorem tentMapRat_cast_eq (q : ℚ) :
    (tentMapRat q : ℝ) = tentMap (q : ℝ) := by
  rw [tentMapRat_def]
  split_ifs with h
  · have hR : (q : ℝ) ≤ (1 / 2 : ℚ) := Rat.cast_le.mpr h
    norm_num at hR
    rw [tentMap_of_le_half hR]
    push_cast; ring
  · have hR : ((1 / 2 : ℚ) : ℝ) ≤ q := Rat.cast_le.mpr (not_le.mp h).le
    norm_num at hR
    rw [tentMap_of_half_le hR]
    push_cast; ring

/-- Iterating `tentMapRat` on `[0, 1]` agrees after real casting with iterating `tentMap`. -/
theorem tentMapRat_iterate_cast_eq {q : ℚ} (hq : q ∈ Icc (0 : ℚ) 1) (n : ℕ) :
    ((tentMapRat^[n]) q : ℝ) = (tentMap^[n]) (q : ℝ) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (tentMapRat_mem_Icc hq), tentMapRat_cast_eq]

/-- Computable `k`-th preimage of `y : ℚ` under `tentMapRat^[n]`. -/
@[nolint defsWithUnderscore] def tentPreimageRat (n : ℕ) (y : ℚ) (k : ℕ) : ℚ :=
  if Even k then ((k : ℚ) + y) / (2 : ℚ) ^ n else ((k : ℚ) + 1 - y) / (2 : ℚ) ^ n

/-- Definitional unfolding of `tentPreimageRat`. -/
lemma tentPreimageRat_def (n : ℕ) (y : ℚ) (k : ℕ) :
    tentPreimageRat n y k =
      if Even k then ((k : ℚ) + y) / (2 : ℚ) ^ n else ((k : ℚ) + 1 - y) / (2 : ℚ) ^ n := by rfl

/-- Real-cast compatibility between `tentPreimageRat` and `tentPreimage`. -/
theorem tentPreimageRat_cast_eq (n : ℕ) (y : ℚ) (k : Fin (2 ^ n)) :
    (tentPreimageRat n y k.val : ℝ) = tentPreimage n (y : ℝ) k := by
  rw [tentPreimageRat_def, tentPreimage_apply]
  split_ifs <;> push_cast <;> rfl

/-- `tentPreimageRat n y k` lies in `[0, 1]` for `y ∈ [0, 1]` and `k < 2 ^ n`. -/
lemma tentPreimageRat_mem_Icc (n : ℕ) {y : ℚ} (hy : y ∈ Icc (0 : ℚ) 1) {k : ℕ}
    (hk : k < 2 ^ n) : tentPreimageRat n y k ∈ Icc (0 : ℚ) 1 := by
  have hmem := tentPreimage_mem_Icc n (⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩ :
    (y : ℝ) ∈ Icc 0 1) ⟨k, hk⟩
  rw [← tentPreimageRat_cast_eq n y ⟨k, hk⟩] at hmem
  exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩

/-- `tentPreimageRat n y k` is an exact `n`-step preimage of `y ∈ [0, 1]` under `tentMapRat`. -/
theorem iterate_tentMapRat_tentPreimageRat (n : ℕ) {y : ℚ} (hy : y ∈ Icc (0 : ℚ) 1) {k : ℕ}
    (hk : k < 2 ^ n) : (tentMapRat^[n]) (tentPreimageRat n y k) = y := by
  apply Rat.cast_injective (α := ℝ)
  rw [tentMapRat_iterate_cast_eq (tentPreimageRat_mem_Icc n hy hk) n,
    tentPreimageRat_cast_eq n y ⟨k, hk⟩]
  exact iterate_tentMap_tentPreimage n ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩ ⟨k, hk⟩

/-- Computable rational Bernoulli doubling map `2 * q - ⌊2 * q⌋`. -/
@[nolint defsWithUnderscore] def betaMapTwoRat (q : ℚ) : ℚ :=
  2 * q - ⌊2 * q⌋

/-- Definitional unfolding of `betaMapTwoRat`. -/
lemma betaMapTwoRat_def (q : ℚ) : betaMapTwoRat q = 2 * q - ⌊2 * q⌋ := by rfl

/-- `betaMapTwoRat q` always lies in `[0, 1)`. -/
lemma betaMapTwoRat_mem_Ico (q : ℚ) : betaMapTwoRat q ∈ Ico (0 : ℚ) 1 := by
  rw [betaMapTwoRat_def]
  exact ⟨sub_nonneg.mpr (Int.floor_le (2 * q)), by linarith [Int.lt_floor_add_one (2 * q)]⟩

/-- Casting `betaMapTwoRat q` to `ℝ` agrees with `Dynamics.betaMap 2 (q : ℝ)`. -/
theorem betaMapTwoRat_cast_eq (q : ℚ) :
    (betaMapTwoRat q : ℝ) = betaMap 2 (q : ℝ) := by
  rw [betaMapTwoRat_def, betaMap_apply, Int.fract]
  have hfl : (⌊2 * (q : ℝ)⌋ : ℤ) = ⌊2 * q⌋ := by
    symm
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Int.floor_le (2 * q), by exact_mod_cast Int.lt_floor_add_one (2 * q)⟩
  push_cast
  rw [hfl]

/-- Iterating `betaMapTwoRat` agrees after real casting with iterating `Dynamics.betaMap 2`. -/
theorem betaMapTwoRat_iterate_cast_eq (q : ℚ) (n : ℕ) :
    ((betaMapTwoRat^[n]) q : ℝ) = ((betaMap 2)^[n]) (q : ℝ) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, betaMapTwoRat_cast_eq]

/-- Computable `k`-th preimage of `y : ℚ` under `betaMapTwoRat^[n]`. -/
@[nolint defsWithUnderscore] def bernoulliPreimageRat (n : ℕ) (y : ℚ) (k : ℕ) : ℚ :=
  ((k : ℚ) + y) / (2 : ℚ) ^ n

/-- Definitional unfolding of `bernoulliPreimageRat`. -/
lemma bernoulliPreimageRat_def (n : ℕ) (y : ℚ) (k : ℕ) :
    bernoulliPreimageRat n y k = ((k : ℚ) + y) / (2 : ℚ) ^ n := by rfl

/-- Real-cast compatibility between `bernoulliPreimageRat` and `bernoulliPreimage`. -/
theorem bernoulliPreimageRat_cast_eq (n : ℕ) (y : ℚ) (k : Fin (2 ^ n)) :
    (bernoulliPreimageRat n y k.val : ℝ) = bernoulliPreimage n (y : ℝ) k := by
  rw [bernoulliPreimageRat_def, bernoulliPreimage_apply]
  push_cast; rfl

/-- `bernoulliPreimageRat n y k` lies in `[0, 1)` for `y ∈ [0, 1)` and `k < 2 ^ n`. -/
lemma bernoulliPreimageRat_mem_Ico (n : ℕ) {y : ℚ} (hy : y ∈ Ico (0 : ℚ) 1) {k : ℕ}
    (hk : k < 2 ^ n) : bernoulliPreimageRat n y k ∈ Ico (0 : ℚ) 1 := by
  have hmem := bernoulliPreimage_mem_Ico n (⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩ :
    (y : ℝ) ∈ Ico 0 1) ⟨k, hk⟩
  rw [← bernoulliPreimageRat_cast_eq n y ⟨k, hk⟩] at hmem
  exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩

/-- `bernoulliPreimageRat n y k` is an exact `n`-step preimage of `y ∈ [0, 1)` under
`betaMapTwoRat`. -/
theorem iterate_betaMapTwoRat_bernoulliPreimageRat (n : ℕ) {y : ℚ} (hy : y ∈ Ico (0 : ℚ) 1)
    {k : ℕ} (hk : k < 2 ^ n) : (betaMapTwoRat^[n]) (bernoulliPreimageRat n y k) = y := by
  apply Rat.cast_injective (α := ℝ)
  rw [betaMapTwoRat_iterate_cast_eq, bernoulliPreimageRat_cast_eq n y ⟨k, hk⟩]
  exact iterate_betaMap_two_bernoulliPreimage n
    ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩ ⟨k, hk⟩

/-- Rational floor `Int.floor : ℚ → ℤ` is computable. -/
theorem computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  let floorDivZ : ℤ × ℕ → ℤ := fun p ↦
    Sum.rec (fun m ↦ Int.ofNat (m / p.2)) (fun m ↦ Int.negSucc (m / p.2))
      (Equiv.intEquivNatSumNat p.1)
  have hdivZ : Primrec floorDivZ :=
    Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_div.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
      (primrec_int_negSucc.comp
        (Primrec.nat_div.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
  refine (hdivZ.to_comp.comp (computable_rat_num.pair computable_rat_den)).of_eq fun q ↦ ?_
  symm; rw [Int.floor_eq_iff]
  have hden_pos_Q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  rcases hnum : q.num with m | m
  · have hfl : floorDivZ (Int.ofNat m, q.den) = ↑(m / q.den) := rfl
    rw [hfl]
    have h1Z : (((m / q.den : ℕ) : ℤ) : ℚ) * q.den ≤ ((m : ℤ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self m q.den
    have h2Z : ((m : ℤ) : ℚ) < ((((m / q.den : ℕ) : ℤ) + 1) : ℚ) * q.den := by
      exact_mod_cast (show m < (m / q.den + 1) * q.den by
        rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add q.den_pos)
    rw [← le_div_iff₀ hden_pos_Q] at h1Z; rw [← div_lt_iff₀ hden_pos_Q] at h2Z
    rw [Int.ofNat_eq_natCast] at hnum
    rw [← hnum, Rat.num_div_den q] at h1Z h2Z
    exact ⟨h1Z, h2Z⟩
  · have hfl : floorDivZ (Int.negSucc m, q.den) = Int.negSucc (m / q.den) := rfl
    rw [hfl]
    have hlt : m / q.den * q.den < m + 1 := Nat.lt_succ_of_le (Nat.div_mul_le_self m q.den)
    have hle : m + 1 ≤ (m / q.den + 1) * q.den := by
      rw [Nat.add_one_mul]; exact Nat.succ_le_of_lt (Nat.lt_div_mul_add q.den_pos)
    have h1Q : ((m / q.den : ℕ) : ℚ) * q.den < (m : ℚ) + 1 := by exact_mod_cast hlt
    have h2Q : (m : ℚ) + 1 ≤ (((m / q.den : ℕ) : ℚ) + 1) * q.den := by exact_mod_cast hle
    have h1Z : (Int.negSucc m : ℚ) < ((Int.negSucc (m / q.den) + 1 : ℤ) : ℚ) * q.den := by
      rw [Int.cast_negSucc, Int.cast_add, Int.cast_negSucc]; push_cast; linarith
    have h2Z : ((Int.negSucc (m / q.den) : ℤ) : ℚ) * q.den ≤ (Int.negSucc m : ℚ) := by
      rw [Int.cast_negSucc, Int.cast_negSucc]; push_cast; linarith
    rw [← le_div_iff₀ hden_pos_Q] at h2Z; rw [← div_lt_iff₀ hden_pos_Q] at h1Z
    rw [← hnum, Rat.num_div_den q] at h1Z h2Z
    exact ⟨h2Z, by simpa using h1Z⟩

/-- `tentMapRat : ℚ → ℚ` is computable. -/
theorem computable_tentMapRat : Computable tentMapRat := by
  have hleZ : Primrec (fun p : ℤ × ℤ ↦ decide (p.1 ≤ p.2)) :=
    (Primrec.sumCasesOn
      (primrec_intEquivNatSumNat.comp (primrec_int_sub.comp Primrec.snd Primrec.fst))
      (Primrec.const true).to₂ (Primrec.const false).to₂).of_eq fun p ↦ by
      cases h : p.2 - p.1 with
      | ofNat m =>
        have hle : p.1 ≤ p.2 := sub_nonneg.mp (h ▸ Int.natCast_nonneg m)
        simp only [hle, decide_true]; rfl
      | negSucc m =>
        have hlt : p.2 < p.1 := sub_neg.mp (h ▸ Int.negSucc_lt_zero m)
        simp only [not_le.mpr hlt, decide_false]; rfl
  have hle : Computable (fun q : ℚ ↦ decide (2 * q.num ≤ (q.den : ℤ))) :=
    hleZ.to_comp.comp ((primrec_int_mul.to_comp.comp (Computable.const (2 : ℤ))
      computable_rat_num).pair (primrec_int_ofNat.to_comp.comp computable_rat_den))
  have h2q : Computable (fun q : ℚ ↦ (2 : ℚ) * q) :=
    computable_rat_mul.comp (Computable.const (2 : ℚ)) Computable.id
  refine (Computable.cond hle h2q (computable_rat_sub.comp (Computable.const (2 : ℚ)) h2q)).of_eq
    fun q ↦ ?_
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hiff : 2 * q.num ≤ (q.den : ℤ) ↔ q ≤ 1 / 2 := by
    conv_rhs => rw [← Rat.num_div_den q]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 2)]
    constructor
    · intro h; have h' : ((2 * q.num : ℤ) : ℚ) ≤ q.den := Int.cast_le.mpr h
      push_cast at h'; linarith
    · intro h; exact Int.cast_le.mp (show ((2 * q.num : ℤ) : ℚ) ≤ q.den by push_cast; linarith)
  by_cases h : 2 * q.num ≤ (q.den : ℤ)
  · simp only [cond_eq_ite, decide_eq_true_eq, tentMapRat_def, h, ↓reduceIte, hiff.mp h]
  · simp only [cond_eq_ite, decide_eq_true_eq, tentMapRat_def, h, ↓reduceIte, mt hiff.mpr h]

/-- `tentPreimageRat` is computable jointly in `((n, y), k)`. -/
theorem computable_tentPreimageRat :
    Computable (fun p : (ℕ × ℚ) × ℕ ↦ tentPreimageRat p.1.1 p.1.2 p.2) := by
  have hev : Computable (fun p : (ℕ × ℚ) × ℕ ↦ decide (Even p.2)) :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).decide.to_comp.of_eq fun p ↦ by simp [Nat.even_iff]
  have hkQ : Computable (fun p : (ℕ × ℚ) × ℕ ↦ (p.2 : ℚ)) :=
    computable_rat_ofNat.comp Computable.snd
  have hyQ : Computable (fun p : (ℕ × ℚ) × ℕ ↦ p.1.2) := Computable.snd.comp Computable.fst
  have hpow : Computable (fun p : (ℕ × ℚ) × ℕ ↦ (2 : ℚ) ^ p.1.1) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)) (Computable.fst.comp Computable.fst)
  have h1 : Computable (fun p : (ℕ × ℚ) × ℕ ↦ ((p.2 : ℚ) + p.1.2) / (2 : ℚ) ^ p.1.1) :=
    computable_rat_div.comp (computable_rat_add.comp hkQ hyQ) hpow
  have h2 : Computable (fun p : (ℕ × ℚ) × ℕ ↦ ((p.2 : ℚ) + 1 - p.1.2) / (2 : ℚ) ^ p.1.1) :=
    computable_rat_div.comp
      (computable_rat_sub.comp (computable_rat_add.comp hkQ (Computable.const (1 : ℚ))) hyQ) hpow
  refine (Computable.cond hev h1 h2).of_eq fun p ↦ ?_
  by_cases h : Even p.2 <;> simp [tentPreimageRat_def, h]

/-- `betaMapTwoRat : ℚ → ℚ` is computable. -/
theorem computable_betaMapTwoRat : Computable betaMapTwoRat := by
  have h2q : Computable (fun q : ℚ ↦ (2 : ℚ) * q) :=
    computable_rat_mul.comp (Computable.const (2 : ℚ)) Computable.id
  exact (computable_rat_sub.comp h2q (computable_rat_ofInt.comp
    (computable_rat_floor.comp h2q))).of_eq fun _ ↦ rfl

/-- `bernoulliPreimageRat` is computable jointly in `((n, y), k)`. -/
theorem computable_bernoulliPreimageRat :
    Computable (fun p : (ℕ × ℚ) × ℕ ↦ bernoulliPreimageRat p.1.1 p.1.2 p.2) := by
  have hkQ : Computable (fun p : (ℕ × ℚ) × ℕ ↦ (p.2 : ℚ)) :=
    computable_rat_ofNat.comp Computable.snd
  have hyQ : Computable (fun p : (ℕ × ℚ) × ℕ ↦ p.1.2) := Computable.snd.comp Computable.fst
  have hpow : Computable (fun p : (ℕ × ℚ) × ℕ ↦ (2 : ℚ) ^ p.1.1) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)) (Computable.fst.comp Computable.fst)
  exact (computable_rat_div.comp (computable_rat_add.comp hkQ hyQ) hpow).of_eq fun _ ↦ rfl

private lemma prefixComplexityOf_comp3_le {α₁ α₂ α₃ β : Type*}
    [Primcodable α₁] [Primcodable α₂] [Primcodable α₃] [Primcodable β]
    {g : α₁ → α₂ → α₃ → β} (hg : Computable (fun p : (α₁ × α₂) × α₃ ↦ g p.1.1 p.1.2 p.2)) :
    ∃ C : ℕ, ∀ a₁ a₂ a₃,
      prefixComplexityOf (g a₁ a₂ a₃) ≤
        prefixComplexityOf a₁ + prefixComplexityOf a₂ + prefixComplexityOf a₃ + C := by
  let evalWords : List Bool × (List Bool × List Bool) → List Bool := fun t ↦
    Option.casesOn (canonicalDecode α₁ (binaryWordEquiv.symm t.1)) [] fun a₁ ↦
      Option.casesOn (canonicalDecode α₂ (binaryWordEquiv.symm t.2.1)) [] fun a₂ ↦
        Option.casesOn (canonicalDecode α₃ (binaryWordEquiv.symm t.2.2)) [] fun a₃ ↦
          encodeWord (g a₁ a₂ a₃)
  have hevalWords : Computable evalWords :=
    Computable.option_casesOn
      ((primrec_canonicalDecode α₁).to_comp.comp
        (computable_binaryWordEquiv_symm.comp Computable.fst))
      (Computable.const [])
      (Computable.option_casesOn
        ((primrec_canonicalDecode α₂).to_comp.comp
          (computable_binaryWordEquiv_symm.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst))))
        (Computable.const [])
        (Computable.option_casesOn
          ((primrec_canonicalDecode α₃).to_comp.comp
            (computable_binaryWordEquiv_symm.comp
              (Computable.snd.comp (Computable.snd.comp
                (Computable.fst.comp Computable.fst)))))
          (Computable.const [])
          ((computable_encodeWord.comp (hg.comp
            (((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
              (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂)).to₂).to₂
  let h : List Bool → List Bool := fun w ↦
    Option.casesOn (unpairStrings w) [] fun p₁ ↦
      Option.casesOn (unpairStrings p₁.2) [] fun p₂ ↦
        evalWords (p₁.1, p₂)
  have hh : Computable h :=
    Computable.option_casesOn primrec_unpairStrings.to_comp (Computable.const [])
      (Computable.option_casesOn
        (primrec_unpairStrings.to_comp.comp (Computable.snd.comp Computable.snd))
        (Computable.const [])
        (hevalWords.comp
          ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
            Computable.snd)).to₂).to₂
  obtain ⟨C₁, hC₁⟩ := prefixComplexity_map_le hh
  obtain ⟨C₀, hC₀⟩ := prefixComplexity_pairStrings_le
  refine ⟨2 * C₀ + C₁, fun a₁ a₂ a₃ ↦ ?_⟩
  have hdec₁ : canonicalDecode α₁ (binaryWordEquiv.symm (encodeWord a₁)) = some a₁ := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]; exact canonicalDecode_eq_some_iff.mpr rfl
  have hdec₂ : canonicalDecode α₂ (binaryWordEquiv.symm (encodeWord a₂)) = some a₂ := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]; exact canonicalDecode_eq_some_iff.mpr rfl
  have hdec₃ : canonicalDecode α₃ (binaryWordEquiv.symm (encodeWord a₃)) = some a₃ := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]; exact canonicalDecode_eq_some_iff.mpr rfl
  have hh_eq :
      h (pairStrings (encodeWord a₁) (pairStrings (encodeWord a₂) (encodeWord a₃))) =
        encodeWord (g a₁ a₂ a₃) := by
    simp [h, evalWords, hdec₁, hdec₂, hdec₃]
  have hstep1 : prefixComplexityOf (g a₁ a₂ a₃) ≤
      prefixComplexity
        (pairStrings (encodeWord a₁) (pairStrings (encodeWord a₂) (encodeWord a₃))) + C₁ := by
    rw [prefixComplexityOf_def, ← encodeWord_def, ← hh_eq]
    exact hC₁ (pairStrings (encodeWord a₁) (pairStrings (encodeWord a₂) (encodeWord a₃)))
  have hpair1 := hC₀ (encodeWord a₁) (pairStrings (encodeWord a₂) (encodeWord a₃))
  have hpair2 := hC₀ (encodeWord a₂) (encodeWord a₃)
  simp only [prefixComplexityOf_def, encodeWord_def] at hstep1 hpair1 hpair2 ⊢
  omega

/-- Forward orbit complexity upper bound for the rational tent map `tentMapRat`. -/
theorem prefixComplexityOf_iterate_tentMapRat_le :
    ∃ C : ℕ, ∀ (n : ℕ) (x₀ : ℚ),
      prefixComplexityOf ((tentMapRat^[n]) x₀) ≤ prefixComplexityOf x₀ + 2 * Nat.log2 n + C := by
  obtain ⟨C₁, hC₁⟩ := prefixComplexityOf_iterate_le computable_tentMapRat
  obtain ⟨C₂, hC₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨C₁ + C₂, fun n x₀ ↦ by have h₁ := hC₁ n x₀; have h₂ := hC₂ n; omega⟩

/-- Preimage candidate complexity upper bound for `tentPreimageRat` with explicit `2 log₂ n`
iteration overhead. -/
theorem prefixComplexityOf_tentPreimageRat_le :
    ∃ C : ℕ, ∀ (n : ℕ) (y : ℚ) (i : ℕ),
      prefixComplexityOf (tentPreimageRat n y i) ≤
        prefixComplexityOf y + 2 * Nat.log2 n + prefixComplexityNat i + C := by
  obtain ⟨C₁, hC₁⟩ := prefixComplexityOf_comp3_le computable_tentPreimageRat
  obtain ⟨C₂, hC₂⟩ := prefixComplexityOf_nat_le_two_log
  obtain ⟨C₃, hC₃⟩ := prefixComplexityNat_asymptoticEq_prefixComplexityOf.2
  exact ⟨C₁ + C₂ + C₃, fun n y i ↦ by
    have h₁ := hC₁ n y i; have h₂ := hC₂ n; have h₃ := hC₃ i; omega⟩

/-- Forward orbit complexity upper bound for the rational Bernoulli doubling map `betaMapTwoRat`. -/
theorem prefixComplexityOf_iterate_betaMapTwoRat_le :
    ∃ C : ℕ, ∀ (n : ℕ) (x₀ : ℚ),
      prefixComplexityOf ((betaMapTwoRat^[n]) x₀) ≤ prefixComplexityOf x₀ + 2 * Nat.log2 n + C := by
  obtain ⟨C₁, hC₁⟩ := prefixComplexityOf_iterate_le computable_betaMapTwoRat
  obtain ⟨C₂, hC₂⟩ := prefixComplexityNat_le_two_log
  exact ⟨C₁ + C₂, fun n x₀ ↦ by have h₁ := hC₁ n x₀; have h₂ := hC₂ n; omega⟩

/-- Preimage candidate complexity upper bound for `bernoulliPreimageRat` with explicit `2 log₂ n`
iteration overhead. -/
theorem prefixComplexityOf_bernoulliPreimageRat_le :
    ∃ C : ℕ, ∀ (n : ℕ) (y : ℚ) (i : ℕ),
      prefixComplexityOf (bernoulliPreimageRat n y i) ≤
        prefixComplexityOf y + 2 * Nat.log2 n + prefixComplexityNat i + C := by
  obtain ⟨C₁, hC₁⟩ := prefixComplexityOf_comp3_le computable_bernoulliPreimageRat
  obtain ⟨C₂, hC₂⟩ := prefixComplexityOf_nat_le_two_log
  obtain ⟨C₃, hC₃⟩ := prefixComplexityNat_asymptoticEq_prefixComplexityOf.2
  exact ⟨C₁ + C₂ + C₃, fun n y i ↦ by
    have h₁ := hC₁ n y i; have h₂ := hC₂ n; have h₃ := hC₃ i; omega⟩

end RationalMaps

/-! ### Section 4: Complexity Lower Bounds, Rank Collapse, and Vanishing Fraction -/

section RankCollapseAndAsymptotics

/-- On any finite candidate set `C`, at most `2 ^ r` candidates have prefix complexity `≤ r` under
an encoding `ι` injective on `C`. -/
theorem card_filter_prefixComplexity_le {α : Type*} (C : Finset α) (ι : α → List Bool)
    (hι : Set.InjOn ι (C : Set α)) (r : ℕ) :
    (C.filter (fun x ↦ prefixComplexity (ι x) ≤ r)).card ≤ 2 ^ r := by
  classical
  have hinj : Set.InjOn ι ((C.filter (fun x ↦ prefixComplexity (ι x) ≤ r) : Finset α) : Set α) :=
    hι.mono fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
  have hsub : ((C.filter (fun x ↦ prefixComplexity (ι x) ≤ r)).image ι : Set (List Bool)) ⊆
      {w : List Bool | prefixComplexity w ≤ r} := by
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  have hnc : ((C.filter (fun x ↦ prefixComplexity (ι x) ≤ r)).image ι).card ≤ 2 ^ r := by
    have hfin := finite_prefixComplexity_le r
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hle
    exact hle.trans (card_prefixComplexity_le r)
  rwa [Finset.card_image_of_injOn hinj] at hnc

/-- On any finite candidate set `C`, strictly fewer than `2 ^ r` candidates have prefix complexity
`< r` under an encoding `ι` injective on `C`. -/
theorem card_filter_prefixComplexity_lt {α : Type*} (C : Finset α) (ι : α → List Bool)
    (hι : Set.InjOn ι (C : Set α)) (r : ℕ) :
    (C.filter (fun x ↦ prefixComplexity (ι x) < r)).card < 2 ^ r := by
  classical
  cases r with
  | zero => simp
  | succ s =>
    have hle : (C.filter (fun x ↦ prefixComplexity (ι x) < s + 1)).card ≤ 2 ^ s := by
      have heq : C.filter (fun x ↦ prefixComplexity (ι x) < s + 1) =
          C.filter (fun x ↦ prefixComplexity (ι x) ≤ s) := by
        ext x; simp
      rw [heq]
      exact card_filter_prefixComplexity_le C ι hι s
    have hpow : (2 : ℕ) ^ s < 2 ^ (s + 1) := by
      have hpos : 0 < 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ]; omega
    exact hle.trans_lt hpow

/-- Typical candidate complexity lower bound: if `2 ^ n ≤ C.card` and `c ≤ n`, then strictly more
than `1 - 2 ^ (-c)` of candidates in `C` have prefix complexity at least `n - c`. -/
theorem fraction_ge_sub_prefixComplexity_gt {α : Type*} {C : Finset α} {ι : α → List Bool}
    (hι : Set.InjOn ι (C : Set α)) {n c : ℕ} (hcard : 2 ^ n ≤ C.card) (hcn : c ≤ n) :
    (1 : ℝ) - (2 : ℝ) ^ (-(c : ℤ)) <
      ((C.filter (fun x ↦ n - c ≤ prefixComplexity (ι x))).card : ℝ) / (C.card : ℝ) := by
  classical
  let S := C.filter (fun x ↦ prefixComplexity (ι x) < n - c)
  let T := C.filter (fun x ↦ n - c ≤ prefixComplexity (ι x))
  have hpart : S.card + T.card = C.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := C)
      (p := fun x ↦ prefixComplexity (ι x) < n - c)]
    congr 2; ext x; simp [T, not_lt]
  have hS_lt : (S.card : ℝ) < (2 : ℝ) ^ (n - c) := by
    exact_mod_cast card_filter_prefixComplexity_lt C ι hι (n - c)
  have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast le_trans Nat.one_le_two_pow hcard
  have hpow_le : (2 : ℝ) ^ n ≤ C.card := by exact_mod_cast hcard
  have hfrac_lt : (S.card : ℝ) / C.card < (2 : ℝ) ^ (n - c) / (2 : ℝ) ^ n :=
    (div_lt_div_of_pos_right hS_lt hC_pos).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
  have hzpow : (2 : ℝ) ^ (n - c) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(c : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]; congr 1; omega
  have hsum_frac : (T.card : ℝ) / C.card = 1 - (S.card : ℝ) / C.card := by
    have hR : (S.card : ℝ) + T.card = C.card := by exact_mod_cast hpart
    field_simp [hC_pos.ne']; linarith
  rw [hsum_frac]; rw [hzpow] at hfrac_lt; linarith

/-- Strict complexity rank of `x₀` in `C` is at most `2 ^ K(ι x₀)`. -/
theorem strictRank_prefixComplexity_le {α : Type*} (C : Finset α) (ι : α → List Bool)
    (hι : Set.InjOn ι (C : Set α)) (x₀ : α) :
    strictRank C (fun x ↦ prefixComplexity (ι x)) x₀ ≤ 2 ^ prefixComplexity (ι x₀) := by
  classical
  rw [strictRank_def]
  convert Nat.succ_le_of_lt (card_filter_prefixComplexity_lt C ι hι (prefixComplexity (ι x₀)))

/-- Tie-broken complexity rank of `x₀ ∈ C` is at most `2 ^ K(ι x₀)`. -/
theorem tieBrokenRank_prefixComplexity_le {α : Type*} [LinearOrder α] {C : Finset α}
    (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C) :
    tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀ ≤ 2 ^ prefixComplexity (ι x₀) := by
  classical
  rw [tieBrokenRank_def]
  let score : α → ℕ := fun x ↦ prefixComplexity (ι x)
  let F := C.filter (fun z ↦ score z < score x₀ ∨ (score z = score x₀ ∧ z < x₀))
  have hxF : x₀ ∉ F := by
    simp only [F, Finset.mem_filter]; rintro ⟨_, hlt | ⟨_, hlt⟩⟩ <;> exact lt_irrefl _ hlt
  have hsub : insert x₀ F ⊆ C.filter (fun z ↦ score z ≤ score x₀) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact Finset.mem_filter.mpr ⟨hx₀, le_rfl⟩
    · rcases Finset.mem_filter.mp hzF with ⟨hzC, hlt | ⟨heq, _⟩⟩
      · exact Finset.mem_filter.mpr ⟨hzC, hlt.le⟩
      · exact Finset.mem_filter.mpr ⟨hzC, heq.le⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxF] at hcard
  convert hcard.trans (card_filter_prefixComplexity_le C ι hι (prefixComplexity (ι x₀)))

private lemma sum_Icc_one_nat (m : ℕ) :
    (∑ r ∈ Finset.Icc 1 m, (r : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    push_cast
    ring

/-- **Section IV.D (`main_PhysD_revision.tex:410`)**: expected rank under uniform guessing over
`{1, ..., m}` equals `(m + 1) / 2`. -/
theorem expectedRank_uniform_Icc {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 m, ((m : ℝ)⁻¹ * (r : ℝ)) = ((m : ℝ) + 1) / 2 := by
  rw [← Finset.mul_sum, sum_Icc_one_nat]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hm).ne'
  field_simp

/-- **Section IV.D, Eq. (17) (`main_PhysD_revision.tex:410`)**: expected rank under uniform guessing
over `2 ^ n` candidates equals `(2 ^ n + 1) / 2`. -/
theorem expectedRank_uniform_two_pow (n : ℕ) :
    ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ n), (((2 : ℝ) ^ n)⁻¹ * (r : ℝ)) = ((2 : ℝ) ^ n + 1) / 2 := by
  simpa using expectedRank_uniform_Icc (m := 2 ^ n) Nat.one_le_two_pow

/-- Expected `tieBrokenRank` under uniform sampling over a nonempty finite candidate set `C` equals
`(C.card + 1) / 2`. -/
theorem expectedRank_uniformFintype_tieBrokenRank {α β : Type*} [LinearOrder α] [LinearOrder β]
    (C : Finset α) (hC : C.Nonempty) (score : α → β) :
    have _ : Nonempty ↥C := hC.coe_sort
    ∑ x : ↥C, (PMF.uniformFintype ↥C x).toReal * (tieBrokenRank C score x.1 : ℝ) =
      ((C.card : ℝ) + 1) / 2 := by
  have _ : Nonempty ↥C := hC.coe_sort
  have hbij := bijOn_tieBrokenRank C score
  have hsum_ranks : (∑ x ∈ C, (tieBrokenRank C score x : ℝ)) =
      ∑ r ∈ Finset.Icc 1 C.card, (r : ℝ) := by
    refine Finset.sum_bij (fun x _ ↦ tieBrokenRank C score x)
      (fun x hx ↦ hbij.mapsTo hx) (fun x hx y hy hxy ↦ hbij.injOn hx hy hxy)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hr
    exact ⟨x, hx, rfl⟩
  have hpmf : ∀ x : ↥C, (PMF.uniformFintype ↥C x).toReal = (C.card : ℝ)⁻¹ := by
    intro x
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_coe]
  dsimp only
  simp_rw [hpmf, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort C (fun x ↦ (tieBrokenRank C score x : ℝ)), hsum_ranks,
    sum_Icc_one_nat]
  have hcard0 : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

/-- **Section IV.D, Eq. (17) (`main_PhysD_revision.tex:410`)**: when `C.card = 2 ^ n`, expected
`tieBrokenRank` under uniform sampling over `C` equals `(2 ^ n + 1) / 2`. -/
theorem expectedRank_uniformFintype_tieBrokenRank_two_pow {α β : Type*} [LinearOrder α]
    [LinearOrder β] {C : Finset α} (score : α → β) {n : ℕ} (hcard : C.card = 2 ^ n) :
    have _ : Nonempty ↥C := (Finset.card_pos.mp (by rw [hcard]; positivity)).coe_sort
    ∑ x : ↥C, (PMF.uniformFintype ↥C x).toReal * (tieBrokenRank C score x.1 : ℝ) =
      ((2 : ℝ) ^ n + 1) / 2 := by
  have hC : C.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  simpa [hcard] using expectedRank_uniformFintype_tieBrokenRank C hC score

/-- **Section IV.D, Eq. (18) (`main_PhysD_revision.tex:419`)**: for any probability distribution `p`
over tie-breaking linear orders `ord ω` on `α`, the expected complexity rank of `x₀ ∈ C` is at
most `2 ^ K(ι x₀)`. -/
theorem expectedRank_tieBrokenRank_prefixComplexity_le {α Ω : Type*} [Fintype Ω]
    {C : Finset α} (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C)
    (p : PMF Ω) (ord : Ω → LinearOrder α) :
    ∑ ω : Ω, (p ω).toReal *
        (@tieBrokenRank α ℕ (ord ω).toLT _ C (fun x ↦ prefixComplexity (ι x)) x₀ : ℝ) ≤
      (2 : ℝ) ^ prefixComplexity (ι x₀) := by
  calc
    ∑ ω : Ω, (p ω).toReal *
        (@tieBrokenRank α ℕ (ord ω).toLT _ C (fun x ↦ prefixComplexity (ι x)) x₀ : ℝ)
        ≤ ∑ ω : Ω, (p ω).toReal * ((2 : ℝ) ^ prefixComplexity (ι x₀)) := by
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast @tieBrokenRank_prefixComplexity_le α (ord ω) C ι hι x₀ hx₀
    _ = (∑ ω : Ω, (p ω).toReal) * ((2 : ℝ) ^ prefixComplexity (ι x₀)) := by
          rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ prefixComplexity (ι x₀) := by
          have hsum1 : ∑ ω : Ω, (p ω).toReal = 1 := by
            have htsum : (∑ ω : Ω, p ω) = 1 := by simpa using p.tsum_coe
            rw [← ENNReal.toReal_sum (fun ω _ ↦ p.apply_ne_top ω), htsum, ENNReal.toReal_one]
          rw [hsum1, one_mul]

/-- Plain rank code length of `x₀ ∈ C` is at most `K(ι x₀)` bits. -/
theorem plainRankCodeLength_tieBrokenRank_prefixComplexity_le {α : Type*} [LinearOrder α]
    {C : Finset α} (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C) :
    plainRankCodeLength (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀) ≤
      (prefixComplexity (ι x₀) : ℝ) := by
  rw [plainRankCodeLength_def]
  have h1 : (0 : ℝ) < tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀ := by
    exact_mod_cast one_le_tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀
  have hle : (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀ : ℝ) ≤
      (2 : ℝ) ^ prefixComplexity (ι x₀) := by
    exact_mod_cast tieBrokenRank_prefixComplexity_le ι hι hx₀
  calc
    Real.logb 2 (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀)
        ≤ Real.logb 2 ((2 : ℝ) ^ prefixComplexity (ι x₀)) :=
      Real.logb_le_logb_of_le (by norm_num) h1 hle
    _ = (prefixComplexity (ι x₀) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Plain rank-coding bit savings at `x₀ ∈ C` are at least `log₂ |C| - K(ι x₀)`. -/
theorem sub_prefixComplexity_le_rankBitsSaved {α : Type*} [LinearOrder α] {C : Finset α}
    (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C) :
    Real.logb 2 C.card - (prefixComplexity (ι x₀) : ℝ) ≤
      rankBitsSaved C.card (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀) := by
  rw [rankBitsSaved_def]
  have h := plainRankCodeLength_tieBrokenRank_prefixComplexity_le ι hι hx₀
  rw [plainRankCodeLength_def] at h
  linarith

/-- When `|C| = 2 ^ n`, plain rank-coding bit savings at `x₀ ∈ C` are at least `n - K(ι x₀)`. -/
theorem nat_sub_prefixComplexity_le_rankBitsSaved {α : Type*} [LinearOrder α] {C : Finset α}
    (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C)
    {n : ℕ} (hcard : C.card = 2 ^ n) :
    (n : ℝ) - (prefixComplexity (ι x₀) : ℝ) ≤
      rankBitsSaved C.card (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀) := by
  have h := sub_prefixComplexity_le_rankBitsSaved ι hι hx₀
  rw [hcard] at h ⊢
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h
  exact h

/-- Uniform non-asymptotic prefix-free logarithmic survival code length upper bound at rank
`r = tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀`. -/
theorem survivalCodeLength_logSurv_tieBrokenRank_lt {α : Type*} [LinearOrder α] {C : Finset α}
    (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C)
    {a : ℝ} (ha : 1 < a) :
    survivalCodeLength (logSurv C.card a)
        (tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀) <
      Real.logb 2 ((2 : ℝ) ^ prefixComplexity (ι x₀) + a) +
        2 * Real.logb 2 (Real.log ((2 : ℝ) ^ prefixComplexity (ι x₀) + a)) -
          Real.logb 2 (Real.log a) := by
  set r := tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀
  have hr1 : 1 ≤ r := one_le_tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀
  have hm1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hlt := survivalCodeLength_logSurv_lt (m := C.card) (r := r) hm1 ha hr1
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ prefixComplexity (ι x₀) := by
    exact_mod_cast tieBrokenRank_prefixComplexity_le ι hι hx₀
  have hlog_pos : 0 < (r : ℝ) + a := by positivity
  have hlog1 : 1 < (r : ℝ) + a := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have hl1 : Real.logb 2 ((r : ℝ) + a) ≤ Real.logb 2 ((2 : ℝ) ^ prefixComplexity (ι x₀) + a) :=
    Real.logb_le_logb_of_le (by norm_num) hlog_pos (by linarith)
  have hl2 : Real.logb 2 (Real.log ((r : ℝ) + a)) ≤
      Real.logb 2 (Real.log ((2 : ℝ) ^ prefixComplexity (ι x₀) + a)) :=
    Real.logb_le_logb_of_le (by norm_num) (Real.log_pos hlog1)
      (Real.log_le_log hlog_pos (by linarith))
  linarith

/-- Existence of an explicit prefix-free rank code on `C` assigning `x₀ ∈ C` codeword length
bounded by a constant independent of `|C|`. -/
theorem exists_isPrefixFreeCode_logSurv_tieBrokenRank_bound {α : Type*} [LinearOrder α]
    {C : Finset α} (ι : α → List Bool) (hι : Set.InjOn ι (C : Set α)) {x₀ : α} (hx₀ : x₀ ∈ C)
    {a : ℝ} (ha : 1 < a) :
    ∃ code : ↥(Finset.Icc 1 C.card) → List Bool, IsPrefixFreeCode code ∧
      ∀ r : ↥(Finset.Icc 1 C.card),
        r.1 = tieBrokenRank C (fun x ↦ prefixComplexity (ι x)) x₀ →
        ((code r).length : ℝ) <
          Real.logb 2 ((2 : ℝ) ^ prefixComplexity (ι x₀) + a) +
            2 * Real.logb 2 (Real.log ((2 : ℝ) ^ prefixComplexity (ι x₀) + a)) -
              Real.logb 2 (Real.log a) + 1 := by
  have hm1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  obtain ⟨code, hpf, hlen⟩ := exists_isPrefixFreeCode_survivalCodeLength
    (surv := logSurv C.card a) (m := C.card) (logSurv_zero hm1 ha).le (logSurv_self C.card a).ge
    fun r _ ↦ survivalProb_logSurv_pos hm1 ha (Finset.mem_Icc.mp ‹_›).1
  refine ⟨code, hpf, fun r hr ↦ ?_⟩
  have h1 := (hlen r).2; have h2 := survivalCodeLength_logSurv_tieBrokenRank_lt ι hι hx₀ ha
  rw [← hr] at h2; linarith

/-- Vanishing fraction of candidates strictly simpler than `x₀` as candidate set size grows. -/
theorem tendsto_fraction_lt_prefixComplexity_zero {α : Type*} (C_n : ℕ → Finset α)
    (ι : α → List Bool) (hι : ∀ n, Set.InjOn ι (C_n n : Set α))
    (hcard : Filter.Tendsto (fun n ↦ (C_n n).card) Filter.atTop Filter.atTop) (x₀ : α) :
    Filter.Tendsto
      (fun n ↦ (((C_n n).filter (fun x ↦ prefixComplexity (ι x) <
        prefixComplexity (ι x₀))).card : ℝ) / ((C_n n).card : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  have hub : Filter.Tendsto
      (fun n ↦ ((2 : ℝ) ^ prefixComplexity (ι x₀)) / ((C_n n).card : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun n ↦ by positivity)
    fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (card_filter_prefixComplexity_lt (C_n n) ι (hι n) (prefixComplexity (ι x₀))).le

/-- Diverging rank-coding bit savings at fixed `x₀` as candidate set size grows. -/
theorem tendsto_rankBitsSaved_prefixComplexity_atTop {α : Type*} [LinearOrder α]
    (C_n : ℕ → Finset α) (ι : α → List Bool) (hι : ∀ n, Set.InjOn ι (C_n n : Set α))
    {x₀ : α} (hx₀ : ∀ n, x₀ ∈ C_n n)
    (hcard : Filter.Tendsto (fun n ↦ (C_n n).card) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ rankBitsSaved (C_n n).card
        (tieBrokenRank (C_n n) (fun x ↦ prefixComplexity (ι x)) x₀))
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n ↦ Real.logb 2 ((C_n n).card : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.comp hcard)
  exact tendsto_atTop_mono (fun n ↦ sub_prefixComplexity_le_rankBitsSaved ι (hι n) (hx₀ n))
    (hlog.atTop_add (tendsto_const_nhds (x := -(prefixComplexity (ι x₀) : ℝ))))

/-- Diverging prefix-free logarithmic survival code bit savings relative to `log₂ |C_n|`. -/
theorem tendsto_logSurv_bitsSaved_prefixComplexity_atTop {α : Type*} [LinearOrder α]
    (C_n : ℕ → Finset α) (ι : α → List Bool) (hι : ∀ n, Set.InjOn ι (C_n n : Set α))
    {x₀ : α} (hx₀ : ∀ n, x₀ ∈ C_n n)
    (hcard : Filter.Tendsto (fun n ↦ (C_n n).card) Filter.atTop Filter.atTop)
    {a : ℝ} (ha : 1 < a) :
    Filter.Tendsto
      (fun n ↦ Real.logb 2 (C_n n).card -
        survivalCodeLength (logSurv (C_n n).card a)
          (tieBrokenRank (C_n n) (fun x ↦ prefixComplexity (ι x)) x₀))
      Filter.atTop Filter.atTop := by
  let B : ℝ := Real.logb 2 ((2 : ℝ) ^ prefixComplexity (ι x₀) + a) +
    2 * Real.logb 2 (Real.log ((2 : ℝ) ^ prefixComplexity (ι x₀) + a)) - Real.logb 2 (Real.log a)
  have hlog : Filter.Tendsto (fun n ↦ Real.logb 2 ((C_n n).card : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.comp hcard)
  refine tendsto_atTop_mono (fun n ↦ ?_) (hlog.atTop_add (tendsto_const_nhds (x := -B)))
  have hlt := survivalCodeLength_logSurv_tieBrokenRank_lt ι (hι n) (hx₀ n) ha
  linarith

/-- Vanishing simpler-candidate fraction for `retrodictionCandidatesOn` in any $2$-to-$1$
dynamical system. -/
theorem tendsto_retrodictionCandidatesOn_fraction_lt_zero {α : Type*} {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (ι : α → List Bool) (hι : Function.Injective ι) {x₀ : α} (hx₀ : x₀ ∈ X) :
    let C_n := fun n ↦
      (finite_retrodictionCandidatesOn_of_const_fiber hmaps h2 n (hmaps.iterate n hx₀)).toFinset
    Filter.Tendsto
      (fun n ↦ (((C_n n).filter (fun x ↦ prefixComplexity (ι x) <
        prefixComplexity (ι x₀))).card : ℝ) / ((C_n n).card : ℝ))
      Filter.atTop (nhds 0) := by
  intro C_n
  refine tendsto_fraction_lt_prefixComplexity_zero C_n ι (fun _ ↦ hι.injOn) ?_ x₀
  have hcard_eq : ∀ n, (C_n n).card = 2 ^ n := fun n ↦ by
    have hfin := finite_retrodictionCandidatesOn_of_const_fiber hmaps h2 n (hmaps.iterate n hx₀)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact ncard_retrodictionCandidatesOn_of_two_to_one hmaps h2 n (hmaps.iterate n hx₀)
  simp only [hcard_eq]
  exact Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

/-- Diverging rank-coding bit savings for `retrodictionCandidatesOn` in any $2$-to-$1$ dynamical
system. -/
theorem tendsto_retrodictionCandidatesOn_rankBitsSaved_atTop {α : Type*} [LinearOrder α]
    {f : α → α} {X : Set α} (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (ι : α → List Bool) (hι : Function.Injective ι) {x₀ : α} (hx₀ : x₀ ∈ X) :
    let C_n := fun n ↦
      (finite_retrodictionCandidatesOn_of_const_fiber hmaps h2 n (hmaps.iterate n hx₀)).toFinset
    Filter.Tendsto
      (fun n ↦ rankBitsSaved (C_n n).card
        (tieBrokenRank (C_n n) (fun x ↦ prefixComplexity (ι x)) x₀))
      Filter.atTop Filter.atTop := by
  intro C_n
  refine tendsto_rankBitsSaved_prefixComplexity_atTop C_n ι (fun _ ↦ hι.injOn) (fun n ↦ ?_) ?_
  · rw [Set.Finite.mem_toFinset]
    exact mem_retrodictionCandidatesOn_self f n hx₀
  · have hcard_eq : ∀ n, (C_n n).card = 2 ^ n := fun n ↦ by
      have hfin := finite_retrodictionCandidatesOn_of_const_fiber hmaps h2 n (hmaps.iterate n hx₀)
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact ncard_retrodictionCandidatesOn_of_two_to_one hmaps h2 n (hmaps.iterate n hx₀)
    simp only [hcard_eq]
    exact Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

/-- Finite candidate preimage set for `tentMapRat` starting from `x₀ : ℚ` after `n` steps. -/
@[nolint defsWithUnderscore] def tentCandidatesRat (n : ℕ) (x₀ : ℚ) : Finset ℚ :=
  (Finset.range (2 ^ n)).image (fun k ↦ tentPreimageRat n ((tentMapRat^[n]) x₀) k)

private lemma mem_tentCandidatesRat_self {x₀ : ℚ} (hx₀ : x₀ ∈ Icc (0 : ℚ) 1) (n : ℕ) :
    x₀ ∈ tentCandidatesRat n x₀ := by
  have hx₀R : (x₀ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hx₀.1, by exact_mod_cast hx₀.2⟩
  have hyIcc : ((tentMapRat^[n]) x₀ : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rw [tentMapRat_iterate_cast_eq hx₀ n]
    exact (mapsTo_tentMap_Icc.iterate n) hx₀R
  have hx_mem : (x₀ : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = ((tentMapRat^[n]) x₀ : ℝ)} :=
    ⟨hx₀R, (tentMapRat_iterate_cast_eq hx₀ n).symm⟩
  rw [← range_tentPreimage_eq n hyIcc, Set.mem_range] at hx_mem
  obtain ⟨k, hk⟩ := hx_mem
  rw [tentCandidatesRat, Finset.mem_image]
  refine ⟨k.val, Finset.mem_range.mpr k.isLt, Rat.cast_injective (α := ℝ) ?_⟩
  rw [tentPreimageRat_cast_eq, hk]

private lemma card_tentCandidatesRat_ge {x₀ : ℚ} (hx₀ : x₀ ∈ Icc (0 : ℚ) 1) {n : ℕ}
    (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ (tentCandidatesRat n x₀).card := by
  have hx₀R : (x₀ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hx₀.1, by exact_mod_cast hx₀.2⟩
  set y : ℝ := (tentMap^[n]) (x₀ : ℝ)
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := (mapsTo_tentMap_Icc.iterate n) hx₀R
  have himg : ((tentCandidatesRat n x₀).image (Rat.cast : ℚ → ℝ) : Set ℝ) =
      {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = y} := by
    rw [← range_tentPreimage_eq n hyIcc]
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, tentCandidatesRat,
      Finset.mem_range, Set.mem_range]
    constructor
    · rintro ⟨q, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      dsimp only [y]
      rw [← tentMapRat_iterate_cast_eq hx₀]
      exact (tentPreimageRat_cast_eq n ((tentMapRat^[n]) x₀) ⟨k, hk⟩).symm
    · rintro ⟨k, rfl⟩
      refine ⟨tentPreimageRat n ((tentMapRat^[n]) x₀) k.val, ⟨k.val, k.isLt, rfl⟩, ?_⟩
      rw [tentPreimageRat_cast_eq, tentMapRat_iterate_cast_eq hx₀]
  have hcard_eq : (tentCandidatesRat n x₀).card =
      Set.ncard {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = y} := by
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Rat.cast_injective]
  rw [hcard_eq]
  rcases eq_or_lt_of_le hyIcc.1 with hy0 | hy0
  · rw [← hy0, ncard_preimage_iterate_tentMap_zero hn]; omega
  · rcases eq_or_lt_of_le hyIcc.2 with hy1 | hy1
    · rw [hy1, ncard_preimage_iterate_tentMap_one hn]
    · rw [ncard_preimage_iterate_tentMap n ⟨hy0, hy1⟩]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)

/-- Vanishing simpler-candidate fraction for `tentPreimageRat` at any rational `x₀ ∈ [0, 1]`. -/
theorem tendsto_tentPreimageRat_fraction_lt_zero {x₀ : ℚ} (hx₀ : x₀ ∈ Icc (0 : ℚ) 1) :
    Filter.Tendsto
      (fun n ↦ (((tentCandidatesRat n x₀).filter (fun x ↦ prefixComplexityOf x <
        prefixComplexityOf x₀)).card : ℝ) / ((tentCandidatesRat n x₀).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hfun : (prefixComplexityOf : ℚ → ℕ) = fun x ↦ prefixComplexity (encodeWord x) :=
    funext fun x ↦ by rw [prefixComplexityOf_def, encodeWord_def]
  simp_rw [hfun]
  refine tendsto_fraction_lt_prefixComplexity_zero (fun n ↦ tentCandidatesRat n x₀)
    encodeWord (fun _ ↦ encodeWord_injective.injOn) ?_ x₀
  have hpow2 : Filter.Tendsto (fun n : ℕ ↦ 2 ^ n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id
  have hpow : Filter.Tendsto (fun n ↦ 2 ^ (n - 1)) Filter.atTop Filter.atTop :=
    hpow2.comp (Filter.tendsto_sub_atTop_nat 1)
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact card_tentCandidatesRat_ge hx₀ hn

/-- Diverging rank-coding bit savings for `tentPreimageRat` at any rational `x₀ ∈ [0, 1]`. -/
theorem tendsto_tentPreimageRat_rankBitsSaved_atTop {x₀ : ℚ} (hx₀ : x₀ ∈ Icc (0 : ℚ) 1) :
    Filter.Tendsto
      (fun n ↦ rankBitsSaved (tentCandidatesRat n x₀).card
        (tieBrokenRank (tentCandidatesRat n x₀) prefixComplexityOf x₀))
      Filter.atTop Filter.atTop := by
  have hfun : (prefixComplexityOf : ℚ → ℕ) = fun x ↦ prefixComplexity (encodeWord x) :=
    funext fun x ↦ by rw [prefixComplexityOf_def, encodeWord_def]
  rw [hfun]
  refine tendsto_rankBitsSaved_prefixComplexity_atTop (fun n ↦ tentCandidatesRat n x₀)
    encodeWord (fun _ ↦ encodeWord_injective.injOn) (mem_tentCandidatesRat_self hx₀) ?_
  have hpow2 : Filter.Tendsto (fun n : ℕ ↦ 2 ^ n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id
  have hpow : Filter.Tendsto (fun n ↦ 2 ^ (n - 1)) Filter.atTop Filter.atTop :=
    hpow2.comp (Filter.tendsto_sub_atTop_nat 1)
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact card_tentCandidatesRat_ge hx₀ hn

/-- Finite candidate preimage set for `betaMapTwoRat` starting from `x₀ : ℚ` after `n` steps. -/
@[nolint defsWithUnderscore] def bernoulliCandidatesRat (n : ℕ) (x₀ : ℚ) : Finset ℚ :=
  (Finset.range (2 ^ n)).image (fun k ↦ bernoulliPreimageRat n ((betaMapTwoRat^[n]) x₀) k)

private lemma mem_bernoulliCandidatesRat_self {x₀ : ℚ} (hx₀ : x₀ ∈ Ico (0 : ℚ) 1) (n : ℕ) :
    x₀ ∈ bernoulliCandidatesRat n x₀ := by
  have hx₀R : (x₀ : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by exact_mod_cast hx₀.1, by exact_mod_cast hx₀.2⟩
  have hyIco : ((betaMapTwoRat^[n]) x₀ : ℝ) ∈ Ico (0 : ℝ) 1 := by
    rw [betaMapTwoRat_iterate_cast_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hx₀R
    · rw [iterate_betaMap_two_eq_fract hn]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hx_mem : (x₀ : ℝ) ∈
      {x ∈ Ico (0 : ℝ) 1 | ((betaMap 2)^[n]) x = ((betaMapTwoRat^[n]) x₀ : ℝ)} :=
    ⟨hx₀R, (betaMapTwoRat_iterate_cast_eq x₀ n).symm⟩
  rw [← range_bernoulliPreimage_eq n hyIco, Set.mem_range] at hx_mem
  obtain ⟨k, hk⟩ := hx_mem
  rw [bernoulliCandidatesRat, Finset.mem_image]
  refine ⟨k.val, Finset.mem_range.mpr k.isLt, Rat.cast_injective (α := ℝ) ?_⟩
  rw [bernoulliPreimageRat_cast_eq, hk]

private lemma card_bernoulliCandidatesRat (n : ℕ) (x₀ : ℚ) :
    (bernoulliCandidatesRat n x₀).card = 2 ^ n := by
  rw [bernoulliCandidatesRat, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hijR : (bernoulliPreimageRat n ((betaMapTwoRat^[n]) x₀) i : ℝ) =
      (bernoulliPreimageRat n ((betaMapTwoRat^[n]) x₀) j : ℝ) := congrArg Rat.cast hij
  have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  rw [bernoulliPreimageRat_cast_eq n _ ⟨i, hi'⟩, bernoulliPreimageRat_cast_eq n _ ⟨j, hj'⟩] at hijR
  exact congrArg Fin.val (injective_bernoulliPreimage n _ hijR)

/-- Vanishing simpler-candidate fraction for `bernoulliPreimageRat` at any `x₀ : ℚ`. -/
theorem tendsto_bernoulliPreimageRat_fraction_lt_zero (x₀ : ℚ) :
    Filter.Tendsto
      (fun n ↦ (((bernoulliCandidatesRat n x₀).filter (fun x ↦ prefixComplexityOf x <
        prefixComplexityOf x₀)).card : ℝ) / ((bernoulliCandidatesRat n x₀).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hfun : (prefixComplexityOf : ℚ → ℕ) = fun x ↦ prefixComplexity (encodeWord x) :=
    funext fun x ↦ by rw [prefixComplexityOf_def, encodeWord_def]
  simp_rw [hfun]
  refine tendsto_fraction_lt_prefixComplexity_zero (fun n ↦ bernoulliCandidatesRat n x₀)
    encodeWord (fun _ ↦ encodeWord_injective.injOn) ?_ x₀
  simp only [card_bernoulliCandidatesRat]
  exact Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

/-- Diverging rank-coding bit savings for `bernoulliPreimageRat` at any `x₀ ∈ [0, 1)`. -/
theorem tendsto_bernoulliPreimageRat_rankBitsSaved_atTop {x₀ : ℚ} (hx₀ : x₀ ∈ Ico (0 : ℚ) 1) :
    Filter.Tendsto
      (fun n ↦ rankBitsSaved (bernoulliCandidatesRat n x₀).card
        (tieBrokenRank (bernoulliCandidatesRat n x₀) prefixComplexityOf x₀))
      Filter.atTop Filter.atTop := by
  have hfun : (prefixComplexityOf : ℚ → ℕ) = fun x ↦ prefixComplexity (encodeWord x) :=
    funext fun x ↦ by rw [prefixComplexityOf_def, encodeWord_def]
  rw [hfun]
  refine tendsto_rankBitsSaved_prefixComplexity_atTop (fun n ↦ bernoulliCandidatesRat n x₀)
    encodeWord (fun _ ↦ encodeWord_injective.injOn) (mem_bernoulliCandidatesRat_self hx₀) ?_
  simp only [card_bernoulliCandidatesRat]
  exact Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

end RankCollapseAndAsymptotics

/-! ### Section 5: Algorithmic Probability and Conditional Trajectory Complexity -/

section AlgorithmicProbability

/-- Consistency predicate for a length-`n + 1` trajectory `traj` matching observations `obs` outside
an unknown index set `U`. -/
@[nolint defsWithUnderscore]
def IsConsistentTrajectory {α : Type*} (n : ℕ) (U : Finset ℕ) (obs : ℕ → α)
    (traj : List α) : Prop :=
  traj.length = n + 1 ∧ ∀ i : ℕ, i ≤ n → i ∉ U → traj[i]? = some (obs i)

/-- Definitional unfolding of `IsConsistentTrajectory`. -/
lemma isConsistentTrajectory_def {α : Type*} (n : ℕ) (U : Finset ℕ) (obs : ℕ → α)
    (traj : List α) :
    IsConsistentTrajectory n U obs traj =
      (traj.length = n + 1 ∧ ∀ i : ℕ, i ≤ n → i ∉ U → traj[i]? = some (obs i)) := by rfl

private lemma isConsistentTrajectory_listRange {α : Type*} (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) :
    IsConsistentTrajectory n U obs ((List.range (n + 1)).map obs) := by
  refine ⟨by simp, fun i hi _ ↦ ?_⟩
  rw [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi)]
  rfl

/-- Conditional minimal trajectory complexity over all trajectories consistent with `obs`
outside the unknown index set `U`. -/
@[nolint defsWithUnderscore]
noncomputable def minTrajectoryComplexityCond {α : Type*} [Primcodable α]
    (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) (aux : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ traj : List α, IsConsistentTrajectory n U obs traj ∧
    prefixComplexityCond (encodeWord traj) aux = k}

/-- Unconditional minimal trajectory complexity over all trajectories consistent with `obs` outside
the unknown index set `U`. -/
@[nolint defsWithUnderscore] noncomputable def minTrajectoryComplexity {α : Type*} [Primcodable α]
    (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) : ℕ :=
  minTrajectoryComplexityCond n U obs []

/-- Definitional unfolding of `minTrajectoryComplexity`. -/
lemma minTrajectoryComplexity_def {α : Type*} [Primcodable α] (n : ℕ) (U : Finset ℕ)
    (obs : ℕ → α) :
    minTrajectoryComplexity n U obs = minTrajectoryComplexityCond n U obs [] := by rfl

/-- Existence of a consistent trajectory attaining `minTrajectoryComplexityCond`. -/
theorem exists_minTrajectoryComplexityCond {α : Type*} [Primcodable α] (n : ℕ) (U : Finset ℕ)
    (obs : ℕ → α) (aux : List Bool) :
    ∃ traj : List α, IsConsistentTrajectory n U obs traj ∧
      prefixComplexityCond (encodeWord traj) aux = minTrajectoryComplexityCond n U obs aux := by
  have hne : {k : ℕ | ∃ traj : List α, IsConsistentTrajectory n U obs traj ∧
      prefixComplexityCond (encodeWord traj) aux = k}.Nonempty :=
    ⟨_, (List.range (n + 1)).map obs, isConsistentTrajectory_listRange n U obs, rfl⟩
  exact Nat.sInf_mem hne

/-- Any consistent trajectory upper-bounds `minTrajectoryComplexityCond`. -/
theorem minTrajectoryComplexityCond_le {α : Type*} [Primcodable α] {n : ℕ} {U : Finset ℕ}
    {obs : ℕ → α} (aux : List Bool) {traj : List α} (htraj : IsConsistentTrajectory n U obs traj) :
    minTrajectoryComplexityCond n U obs aux ≤ prefixComplexityCond (encodeWord traj) aux :=
  Nat.sInf_le ⟨traj, htraj, rfl⟩

/-- Enlarging the unknown index set `U` cannot increase `minTrajectoryComplexityCond`. -/
theorem minTrajectoryComplexityCond_anti {α : Type*} [Primcodable α] (n : ℕ) {U₁ U₂ : Finset ℕ}
    (hU : U₁ ⊆ U₂) (obs : ℕ → α) (aux : List Bool) :
    minTrajectoryComplexityCond n U₂ obs aux ≤ minTrajectoryComplexityCond n U₁ obs aux := by
  obtain ⟨traj, htraj, hmin⟩ := exists_minTrajectoryComplexityCond n U₁ obs aux
  have htraj₂ : IsConsistentTrajectory n U₂ obs traj :=
    ⟨htraj.1, fun i hi hni ↦ htraj.2 i hi fun hi₁ ↦ hni (hU hi₁)⟩
  exact (minTrajectoryComplexityCond_le aux htraj₂).trans hmin.le

/-- When no indices are unknown (`U = ∅`), `minTrajectoryComplexityCond` equals the complexity of
the full observed trajectory. -/
theorem minTrajectoryComplexityCond_empty {α : Type*} [Primcodable α] (n : ℕ) (obs : ℕ → α)
    (aux : List Bool) :
    minTrajectoryComplexityCond n ∅ obs aux =
      prefixComplexityCond (encodeWord ((List.range (n + 1)).map obs)) aux := by
  apply le_antisymm
  · exact minTrajectoryComplexityCond_le aux (isConsistentTrajectory_listRange n ∅ obs)
  · obtain ⟨traj, htraj, hmin⟩ := exists_minTrajectoryComplexityCond n ∅ obs aux
    have heq : traj = (List.range (n + 1)).map obs := by
      refine List.ext_getElem (by simp [htraj.1]) fun i _ hi₂ ↦ ?_
      simp only [List.length_map, List.length_range] at hi₂
      have hi_le : i ≤ n := by omega
      have hget := htraj.2 i hi_le (Finset.notMem_empty i)
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
      simpa using hget
    rw [← hmin, heq]

/-- Dynamical consistency predicate for a length-`n + 1` trajectory `traj` matching observations
`obs` outside `U` and evolving via `traj[i + 1]? = (traj[i]?).map f` for all `i < n`. -/
@[nolint defsWithUnderscore]
def IsDynamicalTrajectory {α : Type*} (f : α → α) (n : ℕ) (U : Finset ℕ) (obs : ℕ → α)
    (traj : List α) : Prop :=
  IsConsistentTrajectory n U obs traj ∧
    ∀ i : ℕ, i < n → traj[i + 1]? = (traj[i]?).map f

/-- Definitional unfolding of `IsDynamicalTrajectory`. -/
lemma isDynamicalTrajectory_def {α : Type*} (f : α → α) (n : ℕ) (U : Finset ℕ) (obs : ℕ → α)
    (traj : List α) :
    IsDynamicalTrajectory f n U obs traj =
      (IsConsistentTrajectory n U obs traj ∧
        ∀ i : ℕ, i < n → traj[i + 1]? = (traj[i]?).map f) := by rfl

/-- Dynamically-constrained conditional minimal trajectory complexity over all trajectories
consistent with `obs` outside `U` and obeying `x_{i + 1} = f(x_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def minDynamicalTrajectoryComplexityCond {α : Type*} [Primcodable α]
    (f : α → α) (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) (aux : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ traj : List α, IsDynamicalTrajectory f n U obs traj ∧
    prefixComplexityCond (encodeWord traj) aux = k}

/-- Dynamically-constrained unconditional minimal trajectory complexity over all trajectories
consistent with `obs` outside `U` and obeying `x_{i + 1} = f(x_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def minDynamicalTrajectoryComplexity {α : Type*} [Primcodable α]
    (f : α → α) (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) : ℕ :=
  minDynamicalTrajectoryComplexityCond f n U obs []

/-- Definitional unfolding of `minDynamicalTrajectoryComplexity`. -/
lemma minDynamicalTrajectoryComplexity_def {α : Type*} [Primcodable α]
    (f : α → α) (n : ℕ) (U : Finset ℕ) (obs : ℕ → α) :
    minDynamicalTrajectoryComplexity f n U obs =
      minDynamicalTrajectoryComplexityCond f n U obs [] := by rfl

/-- Conditional complexity equivalence `K(u, h(u) ∣ y) =⁺ K(u ∣ y)` for any computable map
`h : List Bool → List Bool`. -/
theorem prefixComplexityCond_pairStrings_map_eq {h : List Bool → List Bool} (hh : Computable h) :
    ∃ c₁ c₂ : ℕ, ∀ u y : List Bool,
      prefixComplexityCond (pairStrings u (h u)) y ≤ prefixComplexityCond u y + c₁ ∧
      prefixComplexityCond u y ≤ prefixComplexityCond (pairStrings u (h u)) y + c₂ := by
  have hp : Computable (fun u : List Bool ↦ pairStrings u (h u)) :=
    primrec_pairStrings.to_comp.comp (Computable.id.pair hh)
  have hf : Computable (fun w : List Bool ↦ (unpairStrings w).elim [] Prod.fst) :=
    (Computable.option_casesOn primrec_unpairStrings.to_comp (Computable.const [])
      (Computable.fst.comp Computable.snd).to₂).of_eq fun w ↦ by
      cases h : unpairStrings w <;> rfl
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_map_le hp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_map_le hf
  refine ⟨c₁, c₂, fun u y ↦ ⟨hc₁ u y, ?_⟩⟩
  simpa using hc₂ (pairStrings u (h u)) y

/-- Conditional complexity equivalence `K(x, g(x) ∣ y) =⁺ K(x ∣ y)` for any computable map
`g : α → β`. -/
theorem prefixComplexityCondOf_pair_map_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) :
    ∃ c₁ c₂ : ℕ, ∀ (x : α) (y : List Bool),
      prefixComplexityCond (pairStrings (encodeWord x) (encodeWord (g x))) y ≤
        prefixComplexityCond (encodeWord x) y + c₁ ∧
      prefixComplexityCond (encodeWord x) y ≤
        prefixComplexityCond (pairStrings (encodeWord x) (encodeWord (g x))) y + c₂ := by
  let h : List Bool → List Bool := fun w ↦
    Option.casesOn (canonicalDecode α (binaryWordEquiv.symm w)) [] fun x ↦ encodeWord (g x)
  have hh : Computable h :=
    Computable.option_casesOn
      ((primrec_canonicalDecode α).to_comp.comp computable_binaryWordEquiv_symm)
      (Computable.const []) ((computable_encodeWord.comp hg).comp Computable.snd).to₂
  obtain ⟨c₁, c₂, hc⟩ := prefixComplexityCond_pairStrings_map_eq hh
  refine ⟨c₁, c₂, fun x y ↦ ?_⟩
  have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x)) = some x := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]; exact canonicalDecode_eq_some_iff.mpr rfl
  simpa [h, hdec] using hc (encodeWord x) y

/-- Orbit list `[x₀, f(x₀), ..., f^n(x₀)]` of length `n + 1`. -/
@[nolint defsWithUnderscore] def orbitList {α : Type*} (f : α → α) (n : ℕ) (x₀ : α) : List α :=
  (List.range (n + 1)).map fun i ↦ (f^[i]) x₀

/-- Definitional unfolding of `orbitList`. -/
lemma orbitList_def {α : Type*} (f : α → α) (n : ℕ) (x₀ : α) :
    orbitList f n x₀ = (List.range (n + 1)).map fun i ↦ (f^[i]) x₀ := by rfl

private lemma orbitList_succ {α : Type*} (f : α → α) (n : ℕ) (x₀ : α) :
    orbitList f (n + 1) x₀ = x₀ :: orbitList f n (f x₀) := by
  simp [orbitList, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Function.iterate_succ_apply]

private lemma orbitList_zero {α : Type*} (f : α → α) (x₀ : α) :
    orbitList f 0 x₀ = [x₀] := by
  simp [orbitList]

/-- For `U = Finset.range n` (all `i < n` unknown) and final observation `y` at step `n`, a
trajectory is dynamically consistent with `f` if and only if it is `orbitList f n x₀` for some
preimage `x₀` satisfying `(f^[n]) x₀ = y`. -/
theorem isDynamicalTrajectory_range_iff {α : Type*} (f : α → α) (n : ℕ) (y : α)
    (traj : List α) :
    IsDynamicalTrajectory f n (Finset.range n) (fun _ ↦ y) traj ↔
      ∃ x₀ : α, (f^[n]) x₀ = y ∧ traj = orbitList f n x₀ := by
  constructor
  · rintro ⟨⟨hlen, hobs⟩, hdyn⟩
    have h0_lt : 0 < traj.length := by omega
    let x₀ : α := traj[0]
    have hget : ∀ i : ℕ, i ≤ n → traj[i]? = some ((f^[i]) x₀) := by
      intro i hi; induction i with
      | zero => rw [List.getElem?_eq_getElem h0_lt]; rfl
      | succ k ih =>
        have hk_lt : k < n := by omega
        rw [hdyn k hk_lt, ih hk_lt.le]; simp [Function.iterate_succ_apply']
    have hfn : (f^[n]) x₀ = y :=
      Option.some.inj ((hget n le_rfl).symm.trans (hobs n le_rfl (by simp)))
    refine ⟨x₀, hfn, List.ext_getElem (by simp [orbitList, hlen]) fun i hi₁ hi₂ ↦ ?_⟩
    have hqi := hget i (by omega)
    rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hqi
    simpa only [orbitList_def, List.getElem_map, List.getElem_range] using hqi
  · rintro ⟨x₀, hfn, rfl⟩
    refine ⟨⟨by simp [orbitList], fun i hi hni ↦ ?_⟩, fun i hi ↦ ?_⟩
    · have hi_eq : i = n := by simp only [Finset.mem_range, not_lt] at hni; omega
      subst hi_eq
      simp only [orbitList_def, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self i),
        Option.map_some, hfn]
    · have hi1 : i + 1 < n + 1 := by omega
      have hi0 : i < n + 1 := by omega
      simp only [orbitList_def, List.getElem?_map, List.getElem?_range hi0,
        List.getElem?_range hi1, Option.map_some, Function.iterate_succ_apply']

private lemma computable_orbitList {α : Type*} [Primcodable α] {f : α → α} (hf : Computable f) :
    Computable (fun p : ℕ × α ↦ orbitList f p.1 p.2) := by
  let step : (ℕ × α) → (ℕ × (α × List α)) → (α × List α) := fun _ q ↦
    (f q.2.1, q.2.2 ++ [f q.2.1])
  have hq : Computable (fun r : (ℕ × α) × (ℕ × (α × List α)) ↦ r.2.2) :=
    Computable.snd.comp (Computable.snd (α := ℕ × α) (β := ℕ × (α × List α)))
  have hstep : Computable₂ step :=
    ((hf.comp (Computable.fst.comp hq)).pair
      (Computable₂.comp Computable.list_concat (Computable.snd.comp hq)
        (hf.comp (Computable.fst.comp hq)))).to₂
  have hrec := Computable.nat_rec Computable.fst
    (Computable.snd.pair
      (Computable.list_cons.comp Computable.snd (Computable.const ([] : List α)))) hstep
  refine (Computable.snd.comp hrec).of_eq fun ⟨n, x₀⟩ ↦ ?_
  suffices ∀ n x₀,
      (Nat.rec (x₀, [x₀]) (fun _ q ↦ (f q.1, q.2 ++ [f q.1])) n) =
        ((f^[n]) x₀, orbitList f n x₀) from congrArg Prod.snd (this n x₀)
  intro m a; induction m with
  | zero => simp [orbitList_zero]
  | succ m ih =>
    dsimp only at ih ⊢; rw [ih]
    exact Prod.ext (Function.iterate_succ_apply' f m a).symm
      (by simp [orbitList, List.range_succ, Function.iterate_succ_apply'])

private def orbitListFromPair {α : Type*} [Primcodable α] (f : α → α)
    (stepCount : List Bool → ℕ) (p : List Bool × List Bool) : List Bool :=
  Option.casesOn (canonicalDecode α (binaryWordEquiv.symm p.1)) [] fun x₀ ↦
    encodeWord (orbitList f (stepCount p.2) x₀)

private lemma computable_orbitListFromPair {α : Type*} [Primcodable α] {f : α → α}
    (hf : Computable f) {stepCount : List Bool → ℕ} (hs : Computable stepCount) :
    Computable (orbitListFromPair (α := α) f stepCount) :=
  Computable.option_casesOn
    ((primrec_canonicalDecode α).to_comp.comp
      (computable_binaryWordEquiv_symm.comp Computable.fst))
    (Computable.const [])
    ((computable_encodeWord.comp ((computable_orbitList hf).comp
      ((hs.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂)

private def orbitHeadWord {α : Type*} [Primcodable α] (w : List Bool) : List Bool :=
  Option.casesOn (canonicalDecode (List α) (binaryWordEquiv.symm w)) [] fun L ↦
    Option.casesOn L.head? [] encodeWord

private lemma computable_orbitHeadWord {α : Type*} [Primcodable α] :
    Computable (orbitHeadWord (α := α)) :=
  Computable.option_casesOn
    ((primrec_canonicalDecode (List α)).to_comp.comp computable_binaryWordEquiv_symm)
    (Computable.const [])
    (Computable.option_casesOn (Primrec.list_head?.to_comp.comp Computable.snd)
      (Computable.const []) (computable_encodeWord.comp Computable.snd).to₂).to₂

private lemma prefixComplexityCond_le_orbitList_of_head {α : Type*} [Primcodable α] (f : α → α) :
    ∃ c₂ : ℕ, ∀ (n : ℕ) (x₀ : α) (aux : List Bool),
      prefixComplexityCond (encodeWord x₀) aux ≤
        prefixComplexityCond (encodeWord (orbitList f n x₀)) aux + c₂ := by
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_map_le (computable_orbitHeadWord (α := α))
  refine ⟨c₂, fun n x₀ aux ↦ ?_⟩
  have hdec : canonicalDecode (List α) (binaryWordEquiv.symm (encodeWord (orbitList f n x₀))) =
      some (orbitList f n x₀) := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
    exact canonicalDecode_eq_some_iff.mpr rfl
  have hhead : (orbitList f n x₀).head? = some x₀ := by
    cases n <;> simp [orbitList_zero, orbitList_succ]
  have hproj_eq : orbitHeadWord (α := α) (encodeWord (orbitList f n x₀)) = encodeWord x₀ := by
    simp [orbitHeadWord, hdec, hhead]
  simpa [hproj_eq] using hc₂ (encodeWord (orbitList f n x₀)) aux

private lemma prefixComplexityCond_orbitList_of_stepCount {α : Type*} [Primcodable α]
    {f : α → α} (hf : Computable f) {stepCount : List Bool → ℕ} (hs : Computable stepCount) :
    ∃ c₁ c₂ : ℕ, ∀ (n : ℕ) (x₀ : α) (aux : List Bool), stepCount aux = n →
      prefixComplexityCond (encodeWord (orbitList f n x₀)) aux ≤
        prefixComplexityCond (encodeWord x₀) aux + c₁ ∧
      prefixComplexityCond (encodeWord x₀) aux ≤
        prefixComplexityCond (encodeWord (orbitList f n x₀)) aux + c₂ := by
  let g := orbitListFromPair (α := α) f stepCount
  have hg := computable_orbitListFromPair hf hs
  have hM : IsPrefixFreeMachine (fun p y ↦ (univPrefixMachine p y).map fun u ↦ g (u, y)) := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    · exact Partrec.map (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
        ((hg.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂)
    · exact isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y p₁ hp₁ p₂ hp₂ hpref
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_le_orbitList_of_head (α := α) f
  refine ⟨c₁, c₂, fun n x₀ aux hcnt ↦ ⟨?_, hc₂ n x₀ aux⟩⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexityCond (encodeWord x₀) aux
  have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x₀)) = some x₀ := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]
    exact canonicalDecode_eq_some_iff.mpr rfl
  have hg_eq : g (encodeWord x₀, aux) = encodeWord (orbitList f n x₀) := by
    simp [g, orbitListFromPair, hdec, hcnt]
  have hmem : encodeWord (orbitList f n x₀) ∈
      (univPrefixMachine p aux).map fun u ↦ g (u, aux) := by
    rw [← hg_eq]; exact Part.mem_map _ hp
  exact (hc₁ p (encodeWord (orbitList f n x₀)) aux hmem).trans (by omega)

/-- Conditional trajectory reduction `K([x₀, ..., f^n(x₀)] ∣ n) =⁺ K(x₀ ∣ n)` for any computable
`f : α → α`. -/
theorem prefixComplexityCond_orbitList_given_nat_eq {α : Type*} [Primcodable α]
    {f : α → α} (hf : Computable f) :
    ∃ c₁ c₂ : ℕ, ∀ (n : ℕ) (x₀ : α),
      prefixComplexityCond (encodeWord (orbitList f n x₀)) (natAsString n) ≤
        prefixComplexityCond (encodeWord x₀) (natAsString n) + c₁ ∧
      prefixComplexityCond (encodeWord x₀) (natAsString n) ≤
        prefixComplexityCond (encodeWord (orbitList f n x₀)) (natAsString n) + c₂ := by
  obtain ⟨c₁, c₂, h⟩ := prefixComplexityCond_orbitList_of_stepCount hf Primrec.list_length.to_comp
  exact ⟨c₁, c₂, fun n x₀ ↦ h n x₀ (natAsString n) (by simp)⟩

/-- Conditional trajectory reduction `K([x₀, ..., f^n(x₀)] ∣ w, n) =⁺ K(x₀ ∣ w, n)` uniformly
for any auxiliary word `w` (in particular `w = encodeWord y`), `n : ℕ`, and `x₀ : α`. -/
theorem prefixComplexityCond_orbitList_given_pair_nat_eq {α : Type*} [Primcodable α]
    {f : α → α} (hf : Computable f) :
    ∃ c₁ c₂ : ℕ, ∀ (w : List Bool) (n : ℕ) (x₀ : α),
      let aux := pairStrings w (natAsString n)
      prefixComplexityCond (encodeWord (orbitList f n x₀)) aux ≤
        prefixComplexityCond (encodeWord x₀) aux + c₁ ∧
      prefixComplexityCond (encodeWord x₀) aux ≤
        prefixComplexityCond (encodeWord (orbitList f n x₀)) aux + c₂ := by
  let stepCount : List Bool → ℕ := fun aux ↦ (unpairStrings aux).elim 0 (fun q ↦ q.2.length)
  have hstepCount : Computable stepCount :=
    (Computable.option_casesOn primrec_unpairStrings.to_comp (Computable.const 0)
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd)).to₂).of_eq
      fun aux ↦ by cases h : unpairStrings aux <;> simp [stepCount, h]
  obtain ⟨c₁, c₂, h⟩ := prefixComplexityCond_orbitList_of_stepCount hf hstepCount
  exact ⟨c₁, c₂, fun w n x₀ ↦ h n x₀ (pairStrings w (natAsString n)) (by simp [stepCount])⟩

private lemma minDynamicalTrajectoryComplexityCond_range_eq_sInf_of {α : Type*} [Primcodable α]
    (f : α → α) (n : ℕ) (y : α) (aux : List Bool) (hreach : ∃ x₀ : α, (f^[n]) x₀ = y)
    {c₁ c₂ : ℕ}
    (h1 : ∀ x₀ : α, prefixComplexityCond (encodeWord (orbitList f n x₀)) aux ≤
      prefixComplexityCond (encodeWord x₀) aux + c₁)
    (h2 : ∀ x₀ : α, prefixComplexityCond (encodeWord x₀) aux ≤
      prefixComplexityCond (encodeWord (orbitList f n x₀)) aux + c₂) :
    minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux ≤
      sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
        prefixComplexityCond (encodeWord x₀) aux = k} + c₁ ∧
    sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
        prefixComplexityCond (encodeWord x₀) aux = k} ≤
      minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux + c₂ := by
  let S_traj : Set ℕ := {k : ℕ | ∃ traj : List α,
    IsDynamicalTrajectory f n (Finset.range n) (fun _ ↦ y) traj ∧
    prefixComplexityCond (encodeWord traj) aux = k}
  let S_init : Set ℕ := {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
    prefixComplexityCond (encodeWord x₀) aux = k}
  obtain ⟨x₀_wit, hx₀_wit⟩ := hreach
  have hne_init : S_init.Nonempty := ⟨_, x₀_wit, hx₀_wit, rfl⟩
  have hne_traj : S_traj.Nonempty :=
    ⟨_, orbitList f n x₀_wit,
      (isDynamicalTrajectory_range_iff f n y _).mpr ⟨x₀_wit, hx₀_wit, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := Nat.sInf_mem hne_init
    have hdyn : IsDynamicalTrajectory f n (Finset.range n) (fun _ ↦ y) (orbitList f n x₀) :=
      (isDynamicalTrajectory_range_iff f n y _).mpr ⟨x₀, hx₀, rfl⟩
    have hle : minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux ≤
        prefixComplexityCond (encodeWord (orbitList f n x₀)) aux := Nat.sInf_le ⟨_, hdyn, rfl⟩
    have h1x := h1 x₀
    dsimp only [S_init] at hmin
    omega
  · obtain ⟨traj, htraj, hmin⟩ := Nat.sInf_mem hne_traj
    obtain ⟨x₀, hx₀, rfl⟩ := (isDynamicalTrajectory_range_iff f n y traj).mp htraj
    have hle : sInf S_init ≤ prefixComplexityCond (encodeWord x₀) aux := Nat.sInf_le ⟨x₀, hx₀, rfl⟩
    have h2x := h2 x₀
    dsimp only [S_traj, S_init] at hmin hle
    have htraj_eq : minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux =
        sInf {k : ℕ | ∃ traj : List α,
          IsDynamicalTrajectory f n (Finset.range n) (fun _ ↦ y) traj ∧
          prefixComplexityCond (encodeWord traj) aux = k} := rfl
    omega

/-- **Section IV.F, Eqs. (19)–(20) (`main_PhysD_revision.tex:455-464`)**: combined
dynamically-constrained `sInf` trajectory complexity reduction. For any computable `f : α → α`,
`n : ℕ`, and reachable `y : α`, minimizing `K(traj ∣ y, n)` over all trajectories consistent with
`traj[n] = y` and `x_{i + 1} = f(x_i)` equals minimizing `K(x₀ ∣ y, n)` over all `n`-step
preimages `x₀` of `y`, uniformly up to `O(1)`. -/
theorem minDynamicalTrajectoryComplexityCond_range_eq_sInf {α : Type*} [Primcodable α]
    {f : α → α} (hf : Computable f) :
    ∃ c₁ c₂ : ℕ, ∀ (n : ℕ) (y : α), (∃ x₀ : α, (f^[n]) x₀ = y) →
      let aux := pairStrings (encodeWord y) (natAsString n)
      minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux ≤
        sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
          prefixComplexityCond (encodeWord x₀) aux = k} + c₁ ∧
      sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
          prefixComplexityCond (encodeWord x₀) aux = k} ≤
        minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) aux + c₂ := by
  obtain ⟨c₁, c₂, hred⟩ := prefixComplexityCond_orbitList_given_pair_nat_eq hf
  exact ⟨c₁, c₂, fun n y hreach ↦ minDynamicalTrajectoryComplexityCond_range_eq_sInf_of f n y
    (pairStrings (encodeWord y) (natAsString n)) hreach
    (fun x₀ ↦ (hred (encodeWord y) n x₀).1) (fun x₀ ↦ (hred (encodeWord y) n x₀).2)⟩

/-- **Section IV.F, Eqs. (19)–(20) (`main_PhysD_revision.tex:455-464`)** (fixed `g = f^[n]`):
for any fixed `n : ℕ` and reachable `y`, conditioning directly on `encodeWord y` yields
`minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) (encodeWord y) =⁺`
`sInf {k | ∃ x₀, (f^[n]) x₀ = y ∧ prefixComplexityCond (encodeWord x₀) (encodeWord y) = k}`. -/
theorem minDynamicalTrajectoryComplexityCond_range_given_target_eq_sInf
    {α : Type*} [Primcodable α] {f : α → α} (hf : Computable f) (n : ℕ) :
    ∃ c₁ c₂ : ℕ, ∀ y : α, (∃ x₀ : α, (f^[n]) x₀ = y) →
      minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y) (encodeWord y) ≤
        sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
          prefixComplexityCond (encodeWord x₀) (encodeWord y) = k} + c₁ ∧
      sInf {k : ℕ | ∃ x₀ : α, (f^[n]) x₀ = y ∧
          prefixComplexityCond (encodeWord x₀) (encodeWord y) = k} ≤
        minDynamicalTrajectoryComplexityCond f n (Finset.range n) (fun _ ↦ y)
          (encodeWord y) + c₂ := by
  have horb : Computable (fun x₀ : α ↦ orbitList f n x₀) :=
    (computable_orbitList hf).comp ((Computable.const n).pair Computable.id)
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCondOf_map_le horb
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_le_orbitList_of_head (α := α) f
  exact ⟨c₁, c₂, fun y hreach ↦ minDynamicalTrajectoryComplexityCond_range_eq_sInf_of f n y
    (encodeWord y) hreach (fun x₀ ↦ hc₁ x₀ (encodeWord y)) (fun x₀ ↦ hc₂ n x₀ (encodeWord y))⟩

/-- Unconditional trajectory complexity bound `K([x₀, ..., f^n(x₀)]) ≤ K(x₀) + K(n) + C` for any
computable `f : α → α`. -/
theorem prefixComplexityOf_orbitList_le {α : Type*} [Primcodable α]
    {f : α → α} (hf : Computable f) :
    ∃ C : ℕ, ∀ (n : ℕ) (x₀ : α),
      prefixComplexityOf (orbitList f n x₀) ≤
        prefixComplexityOf x₀ + prefixComplexityNat n + C := by
  let g := orbitListFromPair (α := α) f List.length
  have hg := computable_orbitListFromPair hf Primrec.list_length.to_comp
  let h : List Bool → List Bool := fun w ↦ Option.casesOn (unpairStrings w) [] fun p ↦ g p
  have hh : Computable h :=
    Computable.option_casesOn primrec_unpairStrings.to_comp (Computable.const [])
      (hg.comp Computable.snd).to₂
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hh
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_pairStrings_le
  refine ⟨c₁ + c₂, fun n x₀ ↦ ?_⟩
  have hdec : canonicalDecode α (binaryWordEquiv.symm (encodeWord x₀)) = some x₀ := by
    rw [encodeWord_def, binaryWordEquiv.symm_apply_apply]; exact canonicalDecode_eq_some_iff.mpr rfl
  have hh_eq : h (pairStrings (encodeWord x₀) (natAsString n)) = encodeWord (orbitList f n x₀) := by
    simp [h, g, orbitListFromPair, hdec]
  have h1 := hc₁ (pairStrings (encodeWord x₀) (natAsString n)); rw [hh_eq] at h1
  have h2 := hc₂ (encodeWord x₀) (natAsString n)
  rw [prefixComplexityOf_def, prefixComplexityOf_def, prefixComplexityNat_def,
    ← encodeWord_def, ← encodeWord_def]
  omega

/-- Algorithmic posterior weight `2 ^ (-K(x ∣ y))`. -/
@[nolint defsWithUnderscore] noncomputable def algoPosteriorWeight (x y : List Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ prefixComplexityCond x y

/-- Definitional unfolding of `algoPosteriorWeight`. -/
lemma algoPosteriorWeight_def (x y : List Bool) :
    algoPosteriorWeight x y = (2 : ℝ)⁻¹ ^ prefixComplexityCond x y := by rfl

/-- `algoPosteriorWeight x y` is always strictly positive. -/
lemma algoPosteriorWeight_pos (x y : List Bool) : 0 < algoPosteriorWeight x y := by
  rw [algoPosteriorWeight_def]; positivity

/-- `algoPosteriorWeight x y` is at most `1`. -/
lemma algoPosteriorWeight_le_one (x y : List Bool) : algoPosteriorWeight x y ≤ 1 := by
  rw [algoPosteriorWeight_def]; exact pow_le_one₀ (by positivity) (by norm_num)

/-- Kraft sub-probability inequality for `algoPosteriorWeight` over any finite candidate set `C`
under an encoding `ι` injective on `C`. -/
theorem sum_algoPosteriorWeight_le_one {α : Type*} (C : Finset α) (ι : α → List Bool)
    (hι : Set.InjOn ι (C : Set α)) (y : List Bool) :
    ∑ x ∈ C, algoPosteriorWeight (ι x) y ≤ 1 := by
  classical
  rw [← Finset.sum_image (f := fun w ↦ algoPosteriorWeight w y) hι]
  exact ((summable_two_inv_pow_prefixComplexityCond y).sum_le_tsum (C.image ι)
    fun w _ ↦ (algoPosteriorWeight_pos w y).le).trans
      (tsum_real_two_inv_pow_prefixComplexityCond_le_one y)

/-- Order-reversal equivalence: `algoPosteriorWeight` increases as `prefixComplexityCond`
decreases. -/
theorem algoPosteriorWeight_le_iff {x₁ x₂ y : List Bool} :
    algoPosteriorWeight x₂ y ≤ algoPosteriorWeight x₁ y ↔
      prefixComplexityCond x₁ y ≤ prefixComplexityCond x₂ y := by
  rw [algoPosteriorWeight_def, algoPosteriorWeight_def]
  exact pow_le_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)

/-- Exact relation between the normalized density code length induced by `algoPosteriorWeight` and
conditional prefix complexity `K(ι x ∣ y)`. -/
theorem densityCodeLength_algoPosteriorWeight_eq {α : Type*} {C : Finset α} (ι : α → List Bool)
    (y : List Bool) {x : α} (hx : x ∈ C) :
    densityCodeLength C (fun z ↦ algoPosteriorWeight (ι z) y) x =
      Real.logb 2 (∑ z ∈ C, algoPosteriorWeight (ι z) y) +
        (prefixComplexityCond (ι x) y : ℝ) := by
  let ρ : α → ℝ := fun z ↦ algoPosteriorWeight (ι z) y
  have hZ_pos : 0 < ∑ z ∈ C, ρ z :=
    Finset.sum_pos (fun z _ ↦ algoPosteriorWeight_pos (ι z) y) ⟨x, hx⟩
  rw [densityCodeLength_def, densityPosterior_of_mem ρ hx, inv_div, div_eq_mul_inv,
    show (ρ x)⁻¹ = (2 : ℝ) ^ prefixComplexityCond (ι x) y by
      simp [ρ, algoPosteriorWeight_def, inv_pow, inv_inv],
    Real.logb_mul hZ_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- Variational equivalence on `C`: minimizing `prefixComplexityCond (ι ·) y` is equivalent to
maximizing `algoPosteriorWeight (ι ·) y`, minimizing `densityCodeLength`, and maximizing
`densityPosterior`. -/
theorem algoPosteriorWeight_minimizer_iff {α : Type*} {C : Finset α} (ι : α → List Bool)
    (y : List Bool) {x : α} (hx : x ∈ C) :
    (∀ z ∈ C, prefixComplexityCond (ι x) y ≤ prefixComplexityCond (ι z) y) ↔
      (∀ z ∈ C, algoPosteriorWeight (ι z) y ≤ algoPosteriorWeight (ι x) y) ∧
      (∀ z ∈ C,
        densityCodeLength C (fun w ↦ algoPosteriorWeight (ι w) y) x ≤
          densityCodeLength C (fun w ↦ algoPosteriorWeight (ι w) y) z) ∧
      (∀ z ∈ C,
        densityPosterior C (fun w ↦ algoPosteriorWeight (ι w) y) z ≤
          densityPosterior C (fun w ↦ algoPosteriorWeight (ι w) y) x) := by
  let ρ : α → ℝ := fun w ↦ algoPosteriorWeight (ι w) y
  have hZ_pos : 0 < ∑ w ∈ C, ρ w :=
    Finset.sum_pos (fun w _ ↦ algoPosteriorWeight_pos (ι w) y) ⟨x, hx⟩
  constructor
  · intro hmin
    refine ⟨fun z hz ↦ algoPosteriorWeight_le_iff.mpr (hmin z hz), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [densityCodeLength_algoPosteriorWeight_eq ι y hx,
        densityCodeLength_algoPosteriorWeight_eq ι y hz]
      exact add_le_add_right (by exact_mod_cast hmin z hz) _
    · rw [densityPosterior_of_mem ρ hz, densityPosterior_of_mem ρ hx]
      exact div_le_div_of_nonneg_right (algoPosteriorWeight_le_iff.mpr (hmin z hz)) hZ_pos.le
  · rintro ⟨hmax, _⟩ z hz; exact algoPosteriorWeight_le_iff.mp (hmax z hz)

end AlgorithmicProbability

end Papers.arxiv_2507_04780
