module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18236.Reliability

import PaperLib.InformationTheory.Renyi.DataProcessing
import Papers.arxiv_2501_18236.ChannelResolvability

/-!
# Distinguishing and Semantic Security Achievability for RIS-Assisted Wiretap Channels

This module combines the multi-eavesdropper channel-resolvability concentration bounds and the
joint-typicality decoding reliability bounds to establish distinguishing and semantic security
achievability for RIS-assisted wiretap channels in `arXiv:2501.18236v1` under standard Lean
axioms, together with operational achievable secrecy rate corollaries and a non-vacuity witness.

## Source correspondence

In `arXiv:2501.18236v1`:
- `sections/2-Semantic_Security.tex:27-33, 74-81` (Eqs. (1)–(2) and Definition 5):
  `secrecyMsgCount`, `secrecyRandCount`, `exp_le_secrecyMsgCount`,
  `secrecyMsgCount_le_two_mul_exp`, `le_infoRate_secrecyMsgCount`,
  `ris_exists_simultaneous_secure_code_sequence`, and `ris_isAchievableSecrecyRate`.
- `sections/4-Main_Results.tex:311-319` (Subsection 4.2.3 union-bound failure probability):
  `double_exp_sum_add_exp_eventually_le`.
- `sections/4-Main_Results.tex:55-71, 302-319` (Theorem 4.2 and semantic-security advantage bound):
  `ris_distinguishing_and_semantic_achievability`.
- Intended-domain joint non-vacuity instantiation on a two-stream, two-eavesdropper binary
  `RISWiretapChannel`: `exists_nondegenerate_ris_secrecy_achievability`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_18236

/-! ### Exponential code-size sequences

Source correspondence: `sections/2-Semantic_Security.tex:27-33` and
`sections/4-Main_Results.tex:192-194, 263-268`. -/

/-- Message-set cardinality sequence $\lceil \exp(n R_s) \rceil$ associated with target secrecy
rate $R_s$ at blocklength $n$. -/
noncomputable def secrecyMsgCount (R_s : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((n : ℝ) * R_s))

/-- Unapplied definitional unfolding of `secrecyMsgCount`. -/
theorem secrecyMsgCount_def (R_s : ℝ) :
    secrecyMsgCount R_s = fun n : ℕ ↦ Nat.ceil (Real.exp ((n : ℝ) * R_s)) := by rfl

/-- Pointwise evaluation of `secrecyMsgCount`. -/
@[simp, grind =]
theorem secrecyMsgCount_apply (R_s : ℝ) (n : ℕ) :
    secrecyMsgCount R_s n = Nat.ceil (Real.exp ((n : ℝ) * R_s)) := by rfl

/-- Positivity of `secrecyMsgCount R_s n` for all rates $R_s \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem secrecyMsgCount_pos (R_s : ℝ) (n : ℕ) : 0 < secrecyMsgCount R_s n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

/-- `secrecyMsgCount R_s n` is unconditionally nonzero. -/
instance instNeZeroSecrecyMsgCount (R_s : ℝ) (n : ℕ) : NeZero (secrecyMsgCount R_s n) :=
  ⟨(secrecyMsgCount_pos R_s n).ne'⟩

/-- Lower bound $\exp(n R_s) \le \mathrm{secrecyMsgCount}(R_s, n)$. -/
theorem exp_le_secrecyMsgCount (R_s : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * R_s) ≤ (secrecyMsgCount R_s n : ℝ) :=
  Nat.le_ceil _

/-- Upper bound $\mathrm{secrecyMsgCount}(R_s, n) \le 2 \exp(n R_s)$ for nonnegative $R_s$. -/
theorem secrecyMsgCount_le_two_mul_exp {R_s : ℝ} (hRs : 0 ≤ R_s) (n : ℕ) :
    (secrecyMsgCount R_s n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R_s) :=
  (nat_ceil_exp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) hRs)).2

/-- For positive blocklength $n$, the information rate of `secrecyMsgCount R_s n` is at least
$R_s$. -/
theorem le_infoRate_secrecyMsgCount (R_s : ℝ) {n : ℕ} (hn : 0 < n) :
    R_s ≤ infoRate n (secrecyMsgCount R_s n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : (n : ℝ) * R_s ≤ Real.log (secrecyMsgCount R_s n : ℝ) := by
    have hle := Real.log_le_log (Real.exp_pos _) (exp_le_secrecyMsgCount R_s n)
    rwa [Real.log_exp] at hle
  rw [infoRate_def, le_div_iff₀ hn_pos]
  linarith

/-- Local-randomness cardinality sequence $\lceil \exp(n R_1) \rceil$ associated with randomness
rate $R_1$ at blocklength $n$. -/
noncomputable def secrecyRandCount (R₁ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((n : ℝ) * R₁))

/-- Unapplied definitional unfolding of `secrecyRandCount`. -/
theorem secrecyRandCount_def (R₁ : ℝ) :
    secrecyRandCount R₁ = fun n : ℕ ↦ Nat.ceil (Real.exp ((n : ℝ) * R₁)) := by rfl

/-- Pointwise evaluation of `secrecyRandCount`. -/
@[simp, grind =]
theorem secrecyRandCount_apply (R₁ : ℝ) (n : ℕ) :
    secrecyRandCount R₁ n = Nat.ceil (Real.exp ((n : ℝ) * R₁)) := by rfl

/-- Positivity of `secrecyRandCount R₁ n` for all rates $R_1 \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem secrecyRandCount_pos (R₁ : ℝ) (n : ℕ) : 0 < secrecyRandCount R₁ n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

/-- `secrecyRandCount R₁ n` is unconditionally nonzero. -/
instance instNeZeroSecrecyRandCount (R₁ : ℝ) (n : ℕ) : NeZero (secrecyRandCount R₁ n) :=
  ⟨(secrecyRandCount_pos R₁ n).ne'⟩

/-- Lower bound $\exp(n R_1) \le \mathrm{secrecyRandCount}(R_1, n)$. -/
theorem exp_le_secrecyRandCount (R₁ : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * R₁) ≤ (secrecyRandCount R₁ n : ℝ) :=
  Nat.le_ceil _

/-- Upper bound $\mathrm{secrecyRandCount}(R_1, n) \le 2 \exp(n R_1)$ for nonnegative $R_1$. -/
theorem secrecyRandCount_le_two_mul_exp {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (n : ℕ) :
    (secrecyRandCount R₁ n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R₁) :=
  (nat_ceil_exp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) hR₁)).2

/-- For positive blocklength $n$, the randomness rate of `secrecyRandCount R₁ n` is at least
$R_1$. -/
theorem le_randomnessRate_secrecyRandCount (R₁ : ℝ) {n : ℕ} (hn : 0 < n) :
    R₁ ≤ randomnessRate n (secrecyRandCount R₁ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : (n : ℝ) * R₁ ≤ Real.log (secrecyRandCount R₁ n : ℝ) := by
    have hle := Real.log_le_log (Real.exp_pos _) (exp_le_secrecyRandCount R₁ n)
    rwa [Real.log_exp] at hle
  rw [randomnessRate_def, le_div_iff₀ hn_pos]
  linarith

/-! ### Asymptotic union-bound failure probability

Source correspondence: `sections/4-Main_Results.tex:311-319`. -/

private lemma quarter_sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 4 ≤ Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
  have h2 : y ^ 2 / 4 ≤ (y / 2 + 1) ^ 2 := by nlinarith
  refine h2.trans ?_
  calc (y / 2 + 1) ^ 2
      ≤ Real.exp (y / 2) ^ 2 := sq_le_sq' (by linarith) h1
    _ = Real.exp y := by rw [sq, ← Real.exp_add, add_halves]

/-- Double-exponential eavesdropper tail sums plus single-exponential reliability tail are
eventually dominated by $\exp(-n \lambda_1) < 1$ whenever
$0 < \lambda_1 < \min(\gamma_2, \min_j \zeta_{j,2})$. -/
theorem double_exp_sum_add_exp_eventually_le {d : ℕ} [NeZero d] {ζ₂ : Fin d → ℝ}
    (hζ₂ : ∀ j : Fin d, 0 < ζ₂ j) (R_s : ℝ) {γ₂ lam₁ : ℝ}
    (hlam₁_pos : 0 < lam₁)
    (hlam₁_lt : lam₁ < min γ₂ (Finset.univ.inf' Finset.univ_nonempty ζ₂)) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁,
      (∑ j : Fin d, 2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j))) +
          Real.exp (-(n : ℝ) * γ₂) ≤
        Real.exp (-(n : ℝ) * lam₁) ∧
      Real.exp (-(n : ℝ) * lam₁) < 1 := by
  let ζ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ζ₂
  have hζ_min_pos : 0 < ζ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hζ₂ j
  have hlam₁_γ₂ : lam₁ < γ₂ := hlam₁_lt.trans_le (min_le_left _ _)
  have h4d_pos : 0 < 4 * (d : ℝ) := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  let A : ℝ := max 1 (|R_s + lam₁| + Real.log (4 * (d : ℝ)))
  let N_rel : ℕ := Nat.ceil (Real.log 2 / (γ₂ - lam₁))
  let N_sec : ℕ := max 1 (Nat.ceil (4 * A / ζ_min ^ 2))
  refine ⟨max N_rel N_sec, fun n hn ↦ ?_⟩
  have hn_rel : N_rel ≤ n := (le_max_left _ _).trans hn
  have hn_sec : N_sec ≤ n := (le_max_right _ _).trans hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hn_sec
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := zero_le_one.trans hn_one
  have hterm_rel : Real.exp (-(n : ℝ) * γ₂) ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * lam₁) := by
    have hle : Real.log 2 / (γ₂ - lam₁) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_rel)
    rw [div_le_iff₀ (sub_pos.mpr hlam₁_γ₂)] at hle
    have h2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) * (γ₂ - lam₁)) :=
      (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr hle)
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(n : ℝ) * γ₂)).le
    rw [← Real.exp_add, show (n : ℝ) * (γ₂ - lam₁) + -(n : ℝ) * γ₂ = -(n : ℝ) * lam₁ by ring]
      at hmul
    linarith
  have hterm_sec :
      (∑ j : Fin d, 2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j))) ≤
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * lam₁) := by
    have hj_le : ∀ j : Fin d,
        2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) ≤
          2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ_min)) := fun j ↦ by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr ?_)))
        (by positivity)
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le ζ₂ (Finset.mem_univ j)) hn_nn
    have hsum_le :
        (∑ j : Fin d, 2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j))) ≤
          (d : ℝ) * (2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ_min))) := by
      refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_quad : 4 * A / ζ_min ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn_sec)
    rw [div_le_iff₀ (sq_pos_of_pos hζ_min_pos)] at hn_quad
    have hlin_le_A : Real.log (4 * (d : ℝ)) + (n : ℝ) * (R_s + lam₁) ≤ (n : ℝ) * A := by
      have hA_ge : |R_s + lam₁| + Real.log (4 * (d : ℝ)) ≤ A := le_max_right _ _
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ)) := Real.log_nonneg (by linarith)
      have habs : R_s + lam₁ ≤ |R_s + lam₁| := le_abs_self _
      nlinarith
    have hquad_le_exp : (n : ℝ) * A ≤ Real.exp ((n : ℝ) * ζ_min) := by
      have hq := quarter_sq_le_exp (mul_nonneg hn_nn hζ_min_pos.le)
      rw [show ((n : ℝ) * ζ_min) ^ 2 / 4 = (n : ℝ) * ((n : ℝ) * ζ_min ^ 2) / 4 by ring] at hq
      have hn_mul := mul_le_mul_of_nonneg_left hn_quad hn_nn
      linarith
    have hexp_bound :
        Real.exp (Real.log (4 * (d : ℝ)) + (n : ℝ) * R_s - Real.exp ((n : ℝ) * ζ_min)) ≤
          Real.exp (-(n : ℝ) * lam₁) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrewrite :
        4 * (d : ℝ) * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ_min)) =
          Real.exp (Real.log (4 * (d : ℝ)) + (n : ℝ) * R_s - Real.exp ((n : ℝ) * ζ_min)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h4d_pos]
    linarith
  exact ⟨by linarith, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-! ### Distinguishing and semantic security achievability

Source correspondence: `sections/4-Main_Results.tex:55-71, 302-319` and
`sections/2-Semantic_Security.tex:74-81`. -/

private lemma measureReal_union_le_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A B : Set Ω) : μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  simp only [measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩)
    (measure_union_le A B)).trans_eq ?_
  exact ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have h := measureReal_union_le_add μ (A a) (⋃ i ∈ t, A i)
    linarith

private lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) :
    μ.real (⋃ i : ι, A i) ≤ ∑ i : ι, μ.real (A i) := by
  rw [show (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i by simp]
  exact measureReal_biUnion_finset_le μ Finset.univ A

/-- Distinguishing and semantic security achievability over random wiretap codebooks for an
`RISWiretapChannel`: under finite positive-parameter information-density MGFs for Bob and all $d$
eavesdroppers and $0 \le R_s < I(X; Y) - \max_j I(X; Z_j)$, random codebooks with joint-typicality
decoding simultaneously achieve exponential channel resolvability, distinguishing security,
semantic security, and decoding reliability with probability at least $1 - \exp(-n \lambda_1)$. -/
theorem ris_distinguishing_and_semantic_achievability
    {Θ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {d : ℕ} [NeZero d] {Z : Fin d → Type*} [∀ j, MeasurableSpace (Z j)]
    [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X]
    {R_s : ℝ}
    (hMGF_Bob : HasFiniteInfoDensityMGF Q_X (T.bobKernel θ))
    (hMGF_Eve : ∀ j : Fin d, HasFiniteInfoDensityMGF Q_X (T.eveKernel θ j))
    (hRs_nonneg : 0 ≤ R_s)
    (hRs_lt : R_s < (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal -
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal)) :
    ∃ (ξ : Fin d → ℝ) (lam₁ lam₂ R₁ ε : ℝ) (N₀ : ℕ),
      (∀ j : Fin d, 0 < ξ j) ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < R₁ ∧ 0 < ε ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n →
        let L := secrecyMsgCount R_s n
        let L₁ := secrecyRandCount R₁ n
        let codeOf := fun C : Fin L × Fin L₁ → Fin n → X × X ↦
          jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc C)
        let goodEvent : Set (Fin L × Fin L₁ → Fin n → X × X) :=
          {C | (∀ (j : Fin d) (m : Fin L),
              probTvDist (risEveCondOutput T θ j (codeOf C).encode (unifFinMeasure L₁) m)
                (blockMeasure (T.eveMarginal θ j Q_X) n) ≤ Real.exp (-(n : ℝ) * ξ j)) ∧
            avgDecodingError (T.bobKernel θ) (codeOf C) ≤ Real.exp (-(n : ℝ) * lam₂) ∧
            pairDecodingError (T.bobKernel θ) (codeOf C).encode
              (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codeOf C).encode) ≤
                Real.exp (-(n : ℝ) * lam₂)}
        R_s ≤ infoRate n L ∧
          MeasurableSet goodEvent ∧
          1 - Real.exp (-(n : ℝ) * lam₁) ≤
            (randomCodebookMeasure Q_X n L L₁).real goodEvent ∧
          ∀ C ∈ goodEvent, ∀ j : Fin d,
            distinguishingAdvantage (T.eveKernel θ j) (codeOf C).encode (unifFinMeasure L₁) ≤
              2 * Real.exp (-(n : ℝ) * ξ j) ∧
            semanticAdvantage (T.eveKernel θ j) (codeOf C).encode (unifFinMeasure L₁) ≤
              2 * Real.exp (-(n : ℝ) * ξ j) := by
  let I_Bob : ℝ := (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal
  let I_Eve : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal)
  have hI_Eve_nn : 0 ≤ I_Eve :=
    ENNReal.toReal_nonneg.trans
      (Finset.le_sup' (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal)
        (Finset.mem_univ (0 : Fin d)))
  let R₁ : ℝ := (I_Eve + (I_Bob - R_s)) / 2
  have hR₁_gt : I_Eve < R₁ := by dsimp [R₁, I_Bob, I_Eve] at *; linarith
  have hR₁_lt : R₁ < I_Bob - R_s := by dsimp [R₁, I_Bob, I_Eve] at *; linarith
  have hR₁_pos : 0 < R₁ := hI_Eve_nn.trans_lt hR₁_gt
  obtain ⟨ξ, ζ₂, N_res, hξ_pos, hζ₂_pos, hres_tail⟩ :=
    ris_tv_double_exp_tail T θ Q_X hMGF_Eve hR₁_gt
  obtain ⟨ε, lam₂, γ₂, N_rel, hε_pos, hlam₂_pos, hγ₂_pos, hrel_tail⟩ :=
    ris_avgDecodingError_markov_tail T θ hMGF_Bob hR₁_lt
  let μ_min : ℝ := min γ₂ (Finset.univ.inf' Finset.univ_nonempty ζ₂)
  have hμ_min_pos : 0 < μ_min :=
    lt_min hγ₂_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hζ₂_pos j)
  let lam₁ : ℝ := μ_min / 2
  have hlam₁_pos : 0 < lam₁ := half_pos hμ_min_pos
  have hlam₁_lt : lam₁ < μ_min := half_lt_self hμ_min_pos
  obtain ⟨N_dom, hdom⟩ :=
    double_exp_sum_add_exp_eventually_le hζ₂_pos R_s hlam₁_pos hlam₁_lt
  refine ⟨ξ, lam₁, lam₂, R₁, ε, max 1 (max N_res (max N_rel N_dom)),
    hξ_pos, hlam₁_pos, hlam₂_pos, hR₁_pos, hε_pos, ?_⟩
  intro n hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hn)
  have hn_res : N_res ≤ n := ((le_max_left N_res _).trans (le_max_right 1 _)).trans hn
  have hn_rel : N_rel ≤ n :=
    ((le_max_left N_rel N_dom).trans ((le_max_right N_res _).trans (le_max_right 1 _))).trans hn
  have hn_dom : N_dom ≤ n :=
    ((le_max_right N_rel N_dom).trans ((le_max_right N_res _).trans (le_max_right 1 _))).trans hn
  let L := secrecyMsgCount R_s n
  let L₁ := secrecyRandCount R₁ n
  let codeOf := fun C : Fin L × Fin L₁ → Fin n → X × X ↦
    jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc C)
  let goodEvent : Set (Fin L × Fin L₁ → Fin n → X × X) :=
    {C | (∀ (j : Fin d) (m : Fin L),
        probTvDist (risEveCondOutput T θ j (codeOf C).encode (unifFinMeasure L₁) m)
          (blockMeasure (T.eveMarginal θ j Q_X) n) ≤ Real.exp (-(n : ℝ) * ξ j)) ∧
      avgDecodingError (T.bobKernel θ) (codeOf C) ≤ Real.exp (-(n : ℝ) * lam₂) ∧
      pairDecodingError (T.bobKernel θ) (codeOf C).encode
        (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codeOf C).encode) ≤
          Real.exp (-(n : ℝ) * lam₂)}
  have hrate : R_s ≤ infoRate n L := le_infoRate_secrecyMsgCount R_s hn_pos
  have hgood_eq : goodEvent =
      (⋂ (j : Fin d) (m : Fin L),
        {C | resolvabilityTV (T.eveKernel θ j) Q_X m C ≤ Real.exp (-(n : ℝ) * ξ j)}) ∩
      ({C | avgDecodingError (T.bobKernel θ) (codeOf C) ≤ Real.exp (-(n : ℝ) * lam₂)} ∩
       {C | pairDecodingError (T.bobKernel θ) (codebookEnc C)
          (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codebookEnc C)) ≤
            Real.exp (-(n : ℝ) * lam₂)}) := by
    ext C
    simp only [goodEvent, codeOf, jointTypicalWiretapCode_encode,
      probTvDist_risEveCondOutput_eq_resolvabilityTV, mem_inter_iff, mem_iInter,
      Set.mem_ofPred_eq]
  have hmeas_good : MeasurableSet goodEvent := by
    rw [hgood_eq]
    refine (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun m ↦ ?_).inter
      ((measurableSet_le (measurable_avgDecodingError_jointTypical (T.bobKernel θ) Q_X n ε)
          measurable_const).inter
        (measurableSet_le (measurable_pairDecodingError_jointTypical (T.bobKernel θ) Q_X n ε)
          measurable_const))
    exact measurableSet_le (measurable_resolvabilityTV (T.eveKernel θ j) Q_X m) measurable_const
  let P_C := randomCodebookMeasure Q_X n L L₁
  have hcompl_prob : P_C.real goodEventᶜ ≤ Real.exp (-(n : ℝ) * lam₁) := by
    let badTV : Fin d → Fin L → Set (Fin L × Fin L₁ → Fin n → X × X) := fun j m ↦
      {C | Real.exp (-(n : ℝ) * ξ j) ≤
        probTvDist (risEveCondOutput T θ j (codebookEnc C) (unifFinMeasure L₁) m)
          (blockMeasure (T.eveMarginal θ j Q_X) n)}
    let badPair : Set (Fin L × Fin L₁ → Fin n → X × X) :=
      {C | Real.exp (-(n : ℝ) * lam₂) ≤ pairDecodingError (T.bobKernel θ) (codebookEnc C)
        (jointTypicalPairDecoder (T.bobKernel θ) Q_X n ε (codebookEnc C))}
    have hsub : goodEventᶜ ⊆ (⋃ j : Fin d, ⋃ m : Fin L, badTV j m) ∪ badPair := by
      intro C hC
      by_contra hnot
      simp only [mem_union, mem_iUnion, badTV, badPair, Set.mem_ofPred_eq, not_or, not_exists,
        not_le] at hnot
      apply hC
      refine ⟨fun j m ↦ ?_, ?_, ?_⟩
      · simpa only [codeOf, jointTypicalWiretapCode_encode] using (hnot.1 j m).le
      · exact (avgDecodingError_jointTypical_le_pairDecodingError
          (T.bobKernel θ) Q_X n ε (codebookEnc C)).trans hnot.2.le
      · simpa only [codeOf, jointTypicalWiretapCode_encode] using hnot.2.le
    have hpair_le : P_C.real badPair ≤ Real.exp (-(n : ℝ) * γ₂) :=
      (hrel_tail hn_rel L L₁ (secrecyMsgCount_le_two_mul_exp hRs_nonneg n)
        (secrecyRandCount_le_two_mul_exp hR₁_pos.le n)).1
    have htv_le : ∀ (j : Fin d) (m : Fin L),
        P_C.real (badTV j m) ≤ Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) := fun j m ↦
      hres_tail n hn_res (exp_le_secrecyRandCount R₁ n) j m
    have hsum_tv : P_C.real (⋃ j : Fin d, ⋃ m : Fin L, badTV j m) ≤
        ∑ j : Fin d, 2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) := by
      refine (measureReal_iUnion_fintype_le P_C _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      calc P_C.real (⋃ m : Fin L, badTV j m)
          ≤ ∑ m : Fin L, P_C.real (badTV j m) := measureReal_iUnion_fintype_le P_C _
        _ ≤ ∑ _m : Fin L, Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) :=
            Finset.sum_le_sum fun m _ ↦ htv_le j m
        _ = (L : ℝ) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 2 * Real.exp ((n : ℝ) * R_s) * Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) :=
            mul_le_mul_of_nonneg_right (secrecyMsgCount_le_two_mul_exp hRs_nonneg n)
              (Real.exp_pos _).le
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le_add P_C _ _).trans
        ((add_le_add hsum_tv hpair_le).trans (hdom n hn_dom).1))
  have hprob_good : 1 - Real.exp (-(n : ℝ) * lam₁) ≤ P_C.real goodEvent := by
    have hc : P_C.real goodEventᶜ = 1 - P_C.real goodEvent :=
      probReal_compl_eq_one_sub hmeas_good
    linarith
  refine ⟨hrate, hmeas_good, hprob_good, fun C hC j ↦ ?_⟩
  have hds : distinguishingAdvantage (T.eveKernel θ j) (codeOf C).encode (unifFinMeasure L₁) ≤
      2 * Real.exp (-(n : ℝ) * ξ j) := by
    refine (distinguishingAdvantage_le_two_mul_max_tv (T.eveKernel θ j) (codeOf C).encode
      (unifFinMeasure L₁) (blockMeasure (T.eveMarginal θ j Q_X) n)).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun m _ ↦ ?_) zero_le_two
    rw [← risEveCondOutput_def]
    exact hC.1 j m
  exact ⟨hds, (semanticAdvantage_le_distinguishingAdvantage
    (T.eveKernel θ j) (codeOf C).encode (unifFinMeasure L₁)).trans hds⟩

private lemma nonempty_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (h : 0 < μ.real s) : s.Nonempty := by
  by_contra hne
  simp [Set.not_nonempty_iff_eq_empty.mp hne] at h

/-- Deterministic simultaneous wiretap-code existence for an `RISWiretapChannel`: under the
hypotheses of `ris_distinguishing_and_semantic_achievability`, there exists a single sequence of
wiretap codes achieving vanishing average decoding error for Bob, vanishing semantic security
advantage simultaneously against all $d$ eavesdroppers, and asymptotic information rate at least
$R_s$. -/
theorem ris_exists_simultaneous_secure_code_sequence
    {Θ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {d : ℕ} [NeZero d] {Z : Fin d → Type*} [∀ j, MeasurableSpace (Z j)]
    [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X]
    {R_s : ℝ}
    (hMGF_Bob : HasFiniteInfoDensityMGF Q_X (T.bobKernel θ))
    (hMGF_Eve : ∀ j : Fin d, HasFiniteInfoDensityMGF Q_X (T.eveKernel θ j))
    (hRs_nonneg : 0 ≤ R_s)
    (hRs_lt : R_s < (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal -
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal)) :
    ∃ (L L₁ : ℕ → ℕ) (hL : ∀ n, NeZero (L n)) (_ : ∀ n, NeZero (L₁ n))
      (C_seq : ∀ n, WiretapCode (X × X) (Y × Y) n (L n) (L₁ n)),
      ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ ε₃ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        have := hL n
        avgDecodingError (T.bobKernel θ) (C_seq n) < ε₁ ∧
          (∀ j : Fin d,
            semanticAdvantage (T.eveKernel θ j) (C_seq n).encode (unifFinMeasure (L₁ n)) < ε₂) ∧
          infoRate n (L n) ≥ R_s - ε₃ := by
  classical
  have hX_ne : Nonempty (X × X) := by
    by_contra! h
    have hm : Q_X Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hm
    exact zero_ne_one hm
  obtain ⟨x₀⟩ := hX_ne
  obtain ⟨ξ, lam₁, lam₂, R₁, ε, N₀, hξ_pos, hlam₁_pos, hlam₂_pos, _, _, hmain⟩ :=
    ris_distinguishing_and_semantic_achievability T θ Q_X hMGF_Bob hMGF_Eve hRs_nonneg hRs_lt
  let L : ℕ → ℕ := secrecyMsgCount R_s
  let L₁ : ℕ → ℕ := secrecyRandCount R₁
  let N₁ : ℕ := max 1 N₀
  have hnonempty : ∀ n : ℕ, N₁ ≤ n →
      ∃ C : Fin (L n) × Fin (L₁ n) → Fin n → X × X,
        avgDecodingError (T.bobKernel θ)
            (jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc C)) ≤
          Real.exp (-(n : ℝ) * lam₂) ∧
        ∀ j : Fin d,
          semanticAdvantage (T.eveKernel θ j)
              (jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc C)).encode
              (unifFinMeasure (L₁ n)) ≤
            2 * Real.exp (-(n : ℝ) * ξ j) := fun n hn ↦ by
    have hn_N₀ : N₀ ≤ n := (le_max_right 1 N₀).trans hn
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 N₀).trans hn
    obtain ⟨_, _, hprob, hsec⟩ := hmain hn_N₀
    have hexp_lt : Real.exp (-(n : ℝ) * lam₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    obtain ⟨C, hC⟩ := nonempty_of_measureReal_pos ((sub_pos.mpr hexp_lt).trans_le hprob)
    exact ⟨C, hC.2.1, fun j ↦ (hsec C hC j).2⟩
  let C_seq : ∀ n : ℕ, WiretapCode (X × X) (Y × Y) n (L n) (L₁ n) := fun n ↦
    if hn : N₁ ≤ n then
      jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε (codebookEnc (hnonempty n hn).choose)
    else
      ⟨fun _ _ _ ↦ x₀, fun _ ↦ 0, measurable_const⟩
  refine ⟨L, L₁, fun _ ↦ inferInstance, fun _ ↦ inferInstance, C_seq, ?_⟩
  intro ε₁ hε₁ ε₂ hε₂ ε₃ hε₃
  let ξ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
  have hξ_min_pos : 0 < ξ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hξ_pos j
  let M₁ : ℕ := Nat.ceil (Real.log (1 / ε₁) / lam₂) + 1
  let M₂ : ℕ := Nat.ceil (Real.log (2 / ε₂) / ξ_min) + 1
  refine ⟨max N₁ (max M₁ M₂), fun n hn ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_M₁ : M₁ ≤ n := ((le_max_left M₁ M₂).trans (le_max_right N₁ _)).trans hn
  have hn_M₂ : M₂ ≤ n := ((le_max_right M₁ M₂).trans (le_max_right N₁ _)).trans hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans hn_N₁)
  have hC_eq : C_seq n =
      jointTypicalWiretapCode (T.bobKernel θ) Q_X n ε
        (codebookEnc (hnonempty n hn_N₁).choose) := by
    simp [C_seq, hn_N₁]
  obtain ⟨herr_le, hsem_le⟩ := (hnonempty n hn_N₁).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · rw [hC_eq]
    have hlt_n : Real.log (1 / ε₁) / lam₂ < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_M₁)
    rw [div_lt_iff₀ hlam₂_pos, one_div, Real.log_inv] at hlt_n
    have h1 : -(n : ℝ) * lam₂ < Real.log ε₁ := by linarith
    have hexp_lt : Real.exp (-(n : ℝ) * lam₂) < ε₁ :=
      (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hε₁)
    exact herr_le.trans_lt hexp_lt
  · intro j
    rw [hC_eq]
    have hlt_n : Real.log (2 / ε₂) / ξ_min < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_M₂)
    rw [div_lt_iff₀ hξ_min_pos, ← inv_div, Real.log_inv] at hlt_n
    have hξ_le : ξ_min ≤ ξ j := Finset.inf'_le ξ (Finset.mem_univ j)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : -(n : ℝ) * ξ j < Real.log (ε₂ / 2) := by nlinarith
    have hexp_lt : 2 * Real.exp (-(n : ℝ) * ξ j) < ε₂ := by
      have h2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) zero_lt_two
      rwa [Real.exp_log (half_pos hε₂), mul_div_cancel₀ _ two_ne_zero] at h2
    exact (hsem_le j).trans_lt hexp_lt
  · linarith [le_infoRate_secrecyMsgCount R_s hn_pos]

/-- Operational secrecy-rate achievability for every eavesdropper channel `T.toWiretapChannel θ j`
of an `RISWiretapChannel` whenever $0 \le R_s < I(X; Y) - \max_k I(X; Z_k)$ and the finite
information-density MGF conditions hold. -/
theorem ris_isAchievableSecrecyRate
    {Θ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {d : ℕ} [NeZero d] {Z : Fin d → Type*} [∀ j, MeasurableSpace (Z j)]
    [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X]
    {R_s : ℝ}
    (hMGF_Bob : HasFiniteInfoDensityMGF Q_X (T.bobKernel θ))
    (hMGF_Eve : ∀ j : Fin d, HasFiniteInfoDensityMGF Q_X (T.eveKernel θ j))
    (hRs_nonneg : 0 ≤ R_s)
    (hRs_lt : R_s < (mutualInfo (Q_X ⊗ₘ T.bobKernel θ)).toReal -
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal))
    (j : Fin d) :
    IsAchievableSecrecyRate (T.toWiretapChannel θ j) R_s := by
  obtain ⟨L, L₁, hL, hL₁, C_seq, hach⟩ :=
    ris_exists_simultaneous_secure_code_sequence T θ Q_X hMGF_Bob hMGF_Eve hRs_nonneg hRs_lt
  rw [isAchievableSecrecyRate_iff]
  refine ⟨hRs_nonneg, L, L₁, hL, hL₁, C_seq, fun ε₁ hε₁ ε₂ hε₂ ε₃ hε₃ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hach ε₁ hε₁ ε₂ hε₂ ε₃ hε₃
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨herr, hsem, hrate⟩ := hn₀ n hn
  simp only [RISWiretapChannel.toWiretapChannel_bobKernel,
    RISWiretapChannel.toWiretapChannel_eveKernel]
  exact ⟨herr, hsem j, hrate⟩

/-! ### Intended-domain joint non-vacuity instantiation

Concrete two-stream, two-eavesdropper binary `RISWiretapChannel` witnessing joint satisfiability
of all hypotheses and conclusions of `ris_distinguishing_and_semantic_achievability` and
`ris_isAchievableSecrecyRate` with nontrivial phase dependence and distinct eavesdropper
kernels. -/

private noncomputable abbrev witnessPairMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private noncomputable def witnessRISChannel :
    RISWiretapChannel Bool Bool Bool 2 (fun _ ↦ Bool) where
  directBobKernel := Kernel.id
  risBobKernel θ := if θ then Kernel.id else Kernel.deterministic Bool.not Measurable.of_discrete
  eveKernel _ j :=
    if j = 0 then Kernel.deterministic (Prod.fst : Bool × Bool → Bool) Measurable.of_discrete
    else Kernel.deterministic (Prod.snd : Bool × Bool → Bool) Measurable.of_discrete
  isMarkov_risBob θ := by cases θ <;> dsimp <;> infer_instance
  isMarkov_eve _ _ := by split_ifs <;> infer_instance

private lemma witnessRISChannel_bobKernel_true :
    witnessRISChannel.bobKernel true = (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) := by
  ext x s hs
  rw [RISWiretapChannel.bobKernel_apply]
  change ((Kernel.id x.1).prod (Kernel.id x.2)) s = Kernel.id x s
  rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod_dirac]

private lemma witnessPairMeasure_singleton (x : Bool × Bool) :
    witnessPairMeasure {x} = (4 : ℝ≥0∞)⁻¹ := by
  have hsing : ({x} : Set (Bool × Bool)) = {x.1} ×ˢ {x.2} := by ext p; cases p; cases x; simp
  rw [witnessPairMeasure, hsing, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma hasFiniteInfoDensityMGF_of_singleton_const {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace.CountablyGenerated γ] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Kernel Ω γ) [IsMarkovKernel η]
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (hν : ∀ y : γ, (η ∘ₘ μ) {y} = c) :
    HasFiniteInfoDensityMGF μ η := by
  rw [hasFiniteInfoDensityMGF_iff]
  refine ⟨1, zero_lt_one, ?_⟩
  have hbound : ∀ p : Ω × γ,
      Kernel.rnDeriv η (Kernel.const Ω (η ∘ₘ μ)) p.1 p.2 ^ (1 : ℝ) ≤ c⁻¹ := fun ⟨x, y⟩ ↦ by
    rw [ENNReal.rpow_one]
    have hle := Kernel.setLIntegral_rnDeriv_le (κ := η) (η := Kernel.const Ω (η ∘ₘ μ)) (a := x)
      (measurableSet_singleton y)
    have hcongr :
        ∫⁻ b in ({y} : Set γ), Kernel.rnDeriv η (Kernel.const Ω (η ∘ₘ μ)) x b ∂(η ∘ₘ μ) =
          ∫⁻ _b in ({y} : Set γ), Kernel.rnDeriv η (Kernel.const Ω (η ∘ₘ μ)) x y ∂(η ∘ₘ μ) :=
      setLIntegral_congr_fun (measurableSet_singleton y)
        fun b hb ↦ by rw [mem_singleton_iff.mp hb]
    rw [Kernel.const_apply, hcongr, setLIntegral_const, hν y] at hle
    have hmul := mul_le_mul_of_nonneg_right (hle.trans prob_le_one) (by positivity : 0 ≤ c⁻¹)
    rwa [mul_assoc, ENNReal.mul_inv_cancel hc₀ hc_top, mul_one, one_mul] at hmul
  calc ∫⁻ p, Kernel.rnDeriv η (Kernel.const Ω (η ∘ₘ μ)) p.1 p.2 ^ (1 : ℝ) ∂(μ ⊗ₘ η)
      ≤ ∫⁻ _p, c⁻¹ ∂(μ ⊗ₘ η) := lintegral_mono hbound
    _ = c⁻¹ := by simp
    _ < ⊤ := (ENNReal.inv_ne_top.mpr hc₀).lt_top

private lemma bind_deterministic_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) :
    Kernel.deterministic f hf ∘ₘ μ = μ.map f := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hf hs]
  simp_rw [Kernel.deterministic_apply' hf _ hs]
  change ∫⁻ a, ((f ⁻¹' s).indicator 1) a ∂μ = μ (f ⁻¹' s)
  exact lintegral_indicator_one (hf hs)

private lemma compProd_deterministic_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) [SigmaFinite μ] :
    μ ⊗ₘ Kernel.deterministic f hf = μ.map (fun a ↦ (a, f a)) := by
  have hpair : Measurable (fun a : α ↦ (a, f a)) := measurable_id.prodMk hf
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hpair hs]
  simp_rw [Kernel.deterministic_apply' hf _ (measurable_prodMk_left hs)]
  exact lintegral_indicator_one (hpair hs)

private lemma map_equiv_eq_of_singleton_const {α β : Type*} [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (c : ℝ≥0∞)
    (hμ : ∀ a, μ {a} = c) (hν : ∀ b, ν {b} = c) : μ.map e = ν := by
  classical
  let _ := Fintype.ofFinite β
  ext s _
  have hs : s = ⋃ b ∈ s.toFinset, ({b} : Set β) := by ext b; simp
  rw [hs, Measure.map_apply e.measurable (s.toFinset.measurableSet_biUnion fun _ _ ↦
    measurableSet_singleton _)]
  have hpre : e ⁻¹' (⋃ b ∈ s.toFinset, ({b} : Set β)) =
      ⋃ b ∈ s.toFinset, ({e.symm b} : Set α) := by
    ext a; simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨b, hb, by simpa using congrArg e.symm hab⟩,
      fun ⟨b, hb, hab⟩ ↦ ⟨b, hb, by simp [hab]⟩⟩
  rw [hpre, measure_biUnion_finset
      (fun a _ b _ hab ↦ disjoint_singleton.mpr (e.symm.injective.ne hab))
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hμ, hν]

private lemma klDiv_diagonalBoolMeasure :
    klDiv diagonalBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal (Real.log 2) := by
  have hm := mutualInfo_diagonalBoolMeasure
  rwa [mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure] at hm

private lemma witness_mutualInfo_bob :
    mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.bobKernel true) =
      ENNReal.ofReal (2 * Real.log 2) := by
  let e : ((Bool × Bool) × (Bool × Bool)) ≃ᵐ ((Bool × Bool) × (Bool × Bool)) :=
    ⟨⟨fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)), fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hbind : witnessRISChannel.bobKernel true ∘ₘ witnessPairMeasure = witnessPairMeasure := by
    rw [witnessRISChannel_bobKernel_true,
      show (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) =
        Kernel.deterministic id measurable_id from rfl,
      bind_deterministic_eq_map, Measure.map_id]
  have hmap₁ : ((witnessPairMeasure ⊗ₘ witnessRISChannel.bobKernel true).map e) =
      diagonalBoolMeasure.prod diagonalBoolMeasure := by
    rw [witnessRISChannel_bobKernel_true,
      show (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) =
        Kernel.deterministic id measurable_id from rfl,
      compProd_deterministic_eq_map, Measure.map_map e.measurable Measurable.of_discrete]
    have hfun : (e ∘ fun a : Bool × Bool ↦ (a, id a)) =
        Prod.map (fun b : Bool ↦ (b, b)) (fun b : Bool ↦ (b, b)) := by funext x; cases x; rfl
    rw [hfun, witnessPairMeasure, diagonalBoolMeasure_def]
    exact (Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete).symm
  have h16 : ∀ r : (Bool × Bool) × (Bool × Bool),
      (witnessPairMeasure.prod witnessPairMeasure) {r} = (16 : ℝ≥0∞)⁻¹ := fun r ↦ by
    rw [show ({r} : Set _) = {r.1} ×ˢ {r.2} by ext p; cases p; cases r; simp,
      Measure.prod_prod, witnessPairMeasure_singleton, witnessPairMeasure_singleton,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hmap₂ := map_equiv_eq_of_singleton_const e (16 : ℝ≥0∞)⁻¹ h16 h16
  rw [mutualInfo_compProd, hbind, ← renyiDiv_one, ← renyiDiv_map_measurableEquiv 1 e,
    hmap₁, hmap₂, witnessPairMeasure, renyiDiv_prod, renyiDiv_one, klDiv_diagonalBoolMeasure,
    ← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg one_le_two), two_mul]

private lemma witness_mutualInfo_eve (j : Fin 2) :
    mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true j) =
      ENNReal.ofReal (Real.log 2) := by
  have h8₁ : ∀ r : (Bool × Bool) × Bool,
      (witnessPairMeasure.prod uniformBoolMeasure) {r} = (8 : ℝ≥0∞)⁻¹ := fun r ↦ by
    rw [show ({r} : Set _) = {r.1} ×ˢ {r.2} by ext p; cases p; cases r; simp,
      Measure.prod_prod, witnessPairMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  let κ₀ : Kernel (Bool × Bool) Bool :=
    Kernel.deterministic (Prod.fst : Bool × Bool → Bool) Measurable.of_discrete
  let κ₁ : Kernel (Bool × Bool) Bool :=
    Kernel.deterministic (Prod.snd : Bool × Bool → Bool) Measurable.of_discrete
  fin_cases j
  · change mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true 0) = _
    have heve₀ : witnessRISChannel.eveKernel true 0 = κ₀ := rfl
    rw [heve₀]
    let e₀ : ((Bool × Bool) × Bool) ≃ᵐ ((Bool × Bool) × Bool) :=
      ⟨⟨fun q ↦ ((q.1.1, q.2), q.1.2), fun q ↦ ((q.1.1, q.2), q.1.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    have hbind : κ₀ ∘ₘ witnessPairMeasure = uniformBoolMeasure := by
      rw [bind_deterministic_eq_map, witnessPairMeasure, ← Measure.fst, Measure.fst_prod]
    have hmap₁ : ((witnessPairMeasure ⊗ₘ κ₀).map e₀) =
        diagonalBoolMeasure.prod uniformBoolMeasure := by
      rw [compProd_deterministic_eq_map, Measure.map_map e₀.measurable Measurable.of_discrete]
      have hfun : (e₀ ∘ fun a : Bool × Bool ↦ (a, a.1)) =
          Prod.map (fun b : Bool ↦ (b, b)) id := by funext x; cases x; rfl
      rw [hfun, witnessPairMeasure, diagonalBoolMeasure_def]
      exact (Measure.map_prod_map _ _ Measurable.of_discrete measurable_id).symm.trans
        (by rw [Measure.map_id])
    have hmap₂ := map_equiv_eq_of_singleton_const e₀ (8 : ℝ≥0∞)⁻¹ h8₁ h8₁
    rw [mutualInfo_compProd, hbind, ← renyiDiv_one, ← renyiDiv_map_measurableEquiv 1 e₀,
      hmap₁, hmap₂, witnessPairMeasure, renyiDiv_prod, renyiDiv_self, add_zero, renyiDiv_one,
      klDiv_diagonalBoolMeasure]
  · change mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true 1) = _
    have heve₁ : witnessRISChannel.eveKernel true 1 = κ₁ := by simp [witnessRISChannel, κ₁]
    rw [heve₁]
    let e₁ : ((Bool × Bool) × Bool) ≃ᵐ (Bool × (Bool × Bool)) :=
      ⟨⟨fun q ↦ (q.1.1, (q.1.2, q.2)), fun q ↦ ((q.1, q.2.1), q.2.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    have hbind : κ₁ ∘ₘ witnessPairMeasure = uniformBoolMeasure := by
      rw [bind_deterministic_eq_map, witnessPairMeasure, ← Measure.snd, Measure.snd_prod]
    have hmap₁ : ((witnessPairMeasure ⊗ₘ κ₁).map e₁) =
        uniformBoolMeasure.prod diagonalBoolMeasure := by
      rw [compProd_deterministic_eq_map, Measure.map_map e₁.measurable Measurable.of_discrete]
      have hfun : (e₁ ∘ fun a : Bool × Bool ↦ (a, a.2)) =
          Prod.map id (fun b : Bool ↦ (b, b)) := by funext x; cases x; rfl
      rw [hfun, witnessPairMeasure, diagonalBoolMeasure_def]
      exact (Measure.map_prod_map _ _ measurable_id Measurable.of_discrete).symm.trans
        (by rw [Measure.map_id])
    have h8₂ : ∀ q : Bool × (Bool × Bool),
        (uniformBoolMeasure.prod witnessPairMeasure) {q} = (8 : ℝ≥0∞)⁻¹ := fun q ↦ by
      rw [show ({q} : Set _) = {q.1} ×ˢ {q.2} by ext p; cases p; cases q; simp,
        Measure.prod_prod, uniformBoolMeasure_singleton, witnessPairMeasure_singleton,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hmap₂ := map_equiv_eq_of_singleton_const e₁ (8 : ℝ≥0∞)⁻¹ h8₁ h8₂
    rw [mutualInfo_compProd, hbind, ← renyiDiv_one, ← renyiDiv_map_measurableEquiv 1 e₁,
      hmap₁, hmap₂, witnessPairMeasure, renyiDiv_prod, renyiDiv_self, zero_add, renyiDiv_one,
      klDiv_diagonalBoolMeasure]

/-- Joint non-vacuity instantiation on a two-stream, two-eavesdropper binary `RISWiretapChannel`
where the RIS configuration genuinely alters Bob's channel, the two eavesdroppers observe distinct
streams, all information-density MGF and positive secrecy-gap hypotheses hold simultaneously, and
strictly positive secrecy rate $(\log 2) / 2$ is operationally achievable against every
eavesdropper. -/
theorem exists_nondegenerate_ris_secrecy_achievability :
    ∃ (T : RISWiretapChannel Bool Bool Bool 2 (fun _ ↦ Bool))
      (Q_X : Measure (Bool × Bool)) (_ : IsProbabilityMeasure Q_X),
      T.bobKernel true ≠ T.bobKernel false ∧
      T.eveKernel true 0 ≠ T.eveKernel true 1 ∧
      HasFiniteInfoDensityMGF Q_X (T.bobKernel true) ∧
      (∀ j : Fin 2, HasFiniteInfoDensityMGF Q_X (T.eveKernel true j)) ∧
      (mutualInfo (Q_X ⊗ₘ T.bobKernel true)).toReal = 2 * Real.log 2 ∧
      (∀ j : Fin 2, (mutualInfo (Q_X ⊗ₘ T.eveKernel true j)).toReal = Real.log 2) ∧
      0 < Real.log 2 / 2 ∧
      Real.log 2 / 2 < (mutualInfo (Q_X ⊗ₘ T.bobKernel true)).toReal -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 2 ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel true j)).toReal) ∧
      ∀ j : Fin 2, IsAchievableSecrecyRate (T.toWiretapChannel true j) (Real.log 2 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbob_ne : witnessRISChannel.bobKernel true ≠ witnessRISChannel.bobKernel false := by
    intro h
    have heval := congrArg (fun κ : Kernel (Bool × Bool) (Bool × Bool) ↦
      κ (false, false) ({false} ×ˢ {false})) h
    rw [RISWiretapChannel.bobKernel_apply_prod, RISWiretapChannel.bobKernel_apply_prod] at heval
    simp [witnessRISChannel, Kernel.deterministic_apply, Kernel.id_apply] at heval
  have heve_ne : witnessRISChannel.eveKernel true 0 ≠ witnessRISChannel.eveKernel true 1 := by
    intro h
    have heval := congrArg (fun κ : Kernel (Bool × Bool) Bool ↦ κ (true, false) {true}) h
    simp [witnessRISChannel, Kernel.deterministic_apply] at heval
  have hmgf_bob :
      HasFiniteInfoDensityMGF witnessPairMeasure (witnessRISChannel.bobKernel true) := by
    refine hasFiniteInfoDensityMGF_of_singleton_const witnessPairMeasure
      (witnessRISChannel.bobKernel true) (4 : ℝ≥0∞)⁻¹ (by norm_num) (by norm_num) fun y ↦ ?_
    rw [witnessRISChannel_bobKernel_true,
      show (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) =
        Kernel.deterministic id measurable_id from rfl,
      bind_deterministic_eq_map, Measure.map_id]
    exact witnessPairMeasure_singleton y
  have hmgf_eve : ∀ j : Fin 2,
      HasFiniteInfoDensityMGF witnessPairMeasure (witnessRISChannel.eveKernel true j) := by
    intro j
    refine hasFiniteInfoDensityMGF_of_singleton_const witnessPairMeasure
      (witnessRISChannel.eveKernel true j) (2 : ℝ≥0∞)⁻¹ (by norm_num) (by norm_num) fun y ↦ ?_
    fin_cases j
    · change (witnessRISChannel.eveKernel true 0 ∘ₘ witnessPairMeasure) {y} = _
      have heve₀ : witnessRISChannel.eveKernel true 0 =
          Kernel.deterministic (Prod.fst : Bool × Bool → Bool) Measurable.of_discrete := rfl
      rw [heve₀, bind_deterministic_eq_map, witnessPairMeasure, ← Measure.fst, Measure.fst_prod,
        uniformBoolMeasure_singleton]
    · change (witnessRISChannel.eveKernel true 1 ∘ₘ witnessPairMeasure) {y} = _
      have heve₁ : witnessRISChannel.eveKernel true 1 =
          Kernel.deterministic (Prod.snd : Bool × Bool → Bool) Measurable.of_discrete := by
        simp [witnessRISChannel]
      rw [heve₁, bind_deterministic_eq_map, witnessPairMeasure, ← Measure.snd, Measure.snd_prod,
        uniformBoolMeasure_singleton]
  have hI_bob : (mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.bobKernel true)).toReal =
      2 * Real.log 2 := by
    rw [witness_mutualInfo_bob, ENNReal.toReal_ofReal (by positivity)]
  have hI_eve : ∀ j : Fin 2,
      (mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true j)).toReal =
        Real.log 2 := fun j ↦ by
    rw [witness_mutualInfo_eve j, ENNReal.toReal_ofReal hlog2.le]
  have hsup_eve : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦
        (mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true j)).toReal) =
      Real.log 2 := by
    simp_rw [hI_eve]
    exact Finset.sup'_const Finset.univ_nonempty (Real.log 2)
  have hgap : Real.log 2 / 2 <
      (mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.bobKernel true)).toReal -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 2 ↦
            (mutualInfo (witnessPairMeasure ⊗ₘ witnessRISChannel.eveKernel true j)).toReal) := by
    rw [hI_bob, hsup_eve]; linarith
  exact ⟨witnessRISChannel, witnessPairMeasure, inferInstance, hbob_ne, heve_ne, hmgf_bob,
    hmgf_eve, hI_bob, hI_eve, half_pos hlog2, hgap,
    ris_isAchievableSecrecyRate witnessRISChannel true witnessPairMeasure hmgf_bob hmgf_eve
      (half_pos hlog2).le hgap⟩

end Papers.arxiv_2501_18236
