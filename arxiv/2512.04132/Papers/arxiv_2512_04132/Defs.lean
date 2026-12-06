module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Discrete Distributions, Channels, Convolution, and Bayesian Inversion

Foundational definitions and canonical-carrier bridges for Sections 1, 2.1–2.3, and 4 of Bart
Jacobs, *A Fresh Look at Bivariate Binomial Distributions*
(`arXiv:2512.04132`), stated on `PMF`, `Multiset`, `unitInterval`, `ProbabilityTheory.binomial`,
`MeasureTheory.Measure.conv`, `MeasureTheory.Measure.convolutionPower`, and
`ProbabilityTheory.posterior`.

## Main declarations

- `flipPMF`, `coinBias`, `flipEquiv`, `flipNatPMF`, `binomialPMF`, `binomialNatPMF`: coin-flip and
  binomial distributions bridged to `ProbabilityTheory.bernoulliMeasure` and
  `ProbabilityTheory.binomial`.
- `count_map_eq_sum_filter`, `flrn`, `validity`, `pmfVar`, `pmfCov`: multiset functoriality,
  frequentist learning, expected value (validity), variance, and covariance bridged to Bochner
  integrals and `ProbabilityTheory.variance`/`ProbabilityTheory.covariance`.
- `pmfProd`, `IsNonEntwined`, `isNonEntwined_fin2_iff`, `pmfConv`, `pmfConvPow`: tensor product,
  determinant non-entanglement criterion on `Fin 2 × Fin 2`, convolution, and iterated convolution
  bridged to `MeasureTheory.Measure.conv` and `MeasureTheory.Measure.convolutionPower`.
- `pmfDaggerAt`, `pmfDagger`, `toMeasure_pmfDaggerAt_eq_posterior`: discrete Bayesian channel
  inversion bridged to `ProbabilityTheory.posterior`.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132`):
  - `\label{FlipEqn}`, `\label{BinomialEqn}`: `flipPMF`, `binomialPMF`.
  - `\label{MltFunctorEqn}`, `\label{ValidityEqn}`: `count_map_eq_sum_filter`,
    `flrn`, `validity`.
  - `\label{ProdConvSubsec}`, `\label{ConvolutionEqn}`: `pmfProd`, `IsNonEntwined`,
    `isNonEntwined_fin2_iff`, `pmfConv`, `pmfConvPow`.
  - `\label{PushEqn}`, `\label{DaggerEqn}`: `pmfDaggerAt`, `pmfDagger`.
  - `\label{VarCovarEqn}`: `pmfVar`, `pmfCov`.

## Formalization Notes

None in the definitions formalized in this module; see `README.md#formalization-notes` for
errata in subsequent statements.
-/

public section

namespace Papers.arxiv_2512_04132

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Coin flips and binomial distributions -/

/-- Coin-flip probability mass function on `Fin 2` with bias `r ∈ [0, 1]`, assigning probability
`r` to `1` (heads) and `1 - r` to `0` (tails). -/
noncomputable def flipPMF (r : unitInterval) : PMF (Fin 2) :=
  PMF.ofFintype (fun b : Fin 2 ↦ if b = 1 then ENNReal.ofReal r else ENNReal.ofReal (1 - (r : ℝ)))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr r.2.2) r.2.1]
      simp)

/-- Definitional evaluation for `flipPMF`. -/
lemma flipPMF_def (r : unitInterval) (b : Fin 2) :
    flipPMF r b = if b = 1 then ENNReal.ofReal r else ENNReal.ofReal (1 - (r : ℝ)) := by rfl

/-- Evaluation of `flipPMF` at `1` (heads). -/
@[simp]
lemma flipPMF_one (r : unitInterval) : flipPMF r 1 = ENNReal.ofReal (r : ℝ) := by
  simp [flipPMF]

/-- Evaluation of `flipPMF` at `0` (tails). -/
@[simp]
lemma flipPMF_zero (r : unitInterval) : flipPMF r 0 = ENNReal.ofReal (1 - (r : ℝ)) := by
  simp [flipPMF]

/-- Real probability of heads under `flipPMF`. -/
lemma toReal_flipPMF_one (r : unitInterval) : (flipPMF r 1).toReal = (r : ℝ) := by
  simp [ENNReal.toReal_ofReal r.2.1]

/-- Real probability of tails under `flipPMF`. -/
lemma toReal_flipPMF_zero (r : unitInterval) : (flipPMF r 0).toReal = 1 - (r : ℝ) := by
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)]

/-- Extract the bias parameter `ω(1) ∈ [0, 1]` from a distribution on `Fin 2`. -/
noncomputable def coinBias (ω : PMF (Fin 2)) : unitInterval :=
  ⟨(ω 1).toReal, ENNReal.toReal_nonneg, by
    simpa [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (ω.coe_le_one 1)⟩

/-- Definitional equation for `coinBias`. -/
lemma coinBias_def (ω : PMF (Fin 2)) : (coinBias ω : ℝ) = (ω 1).toReal := by rfl

/-- Real value of `coinBias`. -/
@[simp]
lemma coe_coinBias (ω : PMF (Fin 2)) : (coinBias ω : ℝ) = (ω 1).toReal := by rfl

/-- Bijection `[0, 1] ≃ PMF (Fin 2)` sending bias `r` to `flipPMF r`. -/
noncomputable def flipEquiv : unitInterval ≃ PMF (Fin 2) where
  toFun := flipPMF
  invFun := coinBias
  left_inv r := Subtype.ext (toReal_flipPMF_one r)
  right_inv ω := by
    ext b
    fin_cases b
    · have hsum : (ω 0).toReal + (ω 1).toReal = 1 := by
        have h := ω.sum_toReal_eq_one
        rwa [Fin.sum_univ_two] at h
      change flipPMF (coinBias ω) 0 = ω 0
      rw [flipPMF_zero, coe_coinBias]
      have h0 : 1 - (ω 1).toReal = (ω 0).toReal := by linarith
      rw [h0, ENNReal.ofReal_toReal (ω.apply_ne_top 0)]
    · change flipPMF (coinBias ω) 1 = ω 1
      rw [flipPMF_one, coe_coinBias, ENNReal.ofReal_toReal (ω.apply_ne_top 1)]

/-- Definitional equation for `flipEquiv`. -/
lemma flipEquiv_def : (flipEquiv : unitInterval → PMF (Fin 2)) = flipPMF := by rfl

/-- Forward application of `flipEquiv`. -/
@[simp]
lemma flipEquiv_apply (r : unitInterval) : flipEquiv r = flipPMF r := by rfl

/-- Inverse application of `flipEquiv`. -/
@[simp]
lemma flipEquiv_symm_apply (ω : PMF (Fin 2)) : flipEquiv.symm ω = coinBias ω := by rfl

/-- Coin-flip distribution pushed forward into `ℕ` via `Fin.val`. -/
noncomputable def flipNatPMF (r : unitInterval) : PMF ℕ :=
  (flipPMF r).map Fin.val

/-- Definitional equation for `flipNatPMF`. -/
lemma flipNatPMF_def (r : unitInterval) : flipNatPMF r = (flipPMF r).map Fin.val := by rfl

/-- Evaluation of `flipNatPMF` at `1`. -/
@[simp]
lemma flipNatPMF_one (r : unitInterval) : flipNatPMF r 1 = ENNReal.ofReal (r : ℝ) := by
  rw [flipNatPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  simp

/-- Evaluation of `flipNatPMF` at `0`. -/
@[simp]
lemma flipNatPMF_zero (r : unitInterval) : flipNatPMF r 0 = ENNReal.ofReal (1 - (r : ℝ)) := by
  rw [flipNatPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  simp

/-- Evaluation of `flipNatPMF` at `n ≥ 2`. -/
lemma flipNatPMF_apply_of_two_le (r : unitInterval) {n : ℕ} (hn : 2 ≤ n) :
    flipNatPMF r n = 0 := by
  rw [flipNatPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

/-- Measure bridge: `(flipNatPMF r).toMeasure` equals `ProbabilityTheory.bernoulliMeasure 1 0 r`. -/
theorem toMeasure_flipNatPMF (r : unitInterval) :
    (flipNatPMF r).toMeasure = bernoulliMeasure (1 : ℕ) 0 r := by
  ext s hs
  rw [PMF.toMeasure_apply_eq_tsum _ s, bernoulliMeasure]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    have h1r : ENNReal.ofReal (r : ℝ) = (unitInterval.toNNReal r : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal r.2.1]; rfl
    have h0r : ENNReal.ofReal (1 - (r : ℝ)) =
        (unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr r.2.2)]; rfl
    by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h1 : (1 : ℕ) ∈ s <;>
      simp [Set.indicator, h0, h1, h0r, h1r, add_comm]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h2 : 2 ≤ n := by omega
    simp [Set.indicator, flipNatPMF_apply_of_two_le r h2]

/-- Binomial distribution on `Fin (K + 1)` with `K` trials and heads bias `r ∈ [0, 1]`. -/
noncomputable def binomialPMF (K : ℕ) (r : unitInterval) : PMF (Fin (K + 1)) :=
  PMF.ofFintype
    (fun n : Fin (K + 1) ↦
      ENNReal.ofReal ((K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1)))
    (by
      have hnn : ∀ n : Fin (K + 1),
          0 ≤ (K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1) := fun n ↦ by
        have h1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
        positivity [r.2.1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn n)]
      have hbin : ∑ m ∈ Finset.range (K + 1),
          (r : ℝ) ^ m * (1 - (r : ℝ)) ^ (K - m) * (K.choose m : ℝ) = 1 := by
        have h := (add_pow (r : ℝ) (1 - (r : ℝ)) K).symm
        rwa [add_sub_cancel, one_pow] at h
      have hsum : ∑ n : Fin (K + 1),
          (K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1) = 1 := by
        calc ∑ n : Fin (K + 1), (K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1)
            = ∑ n ∈ Finset.range (K + 1),
                (K.choose n : ℝ) * (r : ℝ) ^ n * (1 - (r : ℝ)) ^ (K - n) :=
              Fin.sum_univ_eq_sum_range
                (fun n ↦ (K.choose n : ℝ) * (r : ℝ) ^ n * (1 - (r : ℝ)) ^ (K - n)) (K + 1)
          _ = ∑ m ∈ Finset.range (K + 1),
                (r : ℝ) ^ m * (1 - (r : ℝ)) ^ (K - m) * (K.choose m : ℝ) :=
              Finset.sum_congr rfl fun n _ ↦ by ring
          _ = 1 := hbin
      rw [hsum, ENNReal.ofReal_one])

/-- Definitional evaluation for `binomialPMF`. -/
lemma binomialPMF_def (K : ℕ) (r : unitInterval) (n : Fin (K + 1)) :
    binomialPMF K r n =
      ENNReal.ofReal ((K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1)) := by rfl

/-- Pointwise `ℝ≥0∞` probability mass of `binomialPMF`. -/
@[simp]
lemma binomialPMF_apply (K : ℕ) (r : unitInterval) (n : Fin (K + 1)) :
    binomialPMF K r n =
      ENNReal.ofReal ((K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1)) := by rfl

/-- Pointwise real probability mass of `binomialPMF`. -/
lemma toReal_binomialPMF_apply (K : ℕ) (r : unitInterval) (n : Fin (K + 1)) :
    (binomialPMF K r n).toReal =
      (K.choose n.1 : ℝ) * (r : ℝ) ^ n.1 * (1 - (r : ℝ)) ^ (K - n.1) := by
  rw [binomialPMF_apply, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
  positivity [r.2.1]

/-- Binomial distribution on `ℕ` obtained by pushing `binomialPMF` along `Fin.val`. -/
noncomputable def binomialNatPMF (K : ℕ) (r : unitInterval) : PMF ℕ :=
  (binomialPMF K r).map Fin.val

/-- Definitional equation for `binomialNatPMF`. -/
lemma binomialNatPMF_def (K : ℕ) (r : unitInterval) :
    binomialNatPMF K r = (binomialPMF K r).map Fin.val := by rfl

/-- Evaluation of `binomialNatPMF` at any `n : ℕ`. -/
lemma binomialNatPMF_apply (K : ℕ) (r : unitInterval) (n : ℕ) :
    binomialNatPMF K r n =
      ENNReal.ofReal ((K.choose n : ℝ) * (r : ℝ) ^ n * (1 - (r : ℝ)) ^ (K - n)) := by
  rw [binomialNatPMF, PMF.map_apply, tsum_fintype]
  by_cases hn : n ≤ K
  · let m : Fin (K + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_eq_single m]
    · simp [m]
    · intro k _ hkm
      have hne : n ≠ k.1 := fun h ↦ hkm (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ m) h
  · have hgt : K < n := Nat.lt_of_not_ge hn
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : n ≠ k.1 := by omega
    simp [hne]

/-- Bridge between `binomialNatPMF` and Mathlib's `ProbabilityTheory.binomial` via `toPMF`. -/
theorem binomialNatPMF_eq_toPMF (K : ℕ) (r : unitInterval) :
    binomialNatPMF K r = (ProbabilityTheory.binomial K r).toPMF := by
  ext n
  rw [binomialNatPMF_apply, Measure.toPMF_apply, ProbabilityTheory.binomial_singleton]

/-- Measure bridge: `(binomialNatPMF K r).toMeasure = ProbabilityTheory.binomial K r`. -/
theorem toMeasure_binomialNatPMF (K : ℕ) (r : unitInterval) :
    (binomialNatPMF K r).toMeasure = ProbabilityTheory.binomial K r := by
  rw [binomialNatPMF_eq_toPMF, Measure.toPMF_toMeasure]

/-! ### Multisets, frequentist learning, and validity -/

/-- Functional form of multiset functoriality: the multiplicity of `y` in `φ.map f` equals the
sum of multiplicities of preimages of `y` in `φ.toFinset`. -/
theorem count_map_eq_sum_filter {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (φ : Multiset X) (y : Y) :
    (φ.map f).count y = ∑ x ∈ φ.toFinset with f x = y, φ.count x := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.toFinset_cons]
    by_cases has : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem has]
      by_cases hfa : f a = y
      · rw [ite_eq_left hfa.symm]
        have ha_filt : a ∈ s.toFinset.filter (fun x ↦ f x = y) :=
          Finset.mem_filter.mpr ⟨has, hfa⟩
        rw [← Finset.add_sum_erase _ _ ha_filt, ← Finset.add_sum_erase _ _ ha_filt]
        rw [Multiset.count_cons_self]
        have hrest : ∑ x ∈ (s.toFinset.filter (fun x ↦ f x = y)).erase a, (a ::ₘ s).count x =
            ∑ x ∈ (s.toFinset.filter (fun x ↦ f x = y)).erase a, s.count x :=
          Finset.sum_congr rfl fun x hx ↦
            Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) _
        rw [hrest]; ring
      · rw [ite_eq_right (Ne.symm hfa)]
        simp only [add_zero]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx : f x = y := (Finset.mem_filter.mp hx).2
        have hne : x ≠ a := fun h ↦ hfa (h ▸ hfx)
        exact (Multiset.count_cons_of_ne hne s).symm
    · have hnotmem : a ∉ s := fun h ↦ has (Multiset.mem_toFinset.mpr h)
      rw [Finset.filter_insert]
      by_cases hfa : f a = y
      · rw [ite_eq_left hfa, ite_eq_left hfa.symm, Finset.sum_insert]
        · rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnotmem]
          have hrest : ∑ x ∈ s.toFinset.filter (fun x ↦ f x = y), (a ::ₘ s).count x =
              ∑ x ∈ s.toFinset.filter (fun x ↦ f x = y), s.count x :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hne : x ≠ a := fun h ↦ has (h ▸ (Finset.mem_filter.mp hx).1)
              exact Multiset.count_cons_of_ne hne s
          rw [hrest]; ring
        · simp [has]
      · rw [ite_eq_right hfa, ite_eq_right (Ne.symm hfa), add_zero]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ has (h ▸ (Finset.mem_filter.mp hx).1)
        exact (Multiset.count_cons_of_ne hne s).symm

/-- Frequentist learning `Flrn(φ) ∈ PMF X` for a nonempty multiset `φ`, normalizing multiplicities
by the total multiset cardinality `φ.card`. -/
noncomputable def flrn {X : Type*} [DecidableEq X] (φ : Multiset X) (hφ : φ ≠ 0) : PMF X :=
  PMF.ofFinset
    (fun x ↦ (φ.count x : ℝ≥0∞) / (φ.card : ℝ≥0∞))
    φ.toFinset
    (by
      have hcard_pos : 0 < φ.card := Multiset.card_pos.mpr hφ
      have hcard_ne : (φ.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      have hsum : ∑ x ∈ φ.toFinset, φ.count x = φ.card := Multiset.toFinset_sum_count_eq φ
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, ← div_eq_mul_inv]
      exact ENNReal.div_self hcard_ne (ENNReal.natCast_ne_top _))
    (fun x hx ↦ by
      have hx' : x ∉ φ := fun h ↦ hx (Multiset.mem_toFinset.mpr h)
      simp [Multiset.count_eq_zero_of_notMem hx'])

/-- Definitional evaluation for `flrn`. -/
lemma flrn_def {X : Type*} [DecidableEq X] (φ : Multiset X) (hφ : φ ≠ 0) (x : X) :
    flrn φ hφ x = (φ.count x : ℝ≥0∞) / (φ.card : ℝ≥0∞) := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `flrn`. -/
@[simp]
lemma flrn_apply {X : Type*} [DecidableEq X] (φ : Multiset X) (hφ : φ ≠ 0) (x : X) :
    flrn φ hφ x = (φ.count x : ℝ≥0∞) / (φ.card : ℝ≥0∞) := by rfl

/-- Pointwise real evaluation of `flrn`. -/
lemma toReal_flrn_apply {X : Type*} [DecidableEq X] (φ : Multiset X) (hφ : φ ≠ 0) (x : X) :
    (flrn φ hφ x).toReal = (φ.count x : ℝ) / (φ.card : ℝ) := by
  rw [flrn_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Validity (expected value) `ω ⊨ p = ∑' x, (ω x).toReal * p x` of an observable `p : X → ℝ`
in a distribution `ω : PMF X`. -/
noncomputable def validity {X : Type*} (ω : PMF X) (p : X → ℝ) : ℝ :=
  ∑' x, (ω x).toReal * p x

/-- Definitional equation for `validity`. -/
lemma validity_def {X : Type*} (ω : PMF X) (p : X → ℝ) :
    validity ω p = ∑' x, (ω x).toReal * p x := by rfl

/-- Finite-sum formula for `validity` on a `Fintype`. -/
lemma validity_eq_sum {X : Type*} [Fintype X] (ω : PMF X) (p : X → ℝ) :
    validity ω p = ∑ x, (ω x).toReal * p x := by
  rw [validity, tsum_fintype]

/-- Bridge between `validity` and Bochner integration against `ω.toMeasure`. -/
theorem validity_eq_integral {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : PMF X) (p : X → ℝ) :
    validity ω p = ∫ x, p x ∂ω.toMeasure := by
  have := Fintype.ofFinite X
  rw [validity_eq_sum, PMF.integral_eq_sum]
  simp [smul_eq_mul]

/-- Validity of a constant observable on a finite type. -/
@[simp]
lemma validity_const {X : Type*} [Finite X] (ω : PMF X) (c : ℝ) :
    validity ω (fun _ ↦ c) = c := by
  have := Fintype.ofFinite X
  rw [validity_eq_sum, ← Finset.sum_mul, ω.sum_toReal_eq_one, one_mul]

/-- Additivity of `validity` on a finite type. -/
lemma validity_add {X : Type*} [Finite X] (ω : PMF X) (p q : X → ℝ) :
    validity ω (fun x ↦ p x + q x) = validity ω p + validity ω q := by
  have := Fintype.ofFinite X
  simp only [validity_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `validity` on a finite type. -/
lemma validity_const_mul {X : Type*} [Finite X] (ω : PMF X) (c : ℝ) (p : X → ℝ) :
    validity ω (fun x ↦ c * p x) = c * validity ω p := by
  have := Fintype.ofFinite X
  simp only [validity_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Change-of-variables law for `validity` along a pushforward `ω.map f` between finite types. -/
theorem validity_map {X Y : Type*} [Finite X] [Finite Y]
    (ω : PMF X) (f : X → Y) (p : Y → ℝ) :
    validity (ω.map f) p = validity ω (p ∘ f) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [validity_eq_sum, validity_eq_sum]
  have hmap : ∀ y : Y, ((ω.map f) y).toReal = ∑ x : X, if f x = y then (ω x).toReal else 0 :=
    fun y ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ ↦ by split <;> simp [ω.apply_ne_top])]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : f x = y
      · simp [h]
      · simp [h, Ne.symm h]
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ (f x)) h

/-- Variance `var(ω, p) = (ω ⊨ p²) - (ω ⊨ p)²` of a real observable `p` in `ω : PMF X`. -/
noncomputable def pmfVar {X : Type*} (ω : PMF X) (p : X → ℝ) : ℝ :=
  validity ω (fun x ↦ p x * p x) - (validity ω p) ^ 2

/-- Definitional equation for `pmfVar`. -/
lemma pmfVar_def {X : Type*} (ω : PMF X) (p : X → ℝ) :
    pmfVar ω p = validity ω (fun x ↦ p x * p x) - (validity ω p) ^ 2 := by rfl

/-- Covariance `cov(ω, p, q) = (ω ⊨ p·q) - (ω ⊨ p)(ω ⊨ q)` of two observables in `ω : PMF X`. -/
noncomputable def pmfCov {X : Type*} (ω : PMF X) (p q : X → ℝ) : ℝ :=
  validity ω (fun x ↦ p x * q x) - validity ω p * validity ω q

/-- Definitional equation for `pmfCov`. -/
lemma pmfCov_def {X : Type*} (ω : PMF X) (p q : X → ℝ) :
    pmfCov ω p q = validity ω (fun x ↦ p x * q x) - validity ω p * validity ω q := by rfl

/-- Covariance of an observable with itself equals its variance. -/
@[simp]
lemma pmfCov_self {X : Type*} (ω : PMF X) (p : X → ℝ) :
    pmfCov ω p p = pmfVar ω p := by
  rw [pmfCov, pmfVar, sq]

/-- Symmetry of `pmfCov`. -/
lemma pmfCov_comm {X : Type*} (ω : PMF X) (p q : X → ℝ) :
    pmfCov ω p q = pmfCov ω q p := by
  simp only [pmfCov, mul_comm]

/-- Bridge between `pmfVar` and Mathlib's `ProbabilityTheory.variance` on `ω.toMeasure`. -/
theorem pmfVar_eq_variance {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : PMF X) (p : X → ℝ) :
    pmfVar ω p = ProbabilityTheory.variance p ω.toMeasure := by
  have hmem : MemLp p 2 ω.toMeasure := MemLp.of_discrete
  rw [ProbabilityTheory.variance_eq_sub hmem, pmfVar, validity_eq_integral, validity_eq_integral]
  congr 1
  simp [sq]

/-- Bridge between `pmfCov` and `ProbabilityTheory.covariance` on `ω.toMeasure`. -/
theorem pmfCov_eq_covariance {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : PMF X) (p q : X → ℝ) :
    pmfCov ω p q = ProbabilityTheory.covariance p q ω.toMeasure := by
  have hp : MemLp p 2 ω.toMeasure := MemLp.of_discrete
  have hq : MemLp q 2 ω.toMeasure := MemLp.of_discrete
  rw [ProbabilityTheory.covariance_eq_sub hp hq, pmfCov, validity_eq_integral,
    validity_eq_integral, validity_eq_integral]
  rfl

/-! ### Tensor products, entanglement, and convolution -/

/-- Parallel (tensor) product `ω ⊗ ρ ∈ PMF (X × Y)` of two distributions. -/
noncomputable def pmfProd {X Y : Type*} (ω : PMF X) (ρ : PMF Y) : PMF (X × Y) :=
  ω.bind fun x ↦ ρ.map fun y ↦ (x, y)

/-- Definitional equation for `pmfProd`. -/
lemma pmfProd_def {X Y : Type*} (ω : PMF X) (ρ : PMF Y) :
    pmfProd ω ρ = ω.bind fun x ↦ ρ.map fun y ↦ (x, y) := by rfl

/-- Pointwise evaluation `(ω ⊗ ρ)(x, y) = ω(x) · ρ(y)`. -/
@[simp]
lemma pmfProd_apply {X Y : Type*} (ω : PMF X) (ρ : PMF Y) (p : X × Y) :
    pmfProd ω ρ p = ω p.1 * ρ p.2 := by
  classical
  rcases p with ⟨x, y⟩
  rw [pmfProd, PMF.bind_apply]
  have hinner : ∀ a : X, (ρ.map fun b ↦ (a, b)) (x, y) = if a = x then ρ y else 0 := fun a ↦ by
    rw [PMF.map_apply]
    by_cases hax : a = x
    · subst hax
      rw [ite_eq_left rfl, tsum_eq_single y]
      · simp
      · intro b hb; simp [hb.symm]
    · rw [ite_eq_right hax]
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      simp [Ne.symm hax]
  simp_rw [hinner]
  rw [tsum_eq_single x]
  · simp
  · intro a ha; simp [ha]

/-- First marginal of a product distribution `ω ⊗ ρ` is `ω`. -/
@[simp]
lemma map_fst_pmfProd {X Y : Type*} (ω : PMF X) (ρ : PMF Y) :
    (pmfProd ω ρ).map Prod.fst = ω := by
  ext x
  rw [PMF.map_fst_apply]
  simp [pmfProd_apply, ENNReal.tsum_mul_left, ρ.tsum_coe]

/-- Second marginal of a product distribution `ω ⊗ ρ` is `ρ`. -/
@[simp]
lemma map_snd_pmfProd {X Y : Type*} (ω : PMF X) (ρ : PMF Y) :
    (pmfProd ω ρ).map Prod.snd = ρ := by
  ext y
  rw [PMF.map_snd_apply]
  simp [pmfProd_apply, ENNReal.tsum_mul_right, ω.tsum_coe]

/-- A joint distribution `τ ∈ PMF (X × Y)` is non-entwined (independent) if it equals the product
of its two marginals. -/
def IsNonEntwined {X Y : Type*} (τ : PMF (X × Y)) : Prop :=
  τ = pmfProd (τ.map Prod.fst) (τ.map Prod.snd)

/-- Definitional equation for `IsNonEntwined`. -/
lemma isNonEntwined_def {X Y : Type*} (τ : PMF (X × Y)) :
    IsNonEntwined τ = (τ = pmfProd (τ.map Prod.fst) (τ.map Prod.snd)) := by rfl

/-- Characterization of `IsNonEntwined`. -/
@[simp]
lemma isNonEntwined_iff {X Y : Type*} (τ : PMF (X × Y)) :
    IsNonEntwined τ ↔ τ = pmfProd (τ.map Prod.fst) (τ.map Prod.snd) := Iff.rfl

/-- Determinant criterion for non-entanglement on `Fin 2 × Fin 2`: `τ` is non-entwined if and only
if `τ(0,0) · τ(1,1) = τ(0,1) · τ(1,0)`. -/
theorem isNonEntwined_fin2_iff (τ : PMF (Fin 2 × Fin 2)) :
    IsNonEntwined τ ↔
      (τ (0, 0)).toReal * (τ (1, 1)).toReal = (τ (0, 1)).toReal * (τ (1, 0)).toReal := by
  have hsum :
      (τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal = 1 := by
    have h := τ.sum_toReal_eq_one
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
    linarith
  have hfst0 : ((τ.map Prod.fst) 0).toReal = (τ (0, 0)).toReal + (τ (0, 1)).toReal := by
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (τ.apply_ne_top _) (τ.apply_ne_top _)]
  have hfst1 : ((τ.map Prod.fst) 1).toReal = (τ (1, 0)).toReal + (τ (1, 1)).toReal := by
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (τ.apply_ne_top _) (τ.apply_ne_top _)]
  have hsnd0 : ((τ.map Prod.snd) 0).toReal = (τ (0, 0)).toReal + (τ (1, 0)).toReal := by
    rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (τ.apply_ne_top _) (τ.apply_ne_top _)]
  have hsnd1 : ((τ.map Prod.snd) 1).toReal = (τ (0, 1)).toReal + (τ (1, 1)).toReal := by
    rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (τ.apply_ne_top _) (τ.apply_ne_top _)]
  constructor
  · intro h
    have h00 : (τ (0, 0)).toReal = ((τ.map Prod.fst) 0).toReal * ((τ.map Prod.snd) 0).toReal := by
      have := congrArg (fun p : PMF (Fin 2 × Fin 2) ↦ (p (0, 0)).toReal) h
      simpa [pmfProd_apply, ENNReal.toReal_mul] using this
    rw [hfst0, hsnd0] at h00
    have hmul : (τ (0, 0)).toReal *
        ((τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal) =
        (τ (0, 0)).toReal := by rw [hsum, mul_one]
    linarith
  · intro hdet
    ext ⟨a, b⟩
    have hpt : (τ (a, b)).toReal = (pmfProd (τ.map Prod.fst) (τ.map Prod.snd) (a, b)).toReal := by
      rw [pmfProd_apply, ENNReal.toReal_mul]
      fin_cases a <;> fin_cases b
      · change (τ (0, 0)).toReal = ((τ.map Prod.fst) 0).toReal * ((τ.map Prod.snd) 0).toReal
        rw [hfst0, hsnd0]
        have hmul : (τ (0, 0)).toReal *
            ((τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal) =
            (τ (0, 0)).toReal := by rw [hsum, mul_one]
        linarith
      · change (τ (0, 1)).toReal = ((τ.map Prod.fst) 0).toReal * ((τ.map Prod.snd) 1).toReal
        rw [hfst0, hsnd1]
        have hmul : (τ (0, 1)).toReal *
            ((τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal) =
            (τ (0, 1)).toReal := by rw [hsum, mul_one]
        linarith
      · change (τ (1, 0)).toReal = ((τ.map Prod.fst) 1).toReal * ((τ.map Prod.snd) 0).toReal
        rw [hfst1, hsnd0]
        have hmul : (τ (1, 0)).toReal *
            ((τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal) =
            (τ (1, 0)).toReal := by rw [hsum, mul_one]
        linarith
      · change (τ (1, 1)).toReal = ((τ.map Prod.fst) 1).toReal * ((τ.map Prod.snd) 1).toReal
        rw [hfst1, hsnd1]
        have hmul : (τ (1, 1)).toReal *
            ((τ (0, 0)).toReal + (τ (0, 1)).toReal + (τ (1, 0)).toReal + (τ (1, 1)).toReal) =
            (τ (1, 1)).toReal := by rw [hsum, mul_one]
        linarith
    exact (ENNReal.toReal_eq_toReal_iff' (τ.apply_ne_top _)
      ((pmfProd (τ.map Prod.fst) (τ.map Prod.snd)).apply_ne_top _)).mp hpt

/-- Convolution of two distributions on an additive commutative monoid `M`:
`pmfConv ω ρ = (ω ⊗ ρ).map (fun (x, y) ↦ x + y)`. -/
noncomputable def pmfConv {M : Type*} [AddCommMonoid M] (ω ρ : PMF M) : PMF M :=
  (pmfProd ω ρ).map fun p ↦ p.1 + p.2

/-- Definitional equation for `pmfConv`. -/
lemma pmfConv_def {M : Type*} [AddCommMonoid M] (ω ρ : PMF M) :
    pmfConv ω ρ = (pmfProd ω ρ).map fun p ↦ p.1 + p.2 := by rfl

/-- Bind expansion of `pmfConv`. -/
lemma pmfConv_eq_bind {M : Type*} [AddCommMonoid M] (ω ρ : PMF M) :
    pmfConv ω ρ = ω.bind fun x ↦ ρ.map fun y ↦ x + y := by
  rw [pmfConv, pmfProd, PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_comp]
  rfl

/-- Commutativity of `pmfConv`. -/
lemma pmfConv_comm {M : Type*} [AddCommMonoid M] (ω ρ : PMF M) :
    pmfConv ω ρ = pmfConv ρ ω := by
  simp only [pmfConv_eq_bind, ← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  congr 1; funext y; congr 1; funext x
  simp [add_comm]

/-- Associativity of `pmfConv`. -/
lemma pmfConv_assoc {M : Type*} [AddCommMonoid M] (ω ρ τ : PMF M) :
    pmfConv (pmfConv ω ρ) τ = pmfConv ω (pmfConv ρ τ) := by
  simp only [pmfConv_eq_bind, ← PMF.bind_pure_comp, PMF.bind_bind]
  congr 1; funext x
  simp only [Function.comp_apply, PMF.pure_bind]
  congr 1; funext y
  congr 1; funext z
  simp [add_assoc]

/-- Right unit law for `pmfConv` with `PMF.pure 0`. -/
@[simp]
lemma pmfConv_pure_zero {M : Type*} [AddCommMonoid M] (ω : PMF M) :
    pmfConv ω (PMF.pure 0) = ω := by
  rw [pmfConv_eq_bind]
  simp [PMF.pure_map, PMF.bind_pure]

/-- Left unit law for `pmfConv` with `PMF.pure 0`. -/
@[simp]
lemma pure_zero_pmfConv {M : Type*} [AddCommMonoid M] (ω : PMF M) :
    pmfConv (PMF.pure 0) ω = ω := by
  rw [pmfConv_comm, pmfConv_pure_zero]

/-- Monoid homomorphisms intertwine `PMF.map` with `pmfConv`. -/
theorem map_pmfConv {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    (f : M →+ M') (ω ρ : PMF M) :
    (pmfConv ω ρ).map f = pmfConv (ω.map f) (ρ.map f) := by
  simp only [pmfConv_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  congr 1; funext x; congr 1; funext y
  exact map_add f x y

/-- Measure bridge: `(pmfConv ω ρ).toMeasure = ω.toMeasure ∗ ρ.toMeasure`. -/
theorem toMeasure_pmfConv {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] (ω ρ : PMF M) :
    (pmfConv ω ρ).toMeasure = ω.toMeasure ∗ ρ.toMeasure := by
  rw [Measure.conv, pmfConv,
    ← PMF.toMeasure_map (fun p : M × M ↦ p.1 + p.2) (pmfProd ω ρ) (measurable_of_countable _)]
  congr 1
  ext s hs
  rw [Measure.prod_apply hs, PMF.toMeasure_apply_eq_tsum _ s,
    MeasureTheory.lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_eq_tsum]
  rw [tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y ↦ ?_
  by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h, pmfProd_apply, mul_comm]

/-- Iterated `K`-fold convolution `K · ω` on an additive commutative monoid `M`. -/
noncomputable def pmfConvPow {M : Type*} [AddCommMonoid M] : ℕ → PMF M → PMF M
  | 0, _ => PMF.pure 0
  | K + 1, ω => pmfConv (pmfConvPow K ω) ω

/-- Definitional recursion for `pmfConvPow`. -/
lemma pmfConvPow_def {M : Type*} [AddCommMonoid M] (K : ℕ) (ω : PMF M) :
    pmfConvPow K ω =
      Nat.rec (PMF.pure 0) (fun _ ih ↦ pmfConv ih ω) K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [pmfConvPow, ih]

/-- Zero-fold convolution is `PMF.pure 0`. -/
@[simp]
lemma pmfConvPow_zero {M : Type*} [AddCommMonoid M] (ω : PMF M) :
    pmfConvPow 0 ω = PMF.pure 0 := by rfl

/-- Recursive step for `pmfConvPow`. -/
@[simp]
lemma pmfConvPow_succ {M : Type*} [AddCommMonoid M] (K : ℕ) (ω : PMF M) :
    pmfConvPow (K + 1) ω = pmfConv (pmfConvPow K ω) ω := by rfl

/-- One-fold convolution is `ω`. -/
lemma pmfConvPow_one {M : Type*} [AddCommMonoid M] (ω : PMF M) :
    pmfConvPow 1 ω = ω := by
  simp [pmfConvPow]

/-- Additivity of iterated convolution powers. -/
theorem pmfConvPow_add {M : Type*} [AddCommMonoid M] (K L : ℕ) (ω : PMF M) :
    pmfConvPow (K + L) ω = pmfConv (pmfConvPow K ω) (pmfConvPow L ω) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, pmfConvPow_succ, ih, pmfConvPow_succ, pmfConv_assoc]

/-- Monoid homomorphisms commute with `pmfConvPow`. -/
theorem map_pmfConvPow {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    (f : M →+ M') (K : ℕ) (ω : PMF M) :
    (pmfConvPow K ω).map f = pmfConvPow K (ω.map f) := by
  induction K with
  | zero => simp [PMF.pure_map]
  | succ K ih =>
    rw [pmfConvPow_succ, map_pmfConv, ih, pmfConvPow_succ]

/-- Measure bridge: `(pmfConvPow K ω).toMeasure = ω.toMeasure.convolutionPower K`. -/
theorem toMeasure_pmfConvPow {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] (K : ℕ) (ω : PMF M) :
    (pmfConvPow K ω).toMeasure = ω.toMeasure.convolutionPower K := by
  induction K with
  | zero => simp [PMF.toMeasure_pure]
  | succ K ih =>
    rw [pmfConvPow_succ, toMeasure_pmfConv, ih, Measure.convolutionPower_succ]

/-! ### Channels and Bayesian inversion (dagger) -/

/-- Pointwise Bayesian inversion (dagger) `c†_ω(y) ∈ PMF X` of a discrete channel `c : X → PMF Y`
with prior `ω : PMF X` at an observation `y : Y` with positive pushforward probability
`(ω.bind c) y ≠ 0`. -/
noncomputable def pmfDaggerAt {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (y : Y)
    (hy : (ω.bind c) y ≠ 0) : PMF X :=
  PMF.normalize (fun x ↦ ω x * c x y)
    (by simpa [PMF.bind_apply] using hy)
    (by
      rw [← PMF.bind_apply]
      exact (ω.bind c).apply_ne_top y)

/-- Definitional evaluation for `pmfDaggerAt`. -/
lemma pmfDaggerAt_def {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (y : Y)
    (hy : (ω.bind c) y ≠ 0) (x : X) :
    pmfDaggerAt c ω y hy x = ω x * c x y / (ω.bind c) y := by
  rw [pmfDaggerAt, PMF.normalize_apply, PMF.bind_apply, div_eq_mul_inv]

/-- Pointwise `ℝ≥0∞` Bayes formula for `pmfDaggerAt`. -/
@[simp]
lemma pmfDaggerAt_apply {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (y : Y)
    (hy : (ω.bind c) y ≠ 0) (x : X) :
    pmfDaggerAt c ω y hy x = ω x * c x y / (ω.bind c) y := by
  rw [pmfDaggerAt, PMF.normalize_apply, PMF.bind_apply, div_eq_mul_inv]

/-- Pointwise real Bayes formula for `pmfDaggerAt`. -/
lemma toReal_pmfDaggerAt_apply {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (y : Y)
    (hy : (ω.bind c) y ≠ 0) (x : X) :
    (pmfDaggerAt c ω y hy x).toReal =
      (ω x).toReal * (c x y).toReal / ((ω.bind c) y).toReal := by
  rw [pmfDaggerAt_apply, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- Total Bayesian inversion channel `c†_ω : Y → PMF X` when `ω.bind c` has full support. -/
noncomputable def pmfDagger {X Y : Type*} (c : X → PMF Y) (ω : PMF X)
    (hsupp : ∀ y, (ω.bind c) y ≠ 0) : Y → PMF X :=
  fun y ↦ pmfDaggerAt c ω y (hsupp y)

/-- Definitional equation for `pmfDagger`. -/
lemma pmfDagger_def {X Y : Type*} (c : X → PMF Y) (ω : PMF X)
    (hsupp : ∀ y, (ω.bind c) y ≠ 0) :
    pmfDagger c ω hsupp = fun y ↦ pmfDaggerAt c ω y (hsupp y) := by rfl

/-- Pointwise evaluation of `pmfDagger`. -/
@[simp]
lemma pmfDagger_apply {X Y : Type*} (c : X → PMF Y) (ω : PMF X)
    (hsupp : ∀ y, (ω.bind c) y ≠ 0) (y : Y) (x : X) :
    pmfDagger c ω hsupp y x = ω x * c x y / (ω.bind c) y :=
  pmfDaggerAt_apply c ω y (hsupp y) x

/-- Measure bridge: on discrete countable standard Borel spaces, `(pmfDaggerAt c ω y hy).toMeasure`
agrees pointwise with Mathlib's canonical posterior kernel `((Kernel.ofPMF c)†ω.toMeasure) y`. -/
theorem toMeasure_pmfDaggerAt_eq_posterior {X Y : Type*} [Countable X] [Nonempty X]
    [MeasurableSpace X] [StandardBorelSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (c : X → PMF Y) (ω : PMF X) (y : Y) (hy : (ω.bind c) y ≠ 0) :
    (pmfDaggerAt c ω y hy).toMeasure = ((Kernel.ofPMF c)†ω.toMeasure) y := by
  classical
  let η : Kernel Y X :=
    Kernel.ofPMF (fun y' ↦ if h : (ω.bind c) y' ≠ 0 then pmfDaggerAt c ω y' h else ω)
  have hcomp : ((Kernel.ofPMF c ∘ₘ ω.toMeasure) ⊗ₘ η) =
      (ω.toMeasure ⊗ₘ Kernel.ofPMF c).map Prod.swap := by
    ext s hs
    have hpush : Kernel.ofPMF c ∘ₘ ω.toMeasure = (ω.bind c).toMeasure :=
      (PMF.toMeasure_bind ω c).symm
    rw [hpush, Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (measurable_swap hs)]
    rw [MeasureTheory.lintegral_countable', MeasureTheory.lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hlhs : ∀ y' : Y, η y' (Prod.mk y' ⁻¹' s) =
        ∑' x : X, if (y', x) ∈ s then
          (if h : (ω.bind c) y' ≠ 0 then ω x * c x y' / (ω.bind c) y' else ω x) else 0 := by
      intro y'
      rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      by_cases hxy : (y', x) ∈ s
      · simp only [Set.indicator_of_mem (show x ∈ Prod.mk y' ⁻¹' s from hxy), hxy, ↓reduceIte]
        split_ifs with h
        · exact pmfDaggerAt_apply c ω y' h x
        · rfl
      · simp [hxy]
    have hrhs : ∀ x : X, Kernel.ofPMF c x (Prod.mk x ⁻¹' (Prod.swap ⁻¹' s)) =
        ∑' y' : Y, if (y', x) ∈ s then c x y' else 0 := by
      intro x
      rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_tsum]
      refine tsum_congr fun y' ↦ ?_
      by_cases hxy : (y', x) ∈ s
      · rw [Set.indicator_of_mem (show y' ∈ Prod.mk x ⁻¹' (Prod.swap ⁻¹' s) from hxy),
          ite_eq_left hxy]
      · rw [Set.indicator_of_notMem (show y' ∉ Prod.mk x ⁻¹' (Prod.swap ⁻¹' s) from hxy),
          ite_eq_right hxy]
    simp_rw [hlhs, hrhs, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun x ↦ tsum_congr fun y' ↦ ?_
    by_cases hxy : (y', x) ∈ s
    · simp only [hxy, ↓reduceIte]
      by_cases hy' : (ω.bind c) y' = 0
      · have hprod0 : ω x * c x y' = 0 := by
          have hle : ω x * c x y' ≤ ∑' a, ω a * c a y' :=
            le_tsum (fun a ↦ ω a * c a y') x
          rw [← PMF.bind_apply, hy'] at hle
          exact le_antisymm hle zero_le
        have hprod0' : c x y' * ω x = 0 := by rwa [mul_comm]
        rw [hy', mul_zero, hprod0']
      · split_ifs with h
        · rw [ENNReal.div_mul_cancel hy' ((ω.bind c).apply_ne_top y'), mul_comm]
        · exact absurd hy' h
    · simp [hxy]
  have hae : η =ᵐ[Kernel.ofPMF c ∘ₘ ω.toMeasure] ((Kernel.ofPMF c)†ω.toMeasure) :=
    ae_eq_posterior_of_compProd_eq hcomp
  have hpos : (Kernel.ofPMF c ∘ₘ ω.toMeasure) {y} ≠ 0 := by
    rw [← PMF.toMeasure_bind, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hy
  have hpt : η y = ((Kernel.ofPMF c)†ω.toMeasure) y := by
    by_contra hne
    exact hpos (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))
  rw [← hpt]
  simp only [η, Kernel.ofPMF_apply]
  split_ifs
  rfl

end Papers.arxiv_2512_04132
