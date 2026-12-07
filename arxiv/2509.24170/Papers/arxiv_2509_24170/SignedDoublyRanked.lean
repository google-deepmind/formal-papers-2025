module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Meyer, "Sign and signed rank tests
   for paired functions", arXiv:2509.24170 (v2), https://arxiv.org/abs/2509.24170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SignedRank
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Signed Doubly Ranked Tests for Paired Functions

This module formalizes Section 4 (and the null-expectation evaluation in Section 6) of Mark J.
Meyer, *Sign and signed rank tests for paired functions* (`arXiv:2509.24170v2`,
`signed_drt.tex`, lines 178–270 and 492).

Under the null hypothesis of no difference between paired functional curves observed on a finite
grid $\mathcal{S} = \{s_1, \dots, s_S\}$, each subject $i \in \{1, \dots, n\}$ yields a difference
curve $d_i(\mathcal{S})$. At each grid point $s$, the signed doubly ranked test (SDRT) forms the
pointwise sign $\mathrm{sign}[d_i(s)]$ and 1-based absolute-value rank $R|d_i(s)|$, averages
signed ranks across $\mathcal{S}$ to produce a scalar summary $t_d[d_i(\mathcal{S})]$ (or
$t^\dagger_d[d_i(\mathcal{S})]$ via three-category indicator vectors when zeros occur), and applies
the one-sample Wilcoxon signed-rank test to the resulting $n$ subject summaries.

Although the gridwise rank $R|d_i(s)|$ couples all $n$ subjects at every grid point, flipping
subject $i$'s entire difference trajectory $d_i(\mathcal{S}) \mapsto -d_i(\mathcal{S})$ preserves
all pointwise magnitudes $|d_j(s)|$ and negates only subject $i$'s summary. Consequently, for
independent subjects with reflection-symmetric difference curves, the vector of subject summaries
is sign-flip invariant, giving unconditional reflection symmetry and mean zero for $W$ and
$W^\dagger$, as well as exact finite-sample Wilcoxon null distributions and moments when the
summaries are almost surely nonzero with distinct magnitudes.

## Main declarations

- **Null distributions & assumptions**: `discreteUniformOneTo`, `uniformThirdSimplex`,
  `signCatVec`, `HasUniformAbsRank`, `HasRademacherSign`, `HasCategoricalSign`,
  `IsSignIndepAbsRank`, and `actualRanks_satisfy_assumptions_of_iid_symmetric`.
- **Remarks**: `remark_exr`, `remark_exc`, `remark_exc_uniform`, and `remark_wts`.
- **Grid summaries & centering**: `sdrtSummaryNoZero`, `sdrtSummaryZero`, `sdrtSummaryRV`,
  `sdrtSummaryCatRV`, `prop_ext`, `prop_ext_concrete`, `prop_extt`, `prop_extt_wts`, and
  `prop_extt_concrete`.
- **Test statistics & null laws**: `sdrtStatNoZero`, `sdrtStatZero`, `sdrtStatPlusNoZero`,
  `sdrtStatPlusZero`, `sdrtSummaryNoZero_flipSubject`, `isSignFlipInvariant_sdrtSummaryNoZero`,
  `sdrtStatNoZero_symmetric_and_mean_zero`, `sdrtStatNoZero_hasLaw_wilcoxonNullLaw`,
  `sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw`, `wilcoxonPlusNullLaw_mean_thirty_four`,
  `integral_sdrtStatPlusNoZero_thirty_four`, and `exists_paired_curves_sdrt_null_witness`.

## Source correspondence

From `signed_drt.tex` (`arXiv:2509.24170v2`):

- Section 4 (`\label{s:sdrt}`, lines 178–184): Signed doubly ranked test overview.
- `\label{a:unif}` (lines 186–188): `discreteUniformOneTo`, `discreteUniformOneTo_def`,
  `isProbabilityMeasure_discreteUniformOneTo`, `integrable_discreteUniformOneTo`,
  `integrable_id_discreteUniformOneTo`, `integral_id_discreteUniformOneTo`, `HasUniformAbsRank`,
  `hasUniformAbsRank_def`, `hasUniformAbsRank_iff`.
- `\label{a:rad}` (lines 190–192): `HasRademacherSign`, `hasRademacherSign_def`,
  `hasRademacherSign_iff`.
- `\label{a:cat}` (lines 194–196): `uniformThirdSimplex`, `uniformThirdSimplex_weights`,
  `signCatVec`, `signCatVec_def`, `signCatVec_neg_one`, `signCatVec_zero`, `signCatVec_one`,
  `measurable_signCatVec`, `HasCategoricalSign`, `hasCategoricalSign_def`,
  `hasCategoricalSign_iff`, `hasCategoricalSign_of_scalar`, `hasCategoricalSign_iff_scalar`.
- `\label{a:ind}` (lines 198–200): `IsSignIndepAbsRank`, `isSignIndepAbsRank_def`,
  `isSignIndepAbsRank_iff`, `actualRanks_satisfy_assumptions_of_iid_symmetric`.
- `\label{rm:exr}` (lines 204–206): `remark_exr`.
- `\label{rm:exc}` (lines 208–210): `remark_exc`, `remark_exc_uniform`.
- `\label{eq:nozeros}` (line 214): `sdrtSummaryNoZero`, `sdrtSummaryNoZero_def`,
  `sdrtSummaryRV`, `sdrtSummaryRV_def`.
- `\label{eq:zeros}` (line 215): `sdrtSummaryZero`, `sdrtSummaryZero_def`,
  `sdrtSummaryCatRV`, `sdrtSummaryCatRV_def`.
- `\label{rm:wts}` (lines 219–223): `remark_wts`, `sdrtSummaryZero_wts_eq_noZero`.
- `\label{prop:ext}` (lines 226–239): `prop_ext`, `prop_ext_concrete`.
- `\label{prop:extt}` (lines 242–258): `prop_extt`, `prop_extt_wts`, `prop_extt_concrete`.
- Section 4, lines 260–270 & Section 6, line 492: `sdrtStatNoZero`, `sdrtStatNoZero_def`,
  `sdrtStatZero`, `sdrtStatZero_def`, `sdrtStatPlusNoZero`, `sdrtStatPlusNoZero_def`,
  `sdrtStatPlusZero`, `sdrtStatPlusZero_def`, `sdrtStatZero_wts_eq_noZero`,
  `sdrtStatPlusZero_wts_eq_noZero`, `sdrtStatNoZero_add_quarter_eq_plus`,
  `sdrtSummaryNoZero_flipSubject`, `isSignFlipInvariant_sdrtSummaryNoZero`,
  `isSignFlipInvariant_sdrtSummaryZero`, `sdrtStatNoZero_symmetric_and_mean_zero`,
  `sdrtStatZero_symmetric_and_mean_zero`, `sdrtStatNoZero_hasLaw_wilcoxonNullLaw`,
  `sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw`, `integral_sdrtStatPlusNoZero`,
  `variance_sdrtStatNoZero`, `variance_sdrtStatPlusNoZero`,
  `sdrtStatZero_hasLaw_wilcoxonNullLaw`, `sdrtStatPlusZero_hasLaw_wilcoxonPlusNullLaw`,
  `integral_sdrtStatPlusZero`, `variance_sdrtStatZero`, `variance_sdrtStatPlusZero`,
  `wilcoxonPlusNullLaw_mean_thirty_four`, `integral_sdrtStatPlusNoZero_thirty_four`,
  `exists_paired_curves_sdrt_null_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_24170

/-! ### Null Distributions and Pointwise Rank/Sign Assumptions -/

section Assumptions

/-- The discrete uniform distribution $\mathcal{U}\{1, \dots, n\}$ on $\{1, \dots, n\} \subset
\mathbb{R}$, defined as the uniform probability measure on the finite image of `{1, ..., n}` in
`ℝ`. -/
@[expose]
def discreteUniformOneTo (n : ℕ) : Measure ℝ :=
  uniformOn (((Finset.Icc 1 n).image Nat.cast : Finset ℝ) : Set ℝ)

/-- Unfolding identity for `discreteUniformOneTo`. -/
lemma discreteUniformOneTo_def (n : ℕ) :
    discreteUniformOneTo n =
      uniformOn (((Finset.Icc 1 n).image Nat.cast : Finset ℝ) : Set ℝ) := rfl

private def finToOneTo (n : ℕ) (k : Fin n) : ℝ := (k : ℝ) + 1

private def finToOneToEmb (n : ℕ) : Fin n ↪ ℝ where
  toFun := finToOneTo n
  inj' _ _ h := Fin.ext (Nat.cast_injective (add_right_cancel h))

private lemma image_Icc_one_eq_map_fin (n : ℕ) :
    ((Finset.Icc 1 n).image Nat.cast : Finset ℝ) = Finset.univ.map (finToOneToEmb n) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ)
    have hm_eq : (m - 1) + 1 = m := by omega
    exact_mod_cast hm_eq
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℕ) + 1, ⟨by omega, k.isLt⟩, ?_⟩
    change (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1; push_cast; rfl

private lemma card_image_Icc_one (n : ℕ) :
    ((Finset.Icc 1 n).image Nat.cast : Finset ℝ).card = n := by
  rw [image_Icc_one_eq_map_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_nat_add_one (n : ℕ) :
    ∑ k : Fin n, ((k : ℝ) + 1) = (n * (n + 1) : ℝ) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)) n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- For `1 ≤ n`, `discreteUniformOneTo n` is a probability measure. -/
theorem isProbabilityMeasure_discreteUniformOneTo {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (discreteUniformOneTo n) := by
  rw [discreteUniformOneTo_def]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    ⟨1, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, Nat.cast_one⟩)⟩

/-- Every real-valued function is integrable with respect to `discreteUniformOneTo n`. -/
theorem integrable_discreteUniformOneTo (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (discreteUniformOneTo n) := by
  rw [discreteUniformOneTo_def]; exact Finset.integrable_uniformOn_finset _ f

/-- The identity function on `ℝ` is integrable with respect to `discreteUniformOneTo n`. -/
theorem integrable_id_discreteUniformOneTo (n : ℕ) :
    Integrable (id : ℝ → ℝ) (discreteUniformOneTo n) :=
  integrable_discreteUniformOneTo n id

/-- For `1 ≤ n`, the expectation of `discreteUniformOneTo n` is `(n + 1) / 2`. -/
theorem integral_id_discreteUniformOneTo {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : ℝ, x ∂discreteUniformOneTo n = (n + 1 : ℝ) / 2 := by
  rw [discreteUniformOneTo_def, Finset.integral_uniformOn_finset, card_image_Icc_one,
    image_Icc_one_eq_map_fin, Finset.sum_map]
  have hsum : ∑ k : Fin n, finToOneToEmb n k = (n * (n + 1) : ℝ) / 2 := sum_fin_nat_add_one n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, smul_eq_mul]; field_simp

/-- The uniform probability vector `(1/3, 1/3, 1/3)` on `Fin 3`. -/
@[expose]
def uniformThirdSimplex : Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three]; norm_num

/-- Each coordinate weight of `uniformThirdSimplex` equals `1 / 3`. -/
@[simp]
lemma uniformThirdSimplex_weights (k : Fin 3) :
    uniformThirdSimplex.weights k = (1 / 3 : ℝ≥0) := by
  simp [uniformThirdSimplex]

/-- Three-category one-hot indicator vector encoding `-1`, `0`, and `1` in `Fin 3 → ℝ`. -/
@[expose]
def signCatVec (g : ℝ) : Fin 3 → ℝ :=
  ![if g = -1 then 1 else 0, if g = 0 then 1 else 0, if g = 1 then 1 else 0]

/-- Unfolding identity for `signCatVec`. -/
lemma signCatVec_def (g : ℝ) :
    signCatVec g = ![if g = -1 then 1 else 0, if g = 0 then 1 else 0, if g = 1 then 1 else 0] := rfl

/-- Evaluation of `signCatVec` at `-1`. -/
@[simp]
lemma signCatVec_neg_one : signCatVec (-1) = ![(1 : ℝ), 0, 0] := by
  ext i; fin_cases i <;> simp [signCatVec]; norm_num

/-- Evaluation of `signCatVec` at `0`. -/
@[simp]
lemma signCatVec_zero : signCatVec 0 = ![(0 : ℝ), 1, 0] := by
  ext i; fin_cases i <;> simp [signCatVec]

/-- Evaluation of `signCatVec` at `1`. -/
@[simp]
lemma signCatVec_one : signCatVec 1 = ![(0 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp [signCatVec]; norm_num

/-- `signCatVec` is Borel measurable from `ℝ` to `Fin 3 → ℝ`. -/
@[fun_prop]
lemma measurable_signCatVec : Measurable signCatVec := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i <;> dsimp [signCatVec] <;>
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pointwise absolute-rank variable `absRankRV` follows the discrete uniform law
$\mathcal{U}\{1, \dots, n\}$. -/
@[expose]
def HasUniformAbsRank (n : ℕ) (absRankRV : Ω → ℝ) (P : Measure Ω) : Prop :=
  HasLaw absRankRV (discreteUniformOneTo n) P

/-- Unfolding identity for `HasUniformAbsRank`. -/
lemma hasUniformAbsRank_def (n : ℕ) (absRankRV : Ω → ℝ) (P : Measure Ω) :
    HasUniformAbsRank n absRankRV P = HasLaw absRankRV (discreteUniformOneTo n) P := rfl

/-- Characterization of `HasUniformAbsRank`. -/
@[simp, grind =]
lemma hasUniformAbsRank_iff (n : ℕ) (absRankRV : Ω → ℝ) (P : Measure Ω) :
    HasUniformAbsRank n absRankRV P ↔ HasLaw absRankRV (discreteUniformOneTo n) P := Iff.rfl

/-- In the absence of zeros, the pointwise sign variable `signRV` follows the Rademacher law
$\mathcal{R}(1/2)$. -/
@[expose]
def HasRademacherSign (signRV : Ω → ℝ) (P : Measure Ω) : Prop :=
  HasLaw signRV TauCeti.Probability.rademacherMeasure P

/-- Unfolding identity for `HasRademacherSign`. -/
lemma hasRademacherSign_def (signRV : Ω → ℝ) (P : Measure Ω) :
    HasRademacherSign signRV P = HasLaw signRV TauCeti.Probability.rademacherMeasure P := rfl

/-- Characterization of `HasRademacherSign`. -/
@[simp, grind =]
lemma hasRademacherSign_iff (signRV : Ω → ℝ) (P : Measure Ω) :
    HasRademacherSign signRV P ↔ HasLaw signRV TauCeti.Probability.rademacherMeasure P := Iff.rfl

/-- In the presence of zeros, the three-category sign vector `signVecRV` follows the categorical
one-hot distribution with probability vector `p`. -/
@[expose]
def HasCategoricalSign (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (signVecRV : Ω → Fin 3 → ℝ) (P : Measure Ω) : Prop :=
  HasLaw signVecRV
    ((TauCeti.Probability.categoricalMeasure p).map (fun k : Fin 3 ↦ Pi.single k (1 : ℝ))) P

/-- Unfolding identity for `HasCategoricalSign`. -/
lemma hasCategoricalSign_def (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (signVecRV : Ω → Fin 3 → ℝ) (P : Measure Ω) :
    HasCategoricalSign p signVecRV P =
      HasLaw signVecRV
        ((TauCeti.Probability.categoricalMeasure p).map (fun k : Fin 3 ↦ Pi.single k (1 : ℝ))) P :=
  rfl

/-- Characterization of `HasCategoricalSign`. -/
@[simp, grind =]
lemma hasCategoricalSign_iff (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (signVecRV : Ω → Fin 3 → ℝ) (P : Measure Ω) :
    HasCategoricalSign p signVecRV P ↔
      HasLaw signVecRV
        ((TauCeti.Probability.categoricalMeasure p).map (fun k : Fin 3 ↦ Pi.single k (1 : ℝ))) P :=
  Iff.rfl

private lemma signCatVec_comp_val :
    signCatVec ∘ (![-1, 0, 1] : Fin 3 → ℝ) = fun k : Fin 3 ↦ Pi.single k (1 : ℝ) := by
  funext k; fin_cases k <;> ext i <;> fin_cases i <;> simp [signCatVec] <;> norm_num

private lemma scalarOfCatVec_comp_piSingle :
    (fun v : Fin 3 → ℝ ↦ -v 0 + v 2) ∘ (fun k : Fin 3 ↦ Pi.single k (1 : ℝ)) =
      (![-1, 0, 1] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp

/-- When a scalar sign variable `signRV` has categorical law on `{-1, 0, 1}` with weights `p`,
any vector variable almost surely equal to `signCatVec ∘ signRV` satisfies `HasCategoricalSign`. -/
theorem hasCategoricalSign_of_scalar
    {p : Convexity.StdSimplex ℝ≥0 (Fin 3)} {signVecRV : Ω → Fin 3 → ℝ}
    {signRV : Ω → ℝ} {P : Measure Ω}
    (hsign : HasLaw signRV ((TauCeti.Probability.categoricalMeasure p).map ![-1, 0, 1]) P)
    (hvec : signVecRV =ᵐ[P] signCatVec ∘ signRV) :
    HasCategoricalSign p signVecRV P := by
  rw [hasCategoricalSign_def]
  have hcomp :
      HasLaw (signCatVec ∘ signRV)
        (((TauCeti.Probability.categoricalMeasure p).map ![-1, 0, 1]).map signCatVec) P :=
    (hasLaw_map measurable_signCatVec.aemeasurable).comp hsign
  rw [Measure.map_map measurable_signCatVec (measurable_of_finite _),
    signCatVec_comp_val] at hcomp
  exact hcomp.congr hvec

/-- Equivalence between `HasCategoricalSign` for `signVecRV =ᵐ[P] signCatVec ∘ signRV` and the
three-category scalar sign law on `{-1, 0, 1}`. -/
theorem hasCategoricalSign_iff_scalar
    {p : Convexity.StdSimplex ℝ≥0 (Fin 3)} {signVecRV : Ω → Fin 3 → ℝ}
    {signRV : Ω → ℝ} {P : Measure Ω}
    (hmeas : AEMeasurable signRV P) (hvec : signVecRV =ᵐ[P] signCatVec ∘ signRV) :
    HasCategoricalSign p signVecRV P ↔
      HasLaw signRV ((TauCeti.Probability.categoricalMeasure p).map ![-1, 0, 1]) P := by
  refine ⟨fun hcat ↦ ?_, fun hsign ↦ hasCategoricalSign_of_scalar hsign hvec⟩
  rw [hasCategoricalSign_def] at hcat
  have hcomp :
      HasLaw (signCatVec ∘ signRV)
        ((TauCeti.Probability.categoricalMeasure p).map (fun k : Fin 3 ↦ Pi.single k (1 : ℝ))) P :=
    hcat.congr hvec.symm
  let toScalar : (Fin 3 → ℝ) → ℝ := fun v ↦ -v 0 + v 2
  have htoScalar_meas : Measurable toScalar :=
    (measurable_pi_apply 0).neg.add (measurable_pi_apply 2)
  have hscalar_law :
      HasLaw (toScalar ∘ (signCatVec ∘ signRV))
        ((TauCeti.Probability.categoricalMeasure p).map ![-1, 0, 1]) P := by
    have h1 := (hasLaw_map htoScalar_meas.aemeasurable).comp hcomp
    rwa [Measure.map_map htoScalar_meas (measurable_of_finite _),
      scalarOfCatVec_comp_piSingle] at h1
  let Svec : Set (Fin 3 → ℝ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  have hSvec_meas : MeasurableSet Svec :=
    (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).measurableSet
  have hae_cat :
      ∀ᵐ v ∂((TauCeti.Probability.categoricalMeasure p).map
        (fun k : Fin 3 ↦ Pi.single k (1 : ℝ))), v ∈ Svec := by
    refine (ae_map_iff (measurable_of_finite _).aemeasurable hSvec_meas).2 ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    fin_cases k
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> rfl)
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> rfl))
    · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> rfl))
  rw [← hcomp.map_eq] at hae_cat
  have hae_eq : signRV =ᵐ[P] toScalar ∘ (signCatVec ∘ signRV) := by
    refine ((ae_map_iff hcomp.aemeasurable hSvec_meas).mp hae_cat).mono fun ω hω ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h | h | h
    · have h0 : signCatVec (signRV ω) 0 = 1 := by simpa using congrFun h 0
      have hm1 : signRV ω = -1 := by by_contra hne; simp [signCatVec, hne] at h0
      simp [toScalar, hm1]
    · have h1 : signCatVec (signRV ω) 1 = 1 := by simpa using congrFun h 1
      have hz : signRV ω = 0 := by by_contra hne; simp [signCatVec, hne] at h1
      simp [toScalar, hz]
    · have h2 : signCatVec (signRV ω) 2 = 1 := by simpa using congrFun h 2
      have hp1 : signRV ω = 1 := by by_contra hne; simp [signCatVec, hne] at h2
      simp [toScalar, hp1]
  exact ⟨hmeas, (hscalar_law.congr hae_eq).map_eq⟩

/-- Independence between the pointwise sign variable `signRV` and the pointwise absolute-rank
variable `absRankRV`. -/
@[expose]
def IsSignIndepAbsRank {β : Type*} [MeasurableSpace β]
    (signRV : Ω → β) (absRankRV : Ω → ℝ) (P : Measure Ω) : Prop :=
  IndepFun signRV absRankRV P

/-- Unfolding identity for `IsSignIndepAbsRank`. -/
lemma isSignIndepAbsRank_def {β : Type*} [MeasurableSpace β]
    (signRV : Ω → β) (absRankRV : Ω → ℝ) (P : Measure Ω) :
    IsSignIndepAbsRank signRV absRankRV P = IndepFun signRV absRankRV P := rfl

/-- Characterization of `IsSignIndepAbsRank`. -/
@[simp, grind =]
lemma isSignIndepAbsRank_iff {β : Type*} [MeasurableSpace β]
    (signRV : Ω → β) (absRankRV : Ω → ℝ) (P : Measure Ω) :
    IsSignIndepAbsRank signRV absRankRV P ↔ IndepFun signRV absRankRV P := Iff.rfl

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_vec_abs (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ fun l : Fin n ↦ |x l|) := by
  simp_rw [← Real.norm_eq_abs]
  exact Measurable.of_eval fun l ↦ (measurable_pi_apply l).norm

private lemma measurable_update_neg {n : ℕ} {β : Type*}
    [MeasurableSpace β] [Neg β] [MeasurableNeg β] {X : Ω → Fin n → β}
    (hX : ∀ j, Measurable (fun ω ↦ X ω j)) (i : Fin n) :
    Measurable (fun ω ↦ Function.update (X ω) i (-X ω i)) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j = i
  · subst j
    have heq : (fun ω ↦ Function.update (X ω) i (-X ω i) i) = fun ω ↦ -X ω i := by ext ω; simp
    rw [heq]; exact (hX i).neg
  · have heq : (fun ω ↦ Function.update (X ω) i (-X ω i) j) = fun ω ↦ X ω j := by
      ext ω; simp [hj]
    rw [heq]; exact hX j

private lemma ae_injective_abs_of_ae_ne {n : ℕ}
    {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (habs : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ᵐ ω ∂P, |D ω j₁| ≠ |D ω j₂|) :
    ∀ᵐ ω ∂P, Function.Injective (fun l : Fin n ↦ |D ω l|) := by
  have hae_pairs : ∀ᵐ ω ∂P, ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → |D ω j₁| ≠ |D ω j₂| := by
    rw [ae_all_iff]; intro j₁; rw [ae_all_iff]; intro j₂
    by_cases hne : j₁ = j₂
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
    · exact (habs j₁ j₂ hne).mono fun _ hω _ ↦ hω
  exact hae_pairs.mono fun ω hω j₁ j₂ heq ↦ by_contra fun hne ↦ hω j₁ j₂ hne heq

private lemma sampleRank_abs_flip_coord {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    ProbabilityTheory.sampleRank (fun j ↦ |(Function.update x i (-x i)) j|) k =
      ProbabilityTheory.sampleRank (fun j ↦ |x j|) k := by
  have habs : (fun j : Fin n ↦ |(Function.update x i (-x i)) j|) = (fun j : Fin n ↦ |x j|) := by
    ext j; by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [habs]

private lemma measure_eq_of_finset_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (s : Finset α)
    (hμ : μ (s : Set α)ᶜ = 0) (hν : ν (s : Set α)ᶜ = 0)
    (hpt : ∀ x ∈ s, μ {x} = ν {x}) : μ = ν := by
  classical
  refine Measure.ext fun A _ ↦ ?_
  have hinter : A ∩ (s : Set α) = ((s.filter (· ∈ A) : Finset α) : Set α) := by
    ext x; simp [and_comm]
  rw [← measure_inter_conull hμ, ← measure_inter_conull hν, hinter,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x hx ↦ hpt x (Finset.mem_filter.mp hx).1

private lemma map_flip_coord_eq_of_symm {n : ℕ}
    {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun j ω ↦ D ω j) P)
    (hmeas : ∀ j, Measurable (fun ω ↦ D ω j))
    (hsym : ∀ j, P.map (fun ω ↦ -D ω j) = P.map (fun ω ↦ D ω j))
    (i : Fin n) :
    P.map (fun ω ↦ Function.update (D ω) i (-D ω i)) = P.map D := by
  have hinv := ProbabilityTheory.isSignFlipInvariant_of_iIndepFun hindep hmeas hsym
  let ε : Fin n → ℝ := Function.update (fun _ ↦ 1) i (-1)
  have hε : ∀ j, ε j = 1 ∨ ε j = -1 := fun j ↦ by by_cases hj : j = i <;> simp [ε, hj]
  have hfun : (fun ω j ↦ ε j * D ω j) = (fun ω ↦ Function.update (D ω) i (-D ω i)) := by
    ext ω j; by_cases hj : j = i
    · subst j; simp [ε]
    · simp [ε, hj]
  rw [← hfun]
  exact hinv ε hε

private lemma map_perm_eq_of_iid {n : ℕ}
    {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun j ω ↦ D ω j) P)
    (hident : ∀ j₁ j₂ : Fin n, IdentDistrib (fun ω ↦ D ω j₁) (fun ω ↦ D ω j₂) P P)
    (σ : Equiv.Perm (Fin n)) :
    P.map (fun ω j ↦ D ω (σ j)) = P.map D :=
  (IdentDistrib.pi (fun j ↦ hident (σ j) j) (hindep.precomp σ.injective) hindep).map_eq

private lemma sampleRank_injective_sum_indicator {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective (fun l : Fin n ↦ |x l|)) (m : ℝ) :
    (∀ l : Fin n, ProbabilityTheory.sampleRank (fun l' ↦ |x l'|) l ∈
      ((Finset.Icc 1 n).image Nat.cast : Finset ℝ)) ∧
    (∑ l : Fin n,
      (if ProbabilityTheory.sampleRank (fun l' ↦ |x l'|) l = m then (1 : ℝ) else 0)) =
      if m ∈ ((Finset.Icc 1 n).image Nat.cast : Finset ℝ) then 1 else 0 := by
  let perm : Equiv.Perm (Fin n) := Tuple.sort (fun l : Fin n ↦ |x l|)
  have hrank (l : Fin n) :
      ProbabilityTheory.sampleRank (fun l' ↦ |x l'|) l = finToOneToEmb n (perm.symm l) := by
    rw [ProbabilityTheory.sampleRank_eq_sort_symm_of_injective hx l]; rfl
  refine ⟨fun l ↦ ?_, ?_⟩
  · rw [hrank l, image_Icc_one_eq_map_fin]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · split_ifs with hm
    · rw [image_Icc_one_eq_map_fin, Finset.mem_map] at hm
      obtain ⟨k, _, rfl⟩ := hm
      rw [Finset.sum_eq_single (perm k)]
      · simp [hrank (perm k)]
      · intro l _ hl
        rw [hrank l, ite_eq_right_iff]
        exact fun heq ↦ absurd (perm.symm_apply_eq.mp ((finToOneToEmb n).injective heq)) hl
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right_iff]
      intro heq
      rw [← heq, hrank l, image_Icc_one_eq_map_fin] at hm
      exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ _)) hm

private lemma actualRanks_marginal_uniform {n : ℕ}
    (hn : 1 ≤ n) {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun j ω ↦ D ω j) P)
    (hident : ∀ j₁ j₂ : Fin n, IdentDistrib (fun ω ↦ D ω j₁) (fun ω ↦ D ω j₂) P P)
    (hmeas : ∀ j, Measurable (fun ω ↦ D ω j))
    (habs : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ᵐ ω ∂P, |D ω j₁| ≠ |D ω j₂|)
    (i : Fin n) :
    P.map (fun ω ↦ ProbabilityTheory.sampleRank (fun l ↦ |D ω l|) i) =
      discreteUniformOneTo n := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Sn : Finset ℝ := (Finset.Icc 1 n).image Nat.cast
  have hD_meas : Measurable D := Measurable.of_eval hmeas
  let R : Fin n → Ω → ℝ := fun l ω ↦ ProbabilityTheory.sampleRank (fun l' ↦ |D ω l'|) l
  have hR_meas (l : Fin n) : Measurable (R l) :=
    (ProbabilityTheory.measurable_sampleRank l).comp ((measurable_vec_abs n).comp hD_meas)
  have hR_map (l : Fin n) : P.map (R l) = P.map (R i) := by
    let σ : Equiv.Perm (Fin n) := Equiv.swap i l
    let rk : (Fin n → ℝ) → ℝ := fun x ↦ ProbabilityTheory.sampleRank (fun l' ↦ |x l'|) i
    have h1 : R l = rk ∘ (fun ω j ↦ D ω (σ j)) := by
      ext ω; simp only [R, rk, Function.comp_apply]
      rw [← Equiv.swap_apply_left i l,
        ← ProbabilityTheory.sampleRank_comp_perm (fun l' ↦ |D ω l'|) σ]; rfl
    have hm_inner : Measurable (fun ω j ↦ D ω (σ j)) := Measurable.of_eval fun j ↦ hmeas (σ j)
    have hm_outer : Measurable rk :=
      (ProbabilityTheory.measurable_sampleRank i).comp (measurable_vec_abs n)
    calc P.map (R l)
        = (P.map (fun ω j ↦ D ω (σ j))).map rk := by
            rw [h1, ← Measure.map_map hm_outer hm_inner]
      _ = P.map (R i) := by
            rw [map_perm_eq_of_iid hindep hident σ, Measure.map_map hm_outer hD_meas]; rfl
  let μ : Measure ℝ := P.map (R i)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hR_meas i) MeasurableSet.univ]; simp⟩
  have hSn_ne : (Sn : Set ℝ).Nonempty :=
    ⟨1, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, Nat.cast_one⟩)⟩
  have hunif_prob : IsProbabilityMeasure (discreteUniformOneTo n) :=
    isProbabilityMeasure_discreteUniformOneTo hn
  have hpt (m : ℝ) : μ {m} = discreteUniformOneTo n {m} := by
    have hterm (l : Fin n) : ∫ ω, (if R l ω = m then (1 : ℝ) else 0) ∂P = μ.real {m} := by
      have hind_eq : (fun ω ↦ if R l ω = m then (1 : ℝ) else 0) =
          fun ω ↦ ({m} : Set ℝ).indicator 1 (R l ω) := by ext ω; simp [Set.indicator_apply]
      rw [hind_eq, ← integral_map (hR_meas l).aemeasurable
        (measurable_one.indicator (measurableSet_singleton m)).aestronglyMeasurable,
        hR_map l, integral_indicator_one (measurableSet_singleton m)]
    have hint_l (l : Fin n) : Integrable (fun ω ↦ if R l ω = m then (1 : ℝ) else 0) P :=
      (integrable_const (1 : ℝ)).mono'
        (Measurable.ite (measurableSet_eq_fun (hR_meas l) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
        (.of_forall fun ω ↦ by split_ifs <;> simp)
    have hsum_int : (n : ℝ) * μ.real {m} = if m ∈ Sn then (1 : ℝ) else 0 := by
      have h1 : (n : ℝ) * μ.real {m} =
          ∫ ω, (∑ l : Fin n, if R l ω = m then (1 : ℝ) else 0) ∂P := by
        rw [integral_finsetSum _ fun l _ ↦ hint_l l]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1, integral_congr_ae ((ae_injective_abs_of_ae_ne habs).mono fun ω hω ↦
          (sampleRank_injective_sum_indicator hω m).2),
        integral_const, probReal_univ, one_smul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (measureReal_eq_measureReal_iff (measure_ne_top μ {m}) (measure_ne_top _ {m})).mp ?_
    simp_rw [measureReal_def]
    rw [discreteUniformOneTo_def, Finset.uniformOn_coe_finset_apply_singleton, card_image_Icc_one]
    by_cases hm : m ∈ Sn
    · rw [ite_eq_left hm] at hsum_int ⊢
      have hreal : μ.real {m} = (n : ℝ)⁻¹ := by
        calc μ.real {m} = ((n : ℝ) * μ.real {m}) / n := by field_simp
          _ = 1 / n := by rw [hsum_int]
          _ = (n : ℝ)⁻¹ := one_div _
      rw [measureReal_def] at hreal; rw [hreal]; simp
    · rw [ite_eq_right hm] at hsum_int ⊢
      have hreal : μ.real {m} = 0 := by
        rcases mul_eq_zero.mp hsum_int with h | h; · exact absurd h hn_ne
        · exact h
      rw [measureReal_def] at hreal; rw [hreal]; simp
  have hμ_supp : μ (Sn : Set ℝ)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (Finset.measurableSet Sn), ← sum_measure_singleton]
    have hsum1 : ∑ m ∈ Sn, μ {m} = ∑ _m ∈ Sn, (n : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hpt m, discreteUniformOneTo_def, Finset.uniformOn_coe_finset_apply_singleton,
        card_image_Icc_one, ite_eq_left hm]
    rw [hsum1, Finset.sum_const, card_image_Icc_one, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)]
  have hunif_supp : discreteUniformOneTo n (Sn : Set ℝ)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (Finset.measurableSet Sn), discreteUniformOneTo_def]
    exact uniformOn_self (Finset.finite_toSet _) hSn_ne
  exact measure_eq_of_finset_support Sn hμ_supp hunif_supp fun m _ ↦ hpt m

private lemma actualRanks_sign_flip_event_symm {n : ℕ}
    {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun j ω ↦ D ω j) P)
    (hmeas : ∀ j, Measurable (fun ω ↦ D ω j))
    (hsym : ∀ j, P.map (fun ω ↦ -D ω j) = P.map (fun ω ↦ D ω j))
    (i : Fin n) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | Real.sign (D ω i) = 1 ∧
        ProbabilityTheory.sampleRank (fun l ↦ |D ω l|) i ∈ B} =
      P {ω | Real.sign (D ω i) = -1 ∧
        ProbabilityTheory.sampleRank (fun l ↦ |D ω l|) i ∈ B} := by
  have hD_meas : Measurable D := Measurable.of_eval hmeas
  have hS_meas : Measurable (fun x : Fin n → ℝ ↦ Real.sign (x i)) :=
    measurable_real_sign.comp (measurable_pi_apply i)
  have hR_meas : Measurable (fun x : Fin n → ℝ ↦ ProbabilityTheory.sampleRank (fun l ↦ |x l|) i) :=
    (ProbabilityTheory.measurable_sampleRank i).comp (measurable_vec_abs n)
  let Apos : Set (Fin n → ℝ) :=
    {x | Real.sign (x i) = 1 ∧ ProbabilityTheory.sampleRank (fun l ↦ |x l|) i ∈ B}
  let Aneg : Set (Fin n → ℝ) :=
    {x | Real.sign (x i) = -1 ∧ ProbabilityTheory.sampleRank (fun l ↦ |x l|) i ∈ B}
  have hApos_meas : MeasurableSet Apos :=
    (measurableSet_eq_fun hS_meas measurable_const).inter (hR_meas hB)
  have hpre : (fun ω ↦ Function.update (D ω) i (-D ω i)) ⁻¹' Apos = D ⁻¹' Aneg := by
    ext ω
    simp only [Set.mem_preimage, Apos, Aneg, Set.mem_ofPred_eq, Function.update_self,
      Real.sign_neg, sampleRank_abs_flip_coord]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; norm_num, h2⟩⟩
  change P (D ⁻¹' Apos) = P (D ⁻¹' Aneg)
  rw [← Measure.map_apply hD_meas hApos_meas, ← map_flip_coord_eq_of_symm hindep hmeas hsym i,
    Measure.map_apply (measurable_update_neg hmeas i) hApos_meas, hpre]

/-- On i.i.d. reflection-symmetric random variables `D : Ω → Fin n → ℝ` (`1 ≤ n`) that are
almost surely nonzero with almost surely distinct magnitudes, the empirical sign
`fun ω ↦ Real.sign (D ω i)` and empirical absolute rank
`fun ω ↦ ProbabilityTheory.sampleRank (fun j ↦ |D ω j|) i` satisfy `HasRademacherSign`,
`HasUniformAbsRank`, and `IsSignIndepAbsRank`. -/
theorem actualRanks_satisfy_assumptions_of_iid_symmetric
    {n : ℕ} (hn : 1 ≤ n) {D : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun j ω ↦ D ω j) P)
    (hident : ∀ j₁ j₂ : Fin n, IdentDistrib (fun ω ↦ D ω j₁) (fun ω ↦ D ω j₂) P P)
    (hmeas : ∀ j, Measurable (fun ω ↦ D ω j))
    (hsym : ∀ j, P.map (fun ω ↦ -D ω j) = P.map (fun ω ↦ D ω j))
    (hzero : ∀ j, ∀ᵐ ω ∂P, D ω j ≠ 0)
    (habs : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ᵐ ω ∂P, |D ω j₁| ≠ |D ω j₂|)
    (i : Fin n) :
    HasRademacherSign (fun ω ↦ Real.sign (D ω i)) P ∧
      HasUniformAbsRank n (fun ω ↦ ProbabilityTheory.sampleRank (fun j ↦ |D ω j|) i) P ∧
      IsSignIndepAbsRank (fun ω ↦ Real.sign (D ω i))
        (fun ω ↦ ProbabilityTheory.sampleRank (fun j ↦ |D ω j|) i) P := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ Real.sign (D ω i)
  let R : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleRank (fun j ↦ |D ω j|) i
  have hS_meas : Measurable S := measurable_real_sign.comp (hmeas i)
  have hR_meas : Measurable R :=
    (ProbabilityTheory.measurable_sampleRank i).comp
      ((measurable_vec_abs n).comp (Measurable.of_eval hmeas))
  have hR_law : P.map R = discreteUniformOneTo n :=
    actualRanks_marginal_uniform hn hindep hident hmeas habs i
  have hae_sign : ∀ᵐ ω ∂P, S ω = 1 ∨ S ω = -1 := by
    refine (hzero i).mono fun ω hω ↦ ?_
    rcases lt_trichotomy (D ω i) 0 with hneg | hz | hpos
    · exact Or.inr (Real.sign_of_neg hneg)
    · exact absurd hz hω
    · exact Or.inl (Real.sign_of_pos hpos)
  have hhalf (B : Set ℝ) (hB : MeasurableSet B) :
      P {ω | S ω = 1 ∧ R ω ∈ B} = (2 : ℝ≥0∞)⁻¹ * P (R ⁻¹' B) ∧
        P {ω | S ω = -1 ∧ R ω ∈ B} = (2 : ℝ≥0∞)⁻¹ * P (R ⁻¹' B) := by
    have hsym_B := actualRanks_sign_flip_event_symm hindep hmeas hsym i hB
    have hneg_m : MeasurableSet {ω | S ω = -1 ∧ R ω ∈ B} :=
      (measurableSet_eq_fun hS_meas measurable_const).inter (hR_meas hB)
    have hdisj : Disjoint {ω | S ω = 1 ∧ R ω ∈ B} {ω | S ω = -1 ∧ R ω ∈ B} := by
      rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩; linarith
    have hunion : ({ω | S ω = 1 ∧ R ω ∈ B} ∪ {ω | S ω = -1 ∧ R ω ∈ B}) =ᵐ[P] R ⁻¹' B := by
      filter_upwards [hae_sign] with ω hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_preimage]
      rcases hω with hω | hω
      · exact ⟨fun h ↦ h.elim And.right And.right, fun hr ↦ Or.inl ⟨hω, hr⟩⟩
      · exact ⟨fun h ↦ h.elim And.right And.right, fun hr ↦ Or.inr ⟨hω, hr⟩⟩
    have hsum : P {ω | S ω = 1 ∧ R ω ∈ B} + P {ω | S ω = -1 ∧ R ω ∈ B} = P (R ⁻¹' B) := by
      rw [← measure_union hdisj hneg_m, measure_congr hunion]
    have h2 : 2 * P {ω | S ω = 1 ∧ R ω ∈ B} = P (R ⁻¹' B) := by rw [two_mul, ← hsum, hsym_B]
    have hpos_eq : P {ω | S ω = 1 ∧ R ω ∈ B} = (2 : ℝ≥0∞)⁻¹ * P (R ⁻¹' B) := by
      rw [← h2, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact ⟨hpos_eq, hsym_B.symm.trans hpos_eq⟩
  have hfactor (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P (S ⁻¹' A ∩ R ⁻¹' B) = TauCeti.Probability.rademacherMeasure A * P (R ⁻¹' B) := by
    let E₁ : Set Ω := {ω | S ω = 1 ∧ R ω ∈ B}
    let E₂ : Set Ω := {ω | S ω = -1 ∧ R ω ∈ B}
    have hE₂_m : MeasurableSet E₂ :=
      (measurableSet_eq_fun hS_meas measurable_const).inter (hR_meas hB)
    have hdisj : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩; linarith
    have hdisj_ite : Disjoint (if (1 : ℝ) ∈ A then E₁ else ∅) (if (-1 : ℝ) ∈ A then E₂ else ∅) := by
      split_ifs <;> simp [hdisj]
    have hmeas_ite : MeasurableSet (if (-1 : ℝ) ∈ A then E₂ else ∅) := by
      split_ifs; exacts [hE₂_m, MeasurableSet.empty]
    have hae :
        S ⁻¹' A ∩ R ⁻¹' B =ᵐ[P]
          (if (1 : ℝ) ∈ A then E₁ else ∅) ∪ (if (-1 : ℝ) ∈ A then E₂ else ∅) := by
      filter_upwards [hae_sign] with ω hω
      rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_union]
      rcases hω with hω | hω
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        by_cases h1 : (1 : ℝ) ∈ A <;> by_cases hm1 : (-1 : ℝ) ∈ A <;>
          simp [E₁, E₂, hω, h1, hm1, hne]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        by_cases h1 : (1 : ℝ) ∈ A <;> by_cases hm1 : (-1 : ℝ) ∈ A <;>
          simp [E₁, E₂, hω, h1, hm1, hne]
    have hite_meas (p : Prop) [Decidable p] (E : Set Ω) :
        P (if p then E else ∅) = if p then P E else 0 := by split_ifs <;> simp
    have hite_mul (p : Prop) [Decidable p] (a b : ℝ≥0∞) :
        (if p then a * b else 0) = (if p then a else 0) * b := by split_ifs <;> simp
    have hradA :
        TauCeti.Probability.rademacherMeasure A =
          (if (1 : ℝ) ∈ A then (2 : ℝ≥0∞)⁻¹ else 0) +
            (if (-1 : ℝ) ∈ A then (2 : ℝ≥0∞)⁻¹ else 0) := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp [Measure.dirac_apply' _ hA, Set.indicator_apply, add_comm]
    rw [measure_congr hae, measure_union hdisj_ite hmeas_ite, hite_meas, hite_meas,
      (hhalf B hB).1, (hhalf B hB).2, hite_mul, hite_mul, ← add_mul, ← hradA]
  have hS_law : P.map S = TauCeti.Probability.rademacherMeasure := by
    refine Measure.ext fun A hA ↦ ?_
    have h := hfactor A Set.univ hA MeasurableSet.univ
    simpa [Measure.map_apply hS_meas hA] using h
  refine ⟨⟨hS_meas.aemeasurable, hS_law⟩, ⟨hR_meas.aemeasurable, hR_law⟩, ?_⟩
  rw [isSignIndepAbsRank_def, indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  rw [hfactor A B hA hB, ← hS_law, Measure.map_apply hS_meas hA]

end Assumptions

/-! ### Null Expectations and Weight Recovery Remarks -/

section Remarks

/-- Under `HasRademacherSign`, the pointwise sign variable has expectation zero. -/
theorem remark_exr {Ω : Type*} [MeasurableSpace Ω] {signRV : Ω → ℝ} {P : Measure Ω}
    (hsign : HasRademacherSign signRV P) :
    ∫ ω, signRV ω ∂P = 0 := by
  rw [(hasRademacherSign_iff signRV P).mp hsign |>.integral_eq,
    TauCeti.Probability.integral_id_rademacherMeasure]

/-- Under `HasCategoricalSign p`, each coordinate of the three-category sign vector has
expectation equal to the corresponding simplex weight `p.weights k`. -/
theorem remark_exc {Ω : Type*} [MeasurableSpace Ω]
    {p : Convexity.StdSimplex ℝ≥0 (Fin 3)} {signVecRV : Ω → Fin 3 → ℝ} {P : Measure Ω}
    (hcat : HasCategoricalSign p signVecRV P) (k : Fin 3) :
    ∫ ω, signVecRV ω k ∂P = (p.weights k : ℝ) := by
  have hlaw := (hasCategoricalSign_iff p signVecRV P).mp hcat
  change ∫ ω, ((fun v : Fin 3 → ℝ ↦ v k) ∘ signVecRV) ω ∂P = (p.weights k : ℝ)
  rw [hlaw.integral_comp (measurable_pi_apply k).aestronglyMeasurable,
    integral_map (φ := fun j : Fin 3 ↦ Pi.single j (1 : ℝ)) (f := fun v : Fin 3 → ℝ ↦ v k)
      (measurable_of_finite _).aemeasurable (measurable_pi_apply k).aestronglyMeasurable,
    TauCeti.Probability.integral_categoricalMeasure]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Under `HasCategoricalSign uniformThirdSimplex`, each coordinate of the three-category sign
vector has expectation `1 / 3`. -/
theorem remark_exc_uniform {Ω : Type*} [MeasurableSpace Ω]
    {signVecRV : Ω → Fin 3 → ℝ} {P : Measure Ω}
    (hcat : HasCategoricalSign uniformThirdSimplex signVecRV P) (k : Fin 3) :
    ∫ ω, signVecRV ω k ∂P = 1 / 3 := by
  rw [remark_exc hcat k, uniformThirdSimplex_weights]; norm_num

/-- Taking the inner product of `signCatVec g` with the canonical weight vector `![-1, 0, 1]`
recovers `g` for every `g ∈ {-1, 0, 1}`. -/
theorem remark_wts {g : ℝ} (hg : g = -1 ∨ g = 0 ∨ g = 1) :
    ∑ k : Fin 3, (![-1, 0, 1] : Fin 3 → ℝ) k * signCatVec g k = g := by
  rw [Fin.sum_univ_three]
  rcases hg with rfl | rfl | rfl <;> simp [signCatVec] <;> norm_num

private lemma real_sign_mem (x : ℝ) :
    Real.sign x = -1 ∨ Real.sign x = 0 ∨ Real.sign x = 1 := by
  rcases lt_trichotomy x 0 with hneg | hz | hpos
  · exact Or.inl (Real.sign_of_neg hneg)
  · rw [hz, Real.sign_zero]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Real.sign_of_pos hpos))

end Remarks

/-! ### Gridwise Signed-Rank Summaries and Null Centering -/

section Summaries

variable {n S : ℕ}

/-- Subject `i`'s signed-rank grid summary `t_d[d_i(S)]` in the absence of zeros: the average over
the `S` grid points of `Real.sign (d i s) * sampleRank (fun j ↦ |d j s|) i`. -/
@[expose]
def sdrtSummaryNoZero (d : Fin n → Fin S → ℝ) (i : Fin n) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S,
    Real.sign (d i s) * ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i

/-- Unfolding identity for `sdrtSummaryNoZero`. -/
lemma sdrtSummaryNoZero_def (d : Fin n → Fin S → ℝ) (i : Fin n) :
    sdrtSummaryNoZero d i =
      (1 / (S : ℝ)) * ∑ s : Fin S,
        Real.sign (d i s) * ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i := rfl

/-- Subject `i`'s weighted three-category signed-rank grid summary `t†_d[d_i(S)]` allowing zeros:
the average over `S` grid points of `(∑ k, w k * signCatVec (Real.sign (d i s)) k) * R|d_i(s)|`. -/
@[expose]
def sdrtSummaryZero (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) (i : Fin n) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S,
    (∑ k : Fin 3, w k * signCatVec (Real.sign (d i s)) k) *
      ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i

/-- Unfolding identity for `sdrtSummaryZero`. -/
lemma sdrtSummaryZero_def (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) (i : Fin n) :
    sdrtSummaryZero w d i =
      (1 / (S : ℝ)) * ∑ s : Fin S,
        (∑ k : Fin 3, w k * signCatVec (Real.sign (d i s)) k) *
          ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i := rfl

/-- Under the canonical weights `![-1, 0, 1]`, `sdrtSummaryZero` coincides with
`sdrtSummaryNoZero` for all real sample matrices `d`. -/
theorem sdrtSummaryZero_wts_eq_noZero (d : Fin n → Fin S → ℝ) (i : Fin n) :
    sdrtSummaryZero ![-1, 0, 1] d i = sdrtSummaryNoZero d i := by
  rw [sdrtSummaryZero_def, sdrtSummaryNoZero_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [remark_wts (real_sign_mem (d i s))]

/-- Random-variable formulation of the zero-free signed-rank grid summary across `s : Fin S`. -/
@[expose]
def sdrtSummaryRV {Ω : Type*} (signRV absRankRV : Fin S → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S, signRV s ω * absRankRV s ω

/-- Unfolding identity for `sdrtSummaryRV`. -/
lemma sdrtSummaryRV_def {Ω : Type*} (signRV absRankRV : Fin S → Ω → ℝ) (ω : Ω) :
    sdrtSummaryRV signRV absRankRV ω =
      (1 / (S : ℝ)) * ∑ s : Fin S, signRV s ω * absRankRV s ω := rfl

/-- Random-variable formulation of the weighted three-category signed-rank grid summary across
`s : Fin S`. -/
@[expose]
def sdrtSummaryCatRV {Ω : Type*} (w : Fin 3 → ℝ)
    (signVecRV : Fin S → Ω → Fin 3 → ℝ) (absRankRV : Fin S → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S, (∑ k : Fin 3, w k * signVecRV s ω k) * absRankRV s ω

/-- Unfolding identity for `sdrtSummaryCatRV`. -/
lemma sdrtSummaryCatRV_def {Ω : Type*} (w : Fin 3 → ℝ)
    (signVecRV : Fin S → Ω → Fin 3 → ℝ) (absRankRV : Fin S → Ω → ℝ) (ω : Ω) :
    sdrtSummaryCatRV w signVecRV absRankRV ω =
      (1 / (S : ℝ)) * ∑ s : Fin S, (∑ k : Fin 3, w k * signVecRV s ω k) * absRankRV s ω := rfl

private lemma measurable_grid_absRank (i : Fin n) (s : Fin S) :
    Measurable (fun d : Fin n → Fin S → ℝ ↦ ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i) := by
  have habs : Measurable (fun d : Fin n → Fin S → ℝ ↦ fun j : Fin n ↦ |d j s|) := by
    simp_rw [← Real.norm_eq_abs]
    exact Measurable.of_eval fun j ↦ ((measurable_pi_apply s).comp (measurable_pi_apply j)).norm
  exact (ProbabilityTheory.measurable_sampleRank i).comp habs

/-- For each subject `i`, `d ↦ sdrtSummaryNoZero d i` is Borel measurable. -/
theorem measurable_sdrtSummaryNoZero (i : Fin n) :
    Measurable (fun d : Fin n → Fin S → ℝ ↦ sdrtSummaryNoZero d i) := by
  rw [funext fun d ↦ sdrtSummaryNoZero_def d i]
  refine (Finset.measurable_sum _ fun s _ ↦ ?_).const_mul (1 / (S : ℝ))
  exact (measurable_real_sign.comp ((measurable_pi_apply s).comp (measurable_pi_apply i))).mul
    (measurable_grid_absRank i s)

/-- The vector map `d ↦ sdrtSummaryNoZero d` is Borel measurable on `Fin n → Fin S → ℝ`. -/
theorem measurable_sdrtSummaryNoZero_vec :
    Measurable (fun d : Fin n → Fin S → ℝ ↦ sdrtSummaryNoZero d) :=
  Measurable.of_eval measurable_sdrtSummaryNoZero

/-- For each subject `i` and weight vector `w`, `d ↦ sdrtSummaryZero w d i` is Borel
measurable. -/
theorem measurable_sdrtSummaryZero (w : Fin 3 → ℝ) (i : Fin n) :
    Measurable (fun d : Fin n → Fin S → ℝ ↦ sdrtSummaryZero w d i) := by
  rw [funext fun d ↦ sdrtSummaryZero_def w d i]
  refine (Finset.measurable_sum _ fun s _ ↦ ?_).const_mul (1 / (S : ℝ))
  have hsign : Measurable (fun d : Fin n → Fin S → ℝ ↦ Real.sign (d i s)) :=
    measurable_real_sign.comp ((measurable_pi_apply s).comp (measurable_pi_apply i))
  have hwt : Measurable (fun d : Fin n → Fin S → ℝ ↦
      ∑ k : Fin 3, w k * signCatVec (Real.sign (d i s)) k) :=
    Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp (measurable_signCatVec.comp hsign)).const_mul (w k)
  exact hwt.mul (measurable_grid_absRank i s)

/-- The vector map `d ↦ sdrtSummaryZero w d` is Borel measurable on `Fin n → Fin S → ℝ`. -/
theorem measurable_sdrtSummaryZero_vec (w : Fin 3 → ℝ) :
    Measurable (fun d : Fin n → Fin S → ℝ ↦ sdrtSummaryZero w d) :=
  Measurable.of_eval (measurable_sdrtSummaryZero w)

private lemma integral_grid_avg_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin S → Ω → ℝ} (hint : ∀ s, Integrable (f s) P) (hzero : ∀ s, ∫ ω, f s ω ∂P = 0) :
    ∫ ω, (1 / (S : ℝ)) * ∑ s : Fin S, f s ω ∂P = 0 := by
  rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ hint s]; simp [hzero]

/-- Under the gridwise uniform absolute-rank, Rademacher sign, and independence assumptions
(`1 ≤ n`), the signed-rank grid summary `sdrtSummaryRV` has expectation zero. -/
theorem prop_ext {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    {signRV absRankRV : Fin S → Ω → ℝ} {P : Measure Ω}
    (hrank : ∀ s : Fin S, HasUniformAbsRank n (absRankRV s) P)
    (hsign : ∀ s : Fin S, HasRademacherSign (signRV s) P)
    (hindep : ∀ s : Fin S, IsSignIndepAbsRank (signRV s) (absRankRV s) P) :
    ∫ ω, sdrtSummaryRV signRV absRankRV ω ∂P = 0 := by
  rw [funext fun ω ↦ sdrtSummaryRV_def signRV absRankRV ω]
  refine integral_grid_avg_zero (fun s ↦ ?_) (fun s ↦ ?_)
  · exact ((isSignIndepAbsRank_iff _ _ _).mp (hindep s)).integrable_mul
      (((hasRademacherSign_iff _ _).mp (hsign s)).integrable
        (TauCeti.Probability.integrable_rademacherMeasure id))
      (((hasUniformAbsRank_iff _ _ _).mp (hrank s)).integrable
        (integrable_id_discreteUniformOneTo n))
  · rw [((isSignIndepAbsRank_iff _ _ _).mp (hindep s)).integral_fun_mul_eq_mul_integral
        ((hasRademacherSign_iff _ _).mp (hsign s)).aemeasurable.aestronglyMeasurable
        ((hasUniformAbsRank_iff _ _ _).mp (hrank s)).aemeasurable.aestronglyMeasurable,
      remark_exr (hsign s), ((hasUniformAbsRank_iff _ _ _).mp (hrank s)).integral_eq,
      integral_id_discreteUniformOneTo hn, zero_mul]

/-- For paired difference curves `D : Ω → Fin n → Fin S → ℝ` whose subject trajectories are
sign-flip invariant, the concrete signed-rank summary `sdrtSummaryNoZero (D ω) i` has
expectation zero for every subject `i` (even when ties or zeros occur). -/
theorem prop_ext_concrete {Ω : Type*} [MeasurableSpace Ω]
    {D : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
    (hD : Measurable D)
    (hflip : ∀ i : Fin n, P.map (fun ω ↦ Function.update (D ω) i (-D ω i)) = P.map D)
    (i : Fin n) :
    ∫ ω, sdrtSummaryNoZero (D ω) i ∂P = 0 := by
  have hflip_meas : Measurable (fun ω ↦ Function.update (D ω) i (-D ω i)) :=
    measurable_update_neg (fun j ↦ (measurable_pi_apply j).comp hD) i
  have hneg_summary (d : Fin n → Fin S → ℝ) :
      sdrtSummaryNoZero (Function.update d i (-d i)) i = -sdrtSummaryNoZero d i := by
    rw [sdrtSummaryNoZero_def, sdrtSummaryNoZero_def, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have habs :
        (fun j : Fin n ↦ |(Function.update d i (-d i)) j s|) = (fun j : Fin n ↦ |d j s|) := by
      ext j; by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    rw [Function.update_self, Pi.neg_apply, Real.sign_neg, habs]; ring
  have hsum_meas := measurable_sdrtSummaryNoZero (n := n) (S := S) i
  have hint_eq : ∫ ω, -sdrtSummaryNoZero (D ω) i ∂P = ∫ ω, sdrtSummaryNoZero (D ω) i ∂P := by
    have hcomp : (fun ω ↦ -sdrtSummaryNoZero (D ω) i) =
        fun ω ↦ (fun d ↦ sdrtSummaryNoZero d i) (Function.update (D ω) i (-D ω i)) := by
      ext ω; exact (hneg_summary (D ω)).symm
    change ∫ ω, -sdrtSummaryNoZero (D ω) i ∂P = ∫ ω, (fun d ↦ sdrtSummaryNoZero d i) (D ω) ∂P
    rw [hcomp, ← integral_map hflip_meas.aemeasurable hsum_meas.aestronglyMeasurable, hflip i,
      integral_map hD.aemeasurable hsum_meas.aestronglyMeasurable]
  rw [integral_neg] at hint_eq; linarith

/-- Under the gridwise uniform absolute-rank, uniform three-category sign, and independence
assumptions (`1 ≤ n`), the weighted summary `sdrtSummaryCatRV w` has expectation zero whenever
`w 0 + w 1 + w 2 = 0`. -/
theorem prop_extt {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    {w : Fin 3 → ℝ} (hw : w 0 + w 1 + w 2 = 0)
    {signVecRV : Fin S → Ω → Fin 3 → ℝ} {absRankRV : Fin S → Ω → ℝ} {P : Measure Ω}
    (hrank : ∀ s : Fin S, HasUniformAbsRank n (absRankRV s) P)
    (hcat : ∀ s : Fin S, HasCategoricalSign uniformThirdSimplex (signVecRV s) P)
    (hindep : ∀ s : Fin S, IsSignIndepAbsRank (signVecRV s) (absRankRV s) P) :
    ∫ ω, sdrtSummaryCatRV w signVecRV absRankRV ω ∂P = 0 := by
  have hint_coord (s : Fin S) (k : Fin 3) : Integrable (fun ω ↦ signVecRV s ω k) P := by
    have hlaw := (hasCategoricalSign_iff uniformThirdSimplex (signVecRV s) P).mp (hcat s)
    exact hlaw.integrable_comp
      ((integrable_map_measure (measurable_pi_apply k).aestronglyMeasurable
        (measurable_of_finite _).aemeasurable).2 Integrable.of_finite)
  have hindep_coord (s : Fin S) (k : Fin 3) :
      IndepFun (fun ω ↦ signVecRV s ω k) (absRankRV s) P :=
    ((isSignIndepAbsRank_iff _ _ _).mp (hindep s)).comp (measurable_pi_apply k) measurable_id
  have hint_prod (s : Fin S) (k : Fin 3) :
      Integrable (fun ω ↦ w k * (signVecRV s ω k * absRankRV s ω)) P :=
    ((hindep_coord s k).integrable_mul (hint_coord s k)
      (((hasUniformAbsRank_iff _ _ _).mp (hrank s)).integrable
        (integrable_id_discreteUniformOneTo n))).const_mul (w k)
  have hrew (s : Fin S) :
      (fun ω ↦ (∑ k : Fin 3, w k * signVecRV s ω k) * absRankRV s ω) =
        fun ω ↦ ∑ k : Fin 3, w k * (signVecRV s ω k * absRankRV s ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [funext fun ω ↦ sdrtSummaryCatRV_def w signVecRV absRankRV ω]
  refine integral_grid_avg_zero
    (fun s ↦ by rw [hrew s]; exact integrable_finsetSum _ fun k _ ↦ hint_prod s k)
    (fun s ↦ ?_)
  rw [hrew s, integral_finsetSum _ fun k _ ↦ hint_prod s k]
  have hcoord (k : Fin 3) :
      ∫ ω, w k * (signVecRV s ω k * absRankRV s ω) ∂P =
        w k * ((1 / 3 : ℝ) * ((n + 1 : ℝ) / 2)) := by
    rw [integral_const_mul,
      (hindep_coord s k).integral_fun_mul_eq_mul_integral
        (hint_coord s k).aestronglyMeasurable
        ((hasUniformAbsRank_iff _ _ _).mp (hrank s)).aemeasurable.aestronglyMeasurable,
      remark_exc_uniform (hcat s) k,
      ((hasUniformAbsRank_iff _ _ _).mp (hrank s)).integral_eq,
      integral_id_discreteUniformOneTo hn]
  simp_rw [hcoord, Fin.sum_univ_three]
  calc w 0 * ((1 / 3 : ℝ) * ((n + 1 : ℝ) / 2)) +
        w 1 * ((1 / 3 : ℝ) * ((n + 1 : ℝ) / 2)) +
        w 2 * ((1 / 3 : ℝ) * ((n + 1 : ℝ) / 2))
      = (w 0 + w 1 + w 2) * ((1 / 3 : ℝ) * ((n + 1 : ℝ) / 2)) := by ring
    _ = 0 := by rw [hw, zero_mul]

/-- Specialization of `prop_extt` to the canonical weight vector `![-1, 0, 1]`. -/
theorem prop_extt_wts {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    {signVecRV : Fin S → Ω → Fin 3 → ℝ} {absRankRV : Fin S → Ω → ℝ} {P : Measure Ω}
    (hrank : ∀ s : Fin S, HasUniformAbsRank n (absRankRV s) P)
    (hcat : ∀ s : Fin S, HasCategoricalSign uniformThirdSimplex (signVecRV s) P)
    (hindep : ∀ s : Fin S, IsSignIndepAbsRank (signVecRV s) (absRankRV s) P) :
    ∫ ω, sdrtSummaryCatRV ![-1, 0, 1] signVecRV absRankRV ω ∂P = 0 :=
  prop_extt hn (by norm_num) hrank hcat hindep

/-- For paired difference curves `D : Ω → Fin n → Fin S → ℝ` under subject-wise sign-flip
invariance (even with zeros and ties), `sdrtSummaryZero ![-1, 0, 1] (D ω) i` has expectation
zero for every subject `i`. -/
theorem prop_extt_concrete {Ω : Type*} [MeasurableSpace Ω]
    {D : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
    (hD : Measurable D)
    (hflip : ∀ i : Fin n, P.map (fun ω ↦ Function.update (D ω) i (-D ω i)) = P.map D)
    (i : Fin n) :
    ∫ ω, sdrtSummaryZero ![-1, 0, 1] (D ω) i ∂P = 0 := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero]; exact prop_ext_concrete hD hflip i

end Summaries

/-! ### Signed Doubly Ranked Test Statistics and Finite-Sample Null Distributions -/

section TestStatistics

variable {n S : ℕ}

/-- The signed doubly ranked test statistic $W$ without zeros, obtained by applying the
two-sided Wilcoxon signed-rank statistic to the subject summaries `sdrtSummaryNoZero d`. -/
@[expose]
def sdrtStatNoZero (d : Fin n → Fin S → ℝ) : ℝ :=
  ProbabilityTheory.wilcoxonSignedRank (sdrtSummaryNoZero d)

/-- Unfolding identity for `sdrtStatNoZero`. -/
lemma sdrtStatNoZero_def (d : Fin n → Fin S → ℝ) :
    sdrtStatNoZero d = ProbabilityTheory.wilcoxonSignedRank (sdrtSummaryNoZero d) := rfl

/-- The signed doubly ranked test statistic $W^\dagger$ allowing zeros, obtained by applying the
two-sided Wilcoxon signed-rank statistic to `sdrtSummaryZero w d`. -/
@[expose]
def sdrtStatZero (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) : ℝ :=
  ProbabilityTheory.wilcoxonSignedRank (sdrtSummaryZero w d)

/-- Unfolding identity for `sdrtStatZero`. -/
lemma sdrtStatZero_def (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) :
    sdrtStatZero w d = ProbabilityTheory.wilcoxonSignedRank (sdrtSummaryZero w d) := rfl

/-- The one-sided positive signed doubly ranked test statistic $W^+$ without zeros, obtained by
applying `ProbabilityTheory.wilcoxonSignedRankPlus` to `sdrtSummaryNoZero d`. -/
@[expose]
def sdrtStatPlusNoZero (d : Fin n → Fin S → ℝ) : ℝ :=
  ProbabilityTheory.wilcoxonSignedRankPlus (sdrtSummaryNoZero d)

/-- Unfolding identity for `sdrtStatPlusNoZero`. -/
lemma sdrtStatPlusNoZero_def (d : Fin n → Fin S → ℝ) :
    sdrtStatPlusNoZero d = ProbabilityTheory.wilcoxonSignedRankPlus (sdrtSummaryNoZero d) := rfl

/-- The one-sided positive signed doubly ranked test statistic $W^{\dagger+}$ allowing zeros,
obtained by applying `ProbabilityTheory.wilcoxonSignedRankPlus` to `sdrtSummaryZero w d`. -/
@[expose]
def sdrtStatPlusZero (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) : ℝ :=
  ProbabilityTheory.wilcoxonSignedRankPlus (sdrtSummaryZero w d)

/-- Unfolding identity for `sdrtStatPlusZero`. -/
lemma sdrtStatPlusZero_def (w : Fin 3 → ℝ) (d : Fin n → Fin S → ℝ) :
    sdrtStatPlusZero w d = ProbabilityTheory.wilcoxonSignedRankPlus (sdrtSummaryZero w d) := rfl

private lemma sdrtSummaryZero_vec_wts_eq_noZero (d : Fin n → Fin S → ℝ) :
    sdrtSummaryZero ![-1, 0, 1] d = sdrtSummaryNoZero d :=
  funext fun i ↦ sdrtSummaryZero_wts_eq_noZero d i

/-- Under `w = ![-1, 0, 1]`, `sdrtStatZero` agrees with `sdrtStatNoZero`. -/
theorem sdrtStatZero_wts_eq_noZero (d : Fin n → Fin S → ℝ) :
    sdrtStatZero ![-1, 0, 1] d = sdrtStatNoZero d := by
  rw [sdrtStatZero_def, sdrtStatNoZero_def, sdrtSummaryZero_vec_wts_eq_noZero]

/-- Under `w = ![-1, 0, 1]`, `sdrtStatPlusZero` agrees with `sdrtStatPlusNoZero`. -/
theorem sdrtStatPlusZero_wts_eq_noZero (d : Fin n → Fin S → ℝ) :
    sdrtStatPlusZero ![-1, 0, 1] d = sdrtStatPlusNoZero d := by
  rw [sdrtStatPlusZero_def, sdrtStatPlusNoZero_def, sdrtSummaryZero_vec_wts_eq_noZero]

/-- When all subject summaries `sdrtSummaryNoZero d i` are nonzero, shifting `sdrtStatNoZero d`
by `n * (n + 1) / 4` yields `sdrtStatPlusNoZero d`. -/
theorem sdrtStatNoZero_add_quarter_eq_plus {d : Fin n → Fin S → ℝ}
    (hd : ∀ i, sdrtSummaryNoZero d i ≠ 0) :
    sdrtStatNoZero d + (n * (n + 1) : ℝ) / 4 = sdrtStatPlusNoZero d :=
  ProbabilityTheory.wilcoxonSignedRank_add_quarter_eq_plus hd

private lemma sdrtSummaryNoZero_smul_signs (d : Fin n → Fin S → ℝ)
    {ε : Fin n → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (i : Fin n) :
    sdrtSummaryNoZero (fun j s ↦ ε j * d j s) i = ε i * sdrtSummaryNoZero d i := by
  have habs (s : Fin S) :
      (fun j : Fin n ↦ |ε j * d j s|) = (fun j : Fin n ↦ |d j s|) := by
    ext j; rcases hε j with h | h <;> simp [h]
  have hsign (s : Fin S) : Real.sign (ε i * d i s) = ε i * Real.sign (d i s) := by
    rcases hε i with h | h <;> simp [h, Real.sign_neg]
  rw [sdrtSummaryNoZero_def, sdrtSummaryNoZero_def]
  have hmul :
      ε i * ((1 / (S : ℝ)) * ∑ s : Fin S,
        Real.sign (d i s) * ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i) =
      (1 / (S : ℝ)) * ∑ s : Fin S,
        ε i * (Real.sign (d i s) * ProbabilityTheory.sampleRank (fun j ↦ |d j s|) i) := by
    rw [← mul_assoc, mul_comm (ε i) (1 / (S : ℝ)), mul_assoc, Finset.mul_sum]
  rw [hmul]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [habs s, hsign s, mul_assoc]

/-- Flipping subject `i`'s trajectory (`Function.update d i (-d i)`) negates
`sdrtSummaryNoZero d i` and leaves `sdrtSummaryNoZero d k` unchanged for `k ≠ i`. -/
theorem sdrtSummaryNoZero_flipSubject (d : Fin n → Fin S → ℝ) (i : Fin n) :
    sdrtSummaryNoZero (Function.update d i (-d i)) i = -sdrtSummaryNoZero d i ∧
      ∀ k : Fin n, k ≠ i →
        sdrtSummaryNoZero (Function.update d i (-d i)) k = sdrtSummaryNoZero d k := by
  let ε : Fin n → ℝ := Function.update (fun _ ↦ 1) i (-1)
  have hε : ∀ j, ε j = 1 ∨ ε j = -1 := fun j ↦ by by_cases hj : j = i <;> simp [ε, hj]
  have hfun : (fun j s ↦ ε j * d j s) = Function.update d i (-d i) := by
    ext j s; by_cases hj : j = i
    · subst j; simp [ε]
    · simp [ε, hj]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [← hfun, sdrtSummaryNoZero_smul_signs d hε i]; simp [ε]
  · rw [← hfun, sdrtSummaryNoZero_smul_signs d hε k]; simp [ε, hk]

section NullLaws

variable {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
  (hindep : iIndepFun (fun i ω ↦ D ω i) P)
  (hmeas : ∀ i, Measurable (fun ω ↦ D ω i))
  (hsym : ∀ i, P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i))

include hindep hmeas hsym

/-- If the paired difference curves `D : Ω → Fin n → Fin S → ℝ` have independent subjects, each
measurable and reflection-symmetric, then the vector of subject summaries
`fun ω ↦ sdrtSummaryNoZero (D ω)` is sign-flip invariant (even though `sampleRank` couples all
subjects at each grid point). -/
theorem isSignFlipInvariant_sdrtSummaryNoZero :
    ProbabilityTheory.IsSignFlipInvariant (fun ω ↦ sdrtSummaryNoZero (D ω)) P := by
  rw [ProbabilityTheory.isSignFlipInvariant_iff]
  intro ε hε
  let Y : Fin n → Ω → (Fin S → ℝ) := fun i ω s ↦ ε i * D ω i s
  have hY_meas (i : Fin n) : Measurable (fun f : Fin S → ℝ ↦ fun s : Fin S ↦ ε i * f s) :=
    Measurable.of_eval fun s ↦
      Measurable.const_mul (f := fun f : Fin S → ℝ ↦ f s) (measurable_pi_apply s) (ε i)
  have hY_ind : iIndepFun Y P := hindep.comp (fun i (f : Fin S → ℝ) s ↦ ε i * f s) hY_meas
  have hid : ∀ i, IdentDistrib (Y i) (fun ω ↦ D ω i) P P := fun i ↦ by
    refine ⟨((hY_meas i).comp (hmeas i)).aemeasurable, (hmeas i).aemeasurable, ?_⟩
    rcases hε i with h1 | hm1
    · have hfun : Y i = fun ω ↦ D ω i := by ext ω s; simp [Y, h1]
      rw [hfun]
    · have hfun : Y i = fun ω ↦ -D ω i := by ext ω s; simp [Y, hm1]
      rw [hfun, hsym i]
  have hD_map : P.map (fun ω i ↦ Y i ω) = P.map D :=
    (IdentDistrib.pi hid hY_ind hindep).map_eq
  have hcomp : (fun ω i ↦ ε i * sdrtSummaryNoZero (D ω) i) =
      (fun d ↦ sdrtSummaryNoZero d) ∘ (fun ω i ↦ Y i ω) := by
    ext ω i; exact (sdrtSummaryNoZero_smul_signs (D ω) hε i).symm
  have hY_vec_meas : Measurable (fun ω i ↦ Y i ω) :=
    Measurable.of_eval fun i ↦ (hY_meas i).comp (hmeas i)
  have hD_meas : Measurable D := Measurable.of_eval hmeas
  rw [hcomp, ← Measure.map_map measurable_sdrtSummaryNoZero_vec hY_vec_meas, hD_map,
    Measure.map_map measurable_sdrtSummaryNoZero_vec hD_meas]
  rfl

/-- Sign-flip invariance of `sdrtSummaryZero ![-1, 0, 1] (D ω)` under independent
reflection-symmetric subject trajectories. -/
theorem isSignFlipInvariant_sdrtSummaryZero :
    ProbabilityTheory.IsSignFlipInvariant (fun ω ↦ sdrtSummaryZero ![-1, 0, 1] (D ω)) P := by
  simpa only [sdrtSummaryZero_vec_wts_eq_noZero] using
    isSignFlipInvariant_sdrtSummaryNoZero hindep hmeas hsym

/-- Under independent reflection-symmetric subject trajectories, `sdrtStatNoZero (D ω)` has a
reflection-symmetric distribution around `0` and expectation `0` unconditionally (even when ties
or zeros occur). -/
theorem sdrtStatNoZero_symmetric_and_mean_zero :
    P.map (fun ω ↦ -sdrtStatNoZero (D ω)) = P.map (fun ω ↦ sdrtStatNoZero (D ω)) ∧
      ∫ ω, sdrtStatNoZero (D ω) ∂P = 0 := by
  have hinv := isSignFlipInvariant_sdrtSummaryNoZero hindep hmeas hsym
  have hsum_meas : Measurable (fun ω ↦ sdrtSummaryNoZero (D ω)) :=
    measurable_sdrtSummaryNoZero_vec.comp (Measurable.of_eval hmeas)
  exact ⟨ProbabilityTheory.wilcoxonSignedRank_neg_map_eq hinv hsum_meas,
    ProbabilityTheory.integral_wilcoxonSignedRank_eq_zero hinv hsum_meas⟩

/-- Under independent reflection-symmetric subject trajectories, `sdrtStatZero ![-1, 0, 1] (D ω)`
has a reflection-symmetric distribution around `0` and expectation `0` unconditionally (even when
ties or zeros occur). -/
theorem sdrtStatZero_symmetric_and_mean_zero :
    P.map (fun ω ↦ -sdrtStatZero ![-1, 0, 1] (D ω)) =
        P.map (fun ω ↦ sdrtStatZero ![-1, 0, 1] (D ω)) ∧
      ∫ ω, sdrtStatZero ![-1, 0, 1] (D ω) ∂P = 0 := by
  simp_rw [sdrtStatZero_wts_eq_noZero]
  exact sdrtStatNoZero_symmetric_and_mean_zero hindep hmeas hsym

section NoZeroDist

variable (hzero : ∀ᵐ ω ∂P, ∀ i, sdrtSummaryNoZero (D ω) i ≠ 0)
  (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |sdrtSummaryNoZero (D ω) i| ≠ |sdrtSummaryNoZero (D ω) j|)

include hzero habs

/-- Exact finite-sample null distribution of `sdrtStatNoZero (D ω)`: under independent
reflection-symmetric subject trajectories whose summaries are almost surely nonzero with distinct
magnitudes, `sdrtStatNoZero (D ω)` follows `ProbabilityTheory.wilcoxonNullLaw n`. -/
theorem sdrtStatNoZero_hasLaw_wilcoxonNullLaw :
    HasLaw (fun ω ↦ sdrtStatNoZero (D ω)) (ProbabilityTheory.wilcoxonNullLaw n) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact ProbabilityTheory.hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant
    (isSignFlipInvariant_sdrtSummaryNoZero hindep hmeas hsym)
    (measurable_sdrtSummaryNoZero_vec.comp (Measurable.of_eval hmeas)) hzero habs

/-- Exact finite-sample null distribution of `sdrtStatPlusNoZero (D ω)`: under the hypotheses of
`sdrtStatNoZero_hasLaw_wilcoxonNullLaw`, `sdrtStatPlusNoZero (D ω)` follows
`ProbabilityTheory.wilcoxonPlusNullLaw n`. -/
theorem sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw :
    HasLaw (fun ω ↦ sdrtStatPlusNoZero (D ω)) (ProbabilityTheory.wilcoxonPlusNullLaw n) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact ProbabilityTheory.hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant
    (isSignFlipInvariant_sdrtSummaryNoZero hindep hmeas hsym)
    (measurable_sdrtSummaryNoZero_vec.comp (Measurable.of_eval hmeas)) hzero habs

/-- Null expectation `n * (n + 1) / 4` of the one-sided positive signed doubly ranked statistic
`sdrtStatPlusNoZero (D ω)`. -/
theorem integral_sdrtStatPlusNoZero :
    ∫ ω, sdrtStatPlusNoZero (D ω) ∂P = (n * (n + 1) : ℝ) / 4 := by
  rw [(sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hindep hmeas hsym hzero habs).integral_eq,
    ProbabilityTheory.integral_id_wilcoxonPlusNullLaw n]

/-- Null variance `n * (n + 1) * (2 * n + 1) / 24` of `sdrtStatNoZero (D ω)`. -/
theorem variance_sdrtStatNoZero :
    Var[fun ω ↦ sdrtStatNoZero (D ω); P] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  rw [(sdrtStatNoZero_hasLaw_wilcoxonNullLaw hindep hmeas hsym hzero habs).variance_eq,
    ProbabilityTheory.variance_id_wilcoxonNullLaw n]

/-- Null variance `n * (n + 1) * (2 * n + 1) / 24` of `sdrtStatPlusNoZero (D ω)`. -/
theorem variance_sdrtStatPlusNoZero :
    Var[fun ω ↦ sdrtStatPlusNoZero (D ω); P] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  rw [(sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hindep hmeas hsym hzero habs).variance_eq,
    ProbabilityTheory.variance_id_wilcoxonPlusNullLaw n]

end NoZeroDist

section ZeroDist

variable (hzero : ∀ᵐ ω ∂P, ∀ i, sdrtSummaryZero ![-1, 0, 1] (D ω) i ≠ 0)
  (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j →
    |sdrtSummaryZero ![-1, 0, 1] (D ω) i| ≠ |sdrtSummaryZero ![-1, 0, 1] (D ω) j|)

include hzero habs

/-- Exact finite-sample null distribution of `sdrtStatZero ![-1, 0, 1] (D ω)`. -/
theorem sdrtStatZero_hasLaw_wilcoxonNullLaw :
    HasLaw (fun ω ↦ sdrtStatZero ![-1, 0, 1] (D ω)) (ProbabilityTheory.wilcoxonNullLaw n) P := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero] at hzero habs
  simpa only [sdrtStatZero_wts_eq_noZero] using
    sdrtStatNoZero_hasLaw_wilcoxonNullLaw hindep hmeas hsym hzero habs

/-- Exact finite-sample null distribution of `sdrtStatPlusZero ![-1, 0, 1] (D ω)`. -/
theorem sdrtStatPlusZero_hasLaw_wilcoxonPlusNullLaw :
    HasLaw (fun ω ↦ sdrtStatPlusZero ![-1, 0, 1] (D ω))
      (ProbabilityTheory.wilcoxonPlusNullLaw n) P := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero] at hzero habs
  simpa only [sdrtStatPlusZero_wts_eq_noZero] using
    sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hindep hmeas hsym hzero habs

/-- Null expectation `n * (n + 1) / 4` of `sdrtStatPlusZero ![-1, 0, 1] (D ω)`. -/
theorem integral_sdrtStatPlusZero :
    ∫ ω, sdrtStatPlusZero ![-1, 0, 1] (D ω) ∂P = (n * (n + 1) : ℝ) / 4 := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero] at hzero habs
  simpa only [sdrtStatPlusZero_wts_eq_noZero] using
    integral_sdrtStatPlusNoZero hindep hmeas hsym hzero habs

/-- Null variance `n * (n + 1) * (2 * n + 1) / 24` of `sdrtStatZero ![-1, 0, 1] (D ω)`. -/
theorem variance_sdrtStatZero :
    Var[fun ω ↦ sdrtStatZero ![-1, 0, 1] (D ω); P] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero] at hzero habs
  simpa only [sdrtStatZero_wts_eq_noZero] using
    variance_sdrtStatNoZero hindep hmeas hsym hzero habs

/-- Null variance `n * (n + 1) * (2 * n + 1) / 24` of `sdrtStatPlusZero ![-1, 0, 1] (D ω)`. -/
theorem variance_sdrtStatPlusZero :
    Var[fun ω ↦ sdrtStatPlusZero ![-1, 0, 1] (D ω); P] =
      (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  simp_rw [sdrtSummaryZero_wts_eq_noZero] at hzero habs
  simpa only [sdrtStatPlusZero_wts_eq_noZero] using
    variance_sdrtStatPlusNoZero hindep hmeas hsym hzero habs

end ZeroDist

end NullLaws

/-- For `n = 34` subjects (the sample size of the crossover flight study), the null expectation
of `ProbabilityTheory.wilcoxonPlusNullLaw 34` is `34 * (34 + 1) / 4 = 297.5`. -/
theorem wilcoxonPlusNullLaw_mean_thirty_four :
    ∫ t : ℝ, t ∂ProbabilityTheory.wilcoxonPlusNullLaw 34 = 297.5 := by
  rw [ProbabilityTheory.integral_id_wilcoxonPlusNullLaw 34]; norm_num

/-- For `n = 34` subjects under the null hypotheses of `integral_sdrtStatPlusNoZero`, the
expected value of `sdrtStatPlusNoZero (D ω)` is `297.5`. -/
theorem integral_sdrtStatPlusNoZero_thirty_four {Ω : Type*} [MeasurableSpace Ω]
    {D : Ω → Fin 34 → Fin S → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ D ω i) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ D ω i))
    (hsym : ∀ i, P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i))
    (hzero : ∀ᵐ ω ∂P, ∀ i, sdrtSummaryNoZero (D ω) i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |sdrtSummaryNoZero (D ω) i| ≠ |sdrtSummaryNoZero (D ω) j|) :
    ∫ ω, sdrtStatPlusNoZero (D ω) ∂P = 297.5 := by
  rw [integral_sdrtStatPlusNoZero hindep hmeas hsym hzero habs]; norm_num

/-- Non-degenerate stochastic paired-curve witness on `Fin 3 × Fin 2` under the product
Rademacher law, realizing `isSignFlipInvariant_sdrtSummaryNoZero`, exact null laws
`wilcoxonNullLaw 3` and `wilcoxonPlusNullLaw 3` for `sdrtStatNoZero` and `sdrtStatPlusNoZero`,
mean `0` (respectively `3`), and variance `7 / 2`. -/
theorem exists_paired_curves_sdrt_null_witness :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
    let D : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ :=
      fun ω i s ↦ ((i : ℝ) + 1) * ((s : ℝ) + 1) * ω i
    ProbabilityTheory.IsSignFlipInvariant (fun ω ↦ sdrtSummaryNoZero (D ω)) P ∧
      HasLaw (fun ω ↦ sdrtStatNoZero (D ω)) (ProbabilityTheory.wilcoxonNullLaw 3) P ∧
      HasLaw (fun ω ↦ sdrtStatPlusNoZero (D ω)) (ProbabilityTheory.wilcoxonPlusNullLaw 3) P ∧
      ∫ ω, sdrtStatNoZero (D ω) ∂P = 0 ∧
      ∫ ω, sdrtStatPlusNoZero (D ω) ∂P = 3 ∧
      Var[fun ω ↦ sdrtStatNoZero (D ω); P] = 7 / 2 := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
  let D : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ :=
    fun ω i s ↦ ((i : ℝ) + 1) * ((s : ℝ) + 1) * ω i
  have hmeas (i : Fin 3) : Measurable (fun ω : Fin 3 → ℝ ↦ D ω i) :=
    Measurable.of_eval fun s ↦ (measurable_pi_apply i).const_mul _
  have hindep : iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ D ω i) P :=
    (iIndepFun_pi (μ := fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ aemeasurable_id)).comp
      (fun i (t : ℝ) (s : Fin 2) ↦ ((i : ℝ) + 1) * ((s : ℝ) + 1) * t)
      (fun i ↦ Measurable.of_eval fun s ↦ measurable_const_mul _)
  have hsym (i : Fin 3) : P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i) := by
    let g : ℝ → (Fin 2 → ℝ) := fun t s ↦ ((i : ℝ) + 1) * ((s : ℝ) + 1) * t
    have hg : Measurable g := Measurable.of_eval fun s ↦ measurable_const_mul _
    have hcomp1 : (fun ω : Fin 3 → ℝ ↦ -D ω i) = (g ∘ Neg.neg) ∘ (fun ω : Fin 3 → ℝ ↦ ω i) := by
      ext ω s; simp [g, D]
    have heval : P.map (fun ω : Fin 3 → ℝ ↦ ω i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    calc P.map (fun ω : Fin 3 → ℝ ↦ -D ω i)
        = (TauCeti.Probability.rademacherMeasure.map Neg.neg).map g := by
            rw [hcomp1, ← Measure.map_map (hg.comp measurable_neg) (measurable_pi_apply i),
              heval, ← Measure.map_map hg measurable_neg]
      _ = P.map (fun ω : Fin 3 → ℝ ↦ D ω i) := by
            rw [TauCeti.Probability.rademacherMeasure_map_neg, ← heval]
            exact Measure.map_map hg (measurable_pi_apply i)
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin 3, ω i = -1 ∨ ω i = 1 := by
    refine ae_all_iff.2 fun i ↦ ?_
    have heval : HasLaw (Function.eval i) TauCeti.Probability.rademacherMeasure P :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
    refine (heval.ae_iff ((measurable_id.eq_const (-1)).or (measurable_id.eq_const 1))).2 ?_
    rw [TauCeti.Probability.rademacherMeasure_eq]; simp
  have hsum_eval (ω : Fin 3 → ℝ) (hω : ∀ i : Fin 3, ω i = -1 ∨ ω i = 1) (i : Fin 3) :
      sdrtSummaryNoZero (D ω) i = ((i : ℝ) + 1) * ω i := by
    have hrank (s : Fin 2) :
        ProbabilityTheory.sampleRank (fun j : Fin 3 ↦ |D ω j s|) i = (i : ℝ) + 1 := by
      have habs_fn :
          (fun j : Fin 3 ↦ |D ω j s|) = fun j : Fin 3 ↦ ((j : ℝ) + 1) * ((s : ℝ) + 1) := by
        ext j; have hj := hω j; dsimp [D]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
        rcases hj with hj | hj <;> simp [hj]
      rw [habs_fn, ProbabilityTheory.sampleRank_eq_of_injective]
      · have hfilt :
            Finset.univ.filter (fun j : Fin 3 ↦
              ((j : ℝ) + 1) * ((s : ℝ) + 1) < ((i : ℝ) + 1) * ((s : ℝ) + 1)) =
            Finset.univ.filter (fun j : Fin 3 ↦ j < i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mul_lt_mul_iff_of_pos_right (by positivity), add_lt_add_iff_right, Nat.cast_lt]
          exact Fin.val_fin_lt
        have hcard : (#{j : Fin 3 | j < i} : ℕ) = (i : ℕ) := by
          rw [Finset.card_filter, Fin.sum_univ_three]; fin_cases i <;> simp
        rw [hfilt, hcard]
      · intro j₁ j₂ heq
        exact Fin.ext (Nat.cast_injective
          (add_right_cancel (mul_right_cancel₀ (by positivity) heq)))
    have hsign_s (s : Fin 2) : Real.sign (D ω i s) = ω i := by
      have hpos : (0 : ℝ) < ((i : ℝ) + 1) * ((s : ℝ) + 1) := by positivity
      dsimp [D]
      rcases hω i with hi | hi
      · rw [hi, mul_neg_one, Real.sign_of_neg (neg_lt_zero.mpr hpos)]
      · rw [hi, mul_one, Real.sign_of_pos hpos]
    rw [sdrtSummaryNoZero_def, Fin.sum_univ_two, hrank 0, hrank 1, hsign_s 0, hsign_s 1]
    norm_num; ring
  have habs_one (ω : Fin 3 → ℝ) (hω : ∀ i : Fin 3, ω i = -1 ∨ ω i = 1) (i : Fin 3) :
      |ω i| = 1 := by rcases hω i with hi | hi <;> rw [hi] <;> norm_num
  have hzero : ∀ᵐ ω ∂P, ∀ i : Fin 3, sdrtSummaryNoZero (D ω) i ≠ 0 := by
    refine hae_all.mono fun ω hω i ↦ ?_
    rw [hsum_eval ω hω i]
    exact mul_ne_zero (by positivity) (by rcases hω i with h | h <;> rw [h] <;> norm_num)
  have habs : ∀ᵐ ω ∂P, ∀ i j : Fin 3, i ≠ j →
      |sdrtSummaryNoZero (D ω) i| ≠ |sdrtSummaryNoZero (D ω) j| := by
    refine hae_all.mono fun ω hω i j hij heq ↦ ?_
    rw [hsum_eval ω hω i, hsum_eval ω hω j, abs_mul, abs_mul,
      habs_one ω hω i, habs_one ω hω j, mul_one, mul_one,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at heq
    exact hij (Fin.ext (Nat.cast_injective (add_right_cancel heq)))
  refine ⟨isSignFlipInvariant_sdrtSummaryNoZero hindep hmeas hsym,
    sdrtStatNoZero_hasLaw_wilcoxonNullLaw hindep hmeas hsym hzero habs,
    sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hindep hmeas hsym hzero habs,
    (sdrtStatNoZero_symmetric_and_mean_zero hindep hmeas hsym).2,
    by rw [integral_sdrtStatPlusNoZero hindep hmeas hsym hzero habs]; norm_num,
    by rw [variance_sdrtStatNoZero hindep hmeas hsym hzero habs]; norm_num⟩

end TestStatistics

end Papers.arxiv_2509_24170
