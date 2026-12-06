module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, M. Manskova, "Norms of partial
   sums operators for a basis with respect to a filter", arXiv:2509.20002 (v1),
   https://arxiv.org/abs/2509.20002v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.FilterBasis
public import Papers.arxiv_2509_20002.FilterAcceptability

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Partial Sum Operators for Filter Bases

Formalization of Section 4 of V. Kadets and M. Manskova, *Norms of partial sums operators for a
basis with respect to a filter* (`arXiv:2509.20002` (v1), `Norms_partial_sums_for_F-basis.tex`):
1:1 recalls of `F`-bases and projection norm inequalities, the operator-valued characterization of
`(w^*, X^*, F)`-acceptability, remainder-norm acceptability, necessary `(F, p)`-admissibility
conditions for partial sum norms in Banach spaces, Hilbert spaces, and `ℓ_p` (`1 < p < 2`),
Kadets' `V(U, B)` perturbation construction, complete prescribed-norm characterizations on `ℓ₁`
and Hilbert spaces, `ℓ_p` sufficiency, and concrete witnesses for `Filter.summableFilter` of the
harmonic series.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2509_20002`:
- `IsFilterBasis`, `one_le_norm_partialSumCLM`, `one_le_norm_remainderCLM`,
  `norm_remainderCLM_le_norm_partialSumCLM_add_one`,
  `norm_partialSumCLM_le_norm_remainderCLM_add_one`,
  `norm_remainderCLM_le_two_mul_norm_partialSumCLM`,
  `norm_partialSumCLM_le_two_mul_norm_remainderCLM`: 1:1 recalls of `NormedSpace.IsFilterBasis`
  and the partial sum / remainder projection norm inequalities.
- `isWeakStarFilterAcceptable_iff_exists_continuousLinearMap_tendsto`: equivalence of
  `(w^*, X^*, F)`-acceptability with sequences of operators `T n : X →L[ℝ] Y` (`[Nontrivial Y]`)
  of norms `a n` tending strongly to `0` along `F`.
- `isWeakStarFilterAcceptable_norm_remainderCLM`: for any free-filter basis with continuous
  coordinate functionals, `n ↦ ‖hu.remainderCLM hcont n‖` is `(w^*, X^*, F)`-acceptable.
- `IsPAdmissible.of_le_mul`: admissibility inheritance under `a n ≤ C * b n`.
- `isPAdmissible_one_norm_partialSumCLM`, `isPAdmissible_two_norm_partialSumCLM_hilbert`,
  `isPAdmissible_two_norm_partialSumCLM_lp_two`, `isPAdmissible_of_lt_norm_partialSumCLM_lp`,
  `isPAdmissible_of_lt_norm_partialSumCLM_lp_ofReal`, `filterBasis_norm_partialSumCLM_necessary`:
  necessary admissibility conditions on partial sum operator norms in real Banach spaces, Hilbert
  spaces, and `ℓ_p` (`1 < p < 2`).
- `exampleBasis`, `exampleBasis_def`, `exampleBasis_apply`, `exampleCoord`, `exampleCoord_def`,
  `exampleCoord_apply`, `isBiorthogonal_example`, `example_partialSum_eq`, `coordFun_exampleBasis`,
  `coordLinear_exampleBasis`, `continuous_coordLinear_exampleBasis`,
  `partialSumCLM_exampleBasis_eq`, `isFilterBasis_exampleBasis_iff`: Kadets' `V(U, B)`
  construction and exact criterion for when `V(U, B)` forms an `F`-basis.
- `exists_isFilterBasis_norm_partialSumCLM_lp`, `exists_isFilterBasis_norm_partialSumCLM_lp_ofReal`,
  `exists_isFilterBasis_norm_partialSumCLM_lp_one_tfae`,
  `exists_isFilterBasis_norm_partialSumCLM_hilbert_iff`,
  `exists_isFilterBasis_norm_partialSumCLM_lp_two_iff`, `lp_partialSumCLM_filterBasis_bounds`,
  `lp_partialSumCLM_filterBasis_bounds_ofReal`: prescribed partial-sum norm realizations and
  characterizations on `ℓ₁`, `ℓ₂`, real Hilbert spaces, and `ℓ_p`.
- `exists_isFilterBasis_norm_partialSumCLM_lp_one_harmonic_add_two`,
  `exists_isFilterBasis_norm_partialSumCLM_lp_two_harmonic_sqrt_add_two`,
  `exists_isFilterBasis_norm_partialSumCLM_lp_three_halves_harmonic_rpow`,
  `not_exists_isFilterBasis_norm_partialSumCLM_hilbert_harmonic_add_two`,
  `not_exists_isFilterBasis_norm_partialSumCLM_lp_three_halves_harmonic_add_two`: concrete
  positive and negative witnesses on `ℓ₁`, `ℓ₂`, real Hilbert spaces, and `ℓ_{3/2}` for the
  harmonic `Filter.summableFilter`.

## Source correspondence

`Norms_partial_sums_for_F-basis.tex` (Section 4):
- `\label{defF-bas}`: `Papers.arxiv_2509_20002.IsFilterBasis` (recall of
  `NormedSpace.IsFilterBasis`).
- `\label{ineqSnRn}`: `Papers.arxiv_2509_20002.one_le_norm_partialSumCLM`,
  `Papers.arxiv_2509_20002.one_le_norm_remainderCLM`,
  `Papers.arxiv_2509_20002.norm_remainderCLM_le_norm_partialSumCLM_add_one`,
  `Papers.arxiv_2509_20002.norm_partialSumCLM_le_norm_remainderCLM_add_one`,
  `Papers.arxiv_2509_20002.norm_remainderCLM_le_two_mul_norm_partialSumCLM`,
  `Papers.arxiv_2509_20002.norm_partialSumCLM_le_two_mul_norm_remainderCLM` (recalls from
  `PaperLib.Analysis.NormedSpace.FilterBasis`).
- `\label{f-op-thm1}`:
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_iff_exists_continuousLinearMap_tendsto`.
- `\label{cor-rem1}`: `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_norm_remainderCLM`.
- `\label{thm-F-bas-nec}`: `Papers.arxiv_2509_20002.isPAdmissible_one_norm_partialSumCLM`,
  `Papers.arxiv_2509_20002.isPAdmissible_two_norm_partialSumCLM_hilbert`,
  `Papers.arxiv_2509_20002.isPAdmissible_two_norm_partialSumCLM_lp_two`,
  `Papers.arxiv_2509_20002.isPAdmissible_of_lt_norm_partialSumCLM_lp`,
  `Papers.arxiv_2509_20002.isPAdmissible_of_lt_norm_partialSumCLM_lp_ofReal`,
  `Papers.arxiv_2509_20002.filterBasis_norm_partialSumCLM_necessary`.
- `\label{example1}` and `\label{eq-ex-newsums}`: `Papers.arxiv_2509_20002.exampleBasis`,
  `Papers.arxiv_2509_20002.exampleCoord`, `Papers.arxiv_2509_20002.isBiorthogonal_example`,
  `Papers.arxiv_2509_20002.example_partialSum_eq`,
  `Papers.arxiv_2509_20002.isFilterBasis_exampleBasis_iff`.
- `\label{thm-F-bas-1}`:
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_lp_one_tfae`.
- `\label{thm-F-bas-2}`:
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_hilbert_iff`,
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_lp_two_iff`.
- `\label{thm-F-bas-3}`: `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_lp`,
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_lp_ofReal`,
  `Papers.arxiv_2509_20002.lp_partialSumCLM_filterBasis_bounds`,
  `Papers.arxiv_2509_20002.lp_partialSumCLM_filterBasis_bounds_ofReal`.

## Implementation notes

- Section 1 of the source paper reserves `X, Y, E` for infinite-dimensional real Banach spaces;
  `\label{f-op-thm1}` generalizes `Y` to any nontrivial real normed space `[Nontrivial Y]`.
- The paper uses 1-based sequence indexing (`b_1 = 1`, `∑_{k=1}^n`), whereas Lean's `ℕ` is 0-based
  (`b 0 = 1`, `Finset.range (n + 1)`).
- Theorem `\label{thm-F-bas-3}` is stated for `1 < p < 2`; the underlying construction holds for
  all `1 ≤ p < ∞`, and is exposed at that natural generality alongside `1 < p < 2` bounds.
-/

@[expose] public section

namespace Papers.arxiv_2509_20002

open Filter Metric Set Topology
open scoped ENNReal Real

/-! ### 0. Recalls of filter basis definition and projection norm inequalities -/

section FilterBasisRecalls

/-- A sequence `u : ℕ → X` is an `F`-basis if every `x : X` admits a unique
scalar sequence `a : ℕ → 𝕜` whose partial sums converge to `x` along `F`. -/
public abbrev IsFilterBasis {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] (F : Filter ℕ) (u : ℕ → X) : Prop :=
  NormedSpace.IsFilterBasis (𝕜 := 𝕜) F u

/-- Every partial sum projection of a free-filter basis has operator norm at least `1`. -/
theorem one_le_norm_partialSumCLM {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {u : ℕ → X}
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    1 ≤ ‖hu.partialSumCLM hcont n‖ :=
  hu.one_le_norm_partialSumCLM hF hcont n

/-- Every remainder projection of a free-filter basis has operator norm at least `1`. -/
theorem one_le_norm_remainderCLM {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {u : ℕ → X}
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    1 ≤ ‖hu.remainderCLM hcont n‖ :=
  hu.one_le_norm_remainderCLM hF hcont n

/-- Operator norm bound `‖R n‖ ≤ ‖S n‖ + 1`. -/
theorem norm_remainderCLM_le_norm_partialSumCLM_add_one {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.remainderCLM hcont n‖ ≤ ‖hu.partialSumCLM hcont n‖ + 1 :=
  hu.norm_remainderCLM_le_norm_partialSumCLM_add_one hcont n

/-- Operator norm bound `‖S n‖ ≤ ‖R n‖ + 1`. -/
theorem norm_partialSumCLM_le_norm_remainderCLM_add_one {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.partialSumCLM hcont n‖ ≤ ‖hu.remainderCLM hcont n‖ + 1 :=
  hu.norm_partialSumCLM_le_norm_remainderCLM_add_one hcont n

/-- Operator norm comparison `‖R n‖ ≤ 2 * ‖S n‖` for free-filter bases. -/
theorem norm_remainderCLM_le_two_mul_norm_partialSumCLM {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.remainderCLM hcont n‖ ≤ 2 * ‖hu.partialSumCLM hcont n‖ :=
  hu.norm_remainderCLM_le_two_mul_norm_partialSumCLM hF hcont n

/-- Operator norm comparison `‖S n‖ ≤ 2 * ‖R n‖` for free-filter bases. -/
theorem norm_partialSumCLM_le_two_mul_norm_remainderCLM {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.partialSumCLM hcont n‖ ≤ 2 * ‖hu.remainderCLM hcont n‖ :=
  hu.norm_partialSumCLM_le_two_mul_norm_remainderCLM hF hcont n

end FilterBasisRecalls

/-! ### 1. Operator characterization and remainder acceptability (`\label{f-op-thm1}`, etc.) -/

section OperatorAndRemainder

/-- **Operator-valued characterization of `(w^*, X^*, F)`-acceptability**:
for real normed spaces `X` and `Y` with `Y` nontrivial, a filter `F : Filter ℕ`, and positive reals
`a : ℕ → ℝ`, `a` is `(w^*, X^*, F)`-acceptable iff there exists `T : ℕ → (X →L[ℝ] Y)` with
`‖T n‖ = a n` and `T n x → 0` along `F` for every `x : X`. -/
theorem isWeakStarFilterAcceptable_iff_exists_continuousLinearMap_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {F : Filter ℕ} {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    IsWeakStarFilterAcceptable X F a ↔
      ∃ T : ℕ → (X →L[ℝ] Y), (∀ n, ‖T n‖ = a n) ∧
        ∀ x : X, Filter.Tendsto (fun n ↦ T n x) F (𝓝 0) := by
  constructor
  · intro hacc
    obtain ⟨_, xStar, hx_norm, hx_tend⟩ := isWeakStarFilterAcceptable_iff_forall_tendsto.mp hacc
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    let y₀ : Y := ‖y‖⁻¹ • y
    have hy₀ : ‖y₀‖ = 1 := by
      simp [y₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    refine ⟨fun n ↦ (xStar n).smulRight y₀, fun n ↦ ?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.norm_smulRight_apply, hx_norm n, hy₀, mul_one]
    · simpa [ContinuousLinearMap.smulRight_apply] using (hx_tend x).smul_const y₀
  · rintro ⟨T, hT_norm, hT_tend⟩
    have hchoose : ∀ n : ℕ, ∃ φ : StrongDual ℝ X,
        a n / 2 < ‖φ‖ ∧ ∀ x : X, |φ x| ≤ ‖T n x‖ := fun n ↦ by
      have hlt : a n / 2 < ‖T n‖ := by rw [hT_norm n]; linarith [ha n]
      obtain ⟨x₀, hx₀, hTx₀⟩ := (T n).exists_lt_apply_of_lt_opNorm hlt
      have hTx₀_ne : ‖T n x₀‖ ≠ 0 := by linarith [ha n]
      obtain ⟨yStar, hyStar_norm, hyStar_apply⟩ := exists_dual_vector ℝ (T n x₀) hTx₀_ne
      refine ⟨yStar.comp (T n), ?_, fun x ↦ ?_⟩
      · have hle_op : ‖(yStar.comp (T n)) x₀‖ ≤ ‖yStar.comp (T n)‖ :=
          (yStar.comp (T n)).le_opNorm_of_le hx₀.le |>.trans_eq (mul_one _)
        have hval : ‖(yStar.comp (T n)) x₀‖ = ‖T n x₀‖ := by
          rw [ContinuousLinearMap.comp_apply, hyStar_apply]
          simp
        exact hTx₀.trans_le (hval ▸ hle_op)
      · calc |(yStar.comp (T n)) x|
            = ‖yStar (T n x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖yStar‖ * ‖T n x‖ := yStar.le_opNorm (T n x)
          _ = ‖T n x‖ := by rw [hyStar_norm, one_mul]
    choose φ hφ_lt hφ_le using hchoose
    let xStar : ℕ → StrongDual ℝ X := fun n ↦ (a n / ‖φ n‖) • φ n
    refine isWeakStarFilterAcceptable_iff_forall_tendsto.mpr ⟨ha, xStar, fun n ↦ ?_, fun x ↦ ?_⟩
    · have hφ_pos : 0 < ‖φ n‖ := by linarith [ha n, hφ_lt n]
      dsimp only [xStar]
      rw [norm_smul, Real.norm_of_nonneg (div_pos (ha n) hφ_pos).le, div_mul_cancel₀ _ hφ_pos.ne']
    · have hbound : ∀ n : ℕ, ‖xStar n x‖ ≤ 2 * ‖T n x‖ := fun n ↦ by
        have hφ_pos : 0 < ‖φ n‖ := by linarith [ha n, hφ_lt n]
        have hdiv_le : a n / ‖φ n‖ ≤ 2 := (div_le_iff₀ hφ_pos).mpr (by linarith [hφ_lt n])
        dsimp only [xStar]
        rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (ha n) hφ_pos)]
        exact (mul_le_mul_of_nonneg_left (hφ_le n x) (div_pos (ha n) hφ_pos).le).trans
          (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _))
      have h2T : Filter.Tendsto (fun n ↦ 2 * ‖T n x‖) F (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hT_tend x).norm
      exact squeeze_zero_norm hbound h2T

/-- **Remainder acceptability**: for every free-filter basis `u` of a real
normed space `X` with continuous coordinate functionals, the sequence of remainder operator norms
`n ↦ ‖hu.remainderCLM hcont n‖` is `(w^*, X^*, F)`-acceptable. -/
theorem isWeakStarFilterAcceptable_norm_remainderCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    IsWeakStarFilterAcceptable X F (fun n ↦ ‖hu.remainderCLM hcont n‖) := by
  have : Nontrivial X := ⟨⟨u 0, 0, hu.ne_zero hF 0⟩⟩
  have ha : ∀ n : ℕ, 0 < ‖hu.remainderCLM hcont n‖ := fun n ↦
    zero_lt_one.trans_le (hu.one_le_norm_remainderCLM hF hcont n)
  exact (isWeakStarFilterAcceptable_iff_exists_continuousLinearMap_tendsto ha).mpr
    ⟨hu.remainderCLM hcont, fun _ ↦ rfl, hu.tendsto_remainderCLM hcont⟩

end OperatorAndRemainder

/-! ### 2. Necessary admissibility conditions -/

section NecessaryConditions

/-- If `b` is `(F, p)`-admissible (`0 ≤ p`), `0 < a n`, and `a n ≤ C * b n` with `0 < C`, then
`a` is also `(F, p)`-admissible. -/
theorem IsPAdmissible.of_le_mul {F : Filter ℕ} {p C : ℝ} (hp : 0 ≤ p) (hC : 0 < C)
    {a b : ℕ → ℝ} (hb : IsPAdmissible F p b) (ha : ∀ n, 0 < a n) (hle : ∀ n, a n ≤ C * b n) :
    IsPAdmissible F p a := by
  refine isPAdmissible_iff.mpr ⟨ha, fun I hI hsum ↦ ?_⟩
  have hle_rpow : ∀ n : ↥I, C ^ (-p) * (b n) ^ (-p) ≤ (a n) ^ (-p) := fun n ↦ by
    rw [← Real.mul_rpow hC.le (hb.1 n).le]
    exact Real.rpow_le_rpow_of_nonpos (ha n) (hle n) (neg_nonpos.mpr hp)
  have hsum_mul : Summable (fun n : ↥I ↦ C ^ (-p) * (b n) ^ (-p)) :=
    hsum.of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (hb.1 n).le _))
      hle_rpow
  have hsum_b : Summable (fun n : ↥I ↦ (b n) ^ (-p)) := by
    have h := hsum_mul.mul_left (C ^ p)
    refine h.congr fun n ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add hC, add_neg_cancel, Real.rpow_zero, one_mul]
  exact hb.2 I hI hsum_b

/-- **Theorem 4.3(i)**: in every real Banach space `X` and for every
free filter `F`, the partial sum operator norms `‖hu.partialSumCLM hcont n‖` of an `F`-basis
with continuous coordinate functionals form an `(F, 1)`-admissible sequence. -/
theorem isPAdmissible_one_norm_partialSumCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    IsPAdmissible F 1 (fun n ↦ ‖hu.partialSumCLM hcont n‖) := by
  have hrem := isPAdmissible_one_of_isWeakStarFilterAcceptable hF
    (isWeakStarFilterAcceptable_norm_remainderCLM hu hF hcont)
  exact hrem.of_le_mul zero_le_one zero_lt_two
    (fun n ↦ zero_lt_one.trans_le (hu.one_le_norm_partialSumCLM hF hcont n))
    (hu.norm_partialSumCLM_le_two_mul_norm_remainderCLM hF hcont)

/-- **Theorem 4.3(ii)** (Hilbert space form): in any real Hilbert space `H`
and for any free filter `F`, the partial sum operator norms `‖hu.partialSumCLM hcont n‖` of an
`F`-basis with continuous coordinate functionals form an `(F, 2)`-admissible sequence. -/
theorem isPAdmissible_two_norm_partialSumCLM_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → H} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    IsPAdmissible F 2 (fun n ↦ ‖hu.partialSumCLM hcont n‖) := by
  have : TopologicalSpace.SeparableSpace H := hu.separableSpace hF
  have hrem := (isWeakStarFilterAcceptable_hilbert_iff (H := H)
    (hu.not_finiteDimensional hF) hF).mp (isWeakStarFilterAcceptable_norm_remainderCLM hu hF hcont)
  exact hrem.of_le_mul (by norm_num) zero_lt_two
    (fun n ↦ zero_lt_one.trans_le (hu.one_le_norm_partialSumCLM hF hcont n))
    (hu.norm_partialSumCLM_le_two_mul_norm_remainderCLM hF hcont)

/-- **Theorem 4.3(ii)** (`ℓ₂` specialization): on `lp (fun _ : ℕ ↦ ℝ) 2`,
the partial sum operator norms `‖hu.partialSumCLM hcont n‖` form an `(F, 2)`-admissible sequence.
-/
theorem isPAdmissible_two_norm_partialSumCLM_lp_two
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hu : IsFilterBasis (𝕜 := ℝ) F u) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    IsPAdmissible F 2 (fun n ↦ ‖hu.partialSumCLM hcont n‖) :=
  isPAdmissible_two_norm_partialSumCLM_hilbert hF hu hcont

/-- **Theorem 4.3(iii)**: on `lp (fun _ : ℕ ↦ ℝ) p` with `1 < p < 2`,
the partial sum operator norms `‖hu.partialSumCLM hcont n‖` form an `(F, s)`-admissible sequence
for every `s` with `1 ≤ s < p.toReal`. -/
theorem isPAdmissible_of_lt_norm_partialSumCLM_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    (hu : IsFilterBasis (𝕜 := ℝ) F u) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
    {s : ℝ} (hs1 : 1 ≤ s) (hsp : s < p.toReal) :
    IsPAdmissible F s (fun n ↦ ‖hu.partialSumCLM hcont n‖) := by
  have hrem := isPAdmissible_of_isWeakStarFilterAcceptable_lp hp1 hp2 hF
    (isWeakStarFilterAcceptable_norm_remainderCLM hu hF hcont) hs1 hsp
  exact hrem.of_le_mul (zero_le_one.trans hs1) zero_lt_two
    (fun n ↦ zero_lt_one.trans_le (hu.one_le_norm_partialSumCLM hF hcont n))
    (hu.norm_partialSumCLM_le_two_mul_norm_remainderCLM hF hcont)

/-- Real-exponent version of `isPAdmissible_of_lt_norm_partialSumCLM_lp`. -/
theorem isPAdmissible_of_lt_norm_partialSumCLM_lp_ofReal
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {F : Filter ℕ} (hF : F.IsFree) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
    ∀ {u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
      (hu : IsFilterBasis (𝕜 := ℝ) F u) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
      {s : ℝ}, 1 ≤ s → s < p →
      IsPAdmissible F s (fun n ↦ ‖hu.partialSumCLM hcont n‖) := by
  intro _ u hu hcont s hs1 hsp
  have hrem := isPAdmissible_of_isWeakStarFilterAcceptable_lp_ofReal hp1 hp2 hF
    (isWeakStarFilterAcceptable_norm_remainderCLM hu hF hcont) hs1 hsp
  exact hrem.of_le_mul (zero_le_one.trans hs1) zero_lt_two
    (fun n ↦ zero_lt_one.trans_le (hu.one_le_norm_partialSumCLM hF hcont n))
    (hu.norm_partialSumCLM_le_two_mul_norm_remainderCLM hF hcont)

/-- Bundled necessary admissibility conditions for partial sum operator
norms of `F`-bases with continuous coordinate functionals in real Banach spaces, `ℓ₂`, and `ℓ_p`
(`1 < p < 2`). -/
theorem filterBasis_norm_partialSumCLM_necessary {F : Filter ℕ} (hF : F.IsFree) :
    (∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        IsPAdmissible F 1 (fun n ↦ ‖hu.partialSumCLM hcont n‖)) ∧
    (∀ {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        IsPAdmissible F 2 (fun n ↦ ‖hu.partialSumCLM hcont n‖)) ∧
    (∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < 2 →
        ∀ {u : ℕ → lp (fun _ : ℕ ↦ ℝ) p} (hu : IsFilterBasis (𝕜 := ℝ) F u)
          (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {s : ℝ},
          1 ≤ s → s < p.toReal → IsPAdmissible F s (fun n ↦ ‖hu.partialSumCLM hcont n‖)) :=
  ⟨fun {_} _ _ _ {_} hu hcont ↦ isPAdmissible_one_norm_partialSumCLM hF hu hcont,
   fun {_} hu hcont ↦ isPAdmissible_two_norm_partialSumCLM_lp_two hF hu hcont,
   fun {_} _ hp1 hp2 {_} hu hcont {_} hs1 hsp ↦
     isPAdmissible_of_lt_norm_partialSumCLM_lp hp1 hp2 hF hu hcont hs1 hsp⟩

end NecessaryConditions

/-! ### 3. Kadets' `V(U, B)` construction -/

section ExampleConstruction

/-- The primal sequence `v n = ∑ i ∈ Finset.range (n + 1), b i • u i` of Kadets' `V(U, B)`
construction. -/
def exampleBasis {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : ℕ → X) (b : ℕ → ℝ) (n : ℕ) : X :=
  ∑ i ∈ Finset.range (n + 1), b i • u i

/-- Definitional unfolding of `exampleBasis`. -/
lemma exampleBasis_def {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : ℕ → X) (b : ℕ → ℝ) (n : ℕ) :
    exampleBasis u b n = ∑ i ∈ Finset.range (n + 1), b i • u i := rfl

/-- Evaluation equation for `exampleBasis`. -/
@[simp, grind =]
lemma exampleBasis_apply {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : ℕ → X) (b : ℕ → ℝ) (n : ℕ) :
    exampleBasis u b n = ∑ i ∈ Finset.range (n + 1), b i • u i := rfl

/-- The biorthogonal coordinate functional `(b n)⁻¹ • uStar n - (b (n + 1))⁻¹ • uStar (n + 1)`
of Kadets' `V(U, B)` construction. -/
noncomputable def exampleCoord {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (uStar : ℕ → StrongDual ℝ X) (b : ℕ → ℝ) (n : ℕ) : StrongDual ℝ X :=
  (b n)⁻¹ • uStar n - (b (n + 1))⁻¹ • uStar (n + 1)

/-- Definitional unfolding of `exampleCoord`. -/
lemma exampleCoord_def {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (uStar : ℕ → StrongDual ℝ X) (b : ℕ → ℝ) (n : ℕ) :
    exampleCoord uStar b n = (b n)⁻¹ • uStar n - (b (n + 1))⁻¹ • uStar (n + 1) := rfl

/-- Pointwise evaluation equation for `exampleCoord`. -/
@[simp, grind =]
lemma exampleCoord_apply {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (uStar : ℕ → StrongDual ℝ X) (b : ℕ → ℝ) (n : ℕ) (x : X) :
    exampleCoord uStar b n x = (b n)⁻¹ * uStar n x - (b (n + 1))⁻¹ * uStar (n + 1) x := rfl

/-- **Biorthogonality of `V(U, B)`**: if `(u, uStar)` is biorthogonal and
`b n ≠ 0` for all `n`, then `(exampleBasis u b, exampleCoord uStar b)` is biorthogonal. -/
theorem isBiorthogonal_example {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {uStar : ℕ → StrongDual ℝ X} (hbio : NormedSpace.IsBiorthogonal u uStar)
    {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0) :
    NormedSpace.IsBiorthogonal (exampleBasis u b) (exampleCoord uStar b) := by
  have heval : ∀ m n : ℕ, uStar m (exampleBasis u b n) = if m ≤ n then b m else 0 := fun m n ↦ by
    rw [exampleBasis_apply, map_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1), uStar m (b i • u i) =
        if m = i then b m else 0 := fun i _ ↦ by
      rw [map_smul, smul_eq_mul, hbio.apply_eq_ite]
      split_ifs with hmi
      · rw [hmi, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    by_cases hlt : m < n + 1
    · simp [hlt, Nat.lt_succ_iff.mp hlt]
    · simp [hlt, Nat.lt_succ_iff.not.mp hlt]
  refine NormedSpace.isBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [exampleCoord_apply, heval i i, heval (i + 1) i]
    simp [hb i]
  · rw [exampleCoord_apply, heval i j, heval (i + 1) j]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : i ≤ j := hlt.le
      have h2 : i + 1 ≤ j := hlt
      simp [h1, h2, hb i, hb (i + 1)]
    · have h1 : ¬ i ≤ j := not_le.mpr hgt
      have h2 : ¬ i + 1 ≤ j := not_le.mpr (hgt.trans (Nat.lt_succ_self i))
      simp [h1, h2]

/-- **Partial sum telescoping identity for `V(U, B)`**: for any sequence
`b` of nonzero scalars, the partial sums of `(exampleBasis u b, exampleCoord uStar b)` satisfy
`∑_{k ≤ n} v_k^*(x) v_k = ∑_{i ≤ n} u_i^*(x) u_i - (u_{n+1}^*(x) / b_{n+1}) ∑_{i ≤ n} b_i u_i`.
-/
theorem example_partialSum_eq {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (u : ℕ → X) (uStar : ℕ → StrongDual ℝ X) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    (n : ℕ) (x : X) :
    ∑ k ∈ Finset.range (n + 1), exampleCoord uStar b k x • exampleBasis u b k =
      (∑ i ∈ Finset.range (n + 1), uStar i x • u i) -
        (uStar (n + 1) x / b (n + 1)) • ∑ i ∈ Finset.range (n + 1), b i • u i := by
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, exampleCoord_apply, exampleBasis_apply,
      sub_smul, smul_smul, zero_add]
    have h0 : (b 0)⁻¹ * uStar 0 x * b 0 = uStar 0 x := by field_simp [hb 0]
    have h1 : (b 1)⁻¹ * uStar 1 x * b 0 = uStar 1 x / b 1 * b 0 := by ring
    rw [h0, h1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    have hex : exampleBasis u b (n + 1) = exampleBasis u b n + b (n + 1) • u (n + 1) := by
      simp [exampleBasis_apply, Finset.sum_range_succ]
    rw [exampleCoord_apply, hex, smul_add, sub_smul, sub_smul, smul_smul, smul_smul]
    have hcancel : (b (n + 1))⁻¹ * uStar (n + 1) x * b (n + 1) = uStar (n + 1) x := by
      field_simp [hb (n + 1)]
    have hcoef : (b (n + 1 + 1))⁻¹ * uStar (n + 1 + 1) x * b (n + 1) =
        (uStar (n + 1 + 1) x / b (n + 1 + 1)) * b (n + 1) := by ring
    have hdiv : (b (n + 1))⁻¹ * uStar (n + 1) x = uStar (n + 1) x / b (n + 1) :=
      (div_eq_inv_mul _ _).symm
    have hdiv2 : (b (n + 1 + 1))⁻¹ * uStar (n + 1 + 1) x = uStar (n + 1 + 1) x / b (n + 1 + 1) :=
      (div_eq_inv_mul _ _).symm
    rw [hcancel, hcoef, hdiv, ← smul_smul (uStar (n + 1 + 1) x / b (n + 1 + 1)) (b (n + 1))]
    simp only [exampleBasis_apply]
    rw [hdiv2, Finset.sum_range_succ (fun i ↦ b i • u i) (n + 1), smul_add]
    abel

private lemma coord_eq_exampleCoord_of_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    {x : X} {a' : ℕ → ℝ}
    (ha' : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), a' j • exampleBasis u b j) F (𝓝 x))
    (k : ℕ) :
    a' k = exampleCoord (hu.coordCLM hcont) b k x := by
  have : F.NeBot := hF.neBot
  have hbio := isBiorthogonal_example (hu.isBiorthogonal_coordCLM hF hcont) hb
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ exampleCoord (hu.coordCLM hcont) b k
        (∑ j ∈ Finset.range (n + 1), a' j • exampleBasis u b j))
      F (𝓝 (exampleCoord (hu.coordCLM hcont) b k x)) :=
    (exampleCoord (hu.coordCLM hcont) b k).continuous.continuousAt.tendsto.comp ha'
  have hev : ∀ᶠ n : ℕ in F,
      exampleCoord (hu.coordCLM hcont) b k
        (∑ j ∈ Finset.range (n + 1), a' j • exampleBasis u b j) = a' k := by
    refine hF.le_atTop (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        exampleCoord (hu.coordCLM hcont) b k (a' j • exampleBasis u b j) =
          if k = j then a' j else 0 := fun j _ ↦ by
      rw [map_smul, smul_eq_mul, hbio.apply_eq_ite]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hn]
  exact tendsto_nhds_unique tendsto_const_nhds (htend.congr' hev)

/-- Coordinate sequences of `exampleBasis u b` are given by `exampleCoord (hu.coordCLM hcont) b`.
-/
theorem coordFun_exampleBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    (hu' : IsFilterBasis (𝕜 := ℝ) F (exampleBasis u b)) (x : X) (k : ℕ) :
    hu'.coordFun x k = exampleCoord (hu.coordCLM hcont) b k x :=
  coord_eq_exampleCoord_of_tendsto hF hu hcont hb (hu'.coordFun_tendsto x) k

/-- Coordinate linear functionals of `exampleBasis u b` agree with
`exampleCoord (hu.coordCLM hcont) b`. -/
theorem coordLinear_exampleBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    (hu' : IsFilterBasis (𝕜 := ℝ) F (exampleBasis u b)) (k : ℕ) :
    hu'.coordLinear k = (exampleCoord (hu.coordCLM hcont) b k : X →ₗ[ℝ] ℝ) := by
  ext x
  exact coordFun_exampleBasis hF hu hcont hb hu' x k

/-- Every coordinate linear functional of `exampleBasis u b` is automatically continuous. -/
theorem continuous_coordLinear_exampleBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    (hu' : IsFilterBasis (𝕜 := ℝ) F (exampleBasis u b)) (k : ℕ) :
    Continuous (hu'.coordLinear k) := by
  have heq : ⇑(hu'.coordLinear k) = ⇑(exampleCoord (hu.coordCLM hcont) b k) := funext fun x ↦
    coordFun_exampleBasis hF hu hcont hb hu' x k
  rw [heq]
  exact (exampleCoord (hu.coordCLM hcont) b k).continuous

/-- Explicit formula for the partial sum projections of `exampleBasis u b`:
`S̃ n = S n - ((b (n + 1))⁻¹ • hu.coordCLM hcont (n + 1)).smulRight (exampleBasis u b n)`. -/
theorem partialSumCLM_exampleBasis_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, b n ≠ 0)
    (hu' : IsFilterBasis (𝕜 := ℝ) F (exampleBasis u b))
    (hcont' : ∀ k : ℕ, Continuous (hu'.coordLinear k)) (n : ℕ) :
    hu'.partialSumCLM hcont' n =
      hu.partialSumCLM hcont n -
        ((b (n + 1))⁻¹ • hu.coordCLM hcont (n + 1)).smulRight (exampleBasis u b n) := by
  ext x
  rw [NormedSpace.IsFilterBasis.partialSumCLM_apply]
  have hsum : ∑ k ∈ Finset.range (n + 1),
        hu'.coordCLM hcont' k x • exampleBasis u b k =
      ∑ k ∈ Finset.range (n + 1),
        exampleCoord (hu.coordCLM hcont) b k x • exampleBasis u b k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [NormedSpace.IsFilterBasis.coordCLM_apply, NormedSpace.IsFilterBasis.coordLinear_apply,
        coordFun_exampleBasis hF hu hcont hb hu' x k]
  rw [hsum, example_partialSum_eq u (hu.coordCLM hcont) hb n x]
  simp [div_eq_inv_mul]

/-- **Characterization of when `V(U, B)` forms an `F`-basis**: given a
free-filter basis `u` with continuous coordinate functionals and positive scalars `b`,
`exampleBasis u b` is an `F`-basis iff the functionals `(‖exampleBasis u b n‖ / b (n + 1)) •
hu.coordCLM hcont (n + 1)` converge weak-star to `0` along `F`. -/
theorem isFilterBasis_exampleBasis_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    IsFilterBasis (𝕜 := ℝ) F (exampleBasis u b) ↔
      Filter.Tendsto
        (fun n ↦ StrongDual.toWeakDual
          ((‖exampleBasis u b n‖ / b (n + 1)) • hu.coordCLM hcont (n + 1)))
        F (𝓝 (0 : WeakDual ℝ X)) := by
  have hb_ne : ∀ n, b n ≠ 0 := fun n ↦ (hb n).ne'
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  have hnorm_eq : ∀ (x : X) (n : ℕ),
      ‖(hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n‖ =
        |(‖exampleBasis u b n‖ / b (n + 1)) * hu.coordCLM hcont (n + 1) x| := fun x n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hb (n + 1)), abs_mul,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (hb (n + 1)).le)]
    ring
  constructor
  · intro hu' x
    have hdiff : Filter.Tendsto
        (fun n : ℕ ↦ (hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n) F (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n) =
          fun n : ℕ ↦ hu.partialSumLinear n x -
            ∑ k ∈ Finset.range (n + 1), hu'.coordFun x k • exampleBasis u b k := by
        ext n
        have hsum : ∑ k ∈ Finset.range (n + 1), hu'.coordFun x k • exampleBasis u b k =
            hu.partialSumLinear n x -
              (hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n := by
          have h1 := example_partialSum_eq u (hu.coordCLM hcont) hb_ne n x
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h1
          rw [coordFun_exampleBasis hF hu hcont hb_ne hu' x k]
        rw [hsum, sub_sub_cancel]
      rw [heq]
      simpa only [sub_self] using (hu.tendsto_partialSumLinear x).sub (hu'.coordFun_tendsto x)
    have hnorm_tend : Filter.Tendsto
        (fun n : ℕ ↦ |(‖exampleBasis u b n‖ / b (n + 1)) * hu.coordCLM hcont (n + 1) x|) F
        (𝓝 0) := by
      simpa only [hnorm_eq, norm_zero] using hdiff.norm
    change Filter.Tendsto
      (fun n : ℕ ↦ (‖exampleBasis u b n‖ / b (n + 1)) * hu.coordCLM hcont (n + 1) x) F (𝓝 0)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hnorm_tend)
  · intro htend x
    have hrem : Filter.Tendsto
        (fun n : ℕ ↦ (hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n) F (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have ht' : Filter.Tendsto
          (fun n : ℕ ↦ (‖exampleBasis u b n‖ / b (n + 1)) * hu.coordCLM hcont (n + 1) x) F
          (𝓝 0) :=
        htend x
      have ht : Filter.Tendsto
          (fun n : ℕ ↦ |(‖exampleBasis u b n‖ / b (n + 1)) * hu.coordCLM hcont (n + 1) x|) F
          (𝓝 0) := by
        simpa only [abs_zero] using ht'.abs
      simpa only [hnorm_eq] using ht
    refine ⟨fun k ↦ exampleCoord (hu.coordCLM hcont) b k x, ?_, fun a' ha' ↦ ?_⟩
    · dsimp only
      have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
          exampleCoord (hu.coordCLM hcont) b k x • exampleBasis u b k) =
          fun n : ℕ ↦ hu.partialSumLinear n x -
            (hu.coordCLM hcont (n + 1) x / b (n + 1)) • exampleBasis u b n := by
        ext n
        exact example_partialSum_eq u (hu.coordCLM hcont) hb_ne n x
      rw [heq]
      simpa only [sub_zero] using (hu.tendsto_partialSumLinear x).sub hrem
    · exact funext fun k ↦ coord_eq_exampleCoord_of_tendsto hF hu hcont hb_ne ha' k

end ExampleConstruction

/-! ### 4. Prescribed norms on `ℓ_p`, `ℓ₁`, and Hilbert spaces -/

section LpAndHilbertRealization

private lemma schauderBasis_coordFun_of_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (b : SchauderBasis ℝ X) {F : Filter ℕ} (hF : F.IsFree) {x : X}
    {a : ℕ → ℝ}
    (ha : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), a i • b i) F (𝓝 x))
    (k : ℕ) :
    a k = b.coord k x := by
  have : F.NeBot := hF.neBot
  have happly : Filter.Tendsto
      (fun n : ℕ ↦ b.coord k (∑ i ∈ Finset.range (n + 1), a i • b i)) F (𝓝 (b.coord k x)) :=
    (b.coord k).continuous.continuousAt.tendsto.comp ha
  have hev : ∀ᶠ n : ℕ in F, b.coord k (∑ i ∈ Finset.range (n + 1), a i • b i) = a k :=
    hF.le_atTop (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦
      b.coord_sum a (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩)
  exact tendsto_nhds_unique tendsto_const_nhds (happly.congr' hev)

private lemma schauderBasis_isFilterBasis_of_isFree {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (b : SchauderBasis ℝ X) {F : Filter ℕ} (hF : F.IsFree) :
    IsFilterBasis (𝕜 := ℝ) F b := fun x ↦
  ⟨fun k ↦ b.coord k x,
   ((Filter.tendsto_add_atTop_iff_nat 1).mpr
     (by simpa [SchauderBasis.proj_apply] using b.tendsto_proj x)).mono_left hF.le_atTop,
   fun _ ha ↦ funext fun k ↦ schauderBasis_coordFun_of_tendsto b hF ha k⟩

private lemma exists_pos_norm_sub_smulRight_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X →L[ℝ] X) (hS : ‖S‖ = 1) (f : StrongDual ℝ X) (hf : ‖f‖ = 1)
    (v : X) (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 1 < a) :
    ∃ t : ℝ, 0 < t ∧ ‖S - (t⁻¹ • f).smulRight v‖ = a := by
  have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have ha2 : 0 < a + 2 := by linarith
  let t₁ : ℝ := ‖v‖ / (a + 2)
  let t₂ : ℝ := max (t₁ + 1) (2 * ‖v‖ / (a - 1))
  have ht₁_pos : 0 < t₁ := div_pos hv_pos ha2
  have ht₁₂ : t₁ ≤ t₂ := (le_of_lt (lt_add_one t₁)).trans (le_max_left _ _)
  let Fop : X →L[ℝ] X := f.smulRight v
  have hFop_norm : ‖Fop‖ = ‖v‖ := by simp [Fop, hf]
  have hsmul_eq : ∀ t : ℝ, (t⁻¹ • f).smulRight v = t⁻¹ • Fop := fun t ↦ by
    ext x
    simp [Fop, smul_smul]
  let g : ℝ → ℝ := fun t ↦ ‖S - (t⁻¹ • f).smulRight v‖
  have hg_eq : g = fun t ↦ ‖S - t⁻¹ • Fop‖ := by
    ext t
    simp [g, hsmul_eq t]
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) := by
    rw [hg_eq]
    refine ContinuousOn.norm (continuousOn_const.sub ?_)
    exact (continuousOn_id.inv₀ fun t (ht' : t ∈ Set.Icc t₁ t₂) ↦
      (ht₁_pos.trans_le ht'.1).ne').smul continuousOn_const
  have hgt₁ : a ≤ g t₁ := by
    rw [hg_eq]
    have ht₁_ne : t₁ ≠ 0 := ht₁_pos.ne'
    have hnorm_t₁ : ‖t₁⁻¹ • Fop‖ = a + 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht₁_pos).le, hFop_norm, ← div_eq_inv_mul]
      dsimp only [t₁]
      field_simp [ha2.ne', hv_pos.ne']
    have hrev := norm_sub_norm_le (t₁⁻¹ • Fop) S
    rw [norm_sub_rev, hnorm_t₁, hS] at hrev
    linarith
  have hgt₂ : g t₂ ≤ a := by
    rw [hg_eq]
    have ht₂_ge : 2 * ‖v‖ / (a - 1) ≤ t₂ := le_max_right _ _
    have ht₂_pos : 0 < t₂ := (div_pos (mul_pos zero_lt_two hv_pos) ha1).trans_le ht₂_ge
    have hnorm_t₂ : ‖t₂⁻¹ • Fop‖ ≤ (a - 1) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht₂_pos).le, hFop_norm, ← div_eq_inv_mul,
        div_le_iff₀ ht₂_pos]
      have hmul := mul_le_mul_of_nonneg_left ht₂_ge (by positivity : (0 : ℝ) ≤ (a - 1) / 2)
      have hcalc : (a - 1) / 2 * (2 * ‖v‖ / (a - 1)) = ‖v‖ := by field_simp [ha1.ne']
      linarith
    have htri := norm_sub_le S (t₂⁻¹ • Fop)
    rw [hS] at htri
    linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' ht₁₂ hg_cont ⟨hgt₂, hgt₁⟩
  exact ⟨t, ht₁_pos.trans_le ht_mem.1, ht_eq⟩

private lemma clusterPt_zero_smul_evalCLM_succ_of_isPAdmissible
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (hadm : IsPAdmissible F p.toReal a)
    {I : Set ℕ} (hI : F.IsPositiveSet I) :
    ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) p))
      (Filter.map (fun k ↦ StrongDual.toWeakDual
        (a (Nat.nth (· ∈ I) k) •
          lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p (Nat.nth (· ∈ I) k + 1))) Filter.atTop) := by
  obtain ⟨ha, hdiv⟩ := (isPAdmissible_iff_nat_nth hF).mp hadm
  have hp1 : 1 ≤ p := Fact.out
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  let φ : ℕ → ℕ := Nat.nth (· ∈ I)
  have hφ_inj : Function.Injective (fun k ↦ φ k + 1) := fun k₁ k₂ h ↦
    (Nat.nth_strictMono (hF.isPositiveSet_infinite hI)).injective (Nat.succ.inj h)
  by_contra hnot
  rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hnot
  push Not at hnot
  obtain ⟨s, ε, hε, K, hK⟩ := hnot
  have hsum_s : Summable (fun k ↦ ∑ y ∈ s, |y (φ k + 1)| ^ p.toReal) := by
    refine summable_sum fun y _ ↦ ?_
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      ((lp.memℓp y).summable hpR_pos).comp_injective hφ_inj
  have hle_sum : ∀ k ≥ K, ε ^ p.toReal * (a (φ k)) ^ (-p.toReal) ≤
      ∑ y ∈ s, |y (φ k + 1)| ^ p.toReal := fun k hk ↦ by
    obtain ⟨y, hys, hy_ge⟩ := hK k hk
    rw [StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul, lp.evalCLM_apply] at hy_ge
    have hmul := mul_le_mul_of_nonneg_left hy_ge (inv_pos.mpr (ha (φ k))).le
    rw [abs_mul, abs_of_pos (ha (φ k)), ← mul_assoc, inv_mul_cancel₀ (ha (φ k)).ne', one_mul]
      at hmul
    have hdiv_le : ε * (a (φ k))⁻¹ ≤ |y (φ k + 1)| := by linarith [mul_comm ε (a (φ k))⁻¹]
    have hrpow_le : (ε * (a (φ k))⁻¹) ^ p.toReal ≤ |y (φ k + 1)| ^ p.toReal :=
      Real.rpow_le_rpow (mul_nonneg hε.le (inv_pos.mpr (ha (φ k))).le) hdiv_le hpR_pos.le
    rw [Real.mul_rpow hε.le (inv_pos.mpr (ha (φ k))).le, Real.inv_rpow (ha (φ k)).le,
      ← Real.rpow_neg (ha (φ k)).le] at hrpow_le
    exact hrpow_le.trans
      (Finset.single_le_sum (fun z _ ↦ Real.rpow_nonneg (abs_nonneg (z (φ k + 1))) p.toReal) hys)
  have htail : Summable (fun m ↦ ε ^ p.toReal * (a (φ (m + K))) ^ (-p.toReal)) :=
    (hsum_s.comp_injective (add_left_injective K)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (ha _).le _))
      fun m ↦ hle_sum (m + K) (Nat.le_add_left K m)
  apply hdiv I hI
  rw [← summable_nat_add_iff K]
  have hmul_inv := htail.mul_left (ε ^ p.toReal)⁻¹
  have hεp : ε ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  simpa [← mul_assoc, inv_mul_cancel₀ hεp] using hmul_inv

private lemma tendsto_evalCLM_zero_atTop {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℝ) p) :
    Filter.Tendsto (fun n : ℕ ↦ x n) Filter.atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hpow_tend : Filter.Tendsto (fun n : ℕ ↦ |x n| ^ p.toReal) Filter.atTop (𝓝 0) := by
    have ht := ((lp.memℓp x).summable hpR_pos).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    simpa only [Real.norm_eq_abs] using ht
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (|x n| ^ p.toReal) ^ p.toReal⁻¹) Filter.atTop (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ r ^ p.toReal⁻¹ :=
      continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hpR_pos).le
    have hc : Filter.Tendsto (fun n : ℕ ↦ (|x n| ^ p.toReal) ^ p.toReal⁻¹) Filter.atTop
        (𝓝 ((0 : ℝ) ^ p.toReal⁻¹)) :=
      (hcont.tendsto 0).comp hpow_tend
    simpa only [Real.zero_rpow (inv_pos.mpr hpR_pos).ne'] using hc
  have habs_tend : Filter.Tendsto (fun n : ℕ ↦ |x n|) Filter.atTop (𝓝 0) :=
    hrpow.congr fun n ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hpR_pos.ne', Real.rpow_one]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_tend)

private lemma norm_lp_evalCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p k‖ = 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, lp.evalCLM_apply]
    exact lp.norm_apply_le_norm hp_pos.ne' x k
  · have h1 := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p k).le_opNorm (lp.single p k (1 : ℝ))
    simpa [lp.norm_single hp_pos] using h1

private lemma norm_lp_unconditionalBasis_proj_range {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (n : ℕ) :
    ‖(lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).proj (Finset.range (n + 1))‖ = 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  let u0 := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp
  refine le_antisymm (lp.norm_unconditionalBasis_proj_le hp (Finset.range (n + 1))) ?_
  have hfix : u0.proj (Finset.range (n + 1)) (lp.single p 0 (1 : ℝ)) = lp.single p 0 (1 : ℝ) := by
    ext i
    rw [lp.unconditionalBasis_proj_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have hle := (u0.proj (Finset.range (n + 1))).le_opNorm (lp.single p 0 (1 : ℝ))
  rw [hfix, lp.norm_single hp_pos, norm_one] at hle
  linarith

private noncomputable def lpChooseStep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) (n : ℕ) (v : lp (fun _ : ℕ ↦ ℝ) p) (hv0 : v 0 = 1) :
    { t : ℝ // 0 < t ∧
      ‖(lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).proj (Finset.range (n + 1)) -
        (t⁻¹ • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p (n + 1)).smulRight v‖ = a n } :=
  let hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  let hv_ge : 1 ≤ ‖v‖ := by simpa [hv0] using lp.norm_apply_le_norm hp_pos.ne' v 0
  let hex := exists_pos_norm_sub_smulRight_eq
    ((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).proj (Finset.range (n + 1)))
    (norm_lp_unconditionalBasis_proj_range hp n)
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p (n + 1))
    (norm_lp_evalCLM (n + 1)) v hv_ge (ha n)
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def lpConstructSeq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) :
    ℕ → { q : ℝ × lp (fun _ : ℕ ↦ ℝ) p // 0 < q.1 ∧ q.2 0 = 1 }
  | 0 => ⟨(1, lp.single p 0 (1 : ℝ)), zero_lt_one, by simp⟩
  | n + 1 =>
    let prev := lpConstructSeq hp a ha n
    let step := lpChooseStep hp a ha n prev.1.2 prev.2.2
    ⟨(step.1, prev.1.2 + step.1 • lp.single p (n + 1) (1 : ℝ)), step.2.1, by
      rw [← lp.evalCLM_apply (𝕜 := ℝ) 0, map_add, map_smul, lp.evalCLM_apply, prev.2.2,
        lp.evalCLM_apply, smul_eq_mul]
      simp⟩

private lemma lpConstructSeq_snd_eq_exampleBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) (n : ℕ) :
    (lpConstructSeq hp a ha n).1.2 =
      exampleBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp)
        (fun k ↦ (lpConstructSeq hp a ha k).1.1) n := by
  induction n with
  | zero =>
    simp [lpConstructSeq, exampleBasis_apply]
  | succ n ih =>
    rw [exampleBasis_apply, Finset.sum_range_succ, ← exampleBasis_apply, ← ih,
      lp.unconditionalBasis_apply]
    rfl

private lemma lpConstructSeq_norm_step {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) (n : ℕ) :
    let u0 := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp
    let b : ℕ → ℝ := fun k ↦ (lpConstructSeq hp a ha k).1.1
    ‖u0.proj (Finset.range (n + 1)) -
      ((b (n + 1))⁻¹ • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p (n + 1)).smulRight
        (exampleBasis u0 b n)‖ = a n := by
  dsimp only
  rw [← lpConstructSeq_snd_eq_exampleBasis hp a ha n]
  exact (lpChooseStep hp a ha n (lpConstructSeq hp a ha n).1.2
    (lpConstructSeq hp a ha n).2.2).2.2

/-- **General `ℓ_p` realization theorem (`1 ≤ p < ∞`)**: for `1 ≤ p < ∞`,
a free filter `F` on `ℕ`, and an `(F, p)`-admissible sequence `a : ℕ → ℝ` with `1 < a n` for all
`n`, there exists an `F`-basis of `lp (fun _ : ℕ ↦ ℝ) p` with continuous coordinate functionals
whose partial sum projections have norms `‖hu.partialSumCLM hcont n‖ = a n`. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (ha : ∀ n, 1 < a n)
    (hadm : IsPAdmissible F p.toReal a) :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (hu : IsFilterBasis (𝕜 := ℝ) F u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n := by
  let X := lp (fun _ : ℕ ↦ ℝ) p
  let u0 := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp
  let b₀ : SchauderBasis ℝ X := u0.toSchauderBasis
  have hu₀ : IsFilterBasis (𝕜 := ℝ) F b₀ := schauderBasis_isFilterBasis_of_isFree b₀ hF
  have hcoord₀ : ∀ k : ℕ, hu₀.coordLinear k = (b₀.coord k : X →ₗ[ℝ] ℝ) := fun k ↦ by
    ext x
    exact schauderBasis_coordFun_of_tendsto b₀ hF (hu₀.coordFun_tendsto x) k
  have hcont₀ : ∀ k : ℕ, Continuous (hu₀.coordLinear k) := fun k ↦ by
    have heq : ⇑(hu₀.coordLinear k) = ⇑(b₀.coord k) := funext fun x ↦ by
      simpa using DFunLike.congr_fun (hcoord₀ k) x
    rw [heq]
    exact (b₀.coord k).continuous
  have hclm₀ : ∀ k : ℕ, hu₀.coordCLM hcont₀ k = lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p k := fun k ↦ by
    ext x
    have h1 : hu₀.coordCLM hcont₀ k x = b₀.coord k x := DFunLike.congr_fun (hcoord₀ k) x
    rw [h1]
    simp [b₀, u0]
  have hproj : ∀ n : ℕ, hu₀.partialSumCLM hcont₀ n = u0.proj (Finset.range (n + 1)) := fun n ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [NormedSpace.IsFilterBasis.partialSumCLM_apply, GeneralSchauderBasis.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hclm₀ i, UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
      lp.unconditionalBasis_coord]
  have hb₀_eq : (b₀ : ℕ → X) = u0 := u0.coe_toSchauderBasis
  let b : ℕ → ℝ := fun n ↦ (lpConstructSeq hp a ha n).1.1
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ (lpConstructSeq hp a ha n).2.1
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ (hb_pos n).ne'
  have hnorm_step : ∀ n : ℕ,
      ‖hu₀.partialSumCLM hcont₀ n -
        ((b (n + 1))⁻¹ • hu₀.coordCLM hcont₀ (n + 1)).smulRight (exampleBasis b₀ b n)‖ = a n :=
    fun n ↦ by
      rw [hproj n, hclm₀ (n + 1), hb₀_eq]
      exact lpConstructSeq_norm_step hp a ha n
  let c : ℕ → ℝ := fun n ↦ ‖exampleBasis b₀ b n‖ / b (n + 1)
  have hc_sub_le : ∀ n : ℕ, |c n - a n| ≤ 1 := fun n ↦ by
    let T : X →L[ℝ] X :=
      ((b (n + 1))⁻¹ • hu₀.coordCLM hcont₀ (n + 1)).smulRight (exampleBasis b₀ b n)
    have hT_norm : ‖T‖ = c n := by
      dsimp only [T, c]
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (hb_pos (n + 1))).le, hclm₀, norm_lp_evalCLM, mul_one,
        inv_mul_eq_div]
    have hrev := abs_norm_sub_norm_le T (T - hu₀.partialSumCLM hcont₀ n)
    rw [sub_sub_cancel, norm_sub_rev T (hu₀.partialSumCLM hcont₀ n),
      hT_norm, hnorm_step n, hproj n, norm_lp_unconditionalBasis_proj_range hp n] at hrev
    exact hrev
  have ha_tend : Filter.Tendsto
      (fun n ↦ StrongDual.toWeakDual (a n • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p (n + 1)))
      F (𝓝 (0 : WeakDual ℝ X)) :=
    (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth hF.le_atTop).mpr fun I hI ↦
      clusterPt_zero_smul_evalCLM_succ_of_isPAdmissible hp hF hadm hI
  have hc_tend : Filter.Tendsto
      (fun n ↦ StrongDual.toWeakDual (c n • hu₀.coordCLM hcont₀ (n + 1)))
      F (𝓝 (0 : WeakDual ℝ X)) := by
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing] at ha_tend ⊢
    intro x
    have ha_x : Filter.Tendsto (fun n : ℕ ↦ a n * x (n + 1)) F (𝓝 0) := ha_tend x
    have hdiff_x : Filter.Tendsto (fun n : ℕ ↦ (c n - a n) * x (n + 1)) F (𝓝 0) := by
      have hx_tend : Filter.Tendsto (fun n : ℕ ↦ |x (n + 1)|) F (𝓝 0) := by
        simpa only [abs_zero] using
          ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_evalCLM_zero_atTop hp x)).abs.mono_left
            hF.le_atTop
      refine squeeze_zero_norm (fun n ↦ ?_) hx_tend
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc_sub_le n)
    have hadd := ha_x.add hdiff_x
    simp only [add_zero] at hadd
    change Filter.Tendsto (fun n : ℕ ↦ c n * hu₀.coordCLM hcont₀ (n + 1) x) F (𝓝 0)
    refine hadd.congr fun n ↦ ?_
    rw [hclm₀, lp.evalCLM_apply]
    ring
  have hv_basis : IsFilterBasis (𝕜 := ℝ) F (exampleBasis b₀ b) :=
    (isFilterBasis_exampleBasis_iff hF hu₀ hcont₀ hb_pos).mpr hc_tend
  have hcont_v : ∀ k : ℕ, Continuous (hv_basis.coordLinear k) :=
    continuous_coordLinear_exampleBasis hF hu₀ hcont₀ hb_ne hv_basis
  refine ⟨exampleBasis b₀ b, hv_basis, hcont_v, fun n ↦ ?_⟩
  rw [partialSumCLM_exampleBasis_eq hF hu₀ hcont₀ hb_ne hv_basis hcont_v n]
  exact hnorm_step n

/-- Real-exponent version of `exists_isFilterBasis_norm_partialSumCLM_lp`.
-/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_ofReal
    {p : ℝ} (hp1 : 1 ≤ p) {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (ha : ∀ n, 1 < a n)
    (hadm : IsPAdmissible F p a) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hu : IsFilterBasis (𝕜 := ℝ) F u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n := by
  intro _
  refine exists_isFilterBasis_norm_partialSumCLM_lp ENNReal.ofReal_ne_top hF ha ?_
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)]

/-- **Complete `ℓ₁` characterization of partial sum operator norms**:
for a free filter `F` on `ℕ` and reals `a : ℕ → ℝ` with `1 < a n`, the following are equivalent:
1. there exists an `F`-basis of `ℓ₁(ℕ, ℝ)` with continuous coordinate functionals and partial sum
   norms `a n`;
2. there exists an infinite-dimensional real Banach space `X` and an `F`-basis of `X` with
   continuous coordinate functionals and partial sum norms `a n`;
3. `a` is `(F, 1)`-admissible. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_one_tfae
    {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) :
    List.TFAE
      [∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (hu : IsFilterBasis (𝕜 := ℝ) F u)
         (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
         ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n,
       ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
         CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
         ∃ (u : ℕ → X) (hu : IsFilterBasis (𝕜 := ℝ) F u)
           (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
           ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n,
       IsPAdmissible F 1 a] := by
  tfae_have 1 → 2 := by
    rintro ⟨u, hu, hcont, hnorm⟩
    exact ⟨lp (fun _ : ℕ ↦ ℝ) 1, inferInstance, inferInstance, inferInstance,
      hu.not_finiteDimensional hF, u, hu, hcont, hnorm⟩
  tfae_have 2 → 3 := by
    rintro ⟨X, _, _, hcomp, _, u, hu, hcont, hnorm⟩
    have hadm := isPAdmissible_one_norm_partialSumCLM hF hu hcont
    simpa only [hnorm] using hadm
  tfae_have 3 → 1 := fun hadm ↦
    exists_isFilterBasis_norm_partialSumCLM_lp (p := 1) ENNReal.one_ne_top hF ha
      (by simpa using hadm)
  tfae_finish

/-- **Complete Hilbert-space characterization of partial sum operator norms**: for a free filter
`F` on `ℕ` and reals `a : ℕ → ℝ` with `1 < a n`, `a` can be realized as the sequence of partial
sum operator norms of an `F`-basis (with continuous coordinate functionals) in some
infinite-dimensional real Hilbert space iff `a` is `(F, 2)`-admissible. -/
theorem exists_isFilterBasis_norm_partialSumCLM_hilbert_iff
    {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (ha : ∀ n, 1 < a n) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
        CompleteSpace H ∧ ¬ FiniteDimensional ℝ H ∧
        ∃ (u : ℕ → H) (hu : IsFilterBasis (𝕜 := ℝ) F u)
          (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
          ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n) ↔
      IsPAdmissible F 2 a := by
  constructor
  · rintro ⟨H, _, _, hcomp, _, u, hu, hcont, hnorm⟩
    have hadm := isPAdmissible_two_norm_partialSumCLM_hilbert hF hu hcont
    simpa only [hnorm] using hadm
  · intro hadm
    obtain ⟨u, hu, hcont, hnorm⟩ := exists_isFilterBasis_norm_partialSumCLM_lp (p := 2)
      ENNReal.ofNat_ne_top hF ha (by simpa using hadm)
    exact ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
      hu.not_finiteDimensional hF, u, hu, hcont, hnorm⟩

/-- **`ℓ₂` specialization of Theorem 4.6**: a sequence `a : ℕ → ℝ` with
`1 < a n` is realized as the partial sum operator norms of an `F`-basis of `ℓ₂(ℕ, ℝ)` with
continuous coordinate functionals iff `a` is `(F, 2)`-admissible. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_two_iff
    {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (ha : ∀ n, 1 < a n) :
    (∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n) ↔
      IsPAdmissible F 2 a := by
  constructor
  · rintro ⟨u, hu, hcont, hnorm⟩
    have hadm := isPAdmissible_two_norm_partialSumCLM_lp_two hF hu hcont
    simpa only [hnorm] using hadm
  · intro hadm
    exact exists_isFilterBasis_norm_partialSumCLM_lp (p := 2) ENNReal.ofNat_ne_top hF ha
      (by simpa using hadm)

/-- **Combined `ℓ_p` partial-sum norm bounds for `1 < p < 2`** (`\label{thm-F-bas-nec}` and
`\label{thm-F-bas-3}`): for a free filter `F` on `ℕ`, `1 < p < 2`, and `a : ℕ → ℝ` with
`1 < a n`:
- if `a` is `(F, p)`-admissible, then `a` is realized by an `F`-basis of `ℓ_p(ℕ, ℝ)` with
  continuous coordinate functionals;
- conversely, any sequence of partial sum operator norms on `ℓ_p(ℕ, ℝ)` is `(F, s)`-admissible
  for all `1 ≤ s < p`. -/
theorem lp_partialSumCLM_filterBasis_bounds
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) :
    (IsPAdmissible F p.toReal a →
      ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n) ∧
    (∀ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {s : ℝ},
        1 ≤ s → s < p.toReal → IsPAdmissible F s (fun n ↦ ‖hu.partialSumCLM hcont n‖)) :=
  ⟨exists_isFilterBasis_norm_partialSumCLM_lp (hp2.trans (by norm_num)).ne hF ha,
   fun _ hu hcont {_} hs1 hsp ↦
     isPAdmissible_of_lt_norm_partialSumCLM_lp hp1 hp2 hF hu hcont hs1 hsp⟩

/-- Real-exponent version of `lp_partialSumCLM_filterBasis_bounds`. -/
theorem lp_partialSumCLM_filterBasis_bounds_ofReal
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ)
    (ha : ∀ n, 1 < a n) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
    (IsPAdmissible F p a →
      ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n) ∧
    (∀ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hu : IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) {s : ℝ},
        1 ≤ s → s < p → IsPAdmissible F s (fun n ↦ ‖hu.partialSumCLM hcont n‖)) := by
  intro _
  exact ⟨fun hadm ↦ exists_isFilterBasis_norm_partialSumCLM_lp_ofReal hp1.le hF ha hadm,
   fun _ hu hcont {_} hs1 hsp ↦
     isPAdmissible_of_lt_norm_partialSumCLM_lp_ofReal hp1 hp2 hF hu hcont hs1 hsp⟩

end LpAndHilbertRealization

/-! ### 5. Concrete positive and negative witnesses for the harmonic `summableFilter` -/

section ConcreteWitnesses

private lemma isPositiveSet_univ_harmonic :
    (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsPositiveSet Set.univ := by
  have : (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).NeBot :=
    Filter.isFree_summableFilter_harmonic.neBot
  exact Filter.isPositiveSet_univ _

private lemma not_summable_add_two_inv_of_isPositiveSet_harmonic {I : Set ℕ}
    (hI : (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsPositiveSet I) :
    ¬ Summable (fun n : ↥I ↦ ((n : ℝ) + 2)⁻¹) := by
  intro hsum
  apply Filter.isPositiveSet_summableFilter_iff.mp hI
  have hle : ∀ n : ↥I, (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [one_div, one_div, ← mul_inv, inv_le_inv₀ (by positivity) hn2]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
  have hsum_half := hsum.of_nonneg_of_le (fun _ ↦ by positivity) hle
  simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
    hsum_half.mul_left 2

private lemma summable_nat_add_two_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-r)) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have h2 : Summable (fun n : ℕ ↦ (((n : ℝ) + 2) ^ r)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr h
  exact h2.congr fun n ↦ (Real.rpow_neg (by positivity) r).symm

/-- **Positive witness on `ℓ₁(ℕ, ℝ)`**: for the harmonic `Filter.summableFilter`, the sequence
`a n = n + 2` is realized as the partial sum operator norms of an `F`-basis with continuous
coordinate functionals. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_one_harmonic_add_two :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1)
      (hu : IsFilterBasis (𝕜 := ℝ)
        (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = (n : ℝ) + 2 := by
  refine ((exists_isFilterBasis_norm_partialSumCLM_lp_one_tfae
    Filter.isFree_summableFilter_harmonic (fun n : ℕ ↦ (n : ℝ) + 2)
    (fun n ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])).out 1 3).mpr ?_
  exact isPAdmissible_one_iff.mpr
    ⟨fun _ ↦ by positivity, fun _ hI ↦ not_summable_add_two_inv_of_isPositiveSet_harmonic hI⟩

/-- **Positive witness on `ℓ₂(ℕ, ℝ)`**: for the harmonic `Filter.summableFilter`, the sequence
`a n = √(n + 2)` is realized as the partial sum operator norms of an `F`-basis with continuous
coordinate functionals. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_two_harmonic_sqrt_add_two :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (hu : IsFilterBasis (𝕜 := ℝ)
        (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = Real.sqrt ((n : ℝ) + 2) := by
  have ha : ∀ n : ℕ, 1 < Real.sqrt ((n : ℝ) + 2) := fun n ↦
    Real.lt_sqrt_of_sq_lt (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  refine (exists_isFilterBasis_norm_partialSumCLM_lp_two_iff
    Filter.isFree_summableFilter_harmonic ha).mpr ?_
  refine isPAdmissible_two_iff.mpr
    ⟨fun n ↦ zero_lt_one.trans (ha n), fun I hI ↦ ?_⟩
  have heq : (fun n : ↥I ↦ (Real.sqrt ((n : ℝ) + 2) ^ 2)⁻¹) =
      fun n : ↥I ↦ ((n : ℝ) + 2)⁻¹ := by
    ext n
    rw [Real.sq_sqrt (by positivity)]
  rw [heq]
  exact not_summable_add_two_inv_of_isPositiveSet_harmonic hI

/-- **Positive witness on `ℓ_{3/2}(ℕ, ℝ)`**: for the harmonic `Filter.summableFilter`, the sequence
`a n = (n + 2) ^ (2 / 3)` is realized as the partial sum operator norms of an `F`-basis with
continuous coordinate functionals. -/
theorem exists_isFilterBasis_norm_partialSumCLM_lp_three_halves_harmonic_rpow :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (hu : IsFilterBasis (𝕜 := ℝ)
        (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = ((n : ℝ) + 2) ^ ((2 : ℝ) / 3) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  have ha : ∀ n : ℕ, 1 < ((n : ℝ) + 2) ^ ((2 : ℝ) / 3) := fun n ↦
    Real.one_lt_rpow (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by norm_num)
  refine exists_isFilterBasis_norm_partialSumCLM_lp_ofReal (p := 3 / 2) (by norm_num)
    Filter.isFree_summableFilter_harmonic ha ?_
  refine isPAdmissible_iff.mpr
    ⟨fun n ↦ zero_lt_one.trans (ha n), fun I hI ↦ ?_⟩
  have heq : (fun n : ↥I ↦ (((n : ℝ) + 2) ^ ((2 : ℝ) / 3)) ^ (-(3 / 2 : ℝ))) =
      fun n : ↥I ↦ ((n : ℝ) + 2)⁻¹ := by
    ext n
    rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * -(3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [heq]
  exact not_summable_add_two_inv_of_isPositiveSet_harmonic hI

/-- **Negative separation witness on real Hilbert spaces**: for the harmonic
`Filter.summableFilter`, the sequence `a n = n + 2` (realizable on `ℓ₁`) cannot be realized as
partial sum operator norms of any `F`-basis with continuous coordinate functionals in any
infinite-dimensional real Hilbert space. -/
theorem not_exists_isFilterBasis_norm_partialSumCLM_hilbert_harmonic_add_two :
    ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
        CompleteSpace H ∧ ¬ FiniteDimensional ℝ H ∧
        ∃ (u : ℕ → H)
          (hu : IsFilterBasis (𝕜 := ℝ)
            (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) u)
          (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
          ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = (n : ℝ) + 2 := by
  intro hex
  have ha : ∀ n : ℕ, 1 < (n : ℝ) + 2 := fun n ↦
    by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hadm := (exists_isFilterBasis_norm_partialSumCLM_hilbert_iff
    Filter.isFree_summableFilter_harmonic ha).mp hex
  have hdiv := (isPAdmissible_two_iff.mp hadm).2 Set.univ isPositiveSet_univ_harmonic
  apply hdiv
  have hsum : Summable (fun n : ℕ ↦ (((n : ℝ) + 2) ^ 2)⁻¹) :=
    (summable_nat_add_two_rpow_neg (r := 2) (by norm_num)).congr fun n ↦ by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  exact hsum.comp_injective Subtype.coe_injective

/-- **Negative separation witness on `ℓ_{3/2}(ℕ, ℝ)`**: for the harmonic `Filter.summableFilter`,
the sequence `a n = n + 2` (realizable on `ℓ₁`) cannot be realized as partial sum operator norms of
any `F`-basis of `ℓ_{3/2}(ℕ, ℝ)` with continuous coordinate functionals. -/
theorem not_exists_isFilterBasis_norm_partialSumCLM_lp_three_halves_harmonic_add_two :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    ¬ ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (hu : IsFilterBasis (𝕜 := ℝ)
        (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = (n : ℝ) + 2 := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  rintro ⟨u, hu, hcont, hnorm⟩
  have hadm := isPAdmissible_of_lt_norm_partialSumCLM_lp_ofReal (p := 3 / 2)
    (by norm_num) (by norm_num) Filter.isFree_summableFilter_harmonic hu hcont
    (s := 5 / 4) (by norm_num) (by norm_num)
  have hdiv := hadm.2 Set.univ isPositiveSet_univ_harmonic
  simp only [hnorm] at hdiv
  exact hdiv ((summable_nat_add_two_rpow_neg (r := 5 / 4) (by norm_num)).comp_injective
    Subtype.coe_injective)

end ConcreteWitnesses

end Papers.arxiv_2509_20002
