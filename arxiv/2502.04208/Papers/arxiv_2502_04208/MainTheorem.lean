module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.MixtureSupermartingale

/-!
# Coordinate-Density Sufficiency Model and One-Sided Test Supermartingales

This module formalizes the elementary conditional-density and Neyman–Fisher sufficiency model of
Grünwald and Koolen (`arXiv:2502.04208v2`, Section 2, Equation (4), Lemma 3, and Theorem 4) and
constructs a continuous Gaussian non-vacuity witness under standard Lean axioms:

1. **Elementary conditional-density and Neyman–Fisher factorization model**: `prefixObs`,
   `prefixFiltration`, `suppJoint`, `fJoint`, `condLR`, `jointLR`, `condStatLR`, `condStatLaw`,
   `HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, and `HasCoordinateDensityLaw`,
   establishing the conditional likelihood-ratio reduction (`condLR_eq_statLR_div_jointLR`),
   conditional Radon–Nikodym identity (`condStatLaw_eq_withDensity_condStatLR`), pointwise
   conditional equivalence (`condLR_eq_condStatLR`), conditional monotonicity in the sufficient
   statistic (`monotoneOn_condStatLR`), product-to-joint likelihood-ratio identity
   (`prod_condStatLR_eq_jointLR`), and test supermartingale property on the coordinate filtration
   (`isTestSupermartingale_jointLRProcess_of_sufficient_mlr`,
   `isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr`).
2. **Non-vacuity witness**: verification on the continuous standard Gaussian location family
   (`exists_gaussian_sufficient_mlr_witness`).

## Main declarations

- `Papers.arxiv_2502_04208.prefixObs`,
  `Papers.arxiv_2502_04208.prefixFiltration`,
  `Papers.arxiv_2502_04208.suppJoint`,
  `Papers.arxiv_2502_04208.fJoint`,
  `Papers.arxiv_2502_04208.condLR`,
  `Papers.arxiv_2502_04208.jointLR`,
  `Papers.arxiv_2502_04208.condStatLR`,
  `Papers.arxiv_2502_04208.condStatLaw`,
  `Papers.arxiv_2502_04208.jointLRProcess`,
  `Papers.arxiv_2502_04208.prodCondStatLRProcess`.
- `Papers.arxiv_2502_04208.HasElementaryCondDensities`,
  `Papers.arxiv_2502_04208.HasNeymanFisherSufficiency`,
  `Papers.arxiv_2502_04208.HasCoordinateDensityLaw`.
- `Papers.arxiv_2502_04208.condLR_eq_statLR_div_jointLR`,
  `Papers.arxiv_2502_04208.condStatLaw_eq_withDensity_condStatLR`,
  `Papers.arxiv_2502_04208.condLR_eq_condStatLR`,
  `Papers.arxiv_2502_04208.monotoneOn_condStatLR`,
  `Papers.arxiv_2502_04208.prod_condStatLR_eq_jointLR`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_jointLRProcess_of_sufficient_mlr`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr`,
  `Papers.arxiv_2502_04208.isTestMartingale_jointLRProcess_and_prodCondStatLRProcess`,
  `Papers.arxiv_2502_04208.exists_gaussian_sufficient_mlr_witness`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):

- `\label{eq:sufficiency}` (Section 2, Eq. (4)): `HasNeymanFisherSufficiency`.
- `\label{eq:suffcons}` and `\label{lem:main}` (Section 2, Eq. (7) and Lemma 3):
  `condLR_eq_statLR_div_jointLR`, `condStatLaw_eq_withDensity_condStatLR`, `condLR_eq_condStatLR`,
  `monotoneOn_condStatLR`.
- `\label{thm:main}` (Section 2, Theorem 4): `prod_condStatLR_eq_jointLR`,
  `prodCondStatLRProcess_ae_eq_jointLRProcess`,
  `isTestSupermartingale_jointLRProcess_of_sufficient_mlr`,
  `isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr`.
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section CoordinateDensityModel

/-- Length-`n` prefix tuple `(U 0 ω, …, U (n - 1) ω)` of a coordinate process
`U : (i : ℕ) → Ω → E i`. -/
@[expose] def prefixObs {Ω : Type*} {E : ℕ → Type*} (U : ∀ i, Ω → E i) (n : ℕ) (ω : Ω) :
    ∀ i : Fin n, E i.val :=
  fun i ↦ U i.val ω

lemma prefixObs_def {Ω : Type*} {E : ℕ → Type*} (U : ∀ i, Ω → E i) (n : ℕ) (ω : Ω) :
    prefixObs U n ω = fun i : Fin n ↦ U i.val ω :=
  rfl

@[simp, grind =]
lemma prefixObs_apply {Ω : Type*} {E : ℕ → Type*} (U : ∀ i, Ω → E i) (n : ℕ) (ω : Ω)
    (i : Fin n) : prefixObs U n ω i = U i.val ω :=
  rfl

@[simp]
lemma prefixObs_succ {Ω : Type*} {E : ℕ → Type*} (U : ∀ i, Ω → E i) (n : ℕ) (ω : Ω) :
    prefixObs U (n + 1) ω = Fin.snoc (prefixObs U n ω) (U n ω) := by
  ext j
  cases j using Fin.lastCases <;> simp

lemma measurable_prefixObs {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {U : ∀ i, Ω → E i} (hU : ∀ i, Measurable (U i)) (n : ℕ) :
    Measurable (prefixObs U n) :=
  Measurable.of_eval fun i ↦ hU i.val

/-- Natural filtration `σ(U_0, …, U_{n-1})` generated by the finite prefixes `prefixObs U n` of a
measurable coordinate process `U`. -/
@[expose] def prefixFiltration {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] (U : ∀ i, Ω → E i) (hU : ∀ i, Measurable (U i)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap (prefixObs U n) inferInstance
  mono' m n hmn := by
    let res : (∀ i : Fin n, E i.val) → ∀ j : Fin m, E j.val :=
      fun u j ↦ u (Fin.castLE hmn j)
    have hres : Measurable res :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE hmn j)
    change MeasurableSpace.comap (res ∘ prefixObs U n) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' n := (measurable_prefixObs hU n).comap_le

@[simp]
lemma prefixFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] (U : ∀ i, Ω → E i) (hU : ∀ i, Measurable (U i)) (n : ℕ) :
    prefixFiltration U hU n = MeasurableSpace.comap (prefixObs U n) inferInstance :=
  rfl

/-- Joint support of the first `n` coordinates generated inductively by one-step conditional
supports `suppStep n uPrev : Set (E n)`. -/
@[expose] def suppJoint {E : ℕ → Type*} (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)) :
    ∀ n, Set (∀ i : Fin n, E i.val)
  | 0 => univ
  | n + 1 => {u | Fin.init u ∈ suppJoint suppStep n ∧ u (Fin.last n) ∈ suppStep n (Fin.init u)}

lemma suppJoint_def {E : ℕ → Type*} (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
    (n : ℕ) : suppJoint suppStep (n + 1) =
      {u : ∀ i : Fin (n + 1), E i.val |
        Fin.init u ∈ suppJoint suppStep n ∧ u (Fin.last n) ∈ suppStep n (Fin.init u)} :=
  rfl

@[simp, grind =]
lemma suppJoint_zero {E : ℕ → Type*} (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)) :
    suppJoint suppStep 0 = univ :=
  rfl

@[simp, grind =]
lemma mem_suppJoint_succ {E : ℕ → Type*}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)} {n : ℕ}
    {u : ∀ i : Fin (n + 1), E i.val} :
    u ∈ suppJoint suppStep (n + 1) ↔
      Fin.init u ∈ suppJoint suppStep n ∧ u (Fin.last n) ∈ suppStep n (Fin.init u) :=
  Iff.rfl

@[grind =]
lemma snoc_mem_suppJoint {E : ℕ → Type*}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)} {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} {uNext : E n} :
    Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1) ↔
      uPrev ∈ suppJoint suppStep n ∧ uNext ∈ suppStep n uPrev := by
  simp [suppJoint]

/-- Joint density `fJoint fCond δ n u = ∏ i : Fin n, fCond δ i (u_{< i}) (u_i)` of the first `n`
coordinates obtained by multiplying elementary conditional densities. -/
@[expose] def fJoint {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ : ℝ) (n : ℕ)
    (u : ∀ i : Fin n, E i.val) : ℝ :=
  ∏ i : Fin n, fCond δ i.val (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j)) (u i)

lemma fJoint_def {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ : ℝ) (n : ℕ)
    (u : ∀ i : Fin n, E i.val) :
    fJoint fCond δ n u =
      ∏ i : Fin n, fCond δ i.val (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j)) (u i) :=
  rfl

@[simp, grind =]
lemma fJoint_zero {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ : ℝ)
    (u : ∀ i : Fin 0, E i.val) : fJoint fCond δ 0 u = 1 := by
  simp [fJoint]

lemma fJoint_succ {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ : ℝ) (n : ℕ)
    (u : ∀ i : Fin (n + 1), E i.val) :
    fJoint fCond δ (n + 1) u =
      fJoint fCond δ n (Fin.init u) * fCond δ n (Fin.init u) (u (Fin.last n)) := by
  rw [fJoint, Fin.prod_univ_castSucc]
  rfl

@[simp, grind =]
lemma fJoint_snoc {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (uNext : E n) :
    fJoint fCond δ (n + 1) (Fin.snoc uPrev uNext) =
      fJoint fCond δ n uPrev * fCond δ n uPrev uNext := by
  rw [fJoint_succ, Fin.init_snoc, Fin.snoc_last]

/-- Elementary one-step conditional likelihood ratio of `uNext` given `uPrev` for `δPlus` relative
to `δ₀`. -/
@[expose] noncomputable def condLR {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (uNext : E n) : ℝ :=
  fCond δPlus n uPrev uNext / fCond δ₀ n uPrev uNext

lemma condLR_def {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (uNext : E n) :
    condLR fCond δ₀ δPlus n uPrev uNext = fCond δPlus n uPrev uNext / fCond δ₀ n uPrev uNext :=
  rfl

/-- Joint likelihood ratio of a length-`n` prefix `u` for `δPlus` relative to `δ₀`. -/
@[expose] noncomputable def jointLR {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (u : ∀ i : Fin n, E i.val) : ℝ :=
  fJoint fCond δPlus n u / fJoint fCond δ₀ n u

lemma jointLR_def {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (u : ∀ i : Fin n, E i.val) :
    jointLR fCond δ₀ δPlus n u = fJoint fCond δPlus n u / fJoint fCond δ₀ n u :=
  rfl

@[simp, grind =]
lemma jointLR_zero {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ)
    (u : ∀ i : Fin 0, E i.val) : jointLR fCond δ₀ δPlus 0 u = 1 := by
  simp [jointLR]

lemma jointLR_succ {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (u : ∀ i : Fin (n + 1), E i.val) :
    jointLR fCond δ₀ δPlus (n + 1) u =
      jointLR fCond δ₀ δPlus n (Fin.init u) *
        condLR fCond δ₀ δPlus n (Fin.init u) (u (Fin.last n)) := by
  rw [jointLR, fJoint_succ, fJoint_succ, mul_div_mul_comm]
  rfl

@[simp, grind =]
lemma jointLR_snoc {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (uNext : E n) :
    jointLR fCond δ₀ δPlus (n + 1) (Fin.snoc uPrev uNext) =
      jointLR fCond δ₀ δPlus n uPrev * condLR fCond δ₀ δPlus n uPrev uNext := by
  rw [jointLR_succ, Fin.init_snoc, Fin.snoc_last]

/-- Conditional likelihood ratio of the sufficient statistic `T_{n+1} = t` given past prefix
`uPrev` for `δPlus` relative to `δ₀`, given by `statLR (fStat n) (suppStat n) δ₀ δPlus t /
jointLR fCond δ₀ δPlus n uPrev`. -/
@[expose] noncomputable def condStatLR {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (fStat : ℕ → ℝ → ℝ → ℝ) (suppStat : ℕ → Set ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (t : ℝ) : ℝ :=
  statLR (fStat n) (suppStat n) δ₀ δPlus t / jointLR fCond δ₀ δPlus n uPrev

lemma condStatLR_def {E : ℕ → Type*}
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (fStat : ℕ → ℝ → ℝ → ℝ) (suppStat : ℕ → Set ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) (t : ℝ) :
    condStatLR fCond fStat suppStat δ₀ δPlus n uPrev t =
      statLR (fStat n) (suppStat n) δ₀ δPlus t / jointLR fCond δ₀ δPlus n uPrev :=
  rfl

/-- Elementary conditional distribution of `T_{n+1} = tStat n (Fin.snoc uPrev U_{n+1})` given past
prefix `uPrev` under parameter `δ`, defined as the pushforward of the elementary conditional
measure `(νStep n).withDensity (ENNReal.ofReal ∘ fCond δ n uPrev)` along `uNext ↦ tStat n
(Fin.snoc uPrev uNext)`. -/
@[expose] noncomputable def condStatLaw {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (νStep : ∀ i, Measure (E i)) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ) (δ : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) : Measure ℝ :=
  ((νStep n).withDensity fun uNext ↦ ENNReal.ofReal (fCond δ n uPrev uNext)).map
    fun uNext ↦ tStat n (Fin.snoc uPrev uNext)

lemma condStatLaw_def {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (νStep : ∀ i, Measure (E i)) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ) (δ : ℝ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) :
    condStatLaw νStep fCond tStat δ n uPrev =
      ((νStep n).withDensity fun uNext ↦ ENNReal.ofReal (fCond δ n uPrev uNext)).map
        fun uNext ↦ tStat n (Fin.snoc uPrev uNext) :=
  rfl

/-- Joint likelihood-ratio stochastic process `n ↦ ω ↦ jointLR fCond δ₀ δPlus n (prefixObs U n ω)`.
-/
@[expose] noncomputable def jointLRProcess {Ω : Type*} {E : ℕ → Type*}
    (U : ∀ i, Ω → E i) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  jointLR fCond δ₀ δPlus n (prefixObs U n ω)

lemma jointLRProcess_def {Ω : Type*} {E : ℕ → Type*}
    (U : ∀ i, Ω → E i) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) :
    jointLRProcess U fCond δ₀ δPlus n ω = jointLR fCond δ₀ δPlus n (prefixObs U n ω) :=
  rfl

/-- Product of past-conditional sufficient-statistic likelihood ratios
`∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i (prefixObs U i ω)
(tStat i (prefixObs U (i + 1) ω))`. -/
@[expose] noncomputable def prodCondStatLRProcess {Ω : Type*} {E : ℕ → Type*}
    (U : ∀ i, Ω → E i) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (fStat : ℕ → ℝ → ℝ → ℝ) (suppStat : ℕ → Set ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.val
    (prefixObs U i.val ω) (tStat i.val (prefixObs U (i.val + 1) ω))

lemma prodCondStatLRProcess_def {Ω : Type*} {E : ℕ → Type*}
    (U : ∀ i, Ω → E i) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (fStat : ℕ → ℝ → ℝ → ℝ) (suppStat : ℕ → Set ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) :
    prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus n ω =
      ∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.val
        (prefixObs U i.val ω) (tStat i.val (prefixObs U (i.val + 1) ω)) :=
  rfl

@[simp, grind =]
lemma prodCondStatLRProcess_zero {Ω : Type*} {E : ℕ → Type*}
    (U : ∀ i, Ω → E i) (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (fStat : ℕ → ℝ → ℝ → ℝ) (suppStat : ℕ → Set ℝ)
    (δ₀ δPlus : ℝ) (ω : Ω) :
    prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus 0 ω = 1 := by
  simp [prodCondStatLRProcess]

/-- Standing regularity of an elementary conditional-density family `fCond` with common conditional
supports `suppStep` on `Δ`: measurability of the joint support sets and uncurried conditional
densities, global nonnegativity, strict positivity on `suppStep`, and vanishing outside `suppStep`
whenever the prefix lies in `suppJoint`. -/
@[expose] def HasElementaryCondDensities {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (Δ : Set ℝ) (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) : Prop :=
  (∀ n, MeasurableSet (suppJoint suppStep n)) ∧
    (∀ δ ∈ Δ, ∀ n, Measurable fun p : (∀ i : Fin n, E i.val) × E n ↦ fCond δ n p.1 p.2) ∧
    (∀ δ ∈ Δ, ∀ n uPrev uNext, 0 ≤ fCond δ n uPrev uNext) ∧
    (∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
      ∀ uNext ∈ suppStep n uPrev, 0 < fCond δ n uPrev uNext) ∧
    ∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
      ∀ uNext ∉ suppStep n uPrev, fCond δ n uPrev uNext = 0

lemma hasElementaryCondDensities_def {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (Δ : Set ℝ) (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ) :
    HasElementaryCondDensities Δ suppStep fCond =
      ((∀ n, MeasurableSet (suppJoint suppStep n)) ∧
        (∀ δ ∈ Δ, ∀ n, Measurable fun p : (∀ i : Fin n, E i.val) × E n ↦ fCond δ n p.1 p.2) ∧
        (∀ δ ∈ Δ, ∀ n uPrev uNext, 0 ≤ fCond δ n uPrev uNext) ∧
        (∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
          ∀ uNext ∈ suppStep n uPrev, 0 < fCond δ n uPrev uNext) ∧
        ∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
          ∀ uNext ∉ suppStep n uPrev, fCond δ n uPrev uNext = 0) :=
  rfl

@[simp, grind =]
lemma hasElementaryCondDensities_iff {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ} :
    HasElementaryCondDensities Δ suppStep fCond ↔
      (∀ n, MeasurableSet (suppJoint suppStep n)) ∧
        (∀ δ ∈ Δ, ∀ n, Measurable fun p : (∀ i : Fin n, E i.val) × E n ↦ fCond δ n p.1 p.2) ∧
        (∀ δ ∈ Δ, ∀ n uPrev uNext, 0 ≤ fCond δ n uPrev uNext) ∧
        (∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
          ∀ uNext ∈ suppStep n uPrev, 0 < fCond δ n uPrev uNext) ∧
        ∀ δ ∈ Δ, ∀ n uPrev, uPrev ∈ suppJoint suppStep n →
          ∀ uNext ∉ suppStep n uPrev, fCond δ n uPrev uNext = 0 :=
  Iff.rfl

lemma HasElementaryCondDensities.measurable_fCond_step {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ)
    (uPrev : ∀ i : Fin n, E i.val) : Measurable (fCond δ n uPrev) :=
  (h.2.1 δ hδ n).comp measurable_prodMk_left

lemma HasElementaryCondDensities.measurable_fJoint {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ) :
    Measurable (fJoint fCond δ n) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hprev : Measurable fun u : ∀ k : Fin n, E k.val ↦
      fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE i.isLt.le j)
  exact (h.2.1 δ hδ i.val).comp (hprev.prodMk (measurable_pi_apply i))

lemma HasElementaryCondDensities.fJoint_nonneg {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ)
    (u : ∀ i : Fin n, E i.val) : 0 ≤ fJoint fCond δ n u :=
  Finset.prod_nonneg fun i _ ↦ h.2.2.1 δ hδ i.val _ _

lemma HasElementaryCondDensities.fJoint_pos_of_mem {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ : ℝ} (hδ : δ ∈ Δ) :
    ∀ {n : ℕ} {u : ∀ i : Fin n, E i.val}, u ∈ suppJoint suppStep n → 0 < fJoint fCond δ n u
  | 0, _, _ => by simp
  | n + 1, u, hu => by
    rw [fJoint_succ]
    exact mul_pos (h.fJoint_pos_of_mem hδ hu.1) (h.2.2.2.1 δ hδ n (Fin.init u) hu.1 _ hu.2)

lemma HasElementaryCondDensities.fJoint_eq_zero_of_notMem {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ : ℝ} (hδ : δ ∈ Δ) :
    ∀ {n : ℕ} {u : ∀ i : Fin n, E i.val}, u ∉ suppJoint suppStep n → fJoint fCond δ n u = 0
  | 0, _, hu => (hu (mem_univ _)).elim
  | n + 1, u, hu => by
    rw [fJoint_succ]
    by_cases hinit : Fin.init u ∈ suppJoint suppStep n
    · have hlast : u (Fin.last n) ∉ suppStep n (Fin.init u) := fun hl ↦ hu ⟨hinit, hl⟩
      rw [h.2.2.2.2 δ hδ n (Fin.init u) hinit _ hlast, mul_zero]
    · rw [h.fJoint_eq_zero_of_notMem hδ hinit, zero_mul]

lemma HasElementaryCondDensities.jointLR_pos_of_mem {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    (h : HasElementaryCondDensities Δ suppStep fCond) {δ₀ δPlus : ℝ}
    (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) {n : ℕ} {u : ∀ i : Fin n, E i.val}
    (hu : u ∈ suppJoint suppStep n) : 0 < jointLR fCond δ₀ δPlus n u :=
  div_pos (h.fJoint_pos_of_mem hδPlus hu) (h.fJoint_pos_of_mem hδ₀ hu)

/-- **Neyman–Fisher sufficiency factorization with MLR statistic densities**: at each sample size
`n + 1`, `tStat n` is measurable, `fStat n` satisfies `HasMLRProperty Δ (suppStat n) (νStat n)
(fStat n)`, `qFactor n` is strictly positive on `suppJoint suppStep (n + 1)`, and on `suppJoint
suppStep (n + 1)` the joint density factors as `fJoint fCond δ (n + 1) u = fStat n δ (tStat n u) *
qFactor n u` for every `δ ∈ Δ`. -/
@[expose] def HasNeymanFisherSufficiency {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (Δ : Set ℝ) (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (suppStat : ℕ → Set ℝ) (νStat : ℕ → Measure ℝ) (fStat : ℕ → ℝ → ℝ → ℝ)
    (qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ) : Prop :=
  (∀ n, Measurable (tStat n)) ∧
    (∀ n, HasMLRProperty Δ (suppStat n) (νStat n) (fStat n)) ∧
    (∀ n, ∀ u ∈ suppJoint suppStep (n + 1), 0 < qFactor n u) ∧
    ∀ δ ∈ Δ, ∀ n, ∀ u ∈ suppJoint suppStep (n + 1),
      fJoint fCond δ (n + 1) u = fStat n δ (tStat n u) * qFactor n u

lemma hasNeymanFisherSufficiency_def {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (Δ : Set ℝ) (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (suppStat : ℕ → Set ℝ) (νStat : ℕ → Measure ℝ) (fStat : ℕ → ℝ → ℝ → ℝ)
    (qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ) :
    HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor =
      ((∀ n, Measurable (tStat n)) ∧
        (∀ n, HasMLRProperty Δ (suppStat n) (νStat n) (fStat n)) ∧
        (∀ n, ∀ u ∈ suppJoint suppStep (n + 1), 0 < qFactor n u) ∧
        ∀ δ ∈ Δ, ∀ n, ∀ u ∈ suppJoint suppStep (n + 1),
          fJoint fCond δ (n + 1) u = fStat n δ (tStat n u) * qFactor n u) :=
  rfl

@[simp, grind =]
lemma hasNeymanFisherSufficiency_iff {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ} :
    HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor ↔
      (∀ n, Measurable (tStat n)) ∧
        (∀ n, HasMLRProperty Δ (suppStat n) (νStat n) (fStat n)) ∧
        (∀ n, ∀ u ∈ suppJoint suppStep (n + 1), 0 < qFactor n u) ∧
        ∀ δ ∈ Δ, ∀ n, ∀ u ∈ suppJoint suppStep (n + 1),
          fJoint fCond δ (n + 1) u = fStat n δ (tStat n u) * qFactor n u :=
  Iff.rfl

/-- Under `HasElementaryCondDensities` and `HasNeymanFisherSufficiency`, every joint-support point
`u ∈ suppJoint suppStep (n + 1)` maps into the statistic support `suppStat n`. -/
lemma mem_suppStat_of_mem_suppJoint {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ : ℝ} (hδ : δ ∈ Δ) {n : ℕ} {u : ∀ i : Fin (n + 1), E i.val}
    (hu : u ∈ suppJoint suppStep (n + 1)) : tStat n u ∈ suppStat n := by
  by_contra hnot
  have hpos := hCond.fJoint_pos_of_mem hδ hu
  rw [hNF.2.2.2 δ hδ n u hu, (hNF.2.1 n).eq_zero_of_notMem hδ hnot, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- Cancellation of the `qFactor` nuisance term in the joint likelihood ratio on `suppJoint`:
`jointLR fCond δ₀ δPlus (n + 1) u = statLR (fStat n) (suppStat n) δ₀ δPlus (tStat n u)`. -/
theorem jointLR_eq_statLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) {n : ℕ}
    {u : ∀ i : Fin (n + 1), E i.val} (hu : u ∈ suppJoint suppStep (n + 1)) :
    jointLR fCond δ₀ δPlus (n + 1) u =
      statLR (fStat n) (suppStat n) δ₀ δPlus (tStat n u) := by
  have ht : tStat n u ∈ suppStat n := mem_suppStat_of_mem_suppJoint hCond hNF hδ₀ hu
  rw [jointLR, hNF.2.2.2 δPlus hδPlus n u hu, hNF.2.2.2 δ₀ hδ₀ n u hu,
    mul_div_mul_right _ _ (hNF.2.2.1 n u hu).ne', statLR_of_mem ht]

/-- **Sufficiency reduction of the one-step conditional likelihood ratio**: for every
`Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1)`, the elementary conditional likelihood ratio
of `uNext` given `uPrev` equals `statLR (fStat n) (suppStat n) δ₀ δPlus (tStat n (Fin.snoc uPrev
uNext)) / jointLR fCond δ₀ δPlus n uPrev`. -/
theorem condLR_eq_statLR_div_jointLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} {uNext : E n}
    (hu : Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1)) :
    condLR fCond δ₀ δPlus n uPrev uNext =
      statLR (fStat n) (suppStat n) δ₀ δPlus (tStat n (Fin.snoc uPrev uNext)) /
        jointLR fCond δ₀ δPlus n uPrev := by
  have hprev : uPrev ∈ suppJoint suppStep n := (snoc_mem_suppJoint.1 hu).1
  have hpos : 0 < jointLR fCond δ₀ δPlus n uPrev := hCond.jointLR_pos_of_mem hδ₀ hδPlus hprev
  have hprod := jointLR_snoc fCond δ₀ δPlus n uPrev uNext
  rw [jointLR_eq_statLR hCond hNF hδ₀ hδPlus hu] at hprod
  exact (eq_div_iff hpos.ne').2 (mul_comm (jointLR fCond δ₀ δPlus n uPrev) _ ▸ hprod.symm)

/-- **Conditional Radon–Nikodym characterization of `condStatLR`**: for every past prefix
`uPrev ∈ suppJoint suppStep n`, the elementary conditional distribution of `T_{n+1}` given `uPrev`
under `δPlus` has density `condStatLR fCond fStat suppStat δ₀ δPlus n uPrev` with respect to the
corresponding conditional distribution under `δ₀`. -/
theorem condStatLaw_eq_withDensity_condStatLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {νStep : ∀ i, Measure (E i)} {Δ : Set ℝ}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} (huPrev : uPrev ∈ suppJoint suppStep n) :
    condStatLaw νStep fCond tStat δPlus n uPrev =
      (condStatLaw νStep fCond tStat δ₀ n uPrev).withDensity
        fun t ↦ ENNReal.ofReal (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev t) := by
  let fSnoc : E n → ∀ i : Fin (n + 1), E i.val := fun uNext ↦ Fin.snoc uPrev uNext
  have hsnoc_meas : Measurable fSnoc := by
    refine Measurable.of_eval fun j ↦ ?_
    cases j using Fin.lastCases with
    | last =>
      have hid : (fun uNext : E n ↦ fSnoc uNext (Fin.last n)) = id := by
        ext uNext; simp [fSnoc]
      rw [hid]; exact measurable_id
    | cast i => simp [fSnoc]
  have ht_step : Measurable fun uNext : E n ↦ tStat n (fSnoc uNext) :=
    (hNF.1 n).comp hsnoc_meas
  have hMLR := hNF.2.1 n
  have hc_meas : Measurable (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev) :=
    (measurable_statLR hMLR.measurableSet
      (hMLR.measurable hδPlus) (hMLR.measurable hδ₀)).div_const _
  have hf₀_meas : Measurable (fCond δ₀ n uPrev) := hCond.measurable_fCond_step hδ₀ n uPrev
  have hfPlus_meas : Measurable (fCond δPlus n uPrev) :=
    hCond.measurable_fCond_step hδPlus n uPrev
  ext B hB
  dsimp only [condStatLaw_def]
  change (Measure.map (fun uNext ↦ tStat n (fSnoc uNext))
      ((νStep n).withDensity fun uNext ↦ ENNReal.ofReal (fCond δPlus n uPrev uNext))) B =
    ((Measure.map (fun uNext ↦ tStat n (fSnoc uNext))
        ((νStep n).withDensity fun uNext ↦ ENNReal.ofReal (fCond δ₀ n uPrev uNext))).withDensity
      fun t ↦ ENNReal.ofReal (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev t)) B
  rw [Measure.map_apply ht_step hB, withDensity_apply _ (ht_step hB),
    withDensity_apply _ hB,
    ← lintegral_indicator hB
      (fun t ↦ ENNReal.ofReal (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev t)),
    lintegral_map (hc_meas.ennreal_ofReal.indicator hB) ht_step,
    lintegral_withDensity_eq_lintegral_mul _ hf₀_meas.ennreal_ofReal
      (g := fun uNext ↦ B.indicator
        (fun t ↦ ENNReal.ofReal (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev t))
        (tStat n (fSnoc uNext)))
      ((hc_meas.ennreal_ofReal.indicator hB).comp ht_step),
    ← lintegral_indicator (ht_step hB) (fun uNext ↦ ENNReal.ofReal (fCond δPlus n uPrev uNext))]
  refine lintegral_congr fun uNext ↦ ?_
  by_cases hmemB : tStat n (fSnoc uNext) ∈ B
  · have hpreB : uNext ∈ (fun uNext ↦ tStat n (fSnoc uNext)) ⁻¹' B := hmemB
    rw [indicator_of_mem hpreB, Pi.mul_apply, indicator_of_mem hmemB]
    dsimp only [fSnoc]
    by_cases hstep : uNext ∈ suppStep n uPrev
    · have hsnoc : Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1) :=
        snoc_mem_suppJoint.2 ⟨huPrev, hstep⟩
      have heq := condLR_eq_statLR_div_jointLR hCond hNF hδ₀ hδPlus hsnoc
      rw [← condStatLR_def, condLR_def] at heq
      rw [← heq, ← ENNReal.ofReal_mul (hCond.2.2.1 δ₀ hδ₀ n uPrev uNext),
        mul_div_cancel₀ _ (hCond.2.2.2.1 δ₀ hδ₀ n uPrev huPrev uNext hstep).ne']
    · simp [hCond.2.2.2.2 δPlus hδPlus n uPrev huPrev uNext hstep,
        hCond.2.2.2.2 δ₀ hδ₀ n uPrev huPrev uNext hstep]
  · have hpreB : uNext ∉ (fun uNext ↦ tStat n (fSnoc uNext)) ⁻¹' B := hmemB
    rw [indicator_of_notMem hpreB, Pi.mul_apply, indicator_of_notMem hmemB, mul_zero]

/-- **Pointwise equality of conditional outcome and conditional statistic likelihood ratios**: for
every `Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1)`,
`condLR fCond δ₀ δPlus n uPrev uNext = condStatLR fCond fStat suppStat δ₀ δPlus n uPrev
(tStat n (Fin.snoc uPrev uNext))`. -/
theorem condLR_eq_condStatLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} {uNext : E n}
    (hu : Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1)) :
    condLR fCond δ₀ δPlus n uPrev uNext =
      condStatLR fCond fStat suppStat δ₀ δPlus n uPrev (tStat n (Fin.snoc uPrev uNext)) :=
  condLR_eq_statLR_div_jointLR hCond hNF hδ₀ hδPlus hu

/-- **Conditional monotonicity of the sufficient-statistic likelihood ratio**: for any
`δ₀ ≤ δPlus` in `Δ` (including `δ₀ < δPlus`) and any `uPrev ∈ suppJoint suppStep n`,
`condStatLR fCond fStat suppStat δ₀ δPlus n uPrev` is nondecreasing on `suppStat n`. -/
theorem monotoneOn_condStatLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle : δ₀ ≤ δPlus) {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} (huPrev : uPrev ∈ suppJoint suppStep n) :
    MonotoneOn (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev) (suppStat n) := by
  have hpos : 0 ≤ jointLR fCond δ₀ δPlus n uPrev :=
    (hCond.jointLR_pos_of_mem hδ₀ hδPlus huPrev).le
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  exact div_le_div_of_nonneg_right
    (monotoneOn_statLR (hNF.2.1 n) hδ₀ hδPlus hle ht₁ ht₂ ht₁₂) hpos

/-- Strict-parameter specialization (`δ₀ < δPlus`) combining conditional outcome-to-statistic
likelihood-ratio equality and conditional monotonicity. -/
theorem condLR_eq_and_monotoneOn_condStatLR_of_lt {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hlt : δ₀ < δPlus) {n : ℕ}
    {uPrev : ∀ i : Fin n, E i.val} {uNext : E n}
    (hu : Fin.snoc uPrev uNext ∈ suppJoint suppStep (n + 1)) :
    condLR fCond δ₀ δPlus n uPrev uNext =
        condStatLR fCond fStat suppStat δ₀ δPlus n uPrev (tStat n (Fin.snoc uPrev uNext)) ∧
      MonotoneOn (condStatLR fCond fStat suppStat δ₀ δPlus n uPrev) (suppStat n) :=
  ⟨condLR_eq_condStatLR hCond hNF hδ₀ hδPlus hu,
    monotoneOn_condStatLR hCond hNF hδ₀ hδPlus hlt.le (snoc_mem_suppJoint.1 hu).1⟩

/-- **Pointwise product-to-joint likelihood-ratio identity**: on `suppJoint suppStep n`, the
product of one-step conditional sufficient-statistic likelihood ratios equals the joint likelihood
ratio `jointLR fCond δ₀ δPlus n u`. -/
theorem prod_condStatLR_eq_jointLR {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) :
    ∀ {n : ℕ} {u : ∀ i : Fin n, E i.val}, u ∈ suppJoint suppStep n →
      (∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.val
          (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j))
          (tStat i.val (fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)))) =
        jointLR fCond δ₀ δPlus n u
  | 0, u, _ => by simp
  | n + 1, u, hu => by
    rw [Fin.prod_univ_castSucc]
    have hinit_prod := prod_condStatLR_eq_jointLR hCond hNF hδ₀ hδPlus hu.1
    have hprefix_eq : (∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.castSucc.val
        (fun j : Fin i.castSucc.val ↦ u (Fin.castLE i.castSucc.isLt.le j))
        (tStat i.castSucc.val
          (fun j : Fin (i.castSucc.val + 1) ↦
            u (Fin.castLE (Nat.succ_le_of_lt i.castSucc.isLt) j)))) =
        jointLR fCond δ₀ δPlus n (Fin.init u) := hinit_prod
    have hlast_arg : (fun j : Fin (n + 1) ↦
        u (Fin.castLE (Nat.succ_le_of_lt (Fin.last n).isLt) j)) = u := by
      ext j
      simp
    have hsnoc_u : Fin.snoc (Fin.init u) (u (Fin.last n)) = u := Fin.snoc_init_self u
    have hsnoc_mem : Fin.snoc (Fin.init u) (u (Fin.last n)) ∈ suppJoint suppStep (n + 1) :=
      hsnoc_u.symm ▸ hu
    have hlast_eq : condStatLR fCond fStat suppStat δ₀ δPlus n (Fin.init u) (tStat n u) =
        condLR fCond δ₀ δPlus n (Fin.init u) (u (Fin.last n)) := by
      have hc := (condLR_eq_condStatLR hCond hNF hδ₀ hδPlus hsnoc_mem).symm
      rw [hsnoc_u] at hc
      exact hc
    change (∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.castSucc.val
        (fun j : Fin i.castSucc.val ↦ u (Fin.castLE i.castSucc.isLt.le j))
        (tStat i.castSucc.val
          (fun j : Fin (i.castSucc.val + 1) ↦
            u (Fin.castLE (Nat.succ_le_of_lt i.castSucc.isLt) j)))) *
      condStatLR fCond fStat suppStat δ₀ δPlus n (Fin.init u)
        (tStat n (fun j : Fin (n + 1) ↦
          u (Fin.castLE (Nat.succ_le_of_lt (Fin.last n).isLt) j))) =
      jointLR fCond δ₀ δPlus (n + 1) u
    rw [hprefix_eq, hlast_arg, hlast_eq, ← jointLR_succ]

/-- Compatibility of a family of probability measures `P : ℝ → Measure Ω` and a coordinate process
`U : (i : ℕ) → Ω → E i` with elementary conditional densities `fCond` and statistic densities
`fStat`: each `U i` is measurable, each `P δ` (`δ ∈ Δ`) is a probability measure under which
`prefixObs U n` has `(Measure.pi fun i : Fin n ↦ νStep i.val)`-density `fJoint fCond δ n`, and at
each sample size `n + 1` the statistic `ω ↦ tStat n (prefixObs U (n + 1) ω)` has `(νStat n)`-density
`fStat n δ`. -/
@[expose] def HasCoordinateDensityLaw {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] (P : ℝ → Measure Ω) (Δ : Set ℝ) (U : ∀ i, Ω → E i)
    (νStep : ∀ i, Measure (E i))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (νStat : ℕ → Measure ℝ) (fStat : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, Measurable (U i)) ∧
    (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
    (∀ δ ∈ Δ, ∀ n, (P δ).map (prefixObs U n) =
      (Measure.pi fun i : Fin n ↦ νStep i.val).withDensity
        fun u ↦ ENNReal.ofReal (fJoint fCond δ n u)) ∧
    ∀ δ ∈ Δ, ∀ n, (P δ).map (fun ω ↦ tStat n (prefixObs U (n + 1) ω)) =
      (νStat n).withDensity fun t ↦ ENNReal.ofReal (fStat n δ t)

lemma hasCoordinateDensityLaw_def {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] (P : ℝ → Measure Ω) (Δ : Set ℝ) (U : ∀ i, Ω → E i)
    (νStep : ∀ i, Measure (E i))
    (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
    (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
    (νStat : ℕ → Measure ℝ) (fStat : ℕ → ℝ → ℝ → ℝ) :
    HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat =
      ((∀ i, Measurable (U i)) ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
        (∀ δ ∈ Δ, ∀ n, (P δ).map (prefixObs U n) =
          (Measure.pi fun i : Fin n ↦ νStep i.val).withDensity
            fun u ↦ ENNReal.ofReal (fJoint fCond δ n u)) ∧
        ∀ δ ∈ Δ, ∀ n, (P δ).map (fun ω ↦ tStat n (prefixObs U (n + 1) ω)) =
          (νStat n).withDensity fun t ↦ ENNReal.ofReal (fStat n δ t)) :=
  rfl

@[simp, grind =]
lemma hasCoordinateDensityLaw_iff {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ} {U : ∀ i, Ω → E i}
    {νStep : ∀ i, Measure (E i)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ} :
    HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat ↔
      (∀ i, Measurable (U i)) ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
        (∀ δ ∈ Δ, ∀ n, (P δ).map (prefixObs U n) =
          (Measure.pi fun i : Fin n ↦ νStep i.val).withDensity
            fun u ↦ ENNReal.ofReal (fJoint fCond δ n u)) ∧
        ∀ δ ∈ Δ, ∀ n, (P δ).map (fun ω ↦ tStat n (prefixObs U (n + 1) ω)) =
          (νStat n).withDensity fun t ↦ ENNReal.ofReal (fStat n δ t) :=
  Iff.rfl

lemma HasCoordinateDensityLaw.measurable_U {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ} {U : ∀ i, Ω → E i}
    {νStep : ∀ i, Measure (E i)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat) :
    ∀ i, Measurable (U i) :=
  hLaw.1

/-- Under `HasElementaryCondDensities` and `HasCoordinateDensityLaw`, `prefixObs U n ω` belongs to
`suppJoint suppStep n` for `P δ`-almost every `ω` (`δ ∈ Δ`). -/
lemma ae_prefixObs_mem_suppJoint {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ} {U : ∀ i, Ω → E i}
    {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ) :
    ∀ᵐ ω ∂P δ, prefixObs U n ω ∈ suppJoint suppStep n := by
  rw [ae_iff]
  change P δ (prefixObs U n ⁻¹' (suppJoint suppStep n)ᶜ) = 0
  rw [← Measure.map_apply (measurable_prefixObs hLaw.measurable_U n) (hCond.1 n).compl,
    hLaw.2.2.1 δ hδ n, withDensity_apply _ (hCond.1 n).compl]
  have hzero : ∀ u ∈ (suppJoint suppStep n)ᶜ, ENNReal.ofReal (fJoint fCond δ n u) = 0 :=
    fun u hu ↦ by simp [hCond.fJoint_eq_zero_of_notMem hδ hu]
  rw [setLIntegral_congr_fun (hCond.1 n).compl hzero, lintegral_zero]

/-- **Almost-everywhere equality of `prodCondStatLRProcess` and `jointLRProcess`** under every
`P δ` (`δ ∈ Δ`). -/
theorem prodCondStatLRProcess_ae_eq_jointLRProcess {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) (n : ℕ) :
    prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus n =ᵐ[P δ]
      jointLRProcess U fCond δ₀ δPlus n := by
  filter_upwards [ae_prefixObs_mem_suppJoint hCond hLaw hδ n] with ω hω
  exact prod_condStatLR_eq_jointLR hCond hNF hδ₀ hδPlus hω

/-- Every elementary conditional-density coordinate process satisfies `IsFiltrationLikelihoodRatio`
on `prefixFiltration U`. -/
theorem isFiltrationLikelihoodRatio_jointLRProcess {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Δ) :
    IsFiltrationLikelihoodRatio (prefixFiltration U hLaw.measurable_U) P Δ δ₀ (prefixObs U)
      (fun δ n u ↦ jointLR fCond δ₀ δ n u) (fun δ ↦ jointLRProcess U fCond δ₀ δ) := by
  refine isFiltrationLikelihoodRatio_of_map_eq_withDensity hδ₀ hLaw.2.1
    (fun _ ↦ rfl)
    (fun δ hδ n ↦ (hCond.measurable_fJoint hδ n).div (hCond.measurable_fJoint hδ₀ n))
    (fun _ _ u ↦ jointLR_zero fCond δ₀ _ u)
    (fun δ hδ n u ↦ div_nonneg (hCond.fJoint_nonneg hδ n u) (hCond.fJoint_nonneg hδ₀ n u))
    (fun _ _ _ _ ↦ rfl) fun δ hδ n ↦ ?_
  have hLR_meas : Measurable fun u ↦ ENNReal.ofReal (jointLR fCond δ₀ δ n u) :=
    ((hCond.measurable_fJoint hδ n).div (hCond.measurable_fJoint hδ₀ n)).ennreal_ofReal
  ext B hB
  rw [hLaw.2.2.1 δ hδ n, hLaw.2.2.1 δ₀ hδ₀ n,
    withDensity_apply _ hB, withDensity_apply _ hB,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (hCond.measurable_fJoint hδ₀ n).ennreal_ofReal hLR_meas hB]
  refine setLIntegral_congr_fun hB fun u _ ↦ ?_
  dsimp only [Pi.mul_apply]
  by_cases hu : u ∈ suppJoint suppStep n
  · rw [jointLR_def, ← ENNReal.ofReal_mul (hCond.fJoint_nonneg hδ₀ n u),
      mul_div_cancel₀ _ (hCond.fJoint_pos_of_mem hδ₀ hu).ne']
  · simp [hCond.fJoint_eq_zero_of_notMem hδ₀ hu, hCond.fJoint_eq_zero_of_notMem hδ hu, jointLR_def]

/-- Under `HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, and `HasCoordinateDensityLaw`,
the coordinate likelihood-ratio process satisfies `HasStepwiseMLRSufficiency` on
`prefixFiltration U`. -/
theorem hasStepwiseMLRSufficiency_jointLRProcess {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Δ) :
    HasStepwiseMLRSufficiency (prefixFiltration U hLaw.measurable_U) P Δ δ₀
      (fun δ ↦ jointLRProcess U fCond δ₀ δ)
      (fun n ω ↦ tStat n (prefixObs U (n + 1) ω)) suppStat νStat fStat := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun δ hδ n ↦ ?_⟩
  · rw [prefixFiltration_apply]
    exact (hNF.1 n).comp (Measurable.of_comap_le le_rfl)
  · exact ⟨(hNF.1 n).comp (measurable_prefixObs hLaw.measurable_U (n + 1)), hNF.2.1 n,
      fun δ hδ ↦ hLaw.2.2.2 δ hδ n⟩
  · filter_upwards [ae_prefixObs_mem_suppJoint hCond hLaw hδ₀ (n + 1)] with ω hω
    exact jointLR_eq_statLR hCond hNF hδ₀ hδ hω

private lemma isTestSupermartingale_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ M₂ : ℕ → Ω → ℝ} (hM₁ : IsTestSupermartingale M₁ ℱ P)
    (hadp₂ : StronglyAdapted ℱ M₂) (hae : ∀ n, M₁ n =ᵐ[P] M₂ n) :
    IsTestSupermartingale M₂ ℱ P := by
  have hint₂ : ∀ n, Integrable (M₂ n) P := fun n ↦ (hM₁.integrable n).congr (hae n)
  refine ⟨supermartingale_of_setIntegral_succ_le hadp₂ hint₂ fun n A hA ↦ ?_,
    fun n ↦ by filter_upwards [hM₁.ae_nonneg n, hae n] with ω h0 heq; exact heq ▸ h0,
    (integral_congr_ae (hae 0)).symm.trans_le hM₁.integral_zero_le_one⟩
  have hle : ∫ ω in A, M₁ (n + 1) ω ∂P ≤ ∫ ω in A, M₁ n ω ∂P :=
    hM₁.supermartingale.setIntegral_le n.le_succ hA
  rw [setIntegral_congr_ae (f := M₁ (n + 1)) (g := M₂ (n + 1))
      (ℱ.le (n + 1) A (ℱ.mono n.le_succ A hA))
      (by filter_upwards [hae (n + 1)] with ω hω _ using hω)] at hle
  rw [setIntegral_congr_ae (f := M₁ n) (g := M₂ n) (ℱ.le n A hA)
      (by filter_upwards [hae n] with ω hω _ using hω)] at hle
  exact hle

private lemma isTestMartingale_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ M₂ : ℕ → Ω → ℝ} (hM₁ : IsTestMartingale M₁ ℱ P)
    (hadp₂ : StronglyAdapted ℱ M₂) (hae : ∀ n, M₁ n =ᵐ[P] M₂ n) :
    IsTestMartingale M₂ ℱ P := by
  have hint₂ : ∀ n, Integrable (M₂ n) P := fun n ↦ (hM₁.integrable n).congr (hae n)
  refine ⟨martingale_of_setIntegral_eq_succ hadp₂ hint₂ fun n A hA ↦ ?_,
    fun n ↦ by filter_upwards [hM₁.ae_nonneg n, hae n] with ω h0 heq; exact heq ▸ h0,
    (integral_congr_ae (hae 0)).symm.trans hM₁.integral_zero_eq_one⟩
  have heq : ∫ ω in A, M₁ n ω ∂P = ∫ ω in A, M₁ (n + 1) ω ∂P :=
    hM₁.martingale.setIntegral_eq n.le_succ hA
  rw [setIntegral_congr_ae (f := M₁ n) (g := M₂ n) (ℱ.le n A hA)
      (by filter_upwards [hae n] with ω hω _ using hω)] at heq
  rw [setIntegral_congr_ae (f := M₁ (n + 1)) (g := M₂ (n + 1))
      (ℱ.le (n + 1) A (ℱ.mono n.le_succ A hA))
      (by filter_upwards [hae (n + 1)] with ω hω _ using hω)] at heq
  exact heq

private lemma stronglyAdapted_prodCondStatLRProcess {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Δ : Set ℝ} {U : ∀ i, Ω → E i} (hU : ∀ i, Measurable (U i))
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) :
    StronglyAdapted (prefixFiltration U hU)
      (prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus) := fun n ↦ by
  let g : (∀ i : Fin n, E i.val) → ℝ := fun u ↦
    ∏ i : Fin n, condStatLR fCond fStat suppStat δ₀ δPlus i.val
      (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j))
      (tStat i.val (fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)))
  have hg : Measurable g := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hMLR := hNF.2.1 i.val
    have hprev : Measurable fun u : ∀ k : Fin n, E k.val ↦
        fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE i.isLt.le j)
    have hcur : Measurable fun u : ∀ k : Fin n, E k.val ↦
        fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j) :=
      Measurable.of_eval fun j ↦
        measurable_pi_apply (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)
    have hnum : Measurable fun u : ∀ k : Fin n, E k.val ↦
        statLR (fStat i.val) (suppStat i.val) δ₀ δPlus
          (tStat i.val (fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j))) :=
      (measurable_statLR hMLR.measurableSet (hMLR.measurable hδPlus) (hMLR.measurable hδ₀)).comp
        ((hNF.1 i.val).comp hcur)
    have hden : Measurable fun u : ∀ k : Fin n, E k.val ↦
        jointLR fCond δ₀ δPlus i.val (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j)) :=
      ((hCond.measurable_fJoint hδPlus i.val).div (hCond.measurable_fJoint hδ₀ i.val)).comp hprev
    exact hnum.div hden
  have heq : prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus n =
      g ∘ prefixObs U n := rfl
  rw [heq]
  have hXℱ : Measurable[prefixFiltration U hU n] (prefixObs U n) := by
    rw [prefixFiltration_apply]
    exact Measurable.of_comap_le le_rfl
  exact (hg.comp hXℱ).stronglyMeasurable

/-- **Main coordinate-process supermartingale theorem (`jointLRProcess`)**: if a sequential
statistical model admits Neyman–Fisher sufficient statistics satisfying the monotone likelihood
ratio property at every sample size, then `jointLRProcess U fCond δ₀ δPlus` is a test
supermartingale on `(Ω, prefixFiltration U, P δ)` for every `δ ≤ δ₀ ≤ δPlus` in `Δ`. -/
theorem isTestSupermartingale_jointLRProcess_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ)
    (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsTestSupermartingale (jointLRProcess U fCond δ₀ δPlus)
      (prefixFiltration U hLaw.measurable_U) (P δ) :=
  isTestSupermartingale_of_sufficient_mlr
    (isFiltrationLikelihoodRatio_jointLRProcess hCond hLaw hδ₀)
    (hasStepwiseMLRSufficiency_jointLRProcess hCond hNF hLaw hδ₀)
    hδ hδPlus hle₀ hlePlus

/-- **Main coordinate-process supermartingale theorem (`prodCondStatLRProcess`)**: the product of
past-conditional sufficient-statistic likelihood ratios is a test supermartingale on
`(Ω, prefixFiltration U, P δ)` for every `δ ≤ δ₀ ≤ δPlus` in `Δ`. -/
theorem isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr
    {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ)
    (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsTestSupermartingale (prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus)
      (prefixFiltration U hLaw.measurable_U) (P δ) := by
  let _ := hLaw.2.1 δ hδ
  exact isTestSupermartingale_congr_ae
    (isTestSupermartingale_jointLRProcess_of_sufficient_mlr hCond hNF hLaw hδ hδ₀ hδPlus hle₀
      hlePlus)
    (stronglyAdapted_prodCondStatLRProcess hLaw.measurable_U hCond hNF hδ₀ hδPlus)
    fun n ↦ (prodCondStatLRProcess_ae_eq_jointLRProcess hCond hNF hLaw hδ hδ₀ hδPlus n).symm

/-- At the simple null `δ = δ₀`, both `jointLRProcess` and `prodCondStatLRProcess` are test
martingales on `(Ω, prefixFiltration U, P δ₀)` for any `δPlus ∈ Δ`. -/
theorem isTestMartingale_jointLRProcess_and_prodCondStatLRProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {U : ∀ i, Ω → E i} {νStep : ∀ i, Measure (E i)}
    {suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n)}
    {fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ}
    {tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    {suppStat : ℕ → Set ℝ} {νStat : ℕ → Measure ℝ} {fStat : ℕ → ℝ → ℝ → ℝ}
    {qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ}
    (hCond : HasElementaryCondDensities Δ suppStep fCond)
    (hNF : HasNeymanFisherSufficiency Δ suppStep fCond tStat suppStat νStat fStat qFactor)
    (hLaw : HasCoordinateDensityLaw P Δ U νStep fCond tStat νStat fStat)
    {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) :
    IsTestMartingale (jointLRProcess U fCond δ₀ δPlus)
        (prefixFiltration U hLaw.measurable_U) (P δ₀) ∧
      IsTestMartingale (prodCondStatLRProcess U fCond tStat fStat suppStat δ₀ δPlus)
        (prefixFiltration U hLaw.measurable_U) (P δ₀) := by
  let _ := hLaw.2.1 δ₀ hδ₀
  have hmart := isTestMartingale_of_filtrationLikelihoodRatio
    (isFiltrationLikelihoodRatio_jointLRProcess hCond hLaw hδ₀) hδPlus
  exact ⟨hmart, isTestMartingale_congr_ae hmart
    (stronglyAdapted_prodCondStatLRProcess hLaw.measurable_U hCond hNF hδ₀ hδPlus)
    fun n ↦ (prodCondStatLRProcess_ae_eq_jointLRProcess hCond hNF hLaw hδ₀ hδ₀ hδPlus n).symm⟩

end CoordinateDensityModel

/-! ### Non-Vacuity Witness on the Continuous Gaussian Location Family -/

section NonVacuity

/-- **Intended-domain sequential non-vacuity witness**: the standard Gaussian location family
`P δ = gaussianReal δ 1` on `(ℝ, Borel(ℝ))` with first-step Gaussian observation `U 0 = id` and
subsequent unit coordinates `U (k + 1) = fun _ ↦ 0` simultaneously inhabits
`HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, `HasCoordinateDensityLaw`,
`IsFiltrationLikelihoodRatio`, and `HasStepwiseMLRSufficiency`, yielding nonconstant likelihood
ratios that are strict test supermartingales under every `δ < 0` against `δPlus > 0`. -/
theorem exists_gaussian_sufficient_mlr_witness :
    ∃ (E : ℕ → Type) (_ : ∀ i, MeasurableSpace (E i))
      (U : ∀ i, ℝ → E i) (hU : ∀ i, Measurable (U i)) (νStep : ∀ i, Measure (E i))
      (suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n))
      (fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ)
      (tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ)
      (suppStat : ℕ → Set ℝ) (νStat : ℕ → Measure ℝ) (fStat : ℕ → ℝ → ℝ → ℝ)
      (qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ),
      HasElementaryCondDensities univ suppStep fCond ∧
      HasNeymanFisherSufficiency univ suppStep fCond tStat suppStat νStat fStat qFactor ∧
      HasCoordinateDensityLaw (fun δ ↦ gaussianReal δ 1) univ U νStep fCond tStat νStat fStat ∧
      jointLRProcess U fCond 0 1 1 0 ≠ jointLRProcess U fCond 0 1 1 1 ∧
      IsTestMartingale (jointLRProcess U fCond 0 1) (prefixFiltration U hU) (gaussianReal 0 1) ∧
      IsTestSupermartingale (jointLRProcess U fCond 0 1) (prefixFiltration U hU)
        (gaussianReal (-1) 1) := by
  let E : ℕ → Type
    | 0 => ℝ
    | _ + 1 => Unit
  let instE : ∀ i, MeasurableSpace (E i)
    | 0 => inferInstance
    | _ + 1 => inferInstance
  let U : ∀ i, ℝ → E i
    | 0 => id
    | _ + 1 => fun _ ↦ ()
  let νStep : ∀ i, Measure (E i)
    | 0 => volume
    | _ + 1 => Measure.dirac ()
  let suppStep : ∀ n, (∀ i : Fin n, E i.val) → Set (E n) := fun _ _ ↦ univ
  let fCond : ℝ → ∀ n, (∀ i : Fin n, E i.val) → E n → ℝ
    | δ, 0, _, x => gaussianPDFReal δ 1 x
    | _, _ + 1, _, _ => 1
  let tStat : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ := fun _ u ↦ u 0
  let suppStat : ℕ → Set ℝ := fun _ ↦ univ
  let νStat : ℕ → Measure ℝ := fun _ ↦ volume
  let fStat : ℕ → ℝ → ℝ → ℝ := fun _ δ ↦ gaussianPDFReal δ 1
  let qFactor : ∀ n, (∀ i : Fin (n + 1), E i.val) → ℝ := fun _ _ ↦ 1
  have hsupp_univ : ∀ n, suppJoint suppStep n = univ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => ext u; simp [suppJoint, ih, suppStep]
  have hfJoint_succ : ∀ δ n (u : ∀ i : Fin (n + 1), E i.val),
      fJoint fCond δ (n + 1) u = gaussianPDFReal δ 1 (u 0) := fun δ n ↦ by
    induction n with
    | zero =>
      intro u
      rw [fJoint_succ, fJoint_zero, one_mul]
      rfl
    | succ k ih =>
      intro u
      rw [fJoint_succ, ih (Fin.init u)]
      change gaussianPDFReal δ 1 (u (Fin.castSucc 0)) * 1 = gaussianPDFReal δ 1 (u 0)
      rw [mul_one]
      rfl
  have hCond : @HasElementaryCondDensities E instE univ suppStep fCond := by
    refine ⟨fun n ↦ by rw [hsupp_univ]; exact MeasurableSet.univ,
      fun δ _ n ↦ ?_, fun δ _ n uPrev uNext ↦ ?_, fun δ _ n _ _ uNext _ ↦ ?_,
      fun _ _ _ _ _ _ hnot ↦ (hnot (mem_univ _)).elim⟩
    · cases n with
      | zero => exact (measurable_gaussianPDFReal δ 1).comp measurable_snd
      | succ _ => exact measurable_const
    · cases n with
      | zero => exact gaussianPDFReal_nonneg δ 1 uNext
      | succ _ => exact zero_le_one
    · cases n with
      | zero => exact gaussianPDFReal_pos δ 1 uNext one_ne_zero
      | succ _ => exact zero_lt_one
  have hNF : @HasNeymanFisherSufficiency E instE univ suppStep fCond tStat suppStat νStat fStat
      qFactor := by
    refine ⟨fun _ ↦ measurable_pi_apply 0,
      fun _ ↦ hasMLRProperty_gaussianPDFReal one_ne_zero,
      fun _ _ _ ↦ zero_lt_one,
      fun δ _ n u _ ↦ ?_⟩
    rw [hfJoint_succ δ n u]
    simp [fStat, tStat, qFactor]
  have hU_meas : ∀ i, @Measurable ℝ (E i) _ (instE i) (U i) := fun i ↦ by
    cases i with
    | zero => exact measurable_id
    | succ _ => exact measurable_const
  have hLaw : @HasCoordinateDensityLaw ℝ _ E instE (fun δ ↦ gaussianReal δ 1) univ U νStep fCond
      tStat νStat fStat := by
    refine ⟨hU_meas, fun δ _ ↦ inferInstance, fun δ _ n ↦ ?_, fun δ _ n ↦ ?_⟩
    · cases n with
      | zero =>
        have hsub : Subsingleton (∀ i : Fin 0, E i.val) := inferInstance
        ext s hs
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨u₀, hu₀⟩
        · simp
        · have hsu : s = univ := eq_univ_of_forall fun u ↦ Subsingleton.elim u₀ u ▸ hu₀
          rw [hsu, Measure.map_apply (measurable_prefixObs hU_meas 0) MeasurableSet.univ,
            preimage_univ, measure_univ]
          have huniv : (univ : Set (∀ i : Fin 0, E i.val)) =
              Set.pi univ fun _ ↦ univ := by ext u; simp
          let _ : ∀ i : Fin 0, SigmaFinite (νStep i.val) := fun i ↦ Fin.elim0 i
          rw [huniv, withDensity_apply _ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ)]
          simp [fJoint_zero]
      | succ k =>
        let e : ℝ ≃ᵐ ∀ i : Fin (k + 1), E i.val :=
          { toFun := fun x i ↦
              match i with
              | ⟨0, _⟩ => x
              | ⟨_ + 1, _⟩ => ()
            invFun := fun u ↦ u 0
            left_inv := fun _ ↦ rfl
            right_inv := fun u ↦ by
              ext ⟨j, hj⟩
              cases j with
              | zero => rfl
              | succ m => exact Subsingleton.elim _ _
            measurable_toFun := by
              refine Measurable.of_eval fun ⟨j, hj⟩ ↦ ?_
              cases j with
              | zero => exact measurable_id
              | succ _ => exact measurable_const
            measurable_invFun := measurable_pi_apply 0 }
        have hpref_eq : prefixObs U (k + 1) = e := by
          ext x ⟨j, hj⟩
          cases j <;> rfl
        have hpi_map : (Measure.pi fun i : Fin (k + 1) ↦ νStep i.val) = volume.map e := by
          let _ : ∀ i : Fin (k + 1), SigmaFinite (νStep i.val) := fun ⟨j, _⟩ ↦ by
            cases j with
            | zero => exact ( inferInstance : SigmaFinite (volume : Measure ℝ) )
            | succ _ => exact ( inferInstance : SigmaFinite (Measure.dirac ()) )
          symm
          refine (Measure.pi_eq fun s hs ↦ ?_).symm
          rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
          classical
          let s0 : Set ℝ := s 0
          have hpre : e ⁻¹' Set.univ.pi s =
              if ∀ m : Fin k, () ∈ s m.succ then s0 else (∅ : Set ℝ) := by
            ext x
            split_ifs with hall
            · simp only [mem_preimage, mem_univ_pi]
              refine ⟨fun hx ↦ hx 0, fun hx0 ⟨j, hj⟩ ↦ ?_⟩
              cases j with
              | zero => exact hx0
              | succ m => exact hall ⟨m, Nat.lt_of_succ_lt_succ hj⟩
            · simp only [mem_preimage, mem_univ_pi, mem_empty_iff_false]
              exact iff_of_false (fun hx ↦ hall fun m ↦ hx m.succ) id
          rw [hpre, Fin.prod_univ_succ]
          split_ifs with hall
          · have hprod1 : (∏ m : Fin k, νStep m.succ.val (s m.succ)) = 1 :=
              Finset.prod_eq_one fun m _ ↦ by
                change Measure.dirac () (s m.succ) = 1
                rw [Measure.dirac_apply_of_mem (hall m)]
            rw [hprod1, mul_one]
            rfl
          · push Not at hall
            obtain ⟨m, hm⟩ := hall
            rw [measure_empty, eq_comm]
            refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ m) ?_)
            change Measure.dirac () (s m.succ) = 0
            rw [Measure.dirac_apply' _ (hs m.succ), indicator_of_notMem hm]
        rw [hpref_eq, hpi_map]
        ext B hB
        dsimp only
        rw [Measure.map_apply e.measurable hB, gaussianReal_of_var_ne_zero δ one_ne_zero,
          withDensity_apply _ (e.measurable hB), withDensity_apply _ hB,
          ← lintegral_indicator hB fun u ↦ ENNReal.ofReal (fJoint fCond δ (k + 1) u),
          lintegral_map
            ((hCond.measurable_fJoint (mem_univ δ) (k + 1)).ennreal_ofReal.indicator hB)
            e.measurable,
          ← lintegral_indicator (e.measurable hB) (gaussianPDF δ 1)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : e x ∈ B
        · have hprex : x ∈ e ⁻¹' B := hx
          simp only [indicator_of_mem hx, indicator_of_mem hprex, gaussianPDF_def]
          rw [hfJoint_succ δ k (e x)]
          rfl
        · have hprex : x ∉ e ⁻¹' B := hx
          simp [hx, hprex]
    · have hcomp : (fun ω : ℝ ↦ tStat n (prefixObs U (n + 1) ω)) = id := rfl
      dsimp only
      rw [hcomp, Measure.map_id, gaussianReal_of_var_ne_zero δ one_ne_zero]
      rfl
  have hne : jointLRProcess U fCond 0 1 1 0 ≠ jointLRProcess U fCond 0 1 1 1 := by
    intro heq
    have h0 : jointLRProcess U fCond 0 1 1 0 = Real.exp (-2⁻¹) := by
      rw [jointLRProcess_def, jointLR_def, hfJoint_succ 1 0, hfJoint_succ 0 0]
      simp only [prefixObs_apply, U, id_eq, gaussianPDFReal, NNReal.coe_one, mul_one]
      field_simp
      rw [← Real.exp_add]
      congr 1
      norm_num
    have h1 : jointLRProcess U fCond 0 1 1 1 = Real.exp (2⁻¹) := by
      rw [jointLRProcess_def, jointLR_def, hfJoint_succ 1 0, hfJoint_succ 0 0]
      simp only [prefixObs_apply, U, id_eq, gaussianPDFReal, NNReal.coe_one, mul_one]
      field_simp
      rw [← Real.exp_add]
      congr 1
      norm_num
    rw [h0, h1, Real.exp_eq_exp] at heq
    norm_num at heq
  refine ⟨E, instE, U, hU_meas, νStep, suppStep, fCond, tStat, suppStat, νStat, fStat, qFactor,
    hCond, hNF, hLaw, hne,
    (isTestMartingale_jointLRProcess_and_prodCondStatLRProcess hCond hNF hLaw
      (mem_univ 0) (mem_univ 1)).1,
    isTestSupermartingale_jointLRProcess_of_sufficient_mlr hCond hNF hLaw
      (mem_univ (-1)) (mem_univ 0) (mem_univ 1) (by norm_num) (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2502_04208

end
