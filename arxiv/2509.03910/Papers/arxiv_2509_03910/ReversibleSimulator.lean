module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Brune, Marcello Carioni, Tristan
   van Leeuwen, Lasse Veenstra, "An invertible generative model for forward and inverse
   problems", arXiv:2509.03910 (v2), https://arxiv.org/abs/2509.03910. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03910.TriangularTransport

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Reversible Simulators: Necessary Conditions, Existence, and Non-Uniqueness

This module formalizes Sections 3.1 and 3.2 of Brune,
Carioni, van Leeuwen, and Veenstra (`arXiv:2509.03910v2`) under standard Lean axioms. Given
reference probability measures $\mu_X, \mu_Y$ and a joint probability measure $\mu_{U,F}$, a
*Reversible Simulator* is a measurable equivalence $S : E_U \times E_Y \simeq^m E_X \times E_F$
with inverse $R = S^{-1}$ simultaneously sampling the likelihood in the forward direction and the
posterior in the reverse direction while exchanging $\mu_U \otimes \mu_Y$ and $\mu_X \otimes \mu_F$.

## Main definitions

* `Papers.arxiv_2509_03910.IsReversibleSimulator`: the four defining properties of a reversible
  simulator.
* `Papers.arxiv_2509_03910.reversibleSimulatorOfTriangular`: explicit construction of $S$ and
  $R = S^{-1}$ from lower- and upper-triangular transport maps.
* `Papers.arxiv_2509_03910.lowerLikelihoodLift` and
  `Papers.arxiv_2509_03910.upperPosteriorLift`: the triangular factors $L(u, y) = (u,
  \widecheck{F}_2(\widecheck{G}_1(u), y))$ and $U(u, f) = (\widehat{G}_1(u, f), f)$.

## Main statements

* `Papers.arxiv_2509_03910.posterior_of_likelihood_and_forward` and
  `Papers.arxiv_2509_03910.likelihood_of_posterior_and_forward`: necessary-condition implications
  (`i) ∧ iii) ⇒ ii)` and `ii) ∧ iii) ⇒ i)`).
* `Papers.arxiv_2509_03910.exists_forward_reverse_not_reversibleSimulator`: concrete correlated
  bivariate Gaussian counterexample showing that conditions `iii)` and `iv)` do not imply `i)` or
  `ii)` (Remark in Section 3).
* `Papers.arxiv_2509_03910.isReversibleSimulator_of_triangular`: existence of a reversible
  simulator constructed from lower- and upper-triangular Knothe–Rosenblatt transport maps.
* `Papers.arxiv_2509_03910.reversibleSimulatorOfTriangular_eq_trans`: decomposition
  $S = U \circ L$ (Decomposition Corollary in Section 3.1).
* `Papers.arxiv_2509_03910.IsReversibleSimulator.conj_measurePreserving`: non-uniqueness under
  left and right composition with fiberwise reference-measure-preserving equivalences
  $S' = P^{-1} \circ S \circ Q$ (Uniqueness Lemma in Section 3.2).

## Source correspondence

* Definition 3.1: `IsReversibleSimulator`.
* Lemma 3.2: `posterior_of_likelihood_and_forward`,
  `likelihood_of_posterior_and_forward`.
* Remark 3.3 (Section 3, lines 453–455): `exists_forward_reverse_not_reversibleSimulator`.
* Theorem 3.4:
  `reversibleSimulatorOfTriangular`, `isReversibleSimulator_of_triangular`.
* Corollary 3.5 (Section 3.1, lines 488–500): `reversibleSimulatorOfTriangular_eq_trans`,
  `likelihood_and_posterior_of_decomposition`.
* Lemma 3.6 (Section 3.2, lines 527–537): `IsReversibleSimulator.conj_measurePreserving`.

## Formalization Notes

* In Theorem 3.4 (line 468 of `reversible_simulator.tex` in `arXiv:2509.03910v2`), the
  target measure is written $\mu_{\U,\Y}$ by a typographical slip for $\mu_{\U,\F}$ (already
  introduced as $\mu_{\U,\F}$ on line 461 and used throughout lines 471–486 of the proof).
  `isReversibleSimulator_of_triangular` states the property for $\mu_{U,F}$.
* In Remark 3.3 (line 454 of `reversible_simulator.tex` in `arXiv:2509.03910v2`), the
  domain/codomain variables in $S = (S_1, S_2)$ with $(S_1)_\# \mu_X = \mu_U$ and
  $(S_2)_\# \mu_F = \mu_Y$ are transposed relative to $S_\#(\mu_U \otimes \mu_Y) = \mu_X \otimes
  \mu_F$: a decoupled product map $S(u, y) = (\varphi_1(u), \varphi_2(y))$ satisfies `iii)` and
  `iv)` when $(\varphi_1)_\# \mu_U = \mu_X$ and $(\varphi_2)_\# \mu_Y = \mu_F$.
  `exists_forward_reverse_not_reversibleSimulator` formalizes this decoupled counterexample on a
  correlated bivariate Gaussian law.
-/

public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_03910

section DefinitionAndNecessaryConditions

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- First component $S_1 : E_U \to E_Y \to E_X$ of a measurable equivalence
$S : E_U \times E_Y \simeq^m E_X \times E_F$. -/
def simFst (S : E_U × E_Y ≃ᵐ E_X × E_F) (u : E_U) (y : E_Y) : E_X :=
  (S (u, y)).1

/-- Second component $S_2 : E_U \to E_Y \to E_F$ of a measurable equivalence
$S : E_U \times E_Y \simeq^m E_X \times E_F$. -/
def simSnd (S : E_U × E_Y ≃ᵐ E_X × E_F) (u : E_U) (y : E_Y) : E_F :=
  (S (u, y)).2

/-- First component $R_1 : E_X \to E_F \to E_U$ of the inverse equivalence
$R = S^{-1} : E_X \times E_F \simeq^m E_U \times E_Y$. -/
def revFst (S : E_U × E_Y ≃ᵐ E_X × E_F) (x : E_X) (f : E_F) : E_U :=
  (S.symm (x, f)).1

/-- Second component $R_2 : E_X \to E_F \to E_Y$ of the inverse equivalence
$R = S^{-1} : E_X \times E_F \simeq^m E_U \times E_Y$. -/
def revSnd (S : E_U × E_Y ≃ᵐ E_X × E_F) (x : E_X) (f : E_F) : E_Y :=
  (S.symm (x, f)).2

@[simp]
theorem simFst_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (u : E_U) (y : E_Y) :
    simFst S u y = (S (u, y)).1 := by
  rfl

@[simp]
theorem simSnd_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (u : E_U) (y : E_Y) :
    simSnd S u y = (S (u, y)).2 := by
  rfl

@[simp]
theorem revFst_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (x : E_X) (f : E_F) :
    revFst S x f = (S.symm (x, f)).1 := by
  rfl

@[simp]
theorem revSnd_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (x : E_X) (f : E_F) :
    revSnd S x f = (S.symm (x, f)).2 := by
  rfl

/-- Joint measurability of $(u, y) \mapsto S_1(u, y)$. -/
theorem measurable_simFst (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (Function.uncurry (simFst S)) := by
  have h : Function.uncurry (simFst S) = Prod.fst ∘ S := by
    ext ⟨u, y⟩
    simp
  rw [h]
  exact measurable_fst.comp S.measurable

/-- Joint measurability of $(u, y) \mapsto S_2(u, y)$. -/
theorem measurable_simSnd (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (Function.uncurry (simSnd S)) := by
  have h : Function.uncurry (simSnd S) = Prod.snd ∘ S := by
    ext ⟨u, y⟩
    simp
  rw [h]
  exact measurable_snd.comp S.measurable

/-- Joint measurability of $(f, x) \mapsto R_1(x, f)$. -/
theorem measurable_revFst_swap (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (Function.uncurry fun f x ↦ revFst S x f) := by
  have h : (Function.uncurry fun f x ↦ revFst S x f) = Prod.fst ∘ S.symm ∘ Prod.swap := by
    ext ⟨f, x⟩
    simp
  rw [h]
  exact measurable_fst.comp (S.symm.measurable.comp measurable_swap)

/-- Joint measurability of $(x, f) \mapsto R_1(x, f)$. -/
theorem measurable_revFst (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (Function.uncurry (revFst S)) := by
  have h : Function.uncurry (revFst S) = Prod.fst ∘ S.symm := by
    ext ⟨x, f⟩
    simp
  rw [h]
  exact measurable_fst.comp S.symm.measurable

/-- **Reversible Simulator**: a measurable equivalence
$S : E_U \times E_Y \simeq^m E_X \times E_F$ with inverse $R = S^{-1}$ satisfying:
1. `likelihood`: $(S_2(u, \cdot))_\# \mu_Y = \mu_{U,F}.\mathrm{condKernel}(u)$ for
   $\mu_{U,F}.\mathrm{fst}$-almost every $u$,
2. `posterior`: $(R_1(\cdot, f))_\# \mu_X = \mathrm{posteriorKernel}\ \mu_{U,F}\ f$ for
   $\mu_{U,F}.\mathrm{snd}$-almost every $f$,
3. `map_forward`: $S_\# (\mu_{U,F}.\mathrm{fst} \otimes \mu_Y) =
   \mu_X \otimes \mu_{U,F}.\mathrm{snd}$,
4. `map_reverse`: $R_\# (\mu_X \otimes \mu_{U,F}.\mathrm{snd}) =
   \mu_{U,F}.\mathrm{fst} \otimes \mu_Y$. -/
structure IsReversibleSimulator
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y)
    (μ_UF : Measure (E_U × E_F)) [IsFiniteMeasure μ_UF] : Prop where
  /-- Condition i): forward second component pushes $\mu_Y$ to the likelihood $\mu_{F \mid U = u}$
  for $\mu_U$-almost every $u$. -/
  likelihood : ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u
  /-- Condition ii): reverse first component pushes $\mu_X$ to the posterior $\mu_{U \mid F = f}$
  for $\mu_F$-almost every $f$. -/
  posterior : ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f
  /-- Condition iii): $S$ pushes $\mu_U \otimes \mu_Y$ forward to $\mu_X \otimes \mu_F$. -/
  map_forward : (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd
  /-- Condition iv): $R = S^{-1}$ pushes $\mu_X \otimes \mu_F$ forward to $\mu_U \otimes \mu_Y$. -/
  map_reverse : (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y

/-- Equivalence of conditions iii) and iv) for any measurable equivalence $S$:
$S_\# (\mu_U \otimes \mu_Y) = \mu_X \otimes \mu_F$ if and only if
$S^{-1}_\# (\mu_X \otimes \mu_F) = \mu_U \otimes \mu_Y$. -/
theorem map_forward_iff_map_reverse (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) :
    (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd ↔
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y := by
  constructor <;> intro h
  · rw [← h, Measure.map_map S.symm.measurable S.measurable]
    simp
  · rw [← h, Measure.map_map S.measurable S.symm.measurable]
    simp

/-- **Necessary conditions, part 1**: conditions i) (likelihood
sampling) and iii) (forward joint pushforward) imply condition ii) (posterior sampling). -/
theorem posterior_of_likelihood_and_forward
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hlike : ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u)
    (hfwd : (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd) :
    ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f := by
  have hlhs : (μ_UF.fst.prod μ_Y).map (fun p ↦ (p.1, simSnd S p.1 p.2)) = μ_UF :=
    map_prod_eq_of_ae_eq_condKernel (measurable_simSnd S) hlike
  have hcomp : ((fun q : E_X × E_F ↦ (revFst S q.1 q.2, q.2)) ∘ S) =
      fun p : E_U × E_Y ↦ (p.1, simSnd S p.1 p.2) := by
    ext ⟨u, y⟩ <;> simp
  have hg : Measurable (fun q : E_X × E_F ↦ (revFst S q.1 q.2, q.2)) :=
    (measurable_revFst S).prodMk measurable_snd
  have hrhs : (μ_X.prod μ_UF.snd).map (fun q ↦ (revFst S q.1 q.2, q.2)) = μ_UF := by
    rw [← hfwd, Measure.map_map hg S.measurable, hcomp, hlhs]
  exact ae_eq_posteriorKernel_of_map_prod_eq (measurable_revFst_swap S) hrhs

/-- **Necessary conditions, part 2**: conditions ii) (posterior
sampling) and iii) (forward joint pushforward) imply condition i) (likelihood sampling). -/
theorem likelihood_of_posterior_and_forward
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hpost : ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f)
    (hfwd : (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd) :
    ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u := by
  have hrhs : (μ_X.prod μ_UF.snd).map (fun q ↦ (revFst S q.1 q.2, q.2)) = μ_UF :=
    map_prod_eq_of_ae_eq_posteriorKernel (measurable_revFst_swap S) hpost
  have hrev : (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y :=
    (map_forward_iff_map_reverse S μ_X μ_Y μ_UF).mp hfwd
  have hcomp : ((fun p : E_U × E_Y ↦ (p.1, simSnd S p.1 p.2)) ∘ S.symm) =
      fun q : E_X × E_F ↦ (revFst S q.1 q.2, q.2) := by
    ext ⟨x, f⟩ <;> simp
  have hg : Measurable (fun p : E_U × E_Y ↦ (p.1, simSnd S p.1 p.2)) :=
    measurable_fst.prodMk (measurable_simSnd S)
  have hlhs : (μ_UF.fst.prod μ_Y).map (fun p ↦ (p.1, simSnd S p.1 p.2)) = μ_UF := by
    rw [← hrev, Measure.map_map hg S.symm.measurable, hcomp, hrhs]
  exact ae_eq_condKernel_of_map_prod_eq (measurable_simSnd S) hlhs

/-- Smart constructor for `IsReversibleSimulator` from conditions i) and iii) via
Lemma 3.2. -/
theorem IsReversibleSimulator.of_likelihood_and_forward
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hlike : ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u)
    (hfwd : (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd) :
    IsReversibleSimulator S μ_X μ_Y μ_UF :=
  { likelihood := hlike
    posterior := posterior_of_likelihood_and_forward S hlike hfwd
    map_forward := hfwd
    map_reverse := (map_forward_iff_map_reverse S μ_X μ_Y μ_UF).mp hfwd }

/-- Smart constructor for `IsReversibleSimulator` from conditions ii) and iii) via
Lemma 3.2. -/
theorem IsReversibleSimulator.of_posterior_and_forward
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hpost : ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f)
    (hfwd : (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd) :
    IsReversibleSimulator S μ_X μ_Y μ_UF :=
  { likelihood := likelihood_of_posterior_and_forward S hpost hfwd
    posterior := hpost
    map_forward := hfwd
    map_reverse := (map_forward_iff_map_reverse S μ_X μ_Y μ_UF).mp hfwd }

end DefinitionAndNecessaryConditions

section RemarkCounterexample

/-- **Section 3 Remark (insufficiency of iii) and iv) alone)**: there exist standard Gaussian
reference measures $\mu_X, \mu_Y$ on $\mathbb{R}$, a correlated bivariate Gaussian target measure
$\mu_{U,F}$ on $\mathbb{R} \times \mathbb{R}$ with non-independent coordinates, and a decoupled
product measurable equivalence $S(u, y) = (\varphi_1(u), \varphi_2(y))$ with
$(\varphi_1)_\# \mu_U = \mu_X$ and $(\varphi_2)_\# \mu_Y = \mu_F$ such that $S$ satisfies both
iii) $S_\#(\mu_U \otimes \mu_Y) = \mu_X \otimes \mu_F$ and iv)
$S^{-1}_\#(\mu_X \otimes \mu_F) = \mu_U \otimes \mu_Y$, yet fails both i) likelihood sampling and
ii) posterior sampling (hence is not a Reversible Simulator). -/
theorem exists_forward_reverse_not_reversibleSimulator :
    ∃ (μ_X μ_Y : Measure ℝ) (μ_UF : Measure (ℝ × ℝ))
      (_ : IsProbabilityMeasure μ_X) (_ : IsProbabilityMeasure μ_Y) (_ : IsProbabilityMeasure μ_UF)
      (S : ℝ × ℝ ≃ᵐ ℝ × ℝ),
      (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd ∧
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y ∧
      ¬ (∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u) ∧
      ¬ (∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f) ∧
      ¬ IsReversibleSimulator S μ_X μ_Y μ_UF := by
  let g01 : Measure ℝ := gaussianReal 0 1
  have hm_to : Measurable (fun p : ℝ × ℝ ↦ (p.1, (p.1 + p.2) / Real.sqrt 2)) := by fun_prop
  have hm_inv : Measurable (fun q : ℝ × ℝ ↦ (q.1, Real.sqrt 2 * q.2 - q.1)) := by fun_prop
  let T : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, (p.1 + p.2) / Real.sqrt 2)
      invFun := fun q ↦ (q.1, Real.sqrt 2 * q.2 - q.1)
      left_inv := fun ⟨x, y⟩ ↦ by
        ext
        · rfl
        · dsimp
          have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [h2]
          ring
      right_inv := fun ⟨u, f⟩ ↦ by
        ext
        · rfl
        · dsimp
          have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [h2]
          ring
      measurable_toFun := hm_to
      measurable_invFun := hm_inv }
  let μ_UF : Measure (ℝ × ℝ) := (g01.prod g01).map T
  have hprob_UF : IsProbabilityMeasure μ_UF :=
    (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  have hfst_UF : μ_UF.fst = g01 := by
    rw [Measure.fst, Measure.map_map measurable_fst T.measurable]
    have hc : Prod.fst ∘ T = Prod.fst := rfl
    rw [hc, ← Measure.fst, Measure.fst_prod]
  have hsnd_UF : μ_UF.snd = g01 := by
    rw [Measure.snd, Measure.map_map measurable_snd T.measurable]
    have hc : (Prod.snd ∘ T : ℝ × ℝ → ℝ) =
        fun p ↦ (1 / Real.sqrt 2) * p.1 + (1 / Real.sqrt 2) * p.2 := by
      ext ⟨x, y⟩
      dsimp [T]
      ring
    rw [hc]
    have hsq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact TauCeti.Probability.gaussianReal_map_linear_combination _ _ hsq
  let S : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.refl (ℝ × ℝ)
  have hfwd : (μ_UF.fst.prod g01).map S = g01.prod μ_UF.snd := by
    rw [hfst_UF, hsnd_UF]
    exact Measure.map_id
  have hrev : (g01.prod μ_UF.snd).map S.symm = μ_UF.fst.prod g01 :=
    (map_forward_iff_map_reverse S g01 g01 μ_UF).mp hfwd
  have hneq_joint : μ_UF ≠ g01.prod g01 := by
    intro heq
    have hpull := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν.map T.symm) heq
    have hl : μ_UF.map T.symm = g01.prod g01 := by
      dsimp [μ_UF]
      rw [Measure.map_map T.symm.measurable T.measurable]
      simp
    rw [hl] at hpull
    have h2snd := congrArg Measure.snd hpull
    rw [Measure.snd_prod] at h2snd
    rw [Measure.snd, Measure.map_map measurable_snd T.symm.measurable] at h2snd
    have hc2 : (Prod.snd ∘ T.symm : ℝ × ℝ → ℝ) =
        fun q ↦ (-1 : ℝ) * q.1 + Real.sqrt 2 * q.2 := by
      ext ⟨u, f⟩
      dsimp [T]
      ring
    rw [hc2] at h2snd
    have hscale : ((g01.prod g01).map fun q : ℝ × ℝ ↦ (-1 : ℝ) * q.1 + Real.sqrt 2 * q.2) =
        gaussianReal 0 3 := by
      have hlin := TauCeti.Probability.gaussianReal_map_linear_combination
        (-1 / Real.sqrt 3) (Real.sqrt 2 / Real.sqrt 3) (by
          have h3 : (0 : ℝ) ≤ 3 := by norm_num
          have h2 : (0 : ℝ) ≤ 2 := by norm_num
          rw [div_pow, div_pow, Real.sq_sqrt h3, Real.sq_sqrt h2]
          norm_num)
      have hmul : (fun q : ℝ × ℝ ↦ (-1 : ℝ) * q.1 + Real.sqrt 2 * q.2) =
          (fun z : ℝ ↦ Real.sqrt 3 * z) ∘
            (fun q : ℝ × ℝ ↦ (-1 / Real.sqrt 3) * q.1 + (Real.sqrt 2 / Real.sqrt 3) * q.2) := by
        ext ⟨u, f⟩
        dsimp
        have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp [h3]
      rw [hmul, ← Measure.map_map (by fun_prop) (by fun_prop), hlin,
        gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hscale] at h2snd
    have hvar : variance id g01 = variance id (gaussianReal 0 3) :=
      congrArg (variance id) h2snd
    dsimp [g01] at hvar
    rw [variance_id_gaussianReal, variance_id_gaussianReal] at hvar
    norm_num at hvar
  have hnot_like : ¬ (∀ᵐ u ∂μ_UF.fst, g01.map (simSnd S u) = μ_UF.condKernel u) := by
    intro hlike
    have hprod_eq := map_prod_eq_of_ae_eq_condKernel (measurable_simSnd S) hlike
    have hid : (fun p : ℝ × ℝ ↦ (p.1, simSnd S p.1 p.2)) = id := by
      ext ⟨u, y⟩ <;> simp [S]
    rw [hid, Measure.map_id, hfst_UF] at hprod_eq
    exact hneq_joint hprod_eq.symm
  have hnot_post : ¬ (∀ᵐ f ∂μ_UF.snd, g01.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f) := by
    intro hpost
    exact hnot_like (likelihood_of_posterior_and_forward S hpost hfwd)
  refine ⟨g01, g01, μ_UF, inferInstance, inferInstance, hprob_UF, S, hfwd, hrev,
    hnot_like, hnot_post, fun hrs ↦ hnot_like hrs.likelihood⟩

end RemarkCounterexample

section ExistenceAndDecomposition

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- The lower-triangular factor $L(u, y) = (u, \widecheck{F}_2(\widecheck{G}_1(u), y)) =
(u, F_{\mathrm{like}}(y; u))$ appearing in the decomposition $S = U \circ L$ (Section 3.1). -/
def lowerLikelihoodLift (lF : LowerTriangularEquiv E_X E_Y E_U E_F) :
    E_U × E_Y ≃ᵐ E_U × E_F where
  toFun := fun p ↦ (p.1, lF.likelihoodEquiv p.1 p.2)
  invFun := fun q ↦ (q.1, (lF.likelihoodEquiv q.1).symm q.2)
  left_inv := fun ⟨u, y⟩ ↦ Prod.ext rfl ((lF.likelihoodEquiv u).symm_apply_apply y)
  right_inv := fun ⟨u, f⟩ ↦ Prod.ext rfl ((lF.likelihoodEquiv u).apply_symm_apply f)
  measurable_toFun := measurable_fst.prodMk lF.measurable_likelihoodEquiv
  measurable_invFun := measurable_fst.prodMk lF.measurable_likelihoodEquiv_symm

@[simp]
theorem lowerLikelihoodLift_apply (lF : LowerTriangularEquiv E_X E_Y E_U E_F) (p : E_U × E_Y) :
    lowerLikelihoodLift lF p = (p.1, lF.likelihoodEquiv p.1 p.2) := by rfl

@[simp]
theorem lowerLikelihoodLift_symm_apply (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (q : E_U × E_F) :
    (lowerLikelihoodLift lF).symm q = (q.1, (lF.likelihoodEquiv q.1).symm q.2) := by rfl

/-- The upper-triangular factor $U(u, f) = (\widehat{G}_1(u, f), f) =
(F_{\mathrm{post}}^{-1}(u; f), f)$ appearing in the decomposition $S = U \circ L$ (Section 3.1). -/
def upperPosteriorLift (uF : UpperTriangularEquiv E_X E_Y E_U E_F) :
    E_U × E_F ≃ᵐ E_X × E_F where
  toFun := fun p ↦ ((uF.posteriorEquiv p.2).symm p.1, p.2)
  invFun := fun q ↦ (uF.posteriorEquiv q.2 q.1, q.2)
  left_inv := fun ⟨u, f⟩ ↦ Prod.ext ((uF.posteriorEquiv f).apply_symm_apply u) rfl
  right_inv := fun ⟨x, f⟩ ↦ Prod.ext ((uF.posteriorEquiv f).symm_apply_apply x) rfl
  measurable_toFun :=
    (uF.measurable_posteriorEquiv_symm.comp measurable_swap).prodMk measurable_snd
  measurable_invFun :=
    (uF.measurable_posteriorEquiv.comp measurable_swap).prodMk measurable_snd

@[simp]
theorem upperPosteriorLift_apply (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (p : E_U × E_F) :
    upperPosteriorLift uF p = ((uF.posteriorEquiv p.2).symm p.1, p.2) := by rfl

@[simp]
theorem upperPosteriorLift_symm_apply (uF : UpperTriangularEquiv E_X E_Y E_U E_F)
    (q : E_X × E_F) :
    (upperPosteriorLift uF).symm q = (uF.posteriorEquiv q.2 q.1, q.2) := by rfl

/-- Explicit Reversible Simulator measurable equivalence
$S : E_U \times E_Y \simeq^m E_X \times E_F$ constructed from a lower-triangular transport map
$\widecheck{F}$ and an upper-triangular transport map $\widehat{F}$:
$$S(u, y) = \bigl(F_{\mathrm{post}}^{-1}(u; F_{\mathrm{like}}(y; u)),\;
  F_{\mathrm{like}}(y; u)\bigr),$$
$$R(x, f) = S^{-1}(x, f) = \bigl(F_{\mathrm{post}}(x; f),\;
  F_{\mathrm{like}}^{-1}(f; F_{\mathrm{post}}(x; f))\bigr).$$ -/
def reversibleSimulatorOfTriangular
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) :
    E_U × E_Y ≃ᵐ E_X × E_F where
  toFun := fun p ↦
    ((uF.posteriorEquiv (lF.likelihoodEquiv p.1 p.2)).symm p.1, lF.likelihoodEquiv p.1 p.2)
  invFun := fun q ↦
    (uF.posteriorEquiv q.2 q.1, (lF.likelihoodEquiv (uF.posteriorEquiv q.2 q.1)).symm q.2)
  left_inv := fun ⟨u, y⟩ ↦ by
    have h1 : uF.posteriorEquiv (lF.likelihoodEquiv u y)
        ((uF.posteriorEquiv (lF.likelihoodEquiv u y)).symm u) = u :=
      (uF.posteriorEquiv (lF.likelihoodEquiv u y)).apply_symm_apply u
    refine Prod.ext h1 ?_
    dsimp
    rw [h1]
    exact (lF.likelihoodEquiv u).symm_apply_apply y
  right_inv := fun ⟨x, f⟩ ↦ by
    have h2 : lF.likelihoodEquiv (uF.posteriorEquiv f x)
        ((lF.likelihoodEquiv (uF.posteriorEquiv f x)).symm f) = f :=
      (lF.likelihoodEquiv (uF.posteriorEquiv f x)).apply_symm_apply f
    refine Prod.ext ?_ h2
    dsimp
    rw [h2]
    exact (uF.posteriorEquiv f).symm_apply_apply x
  measurable_toFun :=
    (uF.measurable_posteriorEquiv_symm.comp
      (lF.measurable_likelihoodEquiv.prodMk measurable_fst)).prodMk
      lF.measurable_likelihoodEquiv
  measurable_invFun :=
    have hpost : Measurable (fun q : E_X × E_F ↦ uF.posteriorEquiv q.2 q.1) :=
      uF.measurable_posteriorEquiv.comp measurable_swap
    hpost.prodMk (lF.measurable_likelihoodEquiv_symm.comp (hpost.prodMk measurable_snd))

@[simp]
theorem reversibleSimulatorOfTriangular_apply
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    reversibleSimulatorOfTriangular lF uF (u, y) =
      ((uF.posteriorEquiv (lF.likelihoodEquiv u y)).symm u, lF.likelihoodEquiv u y) := by rfl

@[simp]
theorem reversibleSimulatorOfTriangular_symm_apply
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (x : E_X) (f : E_F) :
    (reversibleSimulatorOfTriangular lF uF).symm (x, f) =
      (uF.posteriorEquiv f x, (lF.likelihoodEquiv (uF.posteriorEquiv f x)).symm f) := by rfl

/-- First component of `reversibleSimulatorOfTriangular`. -/
theorem simFst_reversibleSimulatorOfTriangular
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    simFst (reversibleSimulatorOfTriangular lF uF) u y =
      (uF.posteriorEquiv (lF.likelihoodEquiv u y)).symm u := by rfl

/-- Second component of `reversibleSimulatorOfTriangular`. -/
theorem simSnd_reversibleSimulatorOfTriangular
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    simSnd (reversibleSimulatorOfTriangular lF uF) u y = lF.likelihoodEquiv u y := by rfl

/-- First component of the inverse of `reversibleSimulatorOfTriangular`. -/
theorem revFst_reversibleSimulatorOfTriangular
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (x : E_X) (f : E_F) :
    revFst (reversibleSimulatorOfTriangular lF uF) x f = uF.posteriorEquiv f x := by rfl

/-- Second component of the inverse of `reversibleSimulatorOfTriangular`. -/
theorem revSnd_reversibleSimulatorOfTriangular
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (x : E_X) (f : E_F) :
    revSnd (reversibleSimulatorOfTriangular lF uF) x f =
      (lF.likelihoodEquiv (uF.posteriorEquiv f x)).symm f := by rfl

/-- **Decomposition Corollary** (Section 3.1, lines 488–493): the constructed map
$S = \mathrm{reversibleSimulatorOfTriangular}\ \widecheck{F}\ \widehat{F}$ factors as
$S = U \circ L$ (`(lowerLikelihoodLift lF).trans (upperPosteriorLift uF)`), where
$L(u, y) = (u, \widecheck{F}_2(\widecheck{G}_1(u), y))$ and
$U(u, f) = (\widehat{G}_1(u, f), f)$. -/
theorem reversibleSimulatorOfTriangular_eq_trans
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) :
    reversibleSimulatorOfTriangular lF uF =
      (lowerLikelihoodLift lF).trans (upperPosteriorLift uF) := by
  ext ⟨u, y⟩ <;> rfl

/-- Pointwise component form of the Decomposition Corollary $S = U \circ L$:
$L(u, y) = (u, \widecheck{F}_2(\widecheck{G}_1(u), y))$ and
$U(u, f) = (\widehat{G}_1(u, f), f)$. -/
theorem reversibleSimulatorOfTriangular_apply_components
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    reversibleSimulatorOfTriangular lF uF (u, y) =
      (uF.invFst u (lF.snd (lF.invFst u) y), lF.snd (lF.invFst u) y) := by
  simp [lF.likelihoodEquiv_apply, uF.posteriorEquiv_symm_apply]

/-- **Existence of Reversible Simulators**: if $\widecheck{F}$ is an
invertible lower-triangular map and $\widehat{F}$ is an invertible upper-triangular map both pushing
$\mu_X \otimes \mu_Y$ forward to $\mu_{U,F}$, then
$S = \mathrm{reversibleSimulatorOfTriangular}\ \widecheck{F}\ \widehat{F}$ is a Reversible
Simulator for $\mu_X$, $\mu_Y$, and $\mu_{U,F}$. -/
theorem isReversibleSimulator_of_triangular
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hlF : (μ_X.prod μ_Y).map lF.toEquiv = μ_UF)
    (huF : (μ_X.prod μ_Y).map uF.toEquiv = μ_UF) :
    IsReversibleSimulator (reversibleSimulatorOfTriangular lF uF) μ_X μ_Y μ_UF := by
  have hlike : ∀ᵐ u ∂μ_UF.fst,
      μ_Y.map (simSnd (reversibleSimulatorOfTriangular lF uF) u) = μ_UF.condKernel u := by
    filter_upwards [lF.likelihood_pushforward_condKernel hlF] with u hu
    have hfun : simSnd (reversibleSimulatorOfTriangular lF uF) u = lF.likelihoodEquiv u := by
      ext y
      exact simSnd_reversibleSimulatorOfTriangular lF uF u y
    rw [hfun, hu]
  have hpost : ∀ᵐ f ∂μ_UF.snd,
      μ_X.map (fun x ↦ revFst (reversibleSimulatorOfTriangular lF uF) x f) =
        posteriorKernel μ_UF f := by
    filter_upwards [uF.posterior_pushforward_condKernel huF] with f hf
    have hfun : (fun x ↦ revFst (reversibleSimulatorOfTriangular lF uF) x f) =
        uF.posteriorEquiv f := by
      ext x
      exact revFst_reversibleSimulatorOfTriangular lF uF x f
    rw [hfun, hf]
  have hL : (μ_UF.fst.prod μ_Y).map (lowerLikelihoodLift lF) = μ_UF := by
    have hfun : (lowerLikelihoodLift lF : E_U × E_Y → E_U × E_F) =
        fun p ↦ (p.1, lF.likelihoodEquiv p.1 p.2) := by
      ext ⟨u, y⟩ <;> simp
    rw [hfun]
    exact lF.likelihood_map_prod_eq hlF
  have hU_symm : (μ_X.prod μ_UF.snd).map (upperPosteriorLift uF).symm = μ_UF := by
    have hfun : ((upperPosteriorLift uF).symm : E_X × E_F → E_U × E_F) =
        fun p ↦ (uF.posteriorEquiv p.2 p.1, p.2) := by
      ext ⟨x, f⟩ <;> simp
    rw [hfun]
    exact uF.posterior_map_prod_eq huF
  have hU : μ_UF.map (upperPosteriorLift uF) = μ_X.prod μ_UF.snd := by
    calc μ_UF.map (upperPosteriorLift uF)
        = ((μ_X.prod μ_UF.snd).map (upperPosteriorLift uF).symm).map (upperPosteriorLift uF) := by
            rw [hU_symm]
      _ = μ_X.prod μ_UF.snd := by
            rw [Measure.map_map (upperPosteriorLift uF).measurable
              (upperPosteriorLift uF).symm.measurable]
            simp
  have hfwd : (μ_UF.fst.prod μ_Y).map (reversibleSimulatorOfTriangular lF uF) =
      μ_X.prod μ_UF.snd := by
    rw [reversibleSimulatorOfTriangular_eq_trans, MeasurableEquiv.coe_trans,
      ← Measure.map_map (upperPosteriorLift uF).measurable (lowerLikelihoodLift lF).measurable,
      hL, hU]
  exact
    { likelihood := hlike
      posterior := hpost
      map_forward := hfwd
      map_reverse :=
        (map_forward_iff_map_reverse (reversibleSimulatorOfTriangular lF uF) μ_X μ_Y μ_UF).mp
          hfwd }

/-- Conditional simulation and inference identities highlighted in the proof of the Decomposition
Corollary (lines 495–500): for $S = U \circ L$, pushing $\mu_Y$ through $S_2(u, \cdot)$ yields
$\mu_{F \mid U = u}$ a.e. and pushing $\mu_X$ through $R_1(\cdot, f)$ yields $\mu_{U \mid F = f}$
a.e. -/
theorem likelihood_and_posterior_of_decomposition
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    (lF : LowerTriangularEquiv E_X E_Y E_U E_F)
    (uF : UpperTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hlF : (μ_X.prod μ_Y).map lF.toEquiv = μ_UF)
    (huF : (μ_X.prod μ_Y).map uF.toEquiv = μ_UF) :
    (∀ᵐ u ∂μ_UF.fst,
      μ_Y.map (simSnd ((lowerLikelihoodLift lF).trans (upperPosteriorLift uF)) u) =
        μ_UF.condKernel u) ∧
    (∀ᵐ f ∂μ_UF.snd,
      μ_X.map (fun x ↦ revFst ((lowerLikelihoodLift lF).trans (upperPosteriorLift uF)) x f) =
        posteriorKernel μ_UF f) := by
  have hrs := isReversibleSimulator_of_triangular lF uF hlF huF
  rw [← reversibleSimulatorOfTriangular_eq_trans]
  exact ⟨hrs.likelihood, hrs.posterior⟩

end ExistenceAndDecomposition

section NonUniqueness

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- Right-factor fiberwise measure-preserving equivalence $Q(u, y) = (u, Q_2(u, y))$ on
$E_U \times E_Y$ fixing the first coordinate $u$. -/
theorem map_prod_eq_self_of_fiberwise_snd
    (Q : E_U × E_Y ≃ᵐ E_U × E_Y)
    (hQ_fst : ∀ u y, (Q (u, y)).1 = u)
    {μ_U : Measure E_U} {μ_Y : Measure E_Y} [SFinite μ_Y]
    (hQ_pres : ∀ u, μ_Y.map (fun y ↦ (Q (u, y)).2) = μ_Y) :
    (μ_U.prod μ_Y).map Q = μ_U.prod μ_Y := by
  ext s hs
  rw [Measure.map_apply Q.measurable hs, Measure.prod_apply (Q.measurable hs),
    Measure.prod_apply hs]
  refine lintegral_congr fun u ↦ ?_
  have hmeas_Qu : Measurable (fun y : E_Y ↦ (Q (u, y)).2) :=
    (measurable_snd.comp Q.measurable).comp measurable_prodMk_left
  have hpre : Prod.mk u ⁻¹' (Q ⁻¹' s) =
      (fun y : E_Y ↦ (Q (u, y)).2) ⁻¹' (Prod.mk u ⁻¹' s) := by
    ext y
    simp only [mem_preimage]
    have hQuy : Q (u, y) = (u, (Q (u, y)).2) := Prod.ext (hQ_fst u y) rfl
    rw [hQuy]
  rw [hpre, ← Measure.map_apply hmeas_Qu (measurable_prodMk_left hs), hQ_pres u]

/-- Left-factor fiberwise measure-preserving equivalence $P(x, f) = (P_1(x, f), f)$ on
$E_X \times E_F$ fixing the second coordinate $f$. -/
theorem map_prod_eq_self_of_fiberwise_fst
    (P : E_X × E_F ≃ᵐ E_X × E_F)
    (hP_snd : ∀ x f, (P (x, f)).2 = f)
    {μ_X : Measure E_X} [SFinite μ_X] {μ_F : Measure E_F} [SFinite μ_F]
    (hP_pres : ∀ f, μ_X.map (fun x ↦ (P (x, f)).1) = μ_X) :
    (μ_X.prod μ_F).map P = μ_X.prod μ_F := by
  let Pswap : E_F × E_X ≃ᵐ E_F × E_X :=
    (MeasurableEquiv.prodComm (α := E_F) (β := E_X)).trans
      (P.trans (MeasurableEquiv.prodComm (α := E_X) (β := E_F)))
  have hPs_fst : ∀ f x, (Pswap (f, x)).1 = f := fun f x ↦ hP_snd x f
  have hPs_pres : ∀ f, μ_X.map (fun x ↦ (Pswap (f, x)).2) = μ_X := hP_pres
  have hswap := map_prod_eq_self_of_fiberwise_snd Pswap hPs_fst (μ_U := μ_F) hPs_pres
  have hfun : (P : E_X × E_F → E_X × E_F) ∘ Prod.swap = Prod.swap ∘ Pswap := rfl
  calc (μ_X.prod μ_F).map P
      = ((μ_F.prod μ_X).map Prod.swap).map P := by rw [Measure.prod_swap]
    _ = ((μ_F.prod μ_X).map Pswap).map Prod.swap := by
          rw [Measure.map_map P.measurable measurable_swap, hfun,
            ← Measure.map_map measurable_swap Pswap.measurable]
    _ = (μ_F.prod μ_X).map Prod.swap := by rw [hswap]
    _ = μ_X.prod μ_F := Measure.prod_swap

/-- Inverse formula $(P^{-1} \circ S \circ Q)^{-1} = Q^{-1} \circ S^{-1} \circ P$ matching the
inverse identity $R' = Q^{-1} \circ R \circ P$ in the Uniqueness Lemma (Section 3.2, line 535). -/
theorem symm_conj_measurePreserving
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (P : E_X × E_F ≃ᵐ E_X × E_F)
    (Q : E_U × E_Y ≃ᵐ E_U × E_Y) :
    (Q.trans (S.trans P.symm)).symm = P.trans (S.symm.trans Q.symm) := by
  ext ⟨x, f⟩ <;> rfl

/-- **Non-uniqueness of Reversible Simulators** (Uniqueness Lemma, Section 3.2, lines 527–537):
if $S : E_U \times E_Y \simeq^m E_X \times E_F$ is a Reversible Simulator with inverse $R = S^{-1}$,
and $P : E_X \times E_F \simeq^m E_X \times E_F$, $Q : E_U \times E_Y \simeq^m E_U \times E_Y$
satisfy $P(x, f) = (P_1(x, f), f)$ with $P_1(\cdot, f)_\# \mu_X = \mu_X$ for all $f$ and
$Q(u, y) = (u, Q_2(u, y))$ with $Q_2(u, \cdot)_\# \mu_Y = \mu_Y$ for all $u$, then
$S' = P^{-1} \circ S \circ Q$ (`Q.trans (S.trans P.symm)`) with inverse
$R' = Q^{-1} \circ R \circ P$ is also a Reversible Simulator. -/
theorem IsReversibleSimulator.conj_measurePreserving
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    {S : E_U × E_Y ≃ᵐ E_X × E_F}
    {μ_X : Measure E_X} [SFinite μ_X] {μ_Y : Measure E_Y} [SFinite μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hS : IsReversibleSimulator S μ_X μ_Y μ_UF)
    (P : E_X × E_F ≃ᵐ E_X × E_F)
    (Q : E_U × E_Y ≃ᵐ E_U × E_Y)
    (hP_snd : ∀ x f, (P (x, f)).2 = f)
    (hQ_fst : ∀ u y, (Q (u, y)).1 = u)
    (hP_pres : ∀ f, μ_X.map (fun x ↦ (P (x, f)).1) = μ_X)
    (hQ_pres : ∀ u, μ_Y.map (fun y ↦ (Q (u, y)).2) = μ_Y) :
    IsReversibleSimulator (Q.trans (S.trans P.symm)) μ_X μ_Y μ_UF := by
  let S' := Q.trans (S.trans P.symm)
  have hP_symm_snd : ∀ q : E_X × E_F, (P.symm q).2 = q.2 := by
    intro ⟨x, f⟩
    have h := P.apply_symm_apply (x, f)
    have h2 := hP_snd (P.symm (x, f)).1 (P.symm (x, f)).2
    rw [Prod.mk.eta, h] at h2
    exact h2.symm
  have hQ_symm_fst : ∀ p : E_U × E_Y, (Q.symm p).1 = p.1 := by
    intro ⟨u, y⟩
    have h := Q.apply_symm_apply (u, y)
    have h1 := hQ_fst (Q.symm (u, y)).1 (Q.symm (u, y)).2
    rw [Prod.mk.eta, h] at h1
    exact h1.symm
  have hP_map : (μ_X.prod μ_UF.snd).map P = μ_X.prod μ_UF.snd :=
    map_prod_eq_self_of_fiberwise_fst P hP_snd hP_pres
  have hP_symm_map : (μ_X.prod μ_UF.snd).map P.symm = μ_X.prod μ_UF.snd := by
    calc (μ_X.prod μ_UF.snd).map P.symm
        = ((μ_X.prod μ_UF.snd).map P).map P.symm := by rw [hP_map]
      _ = μ_X.prod μ_UF.snd := by
            rw [Measure.map_map P.symm.measurable P.measurable]
            simp
  have hQ_map : (μ_UF.fst.prod μ_Y).map Q = μ_UF.fst.prod μ_Y :=
    map_prod_eq_self_of_fiberwise_snd Q hQ_fst hQ_pres
  have hfwd' : (μ_UF.fst.prod μ_Y).map S' = μ_X.prod μ_UF.snd := by
    dsimp [S']
    rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
      ← Measure.map_map (P.symm.measurable.comp S.measurable) Q.measurable, hQ_map,
      ← Measure.map_map P.symm.measurable S.measurable, hS.map_forward, hP_symm_map]
  have hrev' : (μ_X.prod μ_UF.snd).map S'.symm = μ_UF.fst.prod μ_Y :=
    (map_forward_iff_map_reverse S' μ_X μ_Y μ_UF).mp hfwd'
  have hlike' : ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S' u) = μ_UF.condKernel u := by
    filter_upwards [hS.likelihood] with u hu
    have hS'2 : simSnd S' u = simSnd S u ∘ fun y ↦ (Q (u, y)).2 := by
      ext y
      simp only [simSnd_apply, Function.comp_apply, S', MeasurableEquiv.trans_apply, hP_symm_snd]
      have hQuy : Q (u, y) = (u, (Q (u, y)).2) := Prod.ext (hQ_fst u y) rfl
      rw [hQuy]
    have hm1 : Measurable (simSnd S u) :=
      (measurable_simSnd S).comp measurable_prodMk_left
    have hm2 : Measurable (fun y : E_Y ↦ (Q (u, y)).2) :=
      (measurable_snd.comp Q.measurable).comp measurable_prodMk_left
    rw [hS'2, ← Measure.map_map hm1 hm2, hQ_pres u, hu]
  have hpost' : ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S' x f) = posteriorKernel μ_UF f := by
    filter_upwards [hS.posterior] with f hf
    have hR'1 : (fun x ↦ revFst S' x f) = (fun x ↦ revFst S x f) ∘ fun x ↦ (P (x, f)).1 := by
      ext x
      simp only [revFst_apply, Function.comp_apply, S', symm_conj_measurePreserving,
        MeasurableEquiv.trans_apply, hQ_symm_fst]
      have hPxf : P (x, f) = ((P (x, f)).1, f) := Prod.ext rfl (hP_snd x f)
      rw [hPxf]
    have hm1 : Measurable (fun x : E_X ↦ revFst S x f) :=
      (measurable_revFst S).comp (measurable_id.prodMk measurable_const)
    have hm2 : Measurable (fun x : E_X ↦ (P (x, f)).1) :=
      (measurable_fst.comp P.measurable).comp (measurable_id.prodMk measurable_const)
    rw [hR'1, ← Measure.map_map hm1 hm2, hP_pres f, hf]
  exact
    { likelihood := hlike'
      posterior := hpost'
      map_forward := hfwd'
      map_reverse := hrev' }

end NonUniqueness

end Papers.arxiv_2509_03910
