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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2509_03910.ReversibleSimulator
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Variational Loss Formulation and Quantitative Wasserstein Approximation

This module formalizes Section 3.3 (Lemma 3.7 and Corollary 3.8, Eqs. (13)–(16))
of Brune, Carioni, van Leeuwen, and Veenstra (`arXiv:2509.03910v2`) under standard Lean axioms.

Given an invertible candidate map $S : E_U \times E_Y \simeq^m E_X \times E_F$ with inverse
$R = S^{-1}$, reference measures $\mu_X, \mu_Y$, and target joint measure $\mu_{U,F}$, Section 3.3
introduces four training losses $\mathcal{J}_1(S)$, $\mathcal{J}_2(R)$, $\mathcal{J}_3(S)$, and
$\mathcal{J}_4(R)$ comparing pushforward product laws under a discrepancy $\mathcal{M}$ on
probability measures, proves exact zero-loss characterizations of the Reversible Simulator
conditions, and establishes quantitative stability bounds when $\mathcal{M} = W_p$ ($1 \le p <
\infty$) on Euclidean $\ell^2$-product spaces and $S$ is bi-Lipschitz with constant $\alpha$.

## Main definitions

* `Papers.arxiv_2509_03910.likelihoodGraphMap` and
  `Papers.arxiv_2509_03910.posteriorGraphMap`: the partial graph lifts
  $(I_n, S_2)(u, y) = (u, S_2(u, y))$ and $(R_1, I_m)(x, f) = (R_1(x, f), f)$.
* `Papers.arxiv_2509_03910.lossJ1`, `Papers.arxiv_2509_03910.lossJ2`,
  `Papers.arxiv_2509_03910.lossJ3`, and `Papers.arxiv_2509_03910.lossJ4`: the four variational
  losses evaluated under a general measure discrepancy $\mathcal{M}$.
* `Papers.arxiv_2509_03910.toLpProdEquiv`: measurable equivalence `X × Y ≃ᵐ WithLp 2 (X × Y)`
  endowing a product space with the $\ell^2$-product metric `‖(a, b)‖₂ = √(‖a‖² + ‖b‖²)`.
* `Papers.arxiv_2509_03910.wassersteinLossJ1`, `Papers.arxiv_2509_03910.wassersteinLossJ2`,
  `Papers.arxiv_2509_03910.wassersteinLossJ3`, and `Papers.arxiv_2509_03910.wassersteinLossJ4`:
  the concrete $p$-Wasserstein losses ($W_p$) on $\ell^2$-product spaces.

## Main statements

* `Papers.arxiv_2509_03910.lossJ1_eq_zero_iff`, `Papers.arxiv_2509_03910.lossJ2_eq_zero_iff`,
  `Papers.arxiv_2509_03910.lossJ3_eq_zero_iff_lossJ4_eq_zero`,
  `Papers.arxiv_2509_03910.lossJ2_eq_zero_of_lossJ3_of_lossJ1`, and
  `Papers.arxiv_2509_03910.lossJ1_eq_zero_of_lossJ2_of_lossJ4`: the five variational zero-loss
  equivalences and implications (Lemma 3.7 i)–v)), plus
  `Papers.arxiv_2509_03910.isReversibleSimulator_iff_losses_eq_zero`.
* `Papers.arxiv_2509_03910.wassersteinLoss_variational_iff`: specialization of all five parts of
  Lemma 3.7 directly to $p$-Wasserstein distance `TauCeti.wassersteinEDist p`
  ($1 \le p < \infty$) with zero abstract callback binders.
* `Papers.arxiv_2509_03910.wassersteinLossJ4_le_of_lossJ3_le`,
  `Papers.arxiv_2509_03910.wassersteinLossJ3_le_of_lossJ4_le`,
  `Papers.arxiv_2509_03910.wassersteinLossJ2_le_of_add_le`, and
  `Papers.arxiv_2509_03910.wassersteinLossJ1_le_of_add_le`: quantitative
  bi-Lipschitz $p$-Wasserstein stability bounds with exact constants $\alpha$ and
  $\sqrt{1 + \alpha^2}$.

## Source correspondence

* Lemma 3.7 (lines 703–733): `lossJ1_eq_zero_iff`, `lossJ2_eq_zero_iff`,
  `lossJ3_eq_zero_iff_lossJ4_eq_zero`, `lossJ2_eq_zero_of_lossJ3_of_lossJ1`,
  `lossJ1_eq_zero_of_lossJ2_of_lossJ4`, `wassersteinLoss_variational_iff`.
* Corollary 3.8 (Eqs. (13)–(16),
  lines 736–782): `wassersteinLossJ4_le_of_lossJ3_le`, `wassersteinLossJ3_le_of_lossJ4_le`,
  `wassersteinLossJ2_le_of_add_le`, `wassersteinLossJ1_le_of_add_le`,
  `wassersteinLoss_approx_bounds`.

## Formalization Notes

* Minor notation shifts in Lemma 3.7 (lines 715–732 of
  `reversible_simulator.tex` in `arXiv:2509.03910v2`): the statement writes $\pi_\Y$ and $\pi_\X$
  for the reference measures $\mu_\Y$ and $\mu_\X$ introduced on line 704, and the proof writes
  $S(\y, \u)$, $S_2(\y, \u)$, and $\pi_{\F \times \X}$ with transposed argument order where the
  definition uses $S(\u, \y)$, $S_2(\u, \y)$, and $\mu_\X \otimes \mu_\F$. All mathematical claims
  i)–v) and quantitative bounds Eqs. (13)–(16) hold verbatim once stated with
  consistent reference measures $\mu_X, \mu_Y$ and argument order $(u, y)$ / $(x, f)$.
-/

public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_03910

section GeneralVariationalFormulation

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- The forward likelihood graph map $(I_n, S_2) : E_U \times E_Y \to E_U \times E_F$ sending
$(u, y)$ to $(u, S_2(u, y))$ (Section 3.3, line 712). -/
def likelihoodGraphMap (S : E_U × E_Y ≃ᵐ E_X × E_F) (p : E_U × E_Y) : E_U × E_F :=
  (p.1, simSnd S p.1 p.2)

/-- The reverse posterior graph map $(R_1, I_m) : E_X \times E_F \to E_U \times E_F$ sending
$(x, f)$ to $(R_1(x, f), f)$, where $R = S^{-1}$ (Section 3.3, line 712). -/
def posteriorGraphMap (S : E_U × E_Y ≃ᵐ E_X × E_F) (q : E_X × E_F) : E_U × E_F :=
  (revFst S q.1 q.2, q.2)

@[simp]
theorem likelihoodGraphMap_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (p : E_U × E_Y) :
    likelihoodGraphMap S p = (p.1, simSnd S p.1 p.2) := by
  rfl

@[simp]
theorem posteriorGraphMap_apply (S : E_U × E_Y ≃ᵐ E_X × E_F) (q : E_X × E_F) :
    posteriorGraphMap S q = (revFst S q.1 q.2, q.2) := by
  rfl

/-- Measurability of `likelihoodGraphMap S`. -/
theorem measurable_likelihoodGraphMap (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (likelihoodGraphMap S) :=
  measurable_fst.prodMk (measurable_simSnd S)

/-- Measurability of `posteriorGraphMap S`. -/
theorem measurable_posteriorGraphMap (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    Measurable (posteriorGraphMap S) :=
  (measurable_revFst S).prodMk measurable_snd

/-- Composing `posteriorGraphMap S` with $S$ recovers `likelihoodGraphMap S`, since
$R_1(S(u, y)) = (S^{-1}(S(u, y)))_1 = u$ (key algebraic step in the proofs of Lemma 3.7 iv) and
Corollary 3.8, Eq. (15)). -/
@[simp]
theorem posteriorGraphMap_comp_sim (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    posteriorGraphMap S ∘ S = likelihoodGraphMap S := by
  ext ⟨u, y⟩ <;> simp

/-- Composing `likelihoodGraphMap S` with $R = S^{-1}$ recovers `posteriorGraphMap S`, since
$S_2(S^{-1}(x, f)) = (S(S^{-1}(x, f)))_2 = f$ (key algebraic step in Lemma 3.7 v) and Corollary
3.8, Eq. (16)). -/
@[simp]
theorem likelihoodGraphMap_comp_symm (S : E_U × E_Y ≃ᵐ E_X × E_F) :
    likelihoodGraphMap S ∘ S.symm = posteriorGraphMap S := by
  ext ⟨x, f⟩ <;> simp

/-- First variational loss $\mathcal{J}_1(S) = \mathcal{M}((I_n, S_2)_\# (\mu_U \otimes \mu_Y),
\mu_{U,F})$ (Section 3.3, line 706). -/
noncomputable def lossJ1 {V : Type*} (M : Measure (E_U × E_F) → Measure (E_U × E_F) → V)
    (S : E_U × E_Y ≃ᵐ E_X × E_F) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : V :=
  M ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF

/-- Second variational loss $\mathcal{J}_2(R) = \mathcal{M}((R_1, I_m)_\# (\mu_X \otimes \mu_F),
\mu_{U,F})$ (Section 3.3, line 707). -/
noncomputable def lossJ2 {V : Type*} (M : Measure (E_U × E_F) → Measure (E_U × E_F) → V)
    (S : E_U × E_Y ≃ᵐ E_X × E_F) (μ_X : Measure E_X) (μ_UF : Measure (E_U × E_F)) : V :=
  M ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF

/-- Third variational loss $\mathcal{J}_3(S) = \mathcal{M}(S_\# (\mu_U \otimes \mu_Y),
\mu_X \otimes \mu_F)$ (Section 3.3, line 708). -/
noncomputable def lossJ3 {V : Type*} (M : Measure (E_X × E_F) → Measure (E_X × E_F) → V)
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : V :=
  M ((μ_UF.fst.prod μ_Y).map S) (μ_X.prod μ_UF.snd)

/-- Fourth variational loss $\mathcal{J}_4(R) = \mathcal{M}(R_\# (\mu_X \otimes \mu_F),
\mu_U \otimes \mu_Y)$ (Section 3.3, line 709). -/
noncomputable def lossJ4 {V : Type*} (M : Measure (E_U × E_Y) → Measure (E_U × E_Y) → V)
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : V :=
  M ((μ_X.prod μ_UF.snd).map S.symm) (μ_UF.fst.prod μ_Y)

/-- **Variational formulation, part i)**: if $\mathcal{M}$ separates the
pushforward measure and $\mu_{U,F}$, then $\mathcal{J}_1(S) = 0$ if and only if
$(S_2(u, \cdot))_\# \mu_Y = \mu_{F \mid U = u}$ for $\mu_U$-almost every $u$. -/
theorem lossJ1_eq_zero_iff
    [StandardBorelSpace E_F] [Nonempty E_F]
    {V : Type*} [Zero V]
    {M : Measure (E_U × E_F) → Measure (E_U × E_F) → V}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hM : M ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF = 0 ↔
      (μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S) = μ_UF) :
    lossJ1 M S μ_Y μ_UF = 0 ↔
      ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u := by
  rw [lossJ1, hM]
  exact ⟨ae_eq_condKernel_of_map_prod_eq (measurable_simSnd S),
    map_prod_eq_of_ae_eq_condKernel (measurable_simSnd S)⟩

/-- **Variational formulation, part ii)**: if $\mathcal{M}$ separates the
pushforward measure and $\mu_{U,F}$, then $\mathcal{J}_2(R) = 0$ if and only if
$(R_1(\cdot, f))_\# \mu_X = \mu_{U \mid F = f}$ for $\mu_F$-almost every $f$. -/
theorem lossJ2_eq_zero_iff
    [StandardBorelSpace E_U] [Nonempty E_U]
    {V : Type*} [Zero V]
    {M : Measure (E_U × E_F) → Measure (E_U × E_F) → V}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hM : M ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF = 0 ↔
      (μ_X.prod μ_UF.snd).map (posteriorGraphMap S) = μ_UF) :
    lossJ2 M S μ_X μ_UF = 0 ↔
      ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f := by
  rw [lossJ2, hM]
  exact ⟨ae_eq_posteriorKernel_of_map_prod_eq (measurable_revFst_swap S),
    map_prod_eq_of_ae_eq_posteriorKernel (measurable_revFst_swap S)⟩

/-- **Variational formulation, part iii)**: $\mathcal{J}_3(S) = 0$ if and only
if $\mathcal{J}_4(R) = 0$. -/
theorem lossJ3_eq_zero_iff_lossJ4_eq_zero
    {V₃ V₄ : Type*} [Zero V₃] [Zero V₄]
    {M₃ : Measure (E_X × E_F) → Measure (E_X × E_F) → V₃}
    {M₄ : Measure (E_U × E_Y) → Measure (E_U × E_Y) → V₄}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F))
    (hM₃ : M₃ ((μ_UF.fst.prod μ_Y).map S) (μ_X.prod μ_UF.snd) = 0 ↔
      (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd)
    (hM₄ : M₄ ((μ_X.prod μ_UF.snd).map S.symm) (μ_UF.fst.prod μ_Y) = 0 ↔
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y) :
    lossJ3 M₃ S μ_X μ_Y μ_UF = 0 ↔ lossJ4 M₄ S μ_X μ_Y μ_UF = 0 := by
  rw [lossJ3, lossJ4, hM₃, hM₄]
  exact map_forward_iff_map_reverse S μ_X μ_Y μ_UF

/-- **Variational formulation, part iv)**: $\mathcal{J}_3(S) = 0$ and
$\mathcal{J}_1(S) = 0$ together imply $\mathcal{J}_2(R) = 0$. -/
theorem lossJ2_eq_zero_of_lossJ3_of_lossJ1
    {V₁₂ V₃ : Type*} [Zero V₁₂] [Zero V₃]
    {M₁₂ : Measure (E_U × E_F) → Measure (E_U × E_F) → V₁₂}
    {M₃ : Measure (E_X × E_F) → Measure (E_X × E_F) → V₃}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F))
    (hM₁ : M₁₂ ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF = 0 ↔
      (μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S) = μ_UF)
    (hM₂ : M₁₂ ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF = 0 ↔
      (μ_X.prod μ_UF.snd).map (posteriorGraphMap S) = μ_UF)
    (hM₃ : M₃ ((μ_UF.fst.prod μ_Y).map S) (μ_X.prod μ_UF.snd) = 0 ↔
      (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd)
    (hJ₃ : lossJ3 M₃ S μ_X μ_Y μ_UF = 0)
    (hJ₁ : lossJ1 M₁₂ S μ_Y μ_UF = 0) :
    lossJ2 M₁₂ S μ_X μ_UF = 0 := by
  rw [lossJ3, hM₃] at hJ₃
  rw [lossJ1, hM₁] at hJ₁
  rw [lossJ2, hM₂, ← hJ₃, Measure.map_map (measurable_posteriorGraphMap S) S.measurable,
    posteriorGraphMap_comp_sim, hJ₁]

/-- **Variational formulation, part v)**: $\mathcal{J}_2(R) = 0$ and
$\mathcal{J}_4(R) = 0$ together imply $\mathcal{J}_1(S) = 0$. -/
theorem lossJ1_eq_zero_of_lossJ2_of_lossJ4
    {V₁₂ V₄ : Type*} [Zero V₁₂] [Zero V₄]
    {M₁₂ : Measure (E_U × E_F) → Measure (E_U × E_F) → V₁₂}
    {M₄ : Measure (E_U × E_Y) → Measure (E_U × E_Y) → V₄}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F))
    (hM₁ : M₁₂ ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF = 0 ↔
      (μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S) = μ_UF)
    (hM₂ : M₁₂ ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF = 0 ↔
      (μ_X.prod μ_UF.snd).map (posteriorGraphMap S) = μ_UF)
    (hM₄ : M₄ ((μ_X.prod μ_UF.snd).map S.symm) (μ_UF.fst.prod μ_Y) = 0 ↔
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y)
    (hJ₂ : lossJ2 M₁₂ S μ_X μ_UF = 0)
    (hJ₄ : lossJ4 M₄ S μ_X μ_Y μ_UF = 0) :
    lossJ1 M₁₂ S μ_Y μ_UF = 0 := by
  rw [lossJ4, hM₄] at hJ₄
  rw [lossJ2, hM₂] at hJ₂
  rw [lossJ1, hM₁, ← hJ₄, Measure.map_map (measurable_likelihoodGraphMap S) S.symm.measurable,
    likelihoodGraphMap_comp_symm, hJ₂]

/-- Complete variational characterization of `IsReversibleSimulator`: $S$ is a Reversible Simulator
if and only if all four losses $\mathcal{J}_1(S), \mathcal{J}_2(R), \mathcal{J}_3(S),
\mathcal{J}_4(R)$ vanish, and equivalently if and only if $\mathcal{J}_1(S) = 0$ and
$\mathcal{J}_3(S) = 0$. -/
theorem isReversibleSimulator_iff_losses_eq_zero
    [StandardBorelSpace E_U] [Nonempty E_U] [StandardBorelSpace E_F] [Nonempty E_F]
    {V₁₂ V₃ V₄ : Type*} [Zero V₁₂] [Zero V₃] [Zero V₄]
    {M₁₂ : Measure (E_U × E_F) → Measure (E_U × E_F) → V₁₂}
    {M₃ : Measure (E_X × E_F) → Measure (E_X × E_F) → V₃}
    {M₄ : Measure (E_U × E_Y) → Measure (E_U × E_Y) → V₄}
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hM₁ : M₁₂ ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF = 0 ↔
      (μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S) = μ_UF)
    (hM₂ : M₁₂ ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF = 0 ↔
      (μ_X.prod μ_UF.snd).map (posteriorGraphMap S) = μ_UF)
    (hM₃ : M₃ ((μ_UF.fst.prod μ_Y).map S) (μ_X.prod μ_UF.snd) = 0 ↔
      (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd)
    (hM₄ : M₄ ((μ_X.prod μ_UF.snd).map S.symm) (μ_UF.fst.prod μ_Y) = 0 ↔
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y) :
    IsReversibleSimulator S μ_X μ_Y μ_UF ↔
      lossJ1 M₁₂ S μ_Y μ_UF = 0 ∧ lossJ2 M₁₂ S μ_X μ_UF = 0 ∧
      lossJ3 M₃ S μ_X μ_Y μ_UF = 0 ∧ lossJ4 M₄ S μ_X μ_Y μ_UF = 0 := by
  constructor
  · intro hS
    refine ⟨(lossJ1_eq_zero_iff S hM₁).mpr hS.likelihood,
      (lossJ2_eq_zero_iff S hM₂).mpr hS.posterior,
      by rw [lossJ3, hM₃]; exact hS.map_forward,
      by rw [lossJ4, hM₄]; exact hS.map_reverse⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact
      { likelihood := (lossJ1_eq_zero_iff S hM₁).mp h1
        posterior := (lossJ2_eq_zero_iff S hM₂).mp h2
        map_forward := by rwa [lossJ3, hM₃] at h3
        map_reverse := by rwa [lossJ4, hM₄] at h4 }

end GeneralVariationalFormulation

section WassersteinApproximation

/-- Measurable equivalence identifying a product measurable space `X × Y` with its $\ell^2$-product
metric wrapper `WithLp 2 (X × Y)` (`‖(a, b)‖₂ = √(‖a‖² + ‖b‖²)`). -/
def toLpProdEquiv (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    X × Y ≃ᵐ WithLp 2 (X × Y) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := WithLp.measurable_toLp 2 (X × Y)
  measurable_invFun := WithLp.measurable_ofLp 2 (X × Y)

@[simp]
theorem toLpProdEquiv_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (z : X × Y) :
    toLpProdEquiv X Y z = WithLp.toLp 2 z := by
  rfl

@[simp]
theorem toLpProdEquiv_symm_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w : WithLp 2 (X × Y)) :
    (toLpProdEquiv X Y).symm w = WithLp.ofLp w := by
  rfl

/-- Pushforward of a measure on `X × Y` to the $\ell^2$-product space `WithLp 2 (X × Y)`. -/
noncomputable def toLpProdMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) : Measure (WithLp 2 (X × Y)) :=
  μ.map (toLpProdEquiv X Y)

@[simp]
theorem toLpProdMeasure_inj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure (X × Y)} :
    toLpProdMeasure μ = toLpProdMeasure ν ↔ μ = ν := by
  constructor
  · intro h
    have h' := congrArg (fun ρ : Measure (WithLp 2 (X × Y)) ↦ ρ.map (toLpProdEquiv X Y).symm) h
    simpa [toLpProdMeasure, Measure.map_map (toLpProdEquiv X Y).symm.measurable
      (toLpProdEquiv X Y).measurable] using h'
  · rintro rfl
    rfl

instance instIsFiniteMeasure_toLpProdMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (toLpProdMeasure μ) := by
  dsimp [toLpProdMeasure]
  infer_instance

instance instIsProbabilityMeasure_toLpProdMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (toLpProdMeasure μ) :=
  (Measure.isProbabilityMeasure_map_iff (toLpProdEquiv X Y).measurable.aemeasurable).mpr
    inferInstance

/-- Conjugation of a map $F : X_1 \times Y_1 \to X_2 \times Y_2$ to act between the $\ell^2$-product
spaces `WithLp 2 (X₁ × Y₁) → WithLp 2 (X₂ × Y₂)`. -/
def onLpProd {X₁ Y₁ X₂ Y₂ : Type*} (F : X₁ × Y₁ → X₂ × Y₂) :
    WithLp 2 (X₁ × Y₁) → WithLp 2 (X₂ × Y₂) :=
  WithLp.toLp 2 ∘ F ∘ WithLp.ofLp

@[simp]
theorem onLpProd_apply {X₁ Y₁ X₂ Y₂ : Type*} (F : X₁ × Y₁ → X₂ × Y₂) (w : WithLp 2 (X₁ × Y₁)) :
    onLpProd F w = WithLp.toLp 2 (F (WithLp.ofLp w)) := by
  rfl

theorem measurable_onLpProd {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    {F : X₁ × Y₁ → X₂ × Y₂} (hF : Measurable F) :
    Measurable (onLpProd F) :=
  (WithLp.measurable_toLp 2 (X₂ × Y₂)).comp (hF.comp (WithLp.measurable_ofLp 2 (X₁ × Y₁)))

theorem map_onLpProd_toLpProdMeasure {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    {F : X₁ × Y₁ → X₂ × Y₂} (hF : Measurable F) (μ : Measure (X₁ × Y₁)) :
    (toLpProdMeasure μ).map (onLpProd F) = toLpProdMeasure (μ.map F) := by
  dsimp only [toLpProdMeasure]
  rw [Measure.map_map (measurable_onLpProd hF) (toLpProdEquiv X₁ Y₁).measurable,
    Measure.map_map (toLpProdEquiv X₂ Y₂).measurable hF]
  rfl

/-- Concrete $p$-Wasserstein first loss $\mathcal{J}_1(S) = W_p((I_n, S_2)_\#(\mu_U \otimes \mu_Y),
\mu_{U,F})$ on `WithLp 2 (E_U × E_F)` (Section 3.3, lines 706 & 736). -/
noncomputable def wassersteinLossJ1
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoEMetricSpace E_U] [PseudoEMetricSpace E_F]
    (p : ℝ≥0∞) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (X := WithLp 2 (E_U × E_F)) p
    (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)))
    (toLpProdMeasure μ_UF)

/-- Concrete $p$-Wasserstein second loss $\mathcal{J}_2(R) = W_p((R_1, I_m)_\#(\mu_X \otimes \mu_F),
\mu_{U,F})$ on `WithLp 2 (E_U × E_F)` (Section 3.3, lines 707 & 736). -/
noncomputable def wassersteinLossJ2
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoEMetricSpace E_U] [PseudoEMetricSpace E_F]
    (p : ℝ≥0∞) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_UF : Measure (E_U × E_F)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (X := WithLp 2 (E_U × E_F)) p
    (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)))
    (toLpProdMeasure μ_UF)

/-- Concrete $p$-Wasserstein third loss $\mathcal{J}_3(S) = W_p(S_\#(\mu_U \otimes \mu_Y),
\mu_X \otimes \mu_F)$ on `WithLp 2 (E_X × E_F)` (Section 3.3, lines 708 & 736). -/
noncomputable def wassersteinLossJ3
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoEMetricSpace E_X] [PseudoEMetricSpace E_F]
    (p : ℝ≥0∞) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (X := WithLp 2 (E_X × E_F)) p
    (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S))
    (toLpProdMeasure (μ_X.prod μ_UF.snd))

/-- Concrete $p$-Wasserstein fourth loss $\mathcal{J}_4(R) = W_p(R_\#(\mu_X \otimes \mu_F),
\mu_U \otimes \mu_Y)$ on `WithLp 2 (E_U × E_Y)` (Section 3.3, lines 709 & 736). -/
noncomputable def wassersteinLossJ4
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoEMetricSpace E_U] [PseudoEMetricSpace E_Y]
    (p : ℝ≥0∞) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    (μ_X : Measure E_X) (μ_Y : Measure E_Y) (μ_UF : Measure (E_U × E_F)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (X := WithLp 2 (E_U × E_Y)) p
    (toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm))
    (toLpProdMeasure (μ_UF.fst.prod μ_Y))

/-- **Concrete $p$-Wasserstein Variational Lemma** (Lemma 3.7 for $\mathcal{M} = W_p$,
$1 \le p < \infty$): all five statements i)–v) of the Variational Lemma hold unconditionally for
the $p$-Wasserstein losses on Polish metric spaces without any callback hypotheses. -/
theorem wassersteinLoss_variational_iff
    {E_X E_Y E_U E_F : Type*}
    [MetricSpace E_X] [MeasurableSpace E_X] [BorelSpace E_X] [PolishSpace E_X]
    [MetricSpace E_Y] [MeasurableSpace E_Y] [BorelSpace E_Y] [PolishSpace E_Y]
    [MetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [PolishSpace E_U] [Nonempty E_U]
    [MetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [PolishSpace E_F] [Nonempty E_F]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF] :
    (wassersteinLossJ1 p S μ_Y μ_UF = 0 ↔
      ∀ᵐ u ∂μ_UF.fst, μ_Y.map (simSnd S u) = μ_UF.condKernel u) ∧
    (wassersteinLossJ2 p S μ_X μ_UF = 0 ↔
      ∀ᵐ f ∂μ_UF.snd, μ_X.map (fun x ↦ revFst S x f) = posteriorKernel μ_UF f) ∧
    (wassersteinLossJ3 p S μ_X μ_Y μ_UF = 0 ↔ wassersteinLossJ4 p S μ_X μ_Y μ_UF = 0) ∧
    (wassersteinLossJ3 p S μ_X μ_Y μ_UF = 0 ∧ wassersteinLossJ1 p S μ_Y μ_UF = 0 →
      wassersteinLossJ2 p S μ_X μ_UF = 0) ∧
    (wassersteinLossJ2 p S μ_X μ_UF = 0 ∧ wassersteinLossJ4 p S μ_X μ_Y μ_UF = 0 →
      wassersteinLossJ1 p S μ_Y μ_UF = 0) := by
  have : PolishSpace (WithLp 2 (E_U × E_F)) :=
    (WithLp.homeomorphProd 2 E_U E_F).isClosedEmbedding.polishSpace
  have : PolishSpace (WithLp 2 (E_X × E_F)) :=
    (WithLp.homeomorphProd 2 E_X E_F).isClosedEmbedding.polishSpace
  have : PolishSpace (WithLp 2 (E_U × E_Y)) :=
    (WithLp.homeomorphProd 2 E_U E_Y).isClosedEmbedding.polishSpace
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
  let M_UF : Measure (E_U × E_F) → Measure (E_U × E_F) → ℝ≥0∞ :=
    fun μ ν ↦ TauCeti.wassersteinEDist p (toLpProdMeasure μ) (toLpProdMeasure ν)
  let M_XF : Measure (E_X × E_F) → Measure (E_X × E_F) → ℝ≥0∞ :=
    fun μ ν ↦ TauCeti.wassersteinEDist p (toLpProdMeasure μ) (toLpProdMeasure ν)
  let M_UY : Measure (E_U × E_Y) → Measure (E_U × E_Y) → ℝ≥0∞ :=
    fun μ ν ↦ TauCeti.wassersteinEDist p (toLpProdMeasure μ) (toLpProdMeasure ν)
  have hM₁ : M_UF ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) μ_UF = 0 ↔
      (μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S) = μ_UF := by
    have : IsFiniteMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) := inferInstance
    dsimp [M_UF]
    rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hp_top, toLpProdMeasure_inj]
  have hM₂ : M_UF ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) μ_UF = 0 ↔
      (μ_X.prod μ_UF.snd).map (posteriorGraphMap S) = μ_UF := by
    have : IsFiniteMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) := inferInstance
    dsimp [M_UF]
    rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hp_top, toLpProdMeasure_inj]
  have hM₃ : M_XF ((μ_UF.fst.prod μ_Y).map S) (μ_X.prod μ_UF.snd) = 0 ↔
      (μ_UF.fst.prod μ_Y).map S = μ_X.prod μ_UF.snd := by
    have : IsFiniteMeasure ((μ_UF.fst.prod μ_Y).map S) := inferInstance
    dsimp [M_XF]
    rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hp_top, toLpProdMeasure_inj]
  have hM₄ : M_UY ((μ_X.prod μ_UF.snd).map S.symm) (μ_UF.fst.prod μ_Y) = 0 ↔
      (μ_X.prod μ_UF.snd).map S.symm = μ_UF.fst.prod μ_Y := by
    have : IsFiniteMeasure ((μ_X.prod μ_UF.snd).map S.symm) := inferInstance
    dsimp [M_UY]
    rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hp_top, toLpProdMeasure_inj]
  refine ⟨lossJ1_eq_zero_iff S hM₁, lossJ2_eq_zero_iff S hM₂,
    lossJ3_eq_zero_iff_lossJ4_eq_zero S μ_X μ_Y μ_UF hM₃ hM₄, ?_, ?_⟩
  · rintro ⟨h3, h1⟩
    exact lossJ2_eq_zero_of_lossJ3_of_lossJ1 S μ_X μ_Y μ_UF hM₁ hM₂ hM₃ h3 h1
  · rintro ⟨h2, h4⟩
    exact lossJ1_eq_zero_of_lossJ2_of_lossJ4 S μ_X μ_Y μ_UF hM₁ hM₂ hM₄ h2 h4

/-- Exact $\ell^2$-product Lipschitz bound for a right-identity graph lift
$(x, f) \mapsto (g(x, f), f)$: if $g$ is $\alpha$-Lipschitz from `WithLp 2 (X × F)` to `U`, then
$(g, I_F)$ is $\sqrt{1 + \alpha^2}$-Lipschitz from `WithLp 2 (X × F)` to `WithLp 2 (U × F)`
(Section 3.3, lines 768–772). -/
theorem lipschitzWith_onLpProd_posteriorGraphMap
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoMetricSpace E_X] [PseudoMetricSpace E_Y] [PseudoMetricSpace E_U] [PseudoMetricSpace E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F) {α : ℝ≥0}
    (hLipR : LipschitzWith α (onLpProd S.symm)) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2)))
      (onLpProd (posteriorGraphMap S)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  have hR_dist : dist (onLpProd S.symm z) (onLpProd S.symm w) ≤ (α : ℝ) * dist z w :=
    hLipR.dist_le_mul z w
  have hR1_le : dist (revFst S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (revFst S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ≤ (α : ℝ) * dist z w := by
    have hfst_le : dist (onLpProd S.symm z).fst (onLpProd S.symm w).fst ≤
        dist (onLpProd S.symm z) (onLpProd S.symm w) := by
      rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
        ← Real.sqrt_eq_rpow]
      calc dist (onLpProd S.symm z).fst (onLpProd S.symm w).fst
          = Real.sqrt (dist (onLpProd S.symm z).fst (onLpProd S.symm w).fst ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (dist (onLpProd S.symm z).fst (onLpProd S.symm w).fst ^ 2 +
              dist (onLpProd S.symm z).snd (onLpProd S.symm w).snd ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    calc dist (revFst S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
          (revFst S (WithLp.ofLp w).1 (WithLp.ofLp w).2)
        = dist (onLpProd S.symm z).fst (onLpProd S.symm w).fst := by
            rw [revFst_apply, revFst_apply]
            rfl
      _ ≤ dist (onLpProd S.symm z) (onLpProd S.symm w) := hfst_le
      _ ≤ (α : ℝ) * dist z w := hR_dist
  have hf_le : dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ≤ dist z w := by
    rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    calc dist (WithLp.ofLp z).2 (WithLp.ofLp w).2
        = Real.sqrt (dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ^ 2 +
            dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hlhs_sq : dist (onLpProd (posteriorGraphMap S) z) (onLpProd (posteriorGraphMap S) w) =
      Real.sqrt (dist (revFst S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
          (revFst S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ^ 2 +
        dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ^ 2) := by
    rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    rfl
  rw [hlhs_sq]
  have hrhs_eq : (Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2)) : ℝ) * dist z w =
      Real.sqrt ((1 + (α : ℝ) ^ 2) * dist z w ^ 2) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq dist_nonneg]
  rw [hrhs_eq]
  refine Real.sqrt_le_sqrt ?_
  have h1 : dist (revFst S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (revFst S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ^ 2 ≤ ((α : ℝ) * dist z w) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hR1_le 2
  have h2 : dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ^ 2 ≤ dist z w ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hf_le 2
  linarith [show ((α : ℝ) * dist z w) ^ 2 = (α : ℝ) ^ 2 * dist z w ^ 2 by ring]

/-- Exact $\ell^2$-product Lipschitz bound for the forward likelihood graph lift
$(u, y) \mapsto (u, S_2(u, y))$: if $S$ is $\alpha$-Lipschitz on $\ell^2$-products, then
$(I_n, S_2)$ is $\sqrt{1 + \alpha^2}$-Lipschitz. -/
theorem lipschitzWith_onLpProd_likelihoodGraphMap
    {E_X E_Y E_U E_F : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]
    [PseudoMetricSpace E_X] [PseudoMetricSpace E_Y] [PseudoMetricSpace E_U] [PseudoMetricSpace E_F]
    (S : E_U × E_Y ≃ᵐ E_X × E_F) {α : ℝ≥0}
    (hLipS : LipschitzWith α (onLpProd S)) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2)))
      (onLpProd (likelihoodGraphMap S)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  have hS_dist : dist (onLpProd S z) (onLpProd S w) ≤ (α : ℝ) * dist z w :=
    hLipS.dist_le_mul z w
  have hS2_le : dist (simSnd S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (simSnd S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ≤ (α : ℝ) * dist z w := by
    have hsnd_le : dist (onLpProd S z).snd (onLpProd S w).snd ≤
        dist (onLpProd S z) (onLpProd S w) := by
      rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
        ← Real.sqrt_eq_rpow]
      calc dist (onLpProd S z).snd (onLpProd S w).snd
          = Real.sqrt (dist (onLpProd S z).snd (onLpProd S w).snd ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (dist (onLpProd S z).fst (onLpProd S w).fst ^ 2 +
              dist (onLpProd S z).snd (onLpProd S w).snd ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    calc dist (simSnd S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
          (simSnd S (WithLp.ofLp w).1 (WithLp.ofLp w).2)
        = dist (onLpProd S z).snd (onLpProd S w).snd := by
            rw [simSnd_apply, simSnd_apply]
            rfl
      _ ≤ dist (onLpProd S z) (onLpProd S w) := hsnd_le
      _ ≤ (α : ℝ) * dist z w := hS_dist
  have hu_le : dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ≤ dist z w := by
    rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    calc dist (WithLp.ofLp z).1 (WithLp.ofLp w).1
        = Real.sqrt (dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ^ 2 +
            dist (WithLp.ofLp z).2 (WithLp.ofLp w).2 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hlhs_sq : dist (onLpProd (likelihoodGraphMap S) z) (onLpProd (likelihoodGraphMap S) w) =
      Real.sqrt (dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ^ 2 +
        dist (simSnd S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
          (simSnd S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ^ 2) := by
    rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    rfl
  rw [hlhs_sq]
  have hrhs_eq : (Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2)) : ℝ) * dist z w =
      Real.sqrt ((1 + (α : ℝ) ^ 2) * dist z w ^ 2) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq dist_nonneg]
  rw [hrhs_eq]
  refine Real.sqrt_le_sqrt ?_
  have h1 : dist (WithLp.ofLp z).1 (WithLp.ofLp w).1 ^ 2 ≤ dist z w ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hu_le 2
  have h2 : dist (simSnd S (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (simSnd S (WithLp.ofLp w).1 (WithLp.ofLp w).2) ^ 2 ≤ ((α : ℝ) * dist z w) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hS2_le 2
  linarith [show ((α : ℝ) * dist z w) ^ 2 = (α : ℝ) ^ 2 * dist z w ^ 2 by ring]

/-- **Quantitative Wasserstein Approximation, bound 1** (Eq. (13), lines 738–740):
if $R = S^{-1}$ is $\alpha$-Lipschitz on $\ell^2$-products, then
$\mathcal{J}_4(R) \le \alpha \, \mathcal{J}_3(S)$, so $\mathcal{J}_3(S) \le \varepsilon$ implies
$\mathcal{J}_4(R) \le \alpha \varepsilon$. -/
theorem wassersteinLossJ4_le_of_lossJ3_le
    {E_X E_Y E_U E_F : Type*}
    [PseudoMetricSpace E_X] [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [PseudoMetricSpace E_Y] [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    [PseudoMetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [SecondCountableTopology E_U]
    [PseudoMetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [SecondCountableTopology E_F]
    {p : ℝ≥0∞} (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF]
    {α : ℝ≥0} (hLipR : LipschitzWith α (onLpProd S.symm))
    {ε : ℝ≥0∞} (hε : wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ ε) :
    wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ (α : ℝ≥0∞) * ε := by
  have hdUY : Measurable fun w : WithLp 2 (E_U × E_Y) × WithLp 2 (E_U × E_Y) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have hdXF : Measurable fun w : WithLp 2 (E_X × E_F) × WithLp 2 (E_X × E_F) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have h1 : toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm) =
      (toLpProdMeasure (μ_X.prod μ_UF.snd)).map (onLpProd S.symm) :=
    (map_onLpProd_toLpProdMeasure S.symm.measurable (μ_X.prod μ_UF.snd)).symm
  have h2 : toLpProdMeasure (μ_UF.fst.prod μ_Y) =
      (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)).map (onLpProd S.symm) := by
    rw [map_onLpProd_toLpProdMeasure S.symm.measurable ((μ_UF.fst.prod μ_Y).map S),
      Measure.map_map S.symm.measurable S.measurable]
    simp
  have : IsProbabilityMeasure ((μ_UF.fst.prod μ_Y).map S) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable.aemeasurable).mpr inferInstance
  calc wassersteinLossJ4 p S μ_X μ_Y μ_UF
      = TauCeti.wassersteinEDist p
          ((toLpProdMeasure (μ_X.prod μ_UF.snd)).map (onLpProd S.symm))
          ((toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)).map (onLpProd S.symm)) := by
            rw [wassersteinLossJ4, h1, h2]
    _ ≤ (α : ℝ≥0∞) * TauCeti.wassersteinEDist p
          (toLpProdMeasure (μ_X.prod μ_UF.snd))
          (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)) :=
          TauCeti.wassersteinEDist_map_le_mul hdUY (measurable_onLpProd S.symm.measurable) hLipR _ _
    _ = (α : ℝ≥0∞) * wassersteinLossJ3 p S μ_X μ_Y μ_UF := by
          rw [TauCeti.wassersteinEDist_comm hdXF, wassersteinLossJ3]
    _ ≤ (α : ℝ≥0∞) * ε := mul_le_mul_right hε _

/-- **Quantitative Wasserstein Approximation, bound 2** (Eq. (14), lines 741–743):
if $S$ is $\alpha$-Lipschitz on $\ell^2$-products, then
$\mathcal{J}_3(S) \le \alpha \, \mathcal{J}_4(R)$, so $\mathcal{J}_4(R) \le \varepsilon$ implies
$\mathcal{J}_3(S) \le \alpha \varepsilon$. -/
theorem wassersteinLossJ3_le_of_lossJ4_le
    {E_X E_Y E_U E_F : Type*}
    [PseudoMetricSpace E_X] [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [PseudoMetricSpace E_Y] [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    [PseudoMetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [SecondCountableTopology E_U]
    [PseudoMetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [SecondCountableTopology E_F]
    {p : ℝ≥0∞} (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF]
    {α : ℝ≥0} (hLipS : LipschitzWith α (onLpProd S))
    {ε : ℝ≥0∞} (hε : wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ ε) :
    wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ (α : ℝ≥0∞) * ε := by
  have hdUY : Measurable fun w : WithLp 2 (E_U × E_Y) × WithLp 2 (E_U × E_Y) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have hdXF : Measurable fun w : WithLp 2 (E_X × E_F) × WithLp 2 (E_X × E_F) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have h1 : toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S) =
      (toLpProdMeasure (μ_UF.fst.prod μ_Y)).map (onLpProd S) :=
    (map_onLpProd_toLpProdMeasure S.measurable (μ_UF.fst.prod μ_Y)).symm
  have h2 : toLpProdMeasure (μ_X.prod μ_UF.snd) =
      (toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)).map (onLpProd S) := by
    rw [map_onLpProd_toLpProdMeasure S.measurable ((μ_X.prod μ_UF.snd).map S.symm),
      Measure.map_map S.measurable S.symm.measurable]
    simp
  have : IsProbabilityMeasure ((μ_X.prod μ_UF.snd).map S.symm) :=
    (Measure.isProbabilityMeasure_map_iff S.symm.measurable.aemeasurable).mpr inferInstance
  calc wassersteinLossJ3 p S μ_X μ_Y μ_UF
      = TauCeti.wassersteinEDist p
          ((toLpProdMeasure (μ_UF.fst.prod μ_Y)).map (onLpProd S))
          ((toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)).map (onLpProd S)) := by
            rw [wassersteinLossJ3, h1, h2]
    _ ≤ (α : ℝ≥0∞) * TauCeti.wassersteinEDist p
          (toLpProdMeasure (μ_UF.fst.prod μ_Y))
          (toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)) :=
          TauCeti.wassersteinEDist_map_le_mul hdXF (measurable_onLpProd S.measurable) hLipS _ _
    _ = (α : ℝ≥0∞) * wassersteinLossJ4 p S μ_X μ_Y μ_UF := by
          rw [TauCeti.wassersteinEDist_comm hdUY, wassersteinLossJ4]
    _ ≤ (α : ℝ≥0∞) * ε := mul_le_mul_right hε _

/-- **Quantitative Wasserstein Approximation, bound 3** (Eq. (15), lines 745–747 &
767–780): for $1 \le p$, if $R = S^{-1}$ is $\alpha$-Lipschitz on $\ell^2$-products, then
$$\mathcal{J}_2(R) \le \sqrt{1 + \alpha^2}\,\mathcal{J}_3(S) + \mathcal{J}_1(S),$$
and therefore $\mathcal{J}_1(S) + \mathcal{J}_3(S) \le \varepsilon$ implies
$\mathcal{J}_2(R) \le \sqrt{1 + \alpha^2}\,\varepsilon$. -/
theorem wassersteinLossJ2_le_of_add_le
    {E_X E_Y E_U E_F : Type*}
    [PseudoMetricSpace E_X] [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [PseudoMetricSpace E_Y] [MeasurableSpace E_Y]
    [MetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [PolishSpace E_U]
    [MetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [PolishSpace E_F]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF]
    {α : ℝ≥0} (hLipR : LipschitzWith α (onLpProd S.symm))
    {ε : ℝ≥0∞} (hε : wassersteinLossJ1 p S μ_Y μ_UF + wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ ε) :
    wassersteinLossJ2 p S μ_X μ_UF ≤
      ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε := by
  have : PolishSpace (WithLp 2 (E_U × E_F)) :=
    (WithLp.homeomorphProd 2 E_U E_F).isClosedEmbedding.polishSpace
  have hdUF : Measurable fun w : WithLp 2 (E_U × E_F) × WithLp 2 (E_U × E_F) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have hdXF : Measurable fun w : WithLp 2 (E_X × E_F) × WithLp 2 (E_X × E_F) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2))
  have hLipPost : LipschitzWith K (onLpProd (posteriorGraphMap S)) :=
    lipschitzWith_onLpProd_posteriorGraphMap S hLipR
  have hmid : (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)).map
      (onLpProd (posteriorGraphMap S)) =
      toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) := by
    rw [map_onLpProd_toLpProdMeasure (measurable_posteriorGraphMap S)
        ((μ_UF.fst.prod μ_Y).map S),
      Measure.map_map (measurable_posteriorGraphMap S) S.measurable, posteriorGraphMap_comp_sim]
  have hleft : toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) =
      (toLpProdMeasure (μ_X.prod μ_UF.snd)).map (onLpProd (posteriorGraphMap S)) :=
    (map_onLpProd_toLpProdMeasure (measurable_posteriorGraphMap S) (μ_X.prod μ_UF.snd)).symm
  have : IsProbabilityMeasure ((μ_UF.fst.prod μ_Y).map S) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_likelihoodGraphMap S).aemeasurable).mpr
      inferInstance
  have htri := TauCeti.wassersteinEDist_triangle hdUF hp1
    (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)))
    (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)))
    (toLpProdMeasure μ_UF)
  have hpush : TauCeti.wassersteinEDist p
      (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)))
      (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S))) ≤
      (K : ℝ≥0∞) * wassersteinLossJ3 p S μ_X μ_Y μ_UF := by
    rw [hleft, ← hmid]
    calc TauCeti.wassersteinEDist p
          ((toLpProdMeasure (μ_X.prod μ_UF.snd)).map (onLpProd (posteriorGraphMap S)))
          ((toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)).map (onLpProd (posteriorGraphMap S)))
        ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist p
            (toLpProdMeasure (μ_X.prod μ_UF.snd))
            (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map S)) :=
          TauCeti.wassersteinEDist_map_le_mul hdUF
            (measurable_onLpProd (measurable_posteriorGraphMap S)) hLipPost _ _
      _ = (K : ℝ≥0∞) * wassersteinLossJ3 p S μ_X μ_Y μ_UF := by
          rw [TauCeti.wassersteinEDist_comm hdXF, wassersteinLossJ3]
  have h1leK : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by
    have h1r : (1 : ℝ) ≤ Real.sqrt (1 + (α : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (α : ℝ)])
    have h1nn : (1 : ℝ≥0) ≤ K :=
      (Real.le_toNNReal_iff_coe_le (Real.sqrt_nonneg _)).mpr h1r
    exact_mod_cast h1nn
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) := rfl
  calc wassersteinLossJ2 p S μ_X μ_UF
      ≤ TauCeti.wassersteinEDist p
          (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)))
          (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S))) +
        wassersteinLossJ1 p S μ_Y μ_UF := htri
    _ ≤ (K : ℝ≥0∞) * wassersteinLossJ3 p S μ_X μ_Y μ_UF +
          1 * wassersteinLossJ1 p S μ_Y μ_UF := by
          rw [one_mul]
          exact add_le_add_left hpush _
    _ ≤ (K : ℝ≥0∞) * wassersteinLossJ3 p S μ_X μ_Y μ_UF +
          (K : ℝ≥0∞) * wassersteinLossJ1 p S μ_Y μ_UF :=
          add_le_add_right (mul_le_mul_left h1leK _) _
    _ = (K : ℝ≥0∞) * (wassersteinLossJ1 p S μ_Y μ_UF + wassersteinLossJ3 p S μ_X μ_Y μ_UF) := by
          rw [add_comm, mul_add]
    _ ≤ (K : ℝ≥0∞) * ε := mul_le_mul_right hε _
    _ = ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε := by rw [hK_eq]

/-- **Quantitative Wasserstein Approximation, bound 4** (Eq. (16), lines 749–751):
for $1 \le p$, if $S$ is $\alpha$-Lipschitz on $\ell^2$-products, then
$$\mathcal{J}_1(S) \le \sqrt{1 + \alpha^2}\,\mathcal{J}_4(R) + \mathcal{J}_2(R),$$
and therefore $\mathcal{J}_2(R) + \mathcal{J}_4(R) \le \varepsilon$ implies
$\mathcal{J}_1(S) \le \sqrt{1 + \alpha^2}\,\varepsilon$. -/
theorem wassersteinLossJ1_le_of_add_le
    {E_X E_Y E_U E_F : Type*}
    [PseudoMetricSpace E_X] [MeasurableSpace E_X]
    [PseudoMetricSpace E_Y] [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    [MetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [PolishSpace E_U]
    [MetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [PolishSpace E_F]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF]
    {α : ℝ≥0} (hLipS : LipschitzWith α (onLpProd S))
    {ε : ℝ≥0∞} (hε : wassersteinLossJ2 p S μ_X μ_UF + wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ ε) :
    wassersteinLossJ1 p S μ_Y μ_UF ≤
      ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε := by
  have : PolishSpace (WithLp 2 (E_U × E_F)) :=
    (WithLp.homeomorphProd 2 E_U E_F).isClosedEmbedding.polishSpace
  have hdUF : Measurable fun w : WithLp 2 (E_U × E_F) × WithLp 2 (E_U × E_F) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  have hdUY : Measurable fun w : WithLp 2 (E_U × E_Y) × WithLp 2 (E_U × E_Y) ↦ edist w.1 w.2 :=
    TauCeti.measurable_edist_withLp_prod measurable_edist measurable_edist
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt (1 + (α : ℝ) ^ 2))
  have hLipLike : LipschitzWith K (onLpProd (likelihoodGraphMap S)) :=
    lipschitzWith_onLpProd_likelihoodGraphMap S hLipS
  have hmid : (toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)).map
      (onLpProd (likelihoodGraphMap S)) =
      toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) := by
    rw [map_onLpProd_toLpProdMeasure (measurable_likelihoodGraphMap S)
        ((μ_X.prod μ_UF.snd).map S.symm),
      Measure.map_map (measurable_likelihoodGraphMap S) S.symm.measurable,
      likelihoodGraphMap_comp_symm]
  have hleft : toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)) =
      (toLpProdMeasure (μ_UF.fst.prod μ_Y)).map (onLpProd (likelihoodGraphMap S)) :=
    (map_onLpProd_toLpProdMeasure (measurable_likelihoodGraphMap S) (μ_UF.fst.prod μ_Y)).symm
  have : IsProbabilityMeasure ((μ_X.prod μ_UF.snd).map S.symm) :=
    (Measure.isProbabilityMeasure_map_iff S.symm.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_posteriorGraphMap S).aemeasurable).mpr
      inferInstance
  have htri := TauCeti.wassersteinEDist_triangle hdUF hp1
    (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)))
    (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S)))
    (toLpProdMeasure μ_UF)
  have hpush : TauCeti.wassersteinEDist p
      (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)))
      (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S))) ≤
      (K : ℝ≥0∞) * wassersteinLossJ4 p S μ_X μ_Y μ_UF := by
    rw [hleft, ← hmid]
    calc TauCeti.wassersteinEDist p
          ((toLpProdMeasure (μ_UF.fst.prod μ_Y)).map (onLpProd (likelihoodGraphMap S)))
          ((toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)).map
            (onLpProd (likelihoodGraphMap S)))
        ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist p
            (toLpProdMeasure (μ_UF.fst.prod μ_Y))
            (toLpProdMeasure ((μ_X.prod μ_UF.snd).map S.symm)) :=
          TauCeti.wassersteinEDist_map_le_mul hdUF
            (measurable_onLpProd (measurable_likelihoodGraphMap S)) hLipLike _ _
      _ = (K : ℝ≥0∞) * wassersteinLossJ4 p S μ_X μ_Y μ_UF := by
          rw [TauCeti.wassersteinEDist_comm hdUY, wassersteinLossJ4]
  have h1leK : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by
    have h1r : (1 : ℝ) ≤ Real.sqrt (1 + (α : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (α : ℝ)])
    have h1nn : (1 : ℝ≥0) ≤ K :=
      (Real.le_toNNReal_iff_coe_le (Real.sqrt_nonneg _)).mpr h1r
    exact_mod_cast h1nn
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) := rfl
  calc wassersteinLossJ1 p S μ_Y μ_UF
      ≤ TauCeti.wassersteinEDist p
          (toLpProdMeasure ((μ_UF.fst.prod μ_Y).map (likelihoodGraphMap S)))
          (toLpProdMeasure ((μ_X.prod μ_UF.snd).map (posteriorGraphMap S))) +
        wassersteinLossJ2 p S μ_X μ_UF := htri
    _ ≤ (K : ℝ≥0∞) * wassersteinLossJ4 p S μ_X μ_Y μ_UF +
          1 * wassersteinLossJ2 p S μ_X μ_UF := by
          rw [one_mul]
          exact add_le_add_left hpush _
    _ ≤ (K : ℝ≥0∞) * wassersteinLossJ4 p S μ_X μ_Y μ_UF +
          (K : ℝ≥0∞) * wassersteinLossJ2 p S μ_X μ_UF :=
          add_le_add_right (mul_le_mul_left h1leK _) _
    _ = (K : ℝ≥0∞) * (wassersteinLossJ2 p S μ_X μ_UF + wassersteinLossJ4 p S μ_X μ_Y μ_UF) := by
          rw [add_comm, mul_add]
    _ ≤ (K : ℝ≥0∞) * ε := mul_le_mul_right hε _
    _ = ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε := by rw [hK_eq]

/-- **Combined Bi-Lipschitz Wasserstein Approximation Corollary** (Corollary 3.8, Eqs. (13)–(16),
lines 736–752): if $1 \le p < \infty$ and $S$ is bi-Lipschitz with constant
$\alpha$ (both $S$ and $R = S^{-1}$ are $\alpha$-Lipschitz on $\ell^2$-products), then all four
quantitative stability implications hold simultaneously. -/
theorem wassersteinLoss_approx_bounds
    {E_X E_Y E_U E_F : Type*}
    [PseudoMetricSpace E_X] [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [PseudoMetricSpace E_Y] [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    [MetricSpace E_U] [MeasurableSpace E_U] [BorelSpace E_U] [PolishSpace E_U]
    [MetricSpace E_F] [MeasurableSpace E_F] [BorelSpace E_F] [PolishSpace E_F]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (S : E_U × E_Y ≃ᵐ E_X × E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsProbabilityMeasure μ_UF]
    {α : ℝ≥0} (hLipS : LipschitzWith α (onLpProd S))
    (hLipR : LipschitzWith α (onLpProd S.symm)) :
    (∀ ε, wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ ε →
      wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ (α : ℝ≥0∞) * ε) ∧
    (∀ ε, wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ ε →
      wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ (α : ℝ≥0∞) * ε) ∧
    (∀ ε, wassersteinLossJ1 p S μ_Y μ_UF + wassersteinLossJ3 p S μ_X μ_Y μ_UF ≤ ε →
      wassersteinLossJ2 p S μ_X μ_UF ≤ ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε) ∧
    (∀ ε, wassersteinLossJ2 p S μ_X μ_UF + wassersteinLossJ4 p S μ_X μ_Y μ_UF ≤ ε →
      wassersteinLossJ1 p S μ_Y μ_UF ≤ ENNReal.ofReal (Real.sqrt (1 + (α : ℝ) ^ 2)) * ε) :=
  ⟨fun _ hε ↦ wassersteinLossJ4_le_of_lossJ3_le S hLipR hε,
   fun _ hε ↦ wassersteinLossJ3_le_of_lossJ4_le S hLipS hε,
   fun _ hε ↦ wassersteinLossJ2_le_of_add_le hp1 S hLipR hε,
   fun _ hε ↦ wassersteinLossJ1_le_of_add_le hp1 S hLipS hε⟩

end WassersteinApproximation

end Papers.arxiv_2509_03910
