module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Mallein, Francesco Paparella,
   Emmanuel Schertzer, Zsófia Talyigás, "Selection of the fittest or selection of the luckiest:
   the emergence of Goodhart's law in evolution", arXiv:2503.21849 (v2),
   https://arxiv.org/abs/2503.21849v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_21849.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Stochastic Particle Model and Laplace Tail Asymptotics

This module formalizes two components of `arXiv:2503.21849v2` under standard Lean axioms:

1. **Finite-size branching-selection particle model** (Section 2): the super-exponential family
   of mutation/noise densities (matching `TauCeti.Probability.laplacePDFReal` at $\alpha = 1$),
   offspring genotypes and phenotypes, and one-step truncation selection keeping the $K$ offspring
   with largest phenotypes.
2. **Laplace tail asymptotics** (`\eqref{eq:tail}`, Section 4.1, Section S.1.1 `sect:tails`, and
   the $\mu = 1$ remark in Section S.1): explicit non-asymptotic exponential lower and upper bounds
   on $\mathbb{P}(X + Y > t)$ and
   $\mathbb{P}(X \in [(x-\delta)\log N, (x+\delta)\log N], X + Y > y \log N)$ for independent
   $X \sim \mathrm{Laplace}(0, 1)$ and $Y \sim \mathrm{Laplace}(0, \mu^{-1})$, together with
   their $\log(\cdot) / \log N$ limit, $\liminf$, $\limsup$, and $\mu = 1$ conditional uniform
   convergence characterizations.

## Source correspondence

Corresponds to `luckyArXiv.tex`:
- Section 2 (`sec:theModel`, lines 140–177): super-exponential densities and branching-selection
  particle dynamics.
- Section 4.1 (`\eqref{eq:tail}`, lines 247–253), Section S.1.1 (`sect:tails`, lines 603–648),
  and Section S.1 (Remark at $\mu = 1$, lines 710–712): Laplace tail asymptotics and conditional
  uniform limit at $\mu = 1$.
-/

public section

namespace Papers.arxiv_2503_21849

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### 1. Finite-Size Branching-Selection Particle Model -/

/-- Super-exponential density $x \mapsto c \exp(-(\lambda |x|)^\alpha)$ from Section 2. -/
noncomputable def superExpPDFReal (c rate α x : ℝ) : ℝ :=
  c * Real.exp (-((rate * |x|) ^ α))

/-- Definitional expansion of `superExpPDFReal`. -/
theorem superExpPDFReal_def :
    superExpPDFReal = fun c rate α x ↦ c * Real.exp (-((rate * |x|) ^ α)) := by rfl

/-- Pointwise evaluation of `superExpPDFReal`. -/
@[simp]
theorem superExpPDFReal_apply (c rate α x : ℝ) :
    superExpPDFReal c rate α x = c * Real.exp (-((rate * |x|) ^ α)) := by rfl

/-- Nonnegativity of `superExpPDFReal` when the normalizing constant is nonnegative. -/
theorem superExpPDFReal_nonneg {c : ℝ} (hc : 0 ≤ c) (rate α x : ℝ) :
    0 ≤ superExpPDFReal c rate α x :=
  mul_nonneg hc (Real.exp_pos _).le

/-- At exponent $\alpha = 1$ with `rate > 0` and $c = \mathrm{rate}/2$, `superExpPDFReal`
agrees pointwise with `TauCeti.Probability.laplacePDFReal 0 rate⁻¹`. -/
theorem superExpPDFReal_one_eq_laplacePDFReal {rate : ℝ} (hrate : 0 < rate) (x : ℝ) :
    superExpPDFReal (rate / 2) rate 1 x = TauCeti.Probability.laplacePDFReal 0 rate⁻¹ x := by
  rw [superExpPDFReal_apply, Real.rpow_one,
    TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hrate)]
  have hrate0 : rate ≠ 0 := hrate.ne'
  have hcoeff : (2 * rate⁻¹)⁻¹ = rate / 2 := by field_simp
  have hexp : -|x - 0| / rate⁻¹ = -(rate * |x|) := by rw [sub_zero]; field_simp
  rw [hcoeff, hexp]

/-- Offspring genotype $g_i + X_{i,j}$ produced by parent $i$ and child index $j$. -/
def offspringGeno {K r : ℕ} (g : Fin K → ℝ) (X : Fin K → Fin r → ℝ) (p : Fin K × Fin r) : ℝ :=
  g p.1 + X p.1 p.2

/-- Definitional expansion of `offspringGeno`. -/
theorem offspringGeno_def {K r : ℕ} (g : Fin K → ℝ) (X : Fin K → Fin r → ℝ) :
    offspringGeno g X = fun p ↦ g p.1 + X p.1 p.2 := by rfl

/-- Pointwise evaluation of `offspringGeno`. -/
@[simp]
theorem offspringGeno_apply {K r : ℕ} (g : Fin K → ℝ) (X : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) :
    offspringGeno g X p = g p.1 + X p.1 p.2 := by rfl

/-- Offspring phenotype $g_i + X_{i,j} + Y_{i,j}$ produced by parent $i$ and child index $j$. -/
def offspringPheno {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) : ℝ :=
  g p.1 + X p.1 p.2 + Y p.1 p.2

/-- Definitional expansion of `offspringPheno`. -/
theorem offspringPheno_def {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ) :
    offspringPheno g X Y = fun p ↦ g p.1 + X p.1 p.2 + Y p.1 p.2 := by rfl

/-- Pointwise evaluation of `offspringPheno`. -/
@[simp]
theorem offspringPheno_apply {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) :
    offspringPheno g X Y p = g p.1 + X p.1 p.2 + Y p.1 p.2 := by rfl

/-- Relating offspring phenotype to offspring genotype plus phenotypic noise. -/
theorem offspringPheno_eq_offspringGeno_add {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) :
    offspringPheno g X Y p = offspringGeno g X p + Y p.1 p.2 := by rfl

/-- Descending phenotype ranking permutation on flattened offspring indices `Fin (K * r)`. -/
noncomputable def asexualSelectionPerm {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ) :
    Equiv.Perm (Fin (K * r)) :=
  Tuple.sortDesc (fun idx ↦ offspringPheno g X Y (finProdFinEquiv.symm idx))

/-- Definitional expansion of `asexualSelectionPerm`. -/
theorem asexualSelectionPerm_def {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ) :
    asexualSelectionPerm g X Y =
      Tuple.sortDesc (fun idx ↦ offspringPheno g X Y (finProdFinEquiv.symm idx)) := by rfl

/-- Predicate indicating that offspring `p : Fin K × Fin r` ranks among the top $K$ phenotypes
under `asexualSelectionPerm`. -/
def IsSelectedOffspring {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) : Prop :=
  ((asexualSelectionPerm g X Y).symm (finProdFinEquiv p) : ℕ) < K

/-- Equivalence characterization of `IsSelectedOffspring`. -/
theorem isSelectedOffspring_def {K r : ℕ} (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ)
    (p : Fin K × Fin r) :
    IsSelectedOffspring g X Y p ↔
      ((asexualSelectionPerm g X Y).symm (finProdFinEquiv p) : ℕ) < K :=
  Iff.rfl

/-- The `k`-th selected offspring `(i, j)` in descending phenotype order (requires `0 < r`). -/
noncomputable def asexualSelectedOffspring {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) (k : Fin K) : Fin K × Fin r :=
  finProdFinEquiv.symm (asexualSelectionPerm g X Y (Fin.castLE (Nat.le_mul_of_pos_right K hr) k))

/-- Definitional expansion of `asexualSelectedOffspring`. -/
theorem asexualSelectedOffspring_def {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) :
    asexualSelectedOffspring hr g X Y =
      fun k ↦ finProdFinEquiv.symm
        (asexualSelectionPerm g X Y (Fin.castLE (Nat.le_mul_of_pos_right K hr) k)) := by rfl

/-- The indexing map from surviving parent slots `Fin K` to offspring `Fin K × Fin r` is
injective. -/
theorem asexualSelectedOffspring_injective {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) :
    Function.Injective (asexualSelectedOffspring hr g X Y) := by
  intro k₁ k₂ hk
  have h1 := congrArg finProdFinEquiv hk
  simp only [asexualSelectedOffspring, Equiv.apply_symm_apply] at h1
  have h2 := (asexualSelectionPerm g X Y).injective h1
  exact Fin.ext (by simpa using congrArg Fin.val h2)

/-- Every `asexualSelectedOffspring hr g X Y k` satisfies `IsSelectedOffspring`. -/
theorem isSelectedOffspring_asexualSelectedOffspring {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) (k : Fin K) :
    IsSelectedOffspring g X Y (asexualSelectedOffspring hr g X Y k) := by
  rw [isSelectedOffspring_def, asexualSelectedOffspring, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Fin.val_castLE]
  exact k.isLt

/-- Conversely, every selected offspring is `asexualSelectedOffspring hr g X Y k` for a unique
`k : Fin K`. -/
theorem exists_asexualSelectedOffspring_of_isSelected {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) {p : Fin K × Fin r} (hp : IsSelectedOffspring g X Y p) :
    ∃ k : Fin K, asexualSelectedOffspring hr g X Y k = p := by
  refine ⟨⟨((asexualSelectionPerm g X Y).symm (finProdFinEquiv p) : ℕ),
    (isSelectedOffspring_def g X Y p).mp hp⟩, ?_⟩
  rw [asexualSelectedOffspring]
  have hcast :
      Fin.castLE (Nat.le_mul_of_pos_right K hr)
          ⟨((asexualSelectionPerm g X Y).symm (finProdFinEquiv p) : ℕ),
            (isSelectedOffspring_def g X Y p).mp hp⟩ =
        (asexualSelectionPerm g X Y).symm (finProdFinEquiv p) := by
    ext; rfl
  rw [hcast, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- One-generation asexual reproduction-and-truncation-selection update: keep the genotypes of
the $K$ offspring with the largest phenotypes. -/
noncomputable def asexualParticleStep {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) : Fin K → ℝ :=
  fun k ↦ offspringGeno g X (asexualSelectedOffspring hr g X Y k)

/-- Definitional expansion of `asexualParticleStep`. -/
theorem asexualParticleStep_def {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) :
    asexualParticleStep hr g X Y =
      fun k ↦ offspringGeno g X (asexualSelectedOffspring hr g X Y k) := by rfl

/-- Pointwise evaluation of `asexualParticleStep`. -/
theorem asexualParticleStep_apply {K r : ℕ} (hr : 0 < r) (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) (k : Fin K) :
    asexualParticleStep hr g X Y k = offspringGeno g X (asexualSelectedOffspring hr g X Y k) := by
  rfl

/-- Truncation selection dominance: every selected offspring has phenotype at least as large as
every unselected offspring. -/
theorem asexualParticleStep_selection_dominates {K r : ℕ} (g : Fin K → ℝ)
    (X Y : Fin K → Fin r → ℝ) {p q : Fin K × Fin r}
    (hp : IsSelectedOffspring g X Y p) (hq : ¬ IsSelectedOffspring g X Y q) :
    offspringPheno g X Y q ≤ offspringPheno g X Y p := by
  let perm := asexualSelectionPerm g X Y
  let a : Fin (K * r) := perm.symm (finProdFinEquiv p)
  let b : Fin (K * r) := perm.symm (finProdFinEquiv q)
  have ha : (a : ℕ) < K := (isSelectedOffspring_def g X Y p).mp hp
  have hb : K ≤ (b : ℕ) := Nat.le_of_not_lt ((isSelectedOffspring_def g X Y q).not.mp hq)
  have hanti : Antitone
      ((fun idx ↦ offspringPheno g X Y (finProdFinEquiv.symm idx)) ∘ perm) :=
    Tuple.antitone_sortDesc _
  have hle := hanti (Fin.le_def.mpr (ha.le.trans hb))
  dsimp only [Function.comp_apply] at hle
  simpa [perm, a, b, Equiv.apply_symm_apply] using hle

/-- Corollary for a selected slot `k : Fin K` and any unselected offspring `q`. -/
theorem asexualParticleStep_selected_dominates_unselected {K r : ℕ} (hr : 0 < r)
    (g : Fin K → ℝ) (X Y : Fin K → Fin r → ℝ) (k : Fin K) {q : Fin K × Fin r}
    (hq : ¬ IsSelectedOffspring g X Y q) :
    offspringPheno g X Y q ≤ offspringPheno g X Y (asexualSelectedOffspring hr g X Y k) :=
  asexualParticleStep_selection_dominates g X Y
    (isSelectedOffspring_asexualSelectedOffspring hr g X Y k) hq

/-! ### 2. Laplace Tail Asymptotics (`\eqref{eq:tail}`) -/

/-- Joint product law of independent $X \sim \mathrm{Laplace}(0, 1)$ and
$Y \sim \mathrm{Laplace}(0, \mu^{-1})$. -/
noncomputable def laplacePairMeasure (μ : ℝ) : Measure (ℝ × ℝ) :=
  (TauCeti.Probability.laplaceMeasure 0 1).prod (TauCeti.Probability.laplaceMeasure 0 μ⁻¹)

/-- Definitional expansion of `laplacePairMeasure`. -/
theorem laplacePairMeasure_def (μ : ℝ) :
    laplacePairMeasure μ =
      (TauCeti.Probability.laplaceMeasure 0 1).prod
        (TauCeti.Probability.laplaceMeasure 0 μ⁻¹) := by rfl

private lemma prob_laplace_std :
    IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0

private lemma prob_laplace_inv {μ : ℝ} (hμ : 0 < μ) :
    IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 μ⁻¹) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hμ) 0

/-- For $\mu > 0$, `laplacePairMeasure μ` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_laplacePairMeasure {μ : ℝ} (hμ : 0 < μ) :
    IsProbabilityMeasure (laplacePairMeasure μ) := by
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  rw [laplacePairMeasure_def]
  infer_instance

private lemma measurableSet_sum_gt (t : ℝ) : MeasurableSet {p : ℝ × ℝ | t < p.1 + p.2} :=
  measurableSet_lt measurable_const (measurable_fst.add measurable_snd)

private lemma laplaceMeasure_Ioi_apply {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    TauCeti.Probability.laplaceMeasure 0 μ⁻¹ (Ioi t) =
      ENNReal.ofReal (Real.exp (-μ * t) / 2) := by
  have := prob_laplace_inv hμ
  have hreal := TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hμ) (μ := 0) ht
  have hexp : -(t - 0) / μ⁻¹ = -μ * t := by rw [sub_zero]; field_simp [hμ.ne']
  rw [hexp] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.Probability.laplaceMeasure 0 μ⁻¹) (Ioi t)),
    ← measureReal_def, hreal]

private lemma laplaceMeasure_std_Ioi_apply {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.Probability.laplaceMeasure 0 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t) / 2) := by
  have := prob_laplace_std
  have hreal := TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (μ := 0) ht
  rw [sub_zero, div_one] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.Probability.laplaceMeasure 0 1) (Ioi t)),
    ← measureReal_def, hreal]

private lemma laplaceMeasure_std_Iic_zero :
    (TauCeti.Probability.laplaceMeasure 0 1).real (Iic 0) = 1 / 2 := by
  simpa using TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
    zero_lt_one (μ := 0) (x := 0) le_rfl

private lemma laplaceMeasure_std_Ioi_zero :
    (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi 0) = 1 / 2 := by
  simpa using TauCeti.Probability.measureReal_Ioi_laplaceMeasure
    zero_lt_one (μ := 0) (x := 0) le_rfl

/-- Explicit non-asymptotic exponential lower bound on $\mathbb{P}(X + Y > t)$ for $t \ge 0$. -/
theorem laplacePairMeasure_sum_gt_lower {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * Real.exp (-min μ 1 * t) ≤
      (laplacePairMeasure μ).real {p : ℝ × ℝ | t < p.1 + p.2} := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  rcases le_total μ 1 with hμ1 | h1μ
  · rw [min_eq_left hμ1]
    have hsub : (Ioi (0 : ℝ) ×ˢ Ioi t) ⊆ {p : ℝ × ℝ | t < p.1 + p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : 0 < x := hx
      have hy' : t < y := hy
      change t < x + y
      linarith
    have hmono := measureReal_mono hsub (measure_ne_top (laplacePairMeasure μ) _)
    rw [laplacePairMeasure_def, measureReal_prod_prod, ← laplacePairMeasure_def μ,
      laplaceMeasure_std_Ioi_zero,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hμ) (μ := 0) ht] at hmono
    have hexp : -(t - 0) / μ⁻¹ = -μ * t := by rw [sub_zero]; field_simp [hμ.ne']
    rw [hexp] at hmono
    linarith
  · rw [min_eq_right h1μ]
    have hsub : (Ioi t ×ˢ Ioi (0 : ℝ)) ⊆ {p : ℝ × ℝ | t < p.1 + p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : t < x := hx
      have hy' : 0 < y := hy
      change t < x + y
      linarith
    have hmono := measureReal_mono hsub (measure_ne_top (laplacePairMeasure μ) _)
    rw [laplacePairMeasure_def, measureReal_prod_prod, ← laplacePairMeasure_def μ,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (μ := 0) ht,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hμ) (μ := 0) le_rfl]
      at hmono
    simp only [sub_zero, div_one, zero_div, neg_zero, Real.exp_zero] at hmono
    rw [neg_one_mul]
    linarith

private lemma lintegral_Ioc_laplace_bound {μ t : ℝ} (hμ1 : μ ≠ 1) :
    ∫⁻ x in Ioc 0 t,
        ENNReal.ofReal (Real.exp (-μ * (t - x)) / 2) ∂TauCeti.Probability.laplaceMeasure 0 1 ≤
      ENNReal.ofReal ((4 * |μ - 1|)⁻¹ * Real.exp (-min μ 1 * t)) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-μ * (t - x)) / 2)
  have hg : Measurable g :=
    ((measurable_const.sub measurable_id).const_mul (-μ)).exp.div_const 2 |>.ennreal_ofReal
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (TauCeti.Probability.measurable_laplacePDF 0 1) hg measurableSet_Ioc]
  have hcongr :
      ∫⁻ x in Ioc 0 t, (TauCeti.Probability.laplacePDF 0 1 * g) x ∂volume =
        ∫⁻ x in Ioc 0 t,
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp only [Pi.mul_apply, g, TauCeti.Probability.laplacePDF_of_pos zero_lt_one, sub_zero,
      div_one, mul_one]
    rw [abs_of_pos hx.1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : (-x) + (-μ * (t - x)) = (-μ * t) + ((μ - 1) * x) := by ring
    calc 2⁻¹ * Real.exp (-x) * (Real.exp (-μ * (t - x)) / 2)
        = (1 / 4 : ℝ) * (Real.exp (-x) * Real.exp (-μ * (t - x))) := by ring
      _ = (1 / 4 : ℝ) * Real.exp (-x + -μ * (t - x)) := by rw [← Real.exp_add]
      _ = (1 / 4 : ℝ) * Real.exp (-μ * t + (μ - 1) * x) := by rw [hexp]
      _ = (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x) := by rw [Real.exp_add]; ring
  rw [hcongr]
  rcases lt_or_gt_of_ne hμ1 with hlt | hgt
  · refine (lintegral_mono_set Ioc_subset_Ioi_self).trans ?_
    have hint :
        IntegrableOn
          (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : μ - 1 < 0) 0).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (by linarith : μ - 1 < 0) 0, mul_zero,
      Real.exp_zero, abs_of_neg (by linarith : μ - 1 < 0), min_eq_left hlt.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hne : μ - 1 ≠ 0 := by linarith
    field_simp
  · refine (lintegral_mono_set Ioc_subset_Iic_self).trans ?_
    have hint :
        IntegrableOn
          (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x)) (Iic t) :=
      (integrableOn_exp_mul_Iic (by linarith : 0 < μ - 1) t).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Iic (by linarith : 0 < μ - 1) t,
      abs_of_pos (by linarith : 0 < μ - 1), min_eq_right hgt.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp : Real.exp (-μ * t) * Real.exp ((μ - 1) * t) = Real.exp (-1 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : μ - 1 ≠ 0 := by linarith
    calc
      (1 / 4 : ℝ) * Real.exp (-μ * t) * (Real.exp ((μ - 1) * t) / (μ - 1))
        = (4 * (μ - 1))⁻¹ * (Real.exp (-μ * t) * Real.exp ((μ - 1) * t)) := by field_simp
      _ = (4 * (μ - 1))⁻¹ * Real.exp (-1 * t) := by rw [hexp]

private lemma laplacePairMeasure_sum_gt_split {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    laplacePairMeasure μ {p : ℝ × ℝ | t < p.1 + p.2} ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-min μ 1 * t)) +
        (∫⁻ x in Ioc 0 t,
          ENNReal.ofReal (Real.exp (-μ * (t - x)) / 2)
            ∂TauCeti.Probability.laplaceMeasure 0 1) +
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-min μ 1 * t)) := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  set ρ := TauCeti.Probability.laplaceMeasure 0 1
  set ν := TauCeti.Probability.laplaceMeasure 0 μ⁻¹
  have hprod : laplacePairMeasure μ {p : ℝ × ℝ | t < p.1 + p.2} = ∫⁻ x, ν (Ioi (t - x)) ∂ρ := by
    rw [laplacePairMeasure_def, Measure.prod_apply (measurableSet_sum_gt t)]
    refine lintegral_congr fun x ↦ ?_
    congr 1; ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let g₁ : ℝ → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (Real.exp (-μ * t) / 2)
  let g₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-μ * (t - x)) / 2)
  let f₁ : ℝ → ℝ≥0∞ := (Iic 0).indicator g₁
  let f₂ : ℝ → ℝ≥0∞ := (Ioc 0 t).indicator g₂
  let f₃ : ℝ → ℝ≥0∞ := (Ioi t).indicator (fun _ ↦ 1)
  have hf₁ : Measurable f₁ := measurable_const.indicator measurableSet_Iic
  have hf₂ : Measurable f₂ :=
    ((measurable_const.sub measurable_id).const_mul (-μ)).exp.div_const 2
      |>.ennreal_ofReal.indicator measurableSet_Ioc
  have hpt : ∀ x : ℝ, ν (Ioi (t - x)) ≤ f₁ x + f₂ x + f₃ x := by
    intro x
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [laplaceMeasure_Ioi_apply hμ (by linarith)]
      have hexp : -μ * (t - x) ≤ -μ * t := by linarith [mul_nonpos_of_nonneg_of_nonpos hμ.le hx0]
      have hle : Real.exp (-μ * (t - x)) / 2 ≤ Real.exp (-μ * t) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by norm_num)
      exact ((ENNReal.ofReal_le_ofReal hle).trans_eq (indicator_of_mem hx0 g₁).symm).trans
        (le_self_add.trans le_self_add)
    · rcases le_or_gt x t with hxt | hxt
      · rw [laplaceMeasure_Ioi_apply hμ (by linarith)]
        have hxIoc : x ∈ Ioc 0 t := ⟨hx0, hxt⟩
        exact ((indicator_of_mem hxIoc g₂).symm).le.trans
          (le_add_self.trans le_self_add)
      · exact (prob_le_one.trans_eq (indicator_of_mem hxt (fun _ ↦ (1 : ℝ≥0∞))).symm).trans
          le_add_self
  have hlint :
      ∫⁻ x, ν (Ioi (t - x)) ∂ρ ≤ (∫⁻ x, f₁ x ∂ρ) + (∫⁻ x, f₂ x ∂ρ) + (∫⁻ x, f₃ x ∂ρ) := by
    calc
      ∫⁻ x, ν (Ioi (t - x)) ∂ρ ≤ ∫⁻ x, f₁ x + f₂ x + f₃ x ∂ρ := lintegral_mono hpt
      _ = (∫⁻ x, f₁ x + f₂ x ∂ρ) + ∫⁻ x, f₃ x ∂ρ := lintegral_add_left (hf₁.add hf₂) f₃
      _ = (∫⁻ x, f₁ x ∂ρ) + (∫⁻ x, f₂ x ∂ρ) + ∫⁻ x, f₃ x ∂ρ := by rw [lintegral_add_left hf₁ f₂]
  have ht₁ : ∫⁻ x, f₁ x ∂ρ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-min μ 1 * t)) := by
    rw [lintegral_indicator measurableSet_Iic, setLIntegral_const]
    have hρ0 : ρ (Iic 0) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (Iic 0)), ← measureReal_def,
        laplaceMeasure_std_Iic_zero]
    rw [hρ0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-μ * t) ≤ Real.exp (-min μ 1 * t) := by
      gcongr; exact min_le_left μ 1
    linarith
  have ht₂ :
      ∫⁻ x, f₂ x ∂ρ =
        ∫⁻ x in Ioc 0 t, ENNReal.ofReal (Real.exp (-μ * (t - x)) / 2) ∂ρ :=
    lintegral_indicator measurableSet_Ioc _
  have ht₃ : ∫⁻ x, f₃ x ∂ρ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-min μ 1 * t)) := by
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul,
      laplaceMeasure_std_Ioi_apply ht]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-t) ≤ Real.exp (-min μ 1 * t) := by
      gcongr; nlinarith [min_le_right μ 1]
    linarith
  rw [hprod]
  exact hlint.trans (add_le_add (add_le_add ht₁ ht₂.le) ht₃)

private lemma lintegral_Ioc_laplace_bound_one {t : ℝ} :
    ∫⁻ x in Ioc 0 t,
        ENNReal.ofReal (Real.exp (-1 * (t - x)) / 2) ∂TauCeti.Probability.laplaceMeasure 0 1 ≤
      ENNReal.ofReal (t / 4 * Real.exp (-t)) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-1 * (t - x)) / 2)
  have hg : Measurable g :=
    ((measurable_const.sub measurable_id).const_mul (-1 : ℝ)).exp.div_const 2 |>.ennreal_ofReal
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (TauCeti.Probability.measurable_laplacePDF 0 1) hg measurableSet_Ioc]
  have hcongr :
      ∫⁻ x in Ioc 0 t, (TauCeti.Probability.laplacePDF 0 1 * g) x ∂volume =
        ∫⁻ _ in Ioc 0 t, ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-t)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp only [Pi.mul_apply, g, TauCeti.Probability.laplacePDF_of_pos zero_lt_one, sub_zero,
      div_one, mul_one]
    rw [abs_of_pos hx.1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc 2⁻¹ * Real.exp (-x) * (Real.exp (-1 * (t - x)) / 2)
        = (1 / 4 : ℝ) * (Real.exp (-x) * Real.exp (-1 * (t - x))) := by ring
      _ = (1 / 4 : ℝ) * Real.exp (-x + -1 * (t - x)) := by rw [← Real.exp_add]
      _ = (1 / 4 : ℝ) * Real.exp (-t) := by congr 2; ring
  rw [hcongr, setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Explicit non-asymptotic exponential upper bound on $\mathbb{P}(X + Y > t)$ for $\mu \ne 1$
and $t \ge 0$. -/
theorem laplacePairMeasure_sum_gt_upper {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    (laplacePairMeasure μ).real {p : ℝ × ℝ | t < p.1 + p.2} ≤
      (3 / 4 + (4 * |μ - 1|)⁻¹) * Real.exp (-min μ 1 * t) := by
  have hsplit := laplacePairMeasure_sum_gt_split hμ ht
  have ht₂ := lintegral_Ioc_laplace_bound (t := t) hμ1
  have hsum :
      laplacePairMeasure μ {p : ℝ × ℝ | t < p.1 + p.2} ≤
        ENNReal.ofReal ((3 / 4 + (4 * |μ - 1|)⁻¹) * Real.exp (-min μ 1 * t)) := by
    refine hsplit.trans ((add_le_add (add_le_add le_rfl ht₂) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum

/-- Explicit non-asymptotic exponential upper bound on $\mathbb{P}(X + Y > t)$ at $\mu = 1$
and $t \ge 0$. -/
theorem laplacePairMeasure_sum_gt_upper_one {t : ℝ} (ht : 0 ≤ t) :
    (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2} ≤
      (3 / 4 + t / 4) * Real.exp (-t) := by
  have hsplit := laplacePairMeasure_sum_gt_split zero_lt_one ht
  have ht₂ := lintegral_Ioc_laplace_bound_one (t := t)
  have hsum :
      laplacePairMeasure 1 {p : ℝ × ℝ | t < p.1 + p.2} ≤
        ENNReal.ofReal ((3 / 4 + t / 4) * Real.exp (-t)) := by
    refine hsplit.trans ((add_le_add (add_le_add le_rfl ht₂) le_rfl).trans ?_)
    rw [min_self, neg_one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum

private lemma tendsto_log_const_div_log (c : ℝ) :
    Tendsto (fun N : ℝ ↦ Real.log c / Real.log N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

private lemma tendsto_log_mul_log_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℝ ↦ Real.log (c * Real.log N) / Real.log N) atTop (𝓝 0) := by
  have hcomp :
      Tendsto (fun N : ℝ ↦ c * (Real.log (c * Real.log N) / (c * Real.log N)))
        atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (Real.tendsto_log_atTop.const_mul_atTop hc))
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hL : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  field_simp [hc.ne', hL]

private lemma log_div_log_ge_of_mul_exp_le {C E P N : ℝ} (hC : 0 < C) (hN : 1 < N)
    (h : C * Real.exp (-E * Real.log N) ≤ P) :
    Real.log C / Real.log N - E ≤ Real.log P / Real.log N := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlog := Real.log_le_log (mul_pos hC (Real.exp_pos _)) h
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hL.le
  have hEq : (Real.log C + -E * Real.log N) / Real.log N = Real.log C / Real.log N - E := by
    field_simp [hL.ne']; ring
  exact hEq ▸ hdiv

private lemma log_div_log_le_of_le_mul_exp {C E P N : ℝ} (hC : 0 < C) (hP : 0 < P) (hN : 1 < N)
    (h : P ≤ C * Real.exp (-E * Real.log N)) :
    Real.log P / Real.log N ≤ Real.log C / Real.log N - E := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlog := Real.log_le_log hP h
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hL.le
  have hEq : (Real.log C + -E * Real.log N) / Real.log N = Real.log C / Real.log N - E := by
    field_simp [hL.ne']; ring
  exact hEq ▸ hdiv

/-- First asymptotic of `\eqref{eq:tail}`: for $\mu > 0$ and $y \in \mathbb{R}$,
$\log \mathbb{P}(X + Y > y \log N) / \log N \to -\min(\mu, 1) \max(y, 0)$ as $N \to \infty$. -/
theorem laplacePairMeasure_tendsto_log_div_log {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Tendsto
      (fun N : ℝ ↦
        Real.log ((laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
          Real.log N)
      atTop (𝓝 (-min μ 1 * max y 0)) := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy, mul_zero]
    have hlow : ∀ᶠ N : ℝ in atTop,
        Real.log (1 / 4) / Real.log N ≤
          Real.log ((laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
            Real.log N := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
      have hL : 0 < Real.log N := Real.log_pos hN
      have hyL : y * Real.log N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hL.le
      have hsub : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ⊆ {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        have ha' : 0 < a := ha
        have hb' : 0 < b := hb
        change y * Real.log N < a + b
        linarith
      have hmono := measureReal_mono hsub (measure_ne_top (laplacePairMeasure μ) _)
      rw [laplacePairMeasure_def, measureReal_prod_prod, ← laplacePairMeasure_def μ,
        laplaceMeasure_std_Ioi_zero,
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hμ) (μ := 0) le_rfl]
        at hmono
      simp only [sub_zero, zero_div, neg_zero, Real.exp_zero] at hmono
      exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by linarith)) hL.le
    have hhigh : ∀ᶠ N : ℝ in atTop,
        Real.log ((laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
            Real.log N ≤ 0 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos measureReal_nonneg measureReal_le_one) (Real.log_pos hN).le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_const_div_log (1 / 4)) tendsto_const_nhds hlow hhigh
  · rw [max_eq_left hy.le]
    let C₁ : ℝ := 1 / 4
    have hC₁ : 0 < C₁ := by norm_num
    have hlow : ∀ᶠ N : ℝ in atTop,
        Real.log C₁ / Real.log N - min μ 1 * y ≤
          Real.log ((laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
            Real.log N := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
      have hlb := laplacePairMeasure_sum_gt_lower hμ (mul_nonneg hy.le (Real.log_pos hN).le)
      have hlb' : C₁ * Real.exp (-(min μ 1 * y) * Real.log N) ≤
          (laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} := by
        simpa [C₁, mul_assoc] using hlb
      exact log_div_log_ge_of_mul_exp_le hC₁ hN hlb'
    rcases eq_or_ne μ 1 with rfl | hμ1
    · let C₂ : ℝ := 3 / 4 + y / 4
      have hC₂ : 0 < C₂ := by positivity
      have hhigh : ∀ᶠ N : ℝ in atTop,
          Real.log ((laplacePairMeasure 1).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
              Real.log N ≤
            Real.log (C₂ * Real.log N) / Real.log N - min 1 1 * y := by
        filter_upwards [eventually_gt_atTop (Real.exp 1)] with N hN
        have hN1 : 1 < N := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hN
        have hL1 : 1 < Real.log N := by
          simpa using Real.log_lt_log (Real.exp_pos 1) hN
        have ht : 0 ≤ y * Real.log N := mul_nonneg hy.le (Real.log_pos hN1).le
        have hpos :
            0 < (laplacePairMeasure 1).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} :=
          lt_of_lt_of_le (mul_pos hC₁ (Real.exp_pos _))
            (laplacePairMeasure_sum_gt_lower zero_lt_one ht)
        have hub_one := laplacePairMeasure_sum_gt_upper_one ht
        have hcoeff : 3 / 4 + y * Real.log N / 4 ≤ C₂ * Real.log N := by
          dsimp only [C₂]
          nlinarith
        have hub' :
            (laplacePairMeasure 1).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} ≤
              (C₂ * Real.log N) * Real.exp (-(min 1 1 * y) * Real.log N) := by
          refine hub_one.trans ?_
          rw [min_self, one_mul, neg_mul]
          exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        exact log_div_log_le_of_le_mul_exp
          (mul_pos hC₂ (Real.log_pos hN1)) hpos hN1 hub'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using (tendsto_log_const_div_log C₁).sub_const (min 1 1 * y))
        (by simpa using (tendsto_log_mul_log_div_log hC₂).sub_const (min 1 1 * y)) hlow hhigh
    · let C₂ : ℝ := 3 / 4 + (4 * |μ - 1|)⁻¹
      have hC₂ : 0 < C₂ := by positivity
      have hhigh : ∀ᶠ N : ℝ in atTop,
          Real.log ((laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2}) /
              Real.log N ≤
            Real.log C₂ / Real.log N - min μ 1 * y := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
        have ht : 0 ≤ y * Real.log N := mul_nonneg hy.le (Real.log_pos hN).le
        have hpos :
            0 < (laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} :=
          lt_of_lt_of_le (mul_pos hC₁ (Real.exp_pos _)) (laplacePairMeasure_sum_gt_lower hμ ht)
        have hub' : (laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} ≤
            C₂ * Real.exp (-(min μ 1 * y) * Real.log N) := by
          simpa [C₂, mul_assoc] using laplacePairMeasure_sum_gt_upper hμ hμ1 ht
        exact log_div_log_le_of_le_mul_exp hC₂ hpos hN hub'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using (tendsto_log_const_div_log C₁).sub_const (min μ 1 * y))
        (by simpa using (tendsto_log_const_div_log C₂).sub_const (min μ 1 * y)) hlow hhigh

private lemma laplaceMeasure_std_Icc_lower {x δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    δ * L * Real.exp (-(|x| + δ) * L) ≤
      (TauCeti.Probability.laplaceMeasure 0 1).real (Icc ((x - δ) * L) ((x + δ) * L)) := by
  have := prob_laplace_std
  set A : Set ℝ := Icc ((x - δ) * L) ((x + δ) * L)
  have hconst :
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(|x| + δ) * L)) * volume A ≤
        TauCeti.Probability.laplaceMeasure 0 1 A := by
    rw [← setLIntegral_const, TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Icc]
    refine setLIntegral_mono_ae (TauCeti.Probability.measurable_laplacePDF 0 1).aemeasurable
      (ae_of_all _ fun u hu ↦ ?_)
    rw [TauCeti.Probability.laplacePDF_of_pos zero_lt_one, sub_zero, div_one, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_sub : |u - x * L| ≤ δ * L := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hu.1, hu.2]
    have hu_abs : |u| ≤ (|x| + δ) * L := by
      calc |u| = |x * L + (u - x * L)| := by congr 1; ring
        _ ≤ |x * L| + |u - x * L| := abs_add_le _ _
        _ = |x| * L + |u - x * L| := by rw [abs_mul, abs_of_pos hL]
        _ ≤ (|x| + δ) * L := by linarith
    have hexp : Real.exp (-(|x| + δ) * L) ≤ Real.exp (-|u|) := by gcongr; linarith
    linarith
  have hvol : volume A = ENNReal.ofReal (2 * δ * L) := by rw [Real.volume_Icc]; congr 1; ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hconst
  have hmul :
      (1 / 2 : ℝ) * Real.exp (-(|x| + δ) * L) * (2 * δ * L) =
        δ * L * Real.exp (-(|x| + δ) * L) := by ring
  rw [hmul] at hconst
  rw [measureReal_def]
  calc δ * L * Real.exp (-(|x| + δ) * L)
      = (ENNReal.ofReal (δ * L * Real.exp (-(|x| + δ) * L))).toReal :=
        (ENNReal.toReal_ofReal (by positivity)).symm
    _ ≤ ((TauCeti.Probability.laplaceMeasure 0 1) A).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ A) hconst

private lemma laplaceMeasure_std_Icc_upper {x δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    (TauCeti.Probability.laplaceMeasure 0 1).real (Icc ((x - δ) * L) ((x + δ) * L)) ≤
      δ * L * Real.exp (-(|x| - δ) * L) := by
  have := prob_laplace_std
  set A : Set ℝ := Icc ((x - δ) * L) ((x + δ) * L)
  have hconst :
      TauCeti.Probability.laplaceMeasure 0 1 A ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(|x| - δ) * L)) * volume A := by
    rw [← setLIntegral_const, TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Icc]
    refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu ↦ ?_)
    rw [TauCeti.Probability.laplacePDF_of_pos zero_lt_one, sub_zero, div_one, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_sub : |x * L - u| ≤ δ * L := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hu.1, hu.2]
    have hu_abs : (|x| - δ) * L ≤ |u| := by
      have htri : |x * L| ≤ |u| + |x * L - u| := by
        calc |x * L| = |u + (x * L - u)| := by congr 1; ring
          _ ≤ |u| + |x * L - u| := abs_add_le _ _
      rw [abs_mul, abs_of_pos hL] at htri
      linarith
    have hexp : Real.exp (-|u|) ≤ Real.exp (-(|x| - δ) * L) := by gcongr; linarith
    linarith
  have hvol : volume A = ENNReal.ofReal (2 * δ * L) := by rw [Real.volume_Icc]; congr 1; ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hconst
  have hmul :
      (1 / 2 : ℝ) * Real.exp (-(|x| - δ) * L) * (2 * δ * L) =
        δ * L * Real.exp (-(|x| - δ) * L) := by ring
  rw [hmul] at hconst
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hconst

/-- Non-asymptotic lower bound for the joint tail event in `\eqref{eq:tail}`. -/
theorem laplacePairMeasure_joint_tail_lower {μ : ℝ} (hμ : 0 < μ) (x y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {N : ℝ} (hN : 1 < N) :
    (δ * Real.log N / 2) *
        Real.exp (-(|x| + μ * max (y - x) 0 + (1 + μ) * δ) * Real.log N) ≤
      (laplacePairMeasure μ).real
        {p : ℝ × ℝ |
          p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
            y * Real.log N < p.1 + p.2} := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  have hL : 0 < Real.log N := Real.log_pos hN
  set L : ℝ := Real.log N
  set A : Set ℝ := Icc ((x - δ) * L) ((x + δ) * L)
  set B : Set ℝ := Ioi ((max (y - x) 0 + δ) * L)
  have hsub : A ×ˢ B ⊆ {p : ℝ × ℝ | p.1 ∈ A ∧ y * L < p.1 + p.2} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    dsimp only at hu hv ⊢
    have hv' : (max (y - x) 0 + δ) * L < v := hv
    have hmul : (y - x + δ) * L ≤ (max (y - x) 0 + δ) * L :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left (y - x) 0]) hL.le
    exact ⟨hu, by linarith [hu.1, hv']⟩
  have hmono := measureReal_mono hsub (measure_ne_top (laplacePairMeasure μ) _)
  rw [laplacePairMeasure_def, measureReal_prod_prod, ← laplacePairMeasure_def μ] at hmono
  have hA := laplaceMeasure_std_Icc_lower (x := x) hδ hL
  have hB := TauCeti.Probability.measureReal_Ioi_laplaceMeasure
    (inv_pos.mpr hμ) (μ := 0) (by positivity : 0 ≤ (max (y - x) 0 + δ) * L)
  have hexpB : -((max (y - x) 0 + δ) * L - 0) / μ⁻¹ = -μ * (max (y - x) 0 + δ) * L := by
    rw [sub_zero]; field_simp [hμ.ne']
  rw [hexpB] at hB
  have hprod_le :
      (δ * L * Real.exp (-(|x| + δ) * L)) * (Real.exp (-μ * (max (y - x) 0 + δ) * L) / 2) ≤
        (TauCeti.Probability.laplaceMeasure 0 1).real A *
          (TauCeti.Probability.laplaceMeasure 0 μ⁻¹).real B :=
    mul_le_mul hA (le_of_eq hB.symm) (by positivity) measureReal_nonneg
  have hrw :
      (δ * L * Real.exp (-(|x| + δ) * L)) * (Real.exp (-μ * (max (y - x) 0 + δ) * L) / 2) =
        (δ * L / 2) * Real.exp (-(|x| + μ * max (y - x) 0 + (1 + μ) * δ) * L) := by
    have hexp_sum :
        Real.exp (-(|x| + δ) * L) * Real.exp (-μ * (max (y - x) 0 + δ) * L) =
          Real.exp (-(|x| + μ * max (y - x) 0 + (1 + μ) * δ) * L) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (δ * L * Real.exp (-(|x| + δ) * L)) * (Real.exp (-μ * (max (y - x) 0 + δ) * L) / 2)
        = (δ * L / 2) * (Real.exp (-(|x| + δ) * L) * Real.exp (-μ * (max (y - x) 0 + δ) * L)) :=
          by ring
      _ = (δ * L / 2) * Real.exp (-(|x| + μ * max (y - x) 0 + (1 + μ) * δ) * L) := by
          rw [hexp_sum]
  exact (hrw ▸ hprod_le).trans hmono

/-- Non-asymptotic upper bound for the joint tail event in `\eqref{eq:tail}`. -/
theorem laplacePairMeasure_joint_tail_upper {μ : ℝ} (hμ : 0 < μ) (x y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {N : ℝ} (hN : 1 < N) :
    (laplacePairMeasure μ).real
        {p : ℝ × ℝ |
          p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
            y * Real.log N < p.1 + p.2} ≤
      (δ * Real.log N) *
        Real.exp (-(|x| + μ * max (y - x) 0 - (1 + μ) * δ) * Real.log N) := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std
  have := prob_laplace_inv hμ
  have hL : 0 < Real.log N := Real.log_pos hN
  set L : ℝ := Real.log N
  set A : Set ℝ := Icc ((x - δ) * L) ((x + δ) * L)
  set B : Set ℝ := Ioi ((y - x - δ) * L)
  have hsub : {p : ℝ × ℝ | p.1 ∈ A ∧ y * L < p.1 + p.2} ⊆ A ×ˢ B := by
    rintro ⟨u, v⟩ ⟨hu, huv⟩
    dsimp only at hu huv ⊢
    refine ⟨hu, show (y - x - δ) * L < v from ?_⟩
    linarith [hu.2, huv]
  have hmono := measureReal_mono hsub (measure_ne_top (laplacePairMeasure μ) _)
  rw [laplacePairMeasure_def, measureReal_prod_prod, ← laplacePairMeasure_def μ] at hmono
  have hA := laplaceMeasure_std_Icc_upper (x := x) hδ hL
  have hB :
      (TauCeti.Probability.laplaceMeasure 0 μ⁻¹).real B ≤
        Real.exp (-μ * (max (y - x) 0 - δ) * L) := by
    rcases le_or_gt 0 (y - x - δ) with hyx | hyx
    · have hmax : max (y - x) 0 = y - x := max_eq_left (by linarith)
      rw [hmax, TauCeti.Probability.measureReal_Ioi_laplaceMeasure
        (inv_pos.mpr hμ) (μ := 0) (mul_nonneg hyx hL.le)]
      have hexp : -((y - x - δ) * L - 0) / μ⁻¹ = -μ * (y - x - δ) * L := by
        rw [sub_zero]; field_simp [hμ.ne']
      rw [hexp]
      linarith [Real.exp_pos (-μ * (y - x - δ) * L)]
    · have hle : max (y - x) 0 - δ ≤ 0 := by
        rw [sub_nonpos]; exact max_le (by linarith) hδ.le
      have hexp_ge : 1 ≤ Real.exp (-μ * (max (y - x) 0 - δ) * L) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hμ.le) hle) hL.le
      exact measureReal_le_one.trans hexp_ge
  have hprod_le := mul_le_mul hA hB measureReal_nonneg (by positivity)
  have hrw :
      (δ * L * Real.exp (-(|x| - δ) * L)) * Real.exp (-μ * (max (y - x) 0 - δ) * L) =
        (δ * L) * Real.exp (-(|x| + μ * max (y - x) 0 - (1 + μ) * δ) * L) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact hmono.trans (hprod_le.trans_eq hrw)

private lemma joint_tail_eventually_bounds {μ : ℝ} (hμ : 0 < μ) (x y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop,
      Real.log ((δ / 2) * Real.log N) / Real.log N -
          (|x| + μ * max (y - x) 0) - (1 + μ) * δ ≤
        Real.log ((laplacePairMeasure μ).real
          {p : ℝ × ℝ |
            p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
              y * Real.log N < p.1 + p.2}) /
          Real.log N ∧
      Real.log ((laplacePairMeasure μ).real
          {p : ℝ × ℝ |
            p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
              y * Real.log N < p.1 + p.2}) /
          Real.log N ≤
        Real.log (δ * Real.log N) / Real.log N -
          (|x| + μ * max (y - x) 0) + (1 + μ) * δ := by
  let E : ℝ := |x| + μ * max (y - x) 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlb :
      ((δ / 2) * Real.log N) * Real.exp (-(E + (1 + μ) * δ) * Real.log N) ≤
        (laplacePairMeasure μ).real
          {p : ℝ × ℝ |
            p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
              y * Real.log N < p.1 + p.2} := by
    simpa [E, mul_div_assoc', div_mul_eq_mul_div] using
      laplacePairMeasure_joint_tail_lower hμ x y hδ hN
  have hpos_prob :
      0 < (laplacePairMeasure μ).real
        {p : ℝ × ℝ |
          p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
            y * Real.log N < p.1 + p.2} :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.exp_pos _)) hlb
  have hub :
      (laplacePairMeasure μ).real
          {p : ℝ × ℝ |
            p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
              y * Real.log N < p.1 + p.2} ≤
        (δ * Real.log N) * Real.exp (-(E - (1 + μ) * δ) * Real.log N) :=
    laplacePairMeasure_joint_tail_upper hμ x y hδ hN
  have h1 := log_div_log_ge_of_mul_exp_le (by positivity : 0 < (δ / 2) * Real.log N) hN hlb
  have h2 := log_div_log_le_of_le_mul_exp (by positivity : 0 < δ * Real.log N) hpos_prob hN hub
  refine ⟨?_, ?_⟩ <;> linarith

/-- Second asymptotic of `\eqref{eq:tail}` (lower $\liminf$ bound):
the normalized log-probability $\log \mathbb{P}(X \in [(x-\delta)\log N, (x+\delta)\log N],
X+Y > y\log N) / \log N$ has $\liminf \ge -(|x| + \mu(y-x)_+) - (1+\mu)\delta$ as $N \to \infty$.
-/
theorem laplacePairMeasure_joint_tail_liminf {μ : ℝ} (hμ : 0 < μ) (x y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    -(|x| + μ * max (y - x) 0) - (1 + μ) * δ ≤
      Filter.liminf
        (fun N : ℝ ↦
          Real.log ((laplacePairMeasure μ).real
            {p : ℝ × ℝ |
              p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
                y * Real.log N < p.1 + p.2}) /
            Real.log N)
        atTop := by
  let u : ℝ → ℝ := fun N ↦
    Real.log ((laplacePairMeasure μ).real
      {p : ℝ × ℝ |
        p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
          y * Real.log N < p.1 + p.2}) /
      Real.log N
  let E : ℝ := |x| + μ * max (y - x) 0
  have hbds := joint_tail_eventually_bounds hμ x y hδ
  have hhigh : ∀ᶠ N : ℝ in atTop, u N ≤ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    have := isProbabilityMeasure_laplacePairMeasure hμ
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos measureReal_nonneg measureReal_le_one) (Real.log_pos hN).le
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) u := by
    refine ⟨0, fun b hb ↦ ?_⟩
    rw [eventually_map] at hb
    obtain ⟨N, hbN, hN0⟩ := (hb.and hhigh).exists
    exact le_trans hbN hN0
  have htend :
      Tendsto (fun N : ℝ ↦ Real.log ((δ / 2) * Real.log N) / Real.log N - E - (1 + μ) * δ)
        atTop (𝓝 (-E - (1 + μ) * δ)) := by
    have h0 := tendsto_log_mul_log_div_log (half_pos hδ)
    simpa [sub_eq_add_neg, add_assoc] using (h0.sub_const E).sub_const ((1 + μ) * δ)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ N : ℝ in atTop, -E - (1 + μ) * δ - ε ≤ u N := by
    have h1 := htend.eventually (eventually_ge_nhds (by linarith : -E - (1 + μ) * δ - ε <
      -E - (1 + μ) * δ))
    filter_upwards [h1, hbds] with N hN1 hN2
    exact le_trans hN1 hN2.1
  linarith [le_liminf_of_le hcob hev]

/-- Second asymptotic of `\eqref{eq:tail}` (upper $\limsup$ bound):
the normalized log-probability $\log \mathbb{P}(X \in [(x-\delta)\log N, (x+\delta)\log N],
X+Y > y\log N) / \log N$ has $\limsup \le -(|x| + \mu(y-x)_+) + (1+\mu)\delta$ as $N \to \infty$.
-/
theorem laplacePairMeasure_joint_tail_limsup {μ : ℝ} (hμ : 0 < μ) (x y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.limsup
        (fun N : ℝ ↦
          Real.log ((laplacePairMeasure μ).real
            {p : ℝ × ℝ |
              p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
                y * Real.log N < p.1 + p.2}) /
            Real.log N)
        atTop ≤
      -(|x| + μ * max (y - x) 0) + (1 + μ) * δ := by
  let u : ℝ → ℝ := fun N ↦
    Real.log ((laplacePairMeasure μ).real
      {p : ℝ × ℝ |
        p.1 ∈ Icc ((x - δ) * Real.log N) ((x + δ) * Real.log N) ∧
          y * Real.log N < p.1 + p.2}) /
      Real.log N
  let E : ℝ := |x| + μ * max (y - x) 0
  have hbds := joint_tail_eventually_bounds hμ x y hδ
  have htend₁ :
      Tendsto (fun N : ℝ ↦ Real.log ((δ / 2) * Real.log N) / Real.log N - E - (1 + μ) * δ)
        atTop (𝓝 (-E - (1 + μ) * δ)) := by
    have h0 := tendsto_log_mul_log_div_log (half_pos hδ)
    simpa [sub_eq_add_neg, add_assoc] using (h0.sub_const E).sub_const ((1 + μ) * δ)
  have htend₂ :
      Tendsto (fun N : ℝ ↦ Real.log (δ * Real.log N) / Real.log N - E + (1 + μ) * δ)
        atTop (𝓝 (-E + (1 + μ) * δ)) := by
    have h0 := tendsto_log_mul_log_div_log hδ
    simpa [sub_eq_add_neg, add_assoc] using (h0.sub_const E).add_const ((1 + μ) * δ)
  have hbd_below : ∀ᶠ N : ℝ in atTop, -E - (1 + μ) * δ - 1 ≤ u N := by
    have h1 := htend₁.eventually (eventually_ge_nhds (by linarith : -E - (1 + μ) * δ - 1 <
      -E - (1 + μ) * δ))
    filter_upwards [h1, hbds] with N hN1 hN2
    exact le_trans hN1 hN2.1
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) u := by
    refine ⟨-E - (1 + μ) * δ - 1, fun b hb ↦ ?_⟩
    rw [eventually_map] at hb
    obtain ⟨N, hNb, hNlow⟩ := (hb.and hbd_below).exists
    exact le_trans hNlow hNb
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ N : ℝ in atTop, u N ≤ -E + (1 + μ) * δ + ε := by
    have h2 := htend₂.eventually (eventually_le_nhds (by linarith : -E + (1 + μ) * δ <
      -E + (1 + μ) * δ + ε))
    filter_upwards [h2, hbds] with N hN2 hN1
    exact le_trans hN1.2 hN2
  linarith [limsup_le_of_le hcob hev]

private lemma laplaceMeasure_std_Ioi_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    TauCeti.Probability.laplaceMeasure 0 1 (Ioi y) = ENNReal.ofReal (1 - Real.exp y / 2) := by
  have := prob_laplace_std
  have hreal : (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi y) = 1 - Real.exp y / 2 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic,
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le zero_lt_one (μ := 0) hy]
    simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Ioi y)), ← measureReal_def, hreal]

private lemma lintegral_laplace_std_ofReal {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ)
    (hf : Measurable f) (hf0 : ∀ x ∈ s, 0 ≤ f x) {g : ℝ → ℝ} (hg : IntegrableOn g s)
    (heq : ∀ x ∈ s, TauCeti.Probability.laplacePDFReal 0 1 x * f x = g x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) ∂TauCeti.Probability.laplaceMeasure 0 1 =
      ENNReal.ofReal (∫ x in s, g x) := by
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (TauCeti.Probability.measurable_laplacePDF 0 1) hf.ennreal_ofReal hs]
  have hcongr :
      ∫⁻ x in s, (TauCeti.Probability.laplacePDF 0 1 * fun x ↦ ENNReal.ofReal (f x)) x ∂volume =
        ∫⁻ x in s, ENNReal.ofReal (g x) ∂volume := by
    refine setLIntegral_congr_fun hs fun x hx ↦ ?_
    simp only [Pi.mul_apply, TauCeti.Probability.laplacePDF_eq_ofReal]
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.laplacePDFReal_nonneg 0 1 x), heq x hx]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg
    ((ae_restrict_mem hs).mono fun x hx ↦ heq x hx ▸ mul_nonneg
      (TauCeti.Probability.laplacePDFReal_nonneg 0 1 x) (hf0 x hx))]

private lemma laplacePairMeasure_one_fst_mem {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    laplacePairMeasure 1 {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} =
      ∫⁻ x in s, (TauCeti.Probability.laplaceMeasure 0 1) (Ioi (t - x))
        ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  have := prob_laplace_std
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} :=
    (hs.preimage measurable_fst).inter (measurableSet_sum_gt t)
  rw [laplacePairMeasure_def, inv_one, Measure.prod_apply hmeas, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : x ∈ s
  · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} = Ioi (t - x) := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ ⟨hxs, by linarith⟩⟩
    rw [indicator_of_mem hxs, hpre]
  · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} = ∅ := by ext y; simp [hxs]
    rw [indicator_of_notMem hxs, hpre, measure_empty]

private lemma laplacePDFReal_std_mul_half_exp (x t : ℝ) :
    TauCeti.Probability.laplacePDFReal 0 1 x * (Real.exp (-(t - x)) / 2) =
      (1 / 4 : ℝ) * Real.exp (-t) * Real.exp (x - |x|) := by
  simp only [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, mul_one]
  have hexp : Real.exp (-|x|) * Real.exp (-(t - x)) = Real.exp (-t) * Real.exp (x - |x|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc 2⁻¹ * Real.exp (-|x|) * (Real.exp (-(t - x)) / 2)
      = (1 / 4 : ℝ) * (Real.exp (-|x|) * Real.exp (-(t - x))) := by ring
    _ = (1 / 4 : ℝ) * Real.exp (-t) * Real.exp (x - |x|) := by rw [hexp]; ring

private lemma laplacePairMeasure_one_le_and_sum_gt {b t : ℝ} (hbt : b ≤ t) :
    laplacePairMeasure 1 {p : ℝ × ℝ | p.1 ∈ Iic b ∧ t < p.1 + p.2} =
      ENNReal.ofReal (if b ≤ 0 then (1 / 8 : ℝ) * Real.exp (2 * b - t)
        else (1 / 8 + b / 4) * Real.exp (-t)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(t - x)) / 2
  have hf : Measurable f := ((measurable_const.sub measurable_id).neg).exp.div_const 2
  have hIic {a : ℝ} (ha : a ≤ 0) :
      ∫⁻ x in Iic a, ENNReal.ofReal (f x) ∂TauCeti.Probability.laplaceMeasure 0 1 =
        ENNReal.ofReal ((1 / 8 : ℝ) * Real.exp (2 * a - t)) := by
    rw [lintegral_laplace_std_ofReal measurableSet_Iic f hf (fun _ _ ↦ by positivity)
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) a).const_mul
        ((1 / 4 : ℝ) * Real.exp (-t)))
      (fun x hx ↦ by
        rw [laplacePDFReal_std_mul_half_exp, abs_of_nonpos (hx.trans ha)]; congr 2; ring),
      integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) a]
    congr 1
    have : Real.exp (-t) * Real.exp (2 * a) = Real.exp (2 * a - t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [laplacePairMeasure_one_fst_mem measurableSet_Iic t,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦
      laplaceMeasure_std_Ioi_apply (by linarith [show x ≤ b from hx])]
  split_ifs with hb
  · exact hIic hb
  · have hb0 : 0 ≤ b := le_of_not_ge hb
    have hIoc :
        ∫⁻ x in Ioc 0 b, ENNReal.ofReal (f x) ∂TauCeti.Probability.laplaceMeasure 0 1 =
          ENNReal.ofReal ((b / 4 : ℝ) * Real.exp (-t)) := by
      rw [lintegral_laplace_std_ofReal measurableSet_Ioc f hf (fun _ _ ↦ by positivity)
        (integrableOn_const (C := (1 / 4 : ℝ) * Real.exp (-t)) (hs := by simp))
        (fun x hx ↦ by
          rw [laplacePDFReal_std_mul_half_exp, abs_of_pos hx.1, sub_self, Real.exp_zero, mul_one]),
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hb0, smul_eq_mul]
      congr 1; ring
    rw [← Iic_union_Ioc_eq_Iic hb0, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
      hIic le_rfl, hIoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [mul_zero, zero_sub]; ring

/-- Exact tail probability $\mathbb{P}(X + Y > t) = (\frac{1}{2} + \frac{t}{4}) e^{-t}$ at
$\mu = 1$ and $t \ge 0$. -/
theorem laplacePairMeasure_one_sum_gt_eq {t : ℝ} (ht : 0 ≤ t) :
    (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2} = (1 / 2 + t / 4) * Real.exp (-t) := by
  have := isProbabilityMeasure_laplacePairMeasure zero_lt_one
  have hunion : {p : ℝ × ℝ | t < p.1 + p.2} =
      {p : ℝ × ℝ | p.1 ∈ Iic t ∧ t < p.1 + p.2} ∪ {p : ℝ × ℝ | p.1 ∈ Ioi t ∧ t < p.1 + p.2} := by
    ext p; simp only [mem_ofPred_eq, mem_Iic, mem_Ioi, mem_union]
    exact ⟨fun h ↦ (le_or_gt p.1 t).imp (fun h1 ↦ ⟨h1, h⟩) (fun h1 ↦ ⟨h1, h⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hdisj : Disjoint {p : ℝ × ℝ | p.1 ∈ Iic t ∧ t < p.1 + p.2}
      {p : ℝ × ℝ | p.1 ∈ Ioi t ∧ t < p.1 + p.2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1
  have hint₁ : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-1 * x)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t).const_mul _
  have hint₂ : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp t * Real.exp (-2 * x)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) t).const_mul _
  let f : ℝ → ℝ := fun x ↦ 1 - Real.exp (t - x) / 2
  have hgt :
      laplacePairMeasure 1 {p : ℝ × ℝ | p.1 ∈ Ioi t ∧ t < p.1 + p.2} =
        ENNReal.ofReal ((3 / 8 : ℝ) * Real.exp (-t)) := by
    rw [laplacePairMeasure_one_fst_mem measurableSet_Ioi t,
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        laplaceMeasure_std_Ioi_of_nonpos (by linarith [show t < x from hx]),
      lintegral_laplace_std_ofReal measurableSet_Ioi f
        (measurable_const.sub ((measurable_const.sub measurable_id).exp.div_const 2))
        (fun x (hx : t < x) ↦ by
          have : Real.exp (t - x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          dsimp only [f]; linarith)
        (hint₁.sub hint₂) (fun x (hx : t < x) ↦ ?_)]
    · simp only [Pi.sub_apply]
      rw [integral_sub hint₁ hint₂, integral_const_mul, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t,
        integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) t]
      have h1 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-1 * t) = Real.exp (-t) := by congr 1; ring
      congr 1; rw [h2]; linarith
    · simp only [f, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one,
        mul_one]
      rw [abs_of_pos (ht.trans_lt hx)]
      have h1 : Real.exp (-x) * Real.exp (t - x) = Real.exp t * Real.exp (-2 * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-1 * x) = Real.exp (-x) := by congr 1; ring
      calc 2⁻¹ * Real.exp (-x) * (1 - Real.exp (t - x) / 2)
          = (1 / 2 : ℝ) * Real.exp (-x) - (1 / 4 : ℝ) * (Real.exp (-x) * Real.exp (t - x)) := by
            ring
        _ = (1 / 2 : ℝ) * Real.exp (-1 * x) - (1 / 4 : ℝ) * Real.exp t * Real.exp (-2 * x) := by
            rw [h2, h1]; ring
  have hle :
      laplacePairMeasure 1 {p : ℝ × ℝ | p.1 ∈ Iic t ∧ t < p.1 + p.2} =
        ENNReal.ofReal ((1 / 8 + t / 4) * Real.exp (-t)) := by
    rw [laplacePairMeasure_one_le_and_sum_gt (b := t) le_rfl]
    split_ifs with ht0
    · obtain rfl : t = 0 := le_antisymm ht0 ht; congr 1; norm_num
    · rfl
  rw [measureReal_def, hunion,
    measure_union hdisj
      ((measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_sum_gt t)),
    hle, hgt, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma tendsto_const_div_linear (a b c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ a / (b + c * t)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_left atTop b (tendsto_id.const_mul_atTop hc))

/-- Conditional uniform convergence remark at $\mu = 1$ (Section S.1, `luckyArXiv.tex:710-712`):
for $X, Y$ i.i.d. $\mathrm{Laplace}(0, 1)$ and $c > 0$, the conditional distribution of
$X / (c \log N)$ given $X + Y > c \log N$ converges weakly to $\mathrm{Uniform}([0, 1])$ as
$N \to \infty$. -/
theorem laplacePairMeasure_one_cond_le_tendsto {c u : ℝ} (hc : 0 < c) :
    Tendsto
      (fun N : ℝ ↦
        (laplacePairMeasure 1).real
            {p : ℝ × ℝ | p.1 ≤ u * (c * Real.log N) ∧ c * Real.log N < p.1 + p.2} /
          (laplacePairMeasure 1).real {p : ℝ × ℝ | c * Real.log N < p.1 + p.2})
      atTop (𝓝 (max 0 (min u 1))) := by
  have := isProbabilityMeasure_laplacePairMeasure zero_lt_one
  have := prob_laplace_std
  let q : ℝ → ℝ := fun t ↦
    (laplacePairMeasure 1).real {p : ℝ × ℝ | p.1 ∈ Iic (u * t) ∧ t < p.1 + p.2} /
      (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2}
  have hq : Tendsto q atTop (𝓝 (max 0 (min u 1))) := by
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [max_eq_left (min_le_of_left_le hu0)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_const_div_linear 1 4 2 (by norm_num))
        (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hnum : (laplacePairMeasure 1).real {p : ℝ × ℝ | p.1 ∈ Iic (u * t) ∧ t < p.1 + p.2} =
          (1 / 8 : ℝ) * Real.exp (2 * u * t - t) := by
        rw [measureReal_def, laplacePairMeasure_one_le_and_sum_gt (by nlinarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd (mul_nonpos_of_nonpos_of_nonneg hu0 ht.le) h),
          ENNReal.toReal_ofReal (by positivity)]
        congr 2; ring
      have hexp : Real.exp (2 * u * t - t) = Real.exp (2 * u * t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1
      dsimp only [q]
      rw [hnum, laplacePairMeasure_one_sum_gt_eq ht.le, hexp]
      have hquot :
          ((1 / 8 : ℝ) * (Real.exp (2 * u * t) * Real.exp (-t))) /
              ((1 / 2 + t / 4) * Real.exp (-t)) =
            Real.exp (2 * u * t) / (4 + 2 * t) := by
        have := (Real.exp_pos (-t)).ne'; field_simp; norm_num
      rw [hquot]
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by linarith)
    · rcases le_or_gt u 1 with hu1 | hu1
      · rw [min_eq_left hu1, max_eq_right hu0.le]
        have hlim : Tendsto (fun t : ℝ ↦ u + (1 - 4 * u) / (4 + 2 * t)) atTop (𝓝 u) := by
          simpa using (tendsto_const_nhds (x := u)).add
            (tendsto_const_div_linear (1 - 4 * u) 4 2 (by norm_num))
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hnum : (laplacePairMeasure 1).real {p : ℝ × ℝ | p.1 ∈ Iic (u * t) ∧ t < p.1 + p.2} =
            (1 / 8 + u * t / 4) * Real.exp (-t) := by
          rw [measureReal_def, laplacePairMeasure_one_le_and_sum_gt (by nlinarith),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mul_pos hu0 ht))),
            ENNReal.toReal_ofReal (by positivity)]
        dsimp only [q]
        rw [hnum, laplacePairMeasure_one_sum_gt_eq ht.le]
        have := (Real.exp_pos (-t)).ne'; field_simp; ring
      · rw [min_eq_right hu1.le, max_eq_right zero_le_one]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub (tendsto_const_div_linear 2 2 1 zero_lt_one))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hden := laplacePairMeasure_one_sum_gt_eq ht.le
          have hden_pos : 0 < (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2} := by
            rw [hden]; positivity
          have hcov : {p : ℝ × ℝ | t < p.1 + p.2} ⊆
              {p : ℝ × ℝ | p.1 ∈ Iic (u * t) ∧ t < p.1 + p.2} ∪ (Ioi (u * t) ×ˢ univ) := by
            rintro ⟨x, y⟩ hxy
            exact (le_or_gt x (u * t)).imp (fun hx ↦ ⟨hx, hxy⟩) (fun hx ↦ ⟨hx, mem_univ y⟩)
          have hsub := (measureReal_mono hcov (measure_ne_top (laplacePairMeasure 1) _)).trans
            (measureReal_union_le _ _)
          have htail : (laplacePairMeasure 1).real (Ioi (u * t) ×ˢ univ) =
              (1 / 2 : ℝ) * Real.exp (-u * t) := by
            rw [laplacePairMeasure_def, inv_one, measureReal_prod_prod,
              TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (μ :=
                0) (by positivity),
              measureReal_def, measure_univ, ENNReal.toReal_one]
            have hexp_neg : -(u * t - 0) / 1 = -u * t := by ring
            rw [hexp_neg]; ring
          rw [htail] at hsub
          have hdiv := div_le_div_of_nonneg_right hsub hden_pos.le
          rw [div_self hden_pos.ne', add_div] at hdiv
          have hexp_split : Real.exp (-u * t) = Real.exp (-(u - 1) * t) * Real.exp (-t) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp :
              ((1 / 2 : ℝ) * Real.exp (-u * t)) /
                  (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2} ≤
                2 / (2 + t) := by
            rw [hden, hexp_split]
            have hquot :
                ((1 / 2 : ℝ) * (Real.exp (-(u - 1) * t) * Real.exp (-t))) /
                    ((1 / 2 + t / 4) * Real.exp (-t)) =
                  2 * Real.exp (-(u - 1) * t) / (2 + t) := by
              have := (Real.exp_pos (-t)).ne'; field_simp; ring
            rw [hquot]
            exact div_le_div_of_nonneg_right
              (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(u - 1) * t ≤ 0)])
              (by linarith)
          dsimp only [q]
          linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hden_pos : 0 < (laplacePairMeasure 1).real {p : ℝ × ℝ | t < p.1 + p.2} := by
            rw [laplacePairMeasure_one_sum_gt_eq ht.le]; positivity
          exact (div_le_one hden_pos).mpr
            (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top (laplacePairMeasure 1) _))
  exact hq.comp (Real.tendsto_log_atTop.const_mul_atTop hc)

end Papers.arxiv_2503_21849

end
