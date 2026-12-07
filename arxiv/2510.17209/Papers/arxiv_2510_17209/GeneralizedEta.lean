module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.ModularForms.GeneralizedEta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Papers.arxiv_2510_17209.ModularCusps
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Eta
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

import PaperLib.NumberTheory.ModularForms.EtaMultiplier
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Data.Int.GCD

/-!
# Generalized Dedekind Eta Functions and Cusp-Order Asymptotics

This module formalizes the paper-specific Dedekind eta specializations, level-$N$ generalized
eta-products, Robins's cusp-order formula (Theorem 2.3), and the generator transformation laws under
$T$ and $L_N = \begin{pmatrix} 1 & 0 \\ N & 1 \end{pmatrix}$ from Section 2.2 of Chen and Xu
(*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*, `arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

1. **Scaled Dedekind eta $\eta_m$ and generalized eta-products**:
   reuses `Rat.periodicBernoulli 2` / `Real.periodicBernoulli 2` (from
   `PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli`) and
   `ModularForm.generalizedEta` (from `PaperLib.NumberTheory.ModularForms.GeneralizedEta`), and
   defines $\eta_m(\tau) = \eta(m\tau)$ (`etaM`), the canonical holomorphic square root
   $\eta_{\delta/2}(\tau) / \eta_\delta(\tau)$ at $2g = \delta$ (`generalizedEtaHalf`), and
   level-$N$ generalized Dedekind eta-products
   $\prod_{\delta \mid N,\, 0 < g < \delta} \eta_{\delta, g}(\tau)^{r_{\delta, g}}$
   (`generalizedEtaProduct`).
2. **Robins's cusp-order formula (Theorem 2.3)**:
   `generalizedEtaCuspOrder`, `tendsto_log_norm_generalizedEta_cusp` (via
   `ModularForm.generalizedEta_tendsto_log_norm_div_log_norm_q`), and
   `tendsto_norm_generalizedEtaProduct_cusp`, proving that at any cusp
   $a / c = \gamma \cdot \infty$ ($\gamma \in \mathrm{SL}_2(\mathbb{Z})$) and $0 < g < \delta$,
   $\eta_{\delta, g}(\gamma \cdot \tau)$ has exact logarithmic $q$-order
   $\frac{\varepsilon^2}{2\delta} P_2(a g / \varepsilon)$ where $\varepsilon = \gcd(\delta, c)$.
3. **Robins's modularity predicate and parabolic generator transformations**:
   `RobinsExponentCond`, `RobinsModularityCond`, `lowerMat`, `generalizedEtaProduct_T_smul`, and
   `generalizedEtaProduct_lowerMat_smul`.

## Main declarations

* `Papers.arxiv_2510_17209.etaM`, `Papers.arxiv_2510_17209.generalizedEtaHalf`,
  `Papers.arxiv_2510_17209.generalizedEtaFactor`,
  `Papers.arxiv_2510_17209.generalizedEtaProduct`.
* `Papers.arxiv_2510_17209.generalizedEtaCuspOrder`,
  `Papers.arxiv_2510_17209.tendsto_log_norm_generalizedEta_cusp`,
  `Papers.arxiv_2510_17209.tendsto_norm_generalizedEtaProduct_cusp`.
* `Papers.arxiv_2510_17209.RobinsExponentCond`,
  `Papers.arxiv_2510_17209.RobinsModularityCond`, `Papers.arxiv_2510_17209.lowerMat`,
  `Papers.arxiv_2510_17209.generalizedEtaProduct_T_smul`,
  `Papers.arxiv_2510_17209.generalizedEtaProduct_lowerMat_smul`.

## Source correspondence

Corresponds to Section 2.2 (`\subsection{Modular functions}`) of
`sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

* Equation (2.4) and equation (2.5):
  `etaM`, `ModularForm.generalizedEta` (with `Rat.periodicBernoulli 2`),
  `generalizedEtaHalf`, `generalizedEtaFactor`, `generalizedEtaProduct`.
* Theorem 2.3 (`\label{Thm-2.3}`, Robins 1994 Theorem 2): `generalizedEtaCuspOrder`,
  `tendsto_log_norm_generalizedEta_cusp`, `tendsto_norm_generalizedEtaProduct_cusp`.
* Theorem 2.1 (`\label{Thm-2.1}`, Robins 1994 Theorem 3, hypotheses and parabolic generators):
  `RobinsExponentCond`, `RobinsModularityCond`, `generalizedEtaProduct_T_smul`,
  `generalizedEtaProduct_lowerMat_smul`.

## Implementation notes

In equation (2.4), the shorthand
$\prod_{m \equiv \pm g \pmod \delta} (1 - q^m)$ denotes the two-branch product
$(q^g; q^\delta)_\infty (q^{\delta - g}; q^\delta)_\infty$ for all $0 < g < \delta$ as in Robins
(1994, eq. (1)), so that at $g = \delta / 2$ one has
$\eta_{\delta, \delta / 2}(\tau) = (\eta_{\delta / 2}(\tau) / \eta_\delta(\tau))^2$ and half-integer
exponents $r_{\delta, \delta / 2} \in \frac{1}{2}\mathbb{Z}$ define single-valued modular functions
satisfying Theorems 2.1 and 2.3. For Theorem 2.2(ii), see `ModularCusps.lean` and
`Papers/arxiv_2510_17209/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_17209

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularGroup
  MulAction Subgroup TauCeti
open _root_.UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

private lemma coe_SL_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
  have hdet_pos : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
  simp [num, denom]

private lemma denom_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [denom]

/-! ### 1. Periodic Bernoulli Helpers, Scaled Dedekind Eta, and Generalized Eta-Products -/

section GeneralizedEtaDefs

private lemma bernoulliPeriod2_eq_real_periodicBernoulli (t : ℝ) :
    ModularForm.bernoulliPeriod2 t = Real.periodicBernoulli 2 t := by
  rw [ModularForm.bernoulliPeriod2_def, Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]

private lemma periodicBernoulli_two_half {δ g : ℕ} (hg0 : 0 < g) (h2g : 2 * g = δ) :
    Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) = -1 / 12 := by
  apply Rat.cast_injective (α := ℝ)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0.ne'
  have hδ_eq : (δ : ℝ) = 2 * (g : ℝ) := by exact_mod_cast h2g.symm
  rw [Real.periodicBernoulli_ratCast, Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
  push_cast
  rw [hδ_eq, show (g : ℝ) / (2 * (g : ℝ)) = 1 / 2 by field_simp [hg_ne],
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, _root_.bernoulliFun_two]
  norm_num

private lemma bernoulliFun_two_nat_div {δ g : ℕ} (hg0 : 0 < g) (hgd : g < δ) :
    bernoulliFun 2 (((g : ℤ) : ℝ) / (δ : ℝ)) =
      (Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) : ℝ) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (lt_trans hg0 hgd)
  have hlo : (0 : ℝ) ≤ (g : ℝ) / (δ : ℝ) := div_nonneg (Nat.cast_nonneg g) hδ_pos.le
  have hhi : (g : ℝ) / (δ : ℝ) < 1 := (div_lt_one hδ_pos).mpr (Nat.cast_lt.mpr hgd)
  rw [Int.cast_natCast, Real.periodicBernoulli_ratCast,
    Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
  push_cast
  rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

/-- The scaled Dedekind eta function $\eta_m(\tau) = \eta(m \tau)$ on $\mathbb{H}$ for $m \ge 1$. -/
@[expose] noncomputable def etaM (m : ℕ) (τ : ℍ) : ℂ :=
  ModularForm.eta ((m : ℂ) * (τ : ℂ))

/-- Definitional unfolding of `etaM`. -/
theorem etaM_def (m : ℕ) (τ : ℍ) :
    etaM m τ = ModularForm.eta ((m : ℂ) * (τ : ℂ)) :=
  rfl

/-- Nonvanishing of $\eta_m(\tau)$ on $\mathbb{H}$ for $m \ge 1$. -/
theorem etaM_ne_zero {m : ℕ} (hm : 0 < m) (τ : ℍ) : etaM m τ ≠ 0 :=
  ModularForm.eta_ne_zero (by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) τ.im_pos)

/-- Holomorphy of $\eta_m$ on $\mathbb{H}$ for $m \ge 1$. -/
theorem mdifferentiable_etaM {m : ℕ} (hm : 0 < m) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (etaM m) := by
  intro τ
  have him : ((m : ℂ) * (τ : ℂ)) ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) τ.im_pos
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ ModularForm.eta ((m : ℂ) * z)) (τ : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet him).comp (τ : ℂ)
      (differentiableAt_id.const_mul (m : ℂ))
  exact hd.mdifferentiableAt.comp τ τ.mdifferentiable_coe

/-- Product expansion of $\eta_m(\tau)$ for $m \ge 1$:
$\eta_m(\tau) = e^{2\pi i m \tau / 24} (q^m; q^m)_\infty$ with $q = e^{2\pi i \tau}$. -/
theorem etaM_eq_cexp_mul_qPochhammerInf {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    etaM m τ =
      cexp (2 * π * I * (m : ℂ) * (τ : ℂ) / 24) *
        qPochhammerInf (cexp (2 * π * I * (τ : ℂ)) ^ m) (cexp (2 * π * I * (τ : ℂ)) ^ m) := by
  rw [etaM, TauCeti.ModularForm.eta_eq_exp_mul_tprod, qPochhammerInf_def]
  have hq : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = cexp (2 * π * I * (τ : ℂ)) ^ m := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hq]
  have hprod : (∏' n : ℕ, (1 - (cexp (2 * π * I * (τ : ℂ)) ^ m) ^ (n + 1))) =
      (1 - cexp (2 * π * I * (τ : ℂ)) ^ m) *
        ∏' n : ℕ, (1 - (cexp (2 * π * I * (τ : ℂ)) ^ m) ^ (n + 1) *
          cexp (2 * π * I * (τ : ℂ)) ^ m) := by
    have hq_lt : ‖cexp (2 * π * I * (τ : ℂ)) ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (_root_.UpperHalfPlane.norm_exp_two_pi_I_lt_one τ) hm.ne'
    have hshift := tprod_one_sub_pow_mul_eq hq_lt (1 : ℂ)
    simp only [mul_one] at hshift
    exact hshift.trans (congrArg ((1 - cexp (2 * π * I * (τ : ℂ)) ^ m) * ·)
      (tprod_congr fun n ↦ by ring))
  rw [hprod]
  congr 1; congr 1; ring

/-- Canonical holomorphic square root $\eta_{\delta / 2}(\tau) / \eta_\delta(\tau)$ of
$\eta_{\delta, \delta / 2}(\tau)$ when $\delta$ is even, used to evaluate half-integer powers
$r_{\delta, \delta / 2} \in \frac{1}{2}\mathbb{Z}$ unambiguously on $\mathbb{H}$. -/
@[expose] noncomputable def generalizedEtaHalf (δ : ℕ) (τ : ℍ) : ℂ :=
  etaM (δ / 2) τ / etaM δ τ

/-- Definitional unfolding of `generalizedEtaHalf`. -/
theorem generalizedEtaHalf_def (δ : ℕ) (τ : ℍ) :
    generalizedEtaHalf δ τ = etaM (δ / 2) τ / etaM δ τ :=
  rfl

/-- When $0 < g$ and $2 g = \delta$, `generalizedEtaHalf δ τ` squares to
`ModularForm.generalizedEta δ (g : ℤ) τ`. -/
theorem generalizedEtaHalf_sq_eq_generalizedEta {δ g : ℕ} (hg0 : 0 < g) (h2g : 2 * g = δ)
    (τ : ℍ) :
    generalizedEtaHalf δ τ ^ 2 = ModularForm.generalizedEta δ (g : ℤ) τ := by
  have hδ_pos : 0 < δ := by omega
  have hdiv : δ / 2 = g := by omega
  have hrat : (g : ℝ) / (δ : ℝ) = 1 / 2 := by
    have hδ_eq : (δ : ℝ) = 2 * (g : ℝ) := by exact_mod_cast h2g.symm
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0.ne'
    rw [hδ_eq]; field_simp [hg_ne]
  have him : 0 < ((δ : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hδ_pos) τ.im_pos
  have hhalf_arg : ((δ : ℂ) * (τ : ℂ)) / 2 = (g : ℂ) * (τ : ℂ) := by
    have hδ_c : (δ : ℂ) = 2 * (g : ℂ) := by exact_mod_cast h2g.symm
    rw [hδ_c]; ring
  rw [ModularForm.generalizedEta_eq_neg_siegelFunction hδ_pos (g : ℤ) τ, Int.cast_natCast, hrat,
    TauCeti.ModularForm.siegelFunction_half_zero_eq_eta him, neg_neg, hhalf_arg]
  simp [generalizedEtaHalf, etaM, hdiv]

/-- Nonvanishing of `generalizedEtaHalf δ τ` on $\mathbb{H}$ when $2 \le \delta$. -/
theorem generalizedEtaHalf_ne_zero {δ : ℕ} (hδ : 2 ≤ δ) (τ : ℍ) :
    generalizedEtaHalf δ τ ≠ 0 :=
  div_ne_zero (etaM_ne_zero (by omega) τ) (etaM_ne_zero (by omega) τ)

/-- Holomorphy of `generalizedEtaHalf δ` on $\mathbb{H}$ when $2 \le \delta$. -/
theorem mdifferentiable_generalizedEtaHalf {δ : ℕ} (hδ : 2 ≤ δ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (generalizedEtaHalf δ) := by
  intro τ
  have h1 := (mdifferentiable_etaM (m := δ / 2) (by omega) τ)
  have h2 := (mdifferentiable_etaM (m := δ) (by omega) τ)
  rw [_root_.UpperHalfPlane.mdifferentiableAt_iff] at h1 h2 ⊢
  have hne : (etaM δ ∘ ofComplex) (τ : ℂ) ≠ 0 := by
    simpa [ofComplex_apply] using etaM_ne_zero (m := δ) (by omega) τ
  exact h1.div h2 hne

/-- Single factor $\eta_{\delta, g}(\tau)^r$ in a generalized Dedekind eta-product: equal to
$(\eta_{\delta / 2}(\tau) / \eta_\delta(\tau))^{\mathrm{num}(2 r)}$ when $2 g = \delta$ and
$\eta_{\delta, g}(\tau)^{\mathrm{num}(r)}$ otherwise. -/
@[expose] noncomputable def generalizedEtaFactor (δ g : ℕ) (r : ℚ) (τ : ℍ) : ℂ :=
  if 2 * g = δ then generalizedEtaHalf δ τ ^ (2 * r).num
  else ModularForm.generalizedEta δ (g : ℤ) τ ^ r.num

/-- Definitional unfolding of `generalizedEtaFactor`. -/
theorem generalizedEtaFactor_def (δ g : ℕ) (r : ℚ) (τ : ℍ) :
    generalizedEtaFactor δ g r τ =
      if 2 * g = δ then generalizedEtaHalf δ τ ^ (2 * r).num
      else ModularForm.generalizedEta δ (g : ℤ) τ ^ r.num :=
  rfl

/-- Evaluation of `generalizedEtaFactor` on the midpoint branch $2 g = \delta$ when $r = k / 2$. -/
theorem generalizedEtaFactor_of_two_mul_eq {δ g : ℕ} (h2g : 2 * g = δ) {r : ℚ} {k : ℤ}
    (hr : r = (k : ℚ) / 2) (τ : ℍ) :
    generalizedEtaFactor δ g r τ = generalizedEtaHalf δ τ ^ k := by
  have h2r : 2 * r = (k : ℚ) := by rw [hr]; ring
  rw [generalizedEtaFactor_def, ite_eq_left h2g, h2r, Rat.num_intCast]

/-- Evaluation of `generalizedEtaFactor` off the midpoint branch $2 g \ne \delta$ when $r = k$. -/
theorem generalizedEtaFactor_of_two_mul_ne {δ g : ℕ} (h2g : 2 * g ≠ δ) {r : ℚ} {k : ℤ}
    (hr : r = (k : ℚ)) (τ : ℍ) :
    generalizedEtaFactor δ g r τ = ModularForm.generalizedEta δ (g : ℤ) τ ^ k := by
  rw [generalizedEtaFactor_def, ite_eq_right h2g, hr, Rat.num_intCast]

/-- A generalized Dedekind eta-product of level $N$:
$f(\tau) = \prod_{\delta \mid N,\, 0 < g < \delta} \eta_{\delta, g}(\tau)^{r_{\delta, g}}$. -/
@[expose] noncomputable def generalizedEtaProduct (N : ℕ) (r : ℕ → ℕ → ℚ) (τ : ℍ) : ℂ :=
  ∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ, generalizedEtaFactor δ g (r δ g) τ

/-- Definitional unfolding of `generalizedEtaProduct`. -/
theorem generalizedEtaProduct_def (N : ℕ) (r : ℕ → ℕ → ℚ) (τ : ℍ) :
    generalizedEtaProduct N r τ =
      ∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ, generalizedEtaFactor δ g (r δ g) τ :=
  rfl

/-- Nonvanishing of every generalized Dedekind eta-product on $\mathbb{H}$. -/
theorem generalizedEtaProduct_ne_zero (N : ℕ) (r : ℕ → ℕ → ℚ) (τ : ℍ) :
    generalizedEtaProduct N r τ ≠ 0 := by
  rw [generalizedEtaProduct]
  refine Finset.prod_ne_zero_iff.mpr fun δ _ ↦ Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
  rw [Finset.mem_Ioo] at hg
  dsimp only [generalizedEtaFactor]
  split_ifs with h2g
  · exact zpow_ne_zero _ (generalizedEtaHalf_ne_zero (by omega) τ)
  · exact zpow_ne_zero _ (ModularForm.generalizedEta_ne_zero (by omega)
      (fun h ↦ Nat.not_dvd_of_pos_of_lt hg.1 hg.2 (Int.natCast_dvd_natCast.mp h)) τ)

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Holomorphy of every generalized Dedekind eta-product on $\mathbb{H}$. -/
theorem mdifferentiable_generalizedEtaProduct (N : ℕ) (r : ℕ → ℕ → ℚ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (generalizedEtaProduct N r) := by
  intro τ
  rw [_root_.UpperHalfPlane.mdifferentiableAt_iff]
  change DifferentiableAt ℂ
    (fun z ↦ ∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ,
      generalizedEtaFactor δ g (r δ g) (ofComplex z)) (τ : ℂ)
  refine differentiableAt_finset_prod N.divisors _ fun δ _ ↦ ?_
  refine differentiableAt_finset_prod (Finset.Ioo 0 δ) _ fun g hg ↦ ?_
  rw [Finset.mem_Ioo] at hg
  dsimp only [generalizedEtaFactor]
  split_ifs with h2g
  · have hd : DifferentiableAt ℂ (generalizedEtaHalf δ ∘ ofComplex) (τ : ℂ) :=
      (_root_.UpperHalfPlane.mdifferentiableAt_iff.mp
        (mdifferentiable_generalizedEtaHalf (by omega) τ))
    have hne : (generalizedEtaHalf δ ∘ ofComplex) (τ : ℂ) ≠ 0 := by
      simpa [ofComplex_apply] using generalizedEtaHalf_ne_zero (by omega) τ
    exact hd.zpow (Or.inl hne)
  · have hd : DifferentiableAt ℂ (ModularForm.generalizedEta δ (g : ℤ) ∘ ofComplex) (τ : ℂ) :=
      (_root_.UpperHalfPlane.mdifferentiableAt_iff.mp
        (ModularForm.mdifferentiable_generalizedEta (by omega : 0 < δ) (g : ℤ) τ))
    have hne : (ModularForm.generalizedEta δ (g : ℤ) ∘ ofComplex) (τ : ℂ) ≠ 0 := by
      simpa [ofComplex_apply] using ModularForm.generalizedEta_ne_zero (by omega : 0 < δ)
        (fun h ↦ Nat.not_dvd_of_pos_of_lt hg.1 hg.2 (Int.natCast_dvd_natCast.mp h)) τ
    exact hd.zpow (Or.inl hne)

end GeneralizedEtaDefs

/-! ### 2. Invariant Cusp Order of $\eta_{\delta, g}$ (Robins's Cusp-Order Formula) -/

section CuspOrderAsymptotics

/-- Robins's invariant cusp-order quantity
$\mathrm{ord}(\eta_{\delta, g}(\tau); a / c) = \frac{\varepsilon^2}{2\delta} P_2(a g / \varepsilon)$
at a cusp $\zeta = a / c$ ($\gcd(a, c) = 1$), where $\varepsilon = \gcd(\delta, c)$. -/
@[expose] noncomputable def generalizedEtaCuspOrder (δ g : ℕ) (a c : ℤ) : ℚ :=
  let eps : ℕ := Int.gcd (δ : ℤ) c
  ((eps : ℚ) ^ 2 / (2 * (δ : ℚ))) *
    Rat.periodicBernoulli 2 (((a * (g : ℤ) : ℤ) : ℚ) / (eps : ℚ))

private lemma generalizedEtaCuspOrder_cast (δ g : ℕ) (a c : ℤ) :
    (generalizedEtaCuspOrder δ g a c : ℝ) =
      ((Int.gcd c δ : ℝ) ^ 2 / (2 * δ)) *
        ModularForm.bernoulliPeriod2 (((a * (g : ℤ) : ℤ) : ℝ) / (Int.gcd c δ : ℕ)) := by
  simp only [generalizedEtaCuspOrder, Int.gcd_comm (δ : ℤ) c,
    bernoulliPeriod2_eq_real_periodicBernoulli]
  push_cast
  rfl

private lemma tendsto_norm_generalizedEta_cusp {δ g : ℕ} (hg0 : 0 < g) (hgd : g < δ)
    (γ : SL(2, ℤ)) :
    ∃ c_lim : ℝ, 0 < c_lim ∧
      Tendsto (fun τ : ℍ ↦ ‖ModularForm.generalizedEta δ (g : ℤ) (γ • τ)‖ *
        Real.exp (2 * π * (generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℝ) * τ.im))
        atImInfty (𝓝 c_lim) := by
  have hδ : 0 < δ := lt_trans hg0 hgd
  have hndvd : ¬ ((δ : ℤ) ∣ (g : ℤ)) :=
    fun h ↦ Nat.not_dvd_of_pos_of_lt hg0 hgd (Int.natCast_dvd_natCast.mp h)
  obtain ⟨c₀, hc₀, _, hlim⟩ := ModularForm.generalizedEta_tendsto_mul_exp_neg hδ hndvd γ
  refine ⟨‖c₀‖, norm_pos_iff.mpr hc₀, hlim.norm.congr fun τ ↦ ?_⟩
  rw [norm_mul, Complex.norm_exp]
  congr 2
  have hord : (((Int.gcd (γ 1 0) δ : ℂ) ^ 2 / (2 * δ)) *
      (ModularForm.bernoulliPeriod2
        (((γ 0 0 * (g : ℤ) : ℤ) : ℝ) / (Int.gcd (γ 1 0) δ : ℕ)) : ℂ)) =
      ((generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℝ) : ℂ) := by
    rw [generalizedEtaCuspOrder_cast]; push_cast; rfl
  rw [hord]
  simp [Complex.mul_re, Complex.mul_im, coe_im]
  ring

/-- Robins's logarithmic $q$-order theorem at cusps: for $0 < g < \delta$ and
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ representing the cusp $\zeta = a / c = \gamma \cdot \infty$,
$\lim_{\mathrm{Im}(\tau) \to \infty} \frac{\log \|\eta_{\delta, g}(\gamma \cdot \tau)\|}
{\log \|e^{2\pi i \tau}\|} = \frac{\varepsilon^2}{2\delta} P_2(a g / \varepsilon)$. -/
theorem tendsto_log_norm_generalizedEta_cusp {δ g : ℕ} (hg0 : 0 < g) (hgd : g < δ)
    (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦
      Real.log ‖ModularForm.generalizedEta δ (g : ℤ) (γ • τ)‖ /
        Real.log ‖cexp (2 * π * I * (τ : ℂ))‖)
      atImInfty (𝓝 (generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℝ)) := by
  have hδ : 0 < δ := lt_trans hg0 hgd
  have hndvd : ¬ ((δ : ℤ) ∣ (g : ℤ)) :=
    fun h ↦ Nat.not_dvd_of_pos_of_lt hg0 hgd (Int.natCast_dvd_natCast.mp h)
  rw [generalizedEtaCuspOrder_cast]
  exact ModularForm.generalizedEta_tendsto_log_norm_div_log_norm_q hδ hndvd γ

/-- Integrality / half-integrality condition on exponents $r_{\delta, g}$ of a generalized
Dedekind eta-product: $r_{\delta, g} \in \frac{1}{2}\mathbb{Z}$ when $2 g = \delta$ and
$r_{\delta, g} \in \mathbb{Z}$ otherwise. -/
@[expose] def RobinsExponentCond (N : ℕ) (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
    (2 * g = δ → ∃ k : ℤ, r δ g = (k : ℚ) / 2) ∧
    (2 * g ≠ δ → ∃ k : ℤ, r δ g = (k : ℚ))

private lemma tendsto_finset_prod_pos {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℝ) (L : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < L i) (ht : ∀ i ∈ s, Tendsto (F i) atImInfty (𝓝 (L i))) :
    0 < (∏ i ∈ s, L i) ∧ Tendsto (fun τ : ℍ ↦ ∏ i ∈ s, F i τ) atImInfty (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_lt_one, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨hL_t, ht_t⟩ := ih (fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb))
    simp only [Finset.prod_insert ha]
    exact ⟨mul_pos (hpos a (Finset.mem_insert_self a t)) hL_t,
      (ht a (Finset.mem_insert_self a t)).mul ht_t⟩

private lemma real_exp_int_mul (x : ℝ) (k : ℤ) :
    Real.exp ((k : ℝ) * x) = Real.exp x ^ k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [Real.exp_nat_mul]
  · simp [Real.exp_neg, Real.exp_nat_mul]

/-- Leading absolute-value asymptotic of a level-$N$ generalized Dedekind eta-product at any cusp
$\gamma \cdot \infty$ ($\gamma \in \mathrm{SL}_2(\mathbb{Z})$) under `RobinsExponentCond N r`. -/
theorem tendsto_norm_generalizedEtaProduct_cusp {N : ℕ} {r : ℕ → ℕ → ℚ}
    (hexp : RobinsExponentCond N r) (γ : SL(2, ℤ)) :
    ∃ c_lim : ℝ, 0 < c_lim ∧
      Tendsto (fun τ : ℍ ↦ ‖generalizedEtaProduct N r (γ • τ)‖ *
        Real.exp (2 * π *
          ((∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
            r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℚ) : ℝ) * τ.im))
        atImInfty (𝓝 c_lim) := by
  have hfactor : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      ∃ c_dg : ℝ, 0 < c_dg ∧
        Tendsto (fun τ : ℍ ↦ ‖generalizedEtaFactor δ g (r δ g) (γ • τ)‖ *
          Real.exp (2 * π * ((r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℚ) : ℝ) *
            τ.im)) atImInfty (𝓝 c_dg) := by
    intro δ hδ g hg
    obtain ⟨hg0, hgd⟩ := Finset.mem_Ioo.mp hg
    obtain ⟨c₀, hc₀_pos, ht₀⟩ := tendsto_norm_generalizedEta_cusp hg0 hgd γ
    by_cases h2g : 2 * g = δ
    · obtain ⟨k, hk⟩ := (hexp δ hδ g hg).1 h2g
      have hhalf : ∃ c₁ : ℝ, 0 < c₁ ∧
          Tendsto (fun τ : ℍ ↦ ‖generalizedEtaHalf δ (γ • τ)‖ *
            Real.exp (2 * π * ((generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) / 2 : ℚ) : ℝ) * τ.im))
            atImInfty (𝓝 c₁) := by
        refine ⟨Real.sqrt c₀, Real.sqrt_pos.mpr hc₀_pos, (ht₀.sqrt).congr fun τ ↦ ?_⟩
        have hsq := generalizedEtaHalf_sq_eq_generalizedEta hg0 h2g (γ • τ)
        have hn_sq : ‖ModularForm.generalizedEta δ (g : ℤ) (γ • τ)‖ =
            ‖generalizedEtaHalf δ (γ • τ)‖ ^ 2 := by
          rw [← hsq, norm_pow]
        have hexp_sq : Real.exp (2 * π * (generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℝ) *
            τ.im) = (Real.exp (2 * π *
              ((generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) / 2 : ℚ) : ℝ) * τ.im)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hn_sq, hexp_sq, ← mul_pow,
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      obtain ⟨c₁, hc₁_pos, ht₁⟩ := hhalf
      refine ⟨c₁ ^ k, zpow_pos hc₁_pos k, (ht₁.zpow₀ k (Or.inl hc₁_pos.ne')).congr fun τ ↦ ?_⟩
      rw [generalizedEtaFactor_of_two_mul_eq h2g hk, hk, mul_zpow, norm_zpow, ← real_exp_int_mul]
      congr 2; push_cast; ring
    · obtain ⟨k, hk⟩ := (hexp δ hδ g hg).2 h2g
      refine ⟨c₀ ^ k, zpow_pos hc₀_pos k, (ht₀.zpow₀ k (Or.inl hc₀_pos.ne')).congr fun τ ↦ ?_⟩
      rw [generalizedEtaFactor_of_two_mul_ne h2g hk, hk, mul_zpow, norm_zpow, ← real_exp_int_mul]
      congr 2; push_cast; ring
  have hfactor_all : ∀ δ g : ℕ,
      ∃ c_dg : ℝ, 0 < c_dg ∧
        (δ ∈ N.divisors → g ∈ Finset.Ioo 0 δ →
          Tendsto (fun τ : ℍ ↦ ‖generalizedEtaFactor δ g (r δ g) (γ • τ)‖ *
            Real.exp (2 * π * ((r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℚ) : ℝ) *
              τ.im)) atImInfty (𝓝 c_dg)) := by
    intro δ g
    by_cases hmem : δ ∈ N.divisors ∧ g ∈ Finset.Ioo 0 δ
    · obtain ⟨c_dg, hc_pos, ht⟩ := hfactor δ hmem.1 g hmem.2
      exact ⟨c_dg, hc_pos, fun _ _ ↦ ht⟩
    · exact ⟨1, zero_lt_one, fun hδ hg ↦ absurd ⟨hδ, hg⟩ hmem⟩
  choose C_dg hC_pos hC_tend using hfactor_all
  have hinner : ∀ δ ∈ N.divisors,
      0 < (∏ g ∈ Finset.Ioo 0 δ, C_dg δ g) ∧
      Tendsto (fun τ : ℍ ↦ ∏ g ∈ Finset.Ioo 0 δ,
        ‖generalizedEtaFactor δ g (r δ g) (γ • τ)‖ *
          Real.exp (2 * π * ((r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℚ) : ℝ) *
            τ.im))
        atImInfty (𝓝 (∏ g ∈ Finset.Ioo 0 δ, C_dg δ g)) := fun δ hδ ↦
    tendsto_finset_prod_pos (Finset.Ioo 0 δ) _ _ (fun g _ ↦ hC_pos δ g)
      (fun g hg ↦ hC_tend δ g hδ hg)
  obtain ⟨hprod_pos, hprod_tend⟩ := tendsto_finset_prod_pos N.divisors
    (fun δ : ℕ ↦ fun τ : ℍ ↦ ∏ g ∈ Finset.Ioo 0 δ,
      ‖generalizedEtaFactor δ g (r δ g) (γ • τ)‖ *
        Real.exp (2 * π * ((r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) : ℚ) : ℝ) * τ.im))
    (fun δ : ℕ ↦ ∏ g ∈ Finset.Ioo 0 δ, C_dg δ g)
    (fun δ hδ ↦ (hinner δ hδ).1) (fun δ hδ ↦ (hinner δ hδ).2)
  refine ⟨_, hprod_pos, hprod_tend.congr fun τ ↦ ?_⟩
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  · simp [generalizedEtaProduct]
  · congr 1
    simp only [Rat.cast_sum, Finset.mul_sum, Finset.sum_mul]

end CuspOrderAsymptotics

/-! ### 3. Robins's Modularity Predicate and Parabolic Generator Invariance -/

section ParabolicGenerators

/-- Robins's arithmetic modularity criteria for a generalized Dedekind eta-product
$\prod_{\delta \mid N,\, 0 < g < \delta} \eta_{\delta, g}(\tau)^{r_{\delta, g}}$ of level $N$ to
be a modular function on $\Gamma_1(N)$. -/
@[expose] def RobinsModularityCond (N : ℕ) (r : ℕ → ℕ → ℚ) : Prop :=
  RobinsExponentCond N r ∧
  (∃ m₁ : ℤ,
    (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
      (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g) = 2 * (m₁ : ℚ)) ∧
  (∃ m₂ : ℤ,
    (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
      ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g) = 2 * (m₂ : ℚ))

/-- Lower-triangular parabolic matrix $L_m = \begin{pmatrix} 1 & 0 \\ m & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] def lowerMat (m : ℤ) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => m | 1, 1 => 1, by rw [Matrix.det_fin_two]; simp⟩

@[simp]
theorem lowerMat_zero_zero (m : ℤ) : (lowerMat m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 :=
  rfl

@[simp]
theorem lowerMat_zero_one (m : ℤ) : (lowerMat m : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
  rfl

@[simp]
theorem lowerMat_one_zero (m : ℤ) : (lowerMat m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = m :=
  rfl

@[simp]
theorem lowerMat_one_one (m : ℤ) : (lowerMat m : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 :=
  rfl

/-- Membership $L_N \in \Gamma_1(N)$. -/
theorem lowerMat_mem_Gamma1 (N : ℕ) : lowerMat (N : ℤ) ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [lowerMat]

/-- Additivity of the lower-triangular matrices $L_{m_1} L_{m_2} = L_{m_1 + m_2}$. -/
theorem lowerMat_mul (m₁ m₂ : ℤ) : lowerMat m₁ * lowerMat m₂ = lowerMat (m₁ + m₂) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [lowerMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one]; ring)

/-- Identity $L_0 = 1$ in $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp]
theorem lowerMat_zero : lowerMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerMat, Fin.mk_one]

/-- Integer power formula $L_m^k = L_{k m}$ in $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem lowerMat_zpow (m k : ℤ) : lowerMat m ^ k = lowerMat (k * m) := by
  have hpow : ∀ (x : ℤ) (n : ℕ), lowerMat x ^ n = lowerMat ((n : ℤ) * x) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, lowerMat_mul]
      congr 1; push_cast; ring
  have hinv : ∀ x : ℤ, (lowerMat x)⁻¹ = lowerMat (-x) := fun x ↦
    inv_eq_of_mul_eq_one_right (by rw [lowerMat_mul, add_neg_cancel, lowerMat_zero])
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa [zpow_natCast] using hpow m n
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, hinv, hpow]
    congr 1; ring

private lemma generalizedEtaFactor_smul_eq_cexp_mul {N δ g : ℕ} {r : ℕ → ℕ → ℚ}
    (hexp : RobinsExponentCond N r) (hδ : δ ∈ N.divisors) (hg : g ∈ Finset.Ioo 0 δ)
    {γ : SL(2, ℤ)} {c : ℚ} (τ : ℍ)
    (hhalf : 2 * g = δ →
      generalizedEtaHalf δ (γ • τ) = cexp (π * I * ((c / 2 : ℚ) : ℂ)) * generalizedEtaHalf δ τ)
    (hgen : 2 * g ≠ δ →
      ModularForm.generalizedEta δ (g : ℤ) (γ • τ) =
        cexp (π * I * (c : ℂ)) * ModularForm.generalizedEta δ (g : ℤ) τ) :
    generalizedEtaFactor δ g (r δ g) (γ • τ) =
      cexp (π * I * ((c * r δ g : ℚ) : ℂ)) * generalizedEtaFactor δ g (r δ g) τ := by
  by_cases h2g : 2 * g = δ
  · obtain ⟨k, hk⟩ := (hexp δ hδ g hg).1 h2g
    rw [generalizedEtaFactor_of_two_mul_eq h2g hk, generalizedEtaFactor_of_two_mul_eq h2g hk,
      hhalf h2g, mul_zpow, ← Complex.exp_int_mul, hk]
    congr 2; push_cast; ring
  · obtain ⟨k, hk⟩ := (hexp δ hδ g hg).2 h2g
    rw [generalizedEtaFactor_of_two_mul_ne h2g hk, generalizedEtaFactor_of_two_mul_ne h2g hk,
      hgen h2g, mul_zpow, ← Complex.exp_int_mul, hk]
    congr 2; push_cast; ring

/-- Translation invariance of `generalizedEtaProduct N r` under $T : \tau \mapsto \tau + 1$ when
`RobinsModularityCond N r` holds. -/
theorem generalizedEtaProduct_T_smul {N : ℕ} {r : ℕ → ℕ → ℚ}
    (hmod : RobinsModularityCond N r) (τ : ℍ) :
    generalizedEtaProduct N r (T • τ) = generalizedEtaProduct N r τ := by
  have hT_coe : ((T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    simpa [coe_vadd, add_comm] using (ModularGroup.coe_T_zpow_smul_eq τ (n := 1))
  have hT_vadd : T • τ = ((1 : ℤ) : ℝ) +ᵥ τ := by
    apply UpperHalfPlane.ext
    rw [hT_coe, coe_vadd]
    simp [add_comm]
  have hgen_T : ∀ δ g : ℕ, 0 < g → g < δ →
      ModularForm.generalizedEta δ (g : ℤ) (T • τ) =
        cexp (π * I * ((δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) : ℚ)) *
          ModularForm.generalizedEta δ (g : ℤ) τ := fun δ g hg0 hgd ↦ by
    rw [hT_vadd, ModularForm.generalizedEta_intCast_vadd (lt_trans hg0 hgd) (g : ℤ) 1 τ,
      bernoulliFun_two_nat_div hg0 hgd]
    congr 1; congr 1
    rw [Complex.ofReal_ratCast]
    simp only [Int.cast_one, mul_one, Rat.cast_mul, Rat.cast_natCast]
    ring
  have hhalf_T : ∀ δ g : ℕ, 0 < g → 2 * g = δ →
      generalizedEtaHalf δ (T • τ) =
        cexp (π * I *
          (((δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) / 2 : ℚ) : ℂ)) *
          generalizedEtaHalf δ τ := fun δ g hg0 h2g ↦ by
    dsimp only [generalizedEtaHalf, etaM]
    have h1 : (δ / 2 : ℕ) = g := by omega
    rw [h1, hT_coe, show (g : ℂ) * ((τ : ℂ) + 1) = (g : ℂ) * (τ : ℂ) + ((g : ℤ) : ℂ) by
        push_cast; ring,
      show (δ : ℂ) * ((τ : ℂ) + 1) = (δ : ℂ) * (τ : ℂ) + ((δ : ℤ) : ℂ) by push_cast; ring,
      ModularForm.eta_add_int, ModularForm.eta_add_int, periodicBernoulli_two_half hg0 h2g]
    have hexp : cexp (π * I * ((g : ℤ) : ℂ) / 12) / cexp (π * I * ((δ : ℤ) : ℂ) / 12) =
        cexp (π * I * (((δ : ℚ) * (-1 / 12) / 2 : ℚ) : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1
      have hδ_c : (δ : ℂ) = 2 * (g : ℂ) := by exact_mod_cast h2g.symm
      push_cast; rw [hδ_c]; ring
    have hη_ne : ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ≠ 0 := etaM_ne_zero (by omega) τ
    have he_ne : cexp (π * I * ((δ : ℤ) : ℂ) / 12) ≠ 0 := Complex.exp_ne_zero _
    rw [← hexp]; field_simp [hη_ne, he_ne]
  have hfac_T : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      generalizedEtaFactor δ g (r δ g) (T • τ) =
        cexp (π * I *
          (((δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g : ℚ) : ℂ)) *
          generalizedEtaFactor δ g (r δ g) τ := fun δ hδ g hg ↦ by
    obtain ⟨hg0, hgd⟩ := Finset.mem_Ioo.mp hg
    exact generalizedEtaFactor_smul_eq_cexp_mul hmod.1 hδ hg τ
      (hhalf_T δ g hg0) (fun _ ↦ hgen_T δ g hg0 hgd)
  have hprod_eq : generalizedEtaProduct N r (T • τ) =
      (∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ,
        cexp (π * I *
          (((δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g : ℚ) : ℂ))) *
        generalizedEtaProduct N r τ := by
    dsimp only [generalizedEtaProduct]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun g hg ↦ hfac_T δ hδ g hg
  rw [hprod_eq]
  obtain ⟨m₁, hm₁⟩ := hmod.2.1
  simp only [← Complex.exp_sum, ← Finset.mul_sum, ← Rat.cast_sum, hm₁]
  have h1 : cexp (π * I * ((2 * (m₁ : ℚ) : ℚ) : ℂ)) = 1 := by
    rw [show π * I * ((2 * (m₁ : ℚ) : ℚ) : ℂ) = (m₁ : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, one_mul]

/-- Transformation of `etaM m` under $L_N = \begin{pmatrix} 1 & 0 \\ N & 1 \end{pmatrix}$ for
$m \mid N$ ($m, N \ge 1$). -/
private lemma etaM_lowerMat_smul {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (hdvd : m ∣ N) (τ : ℍ) :
    etaM m (lowerMat (N : ℤ) • τ) =
      cexp (-π * I * ((N / m : ℕ) : ℂ) / 12) *
        Complex.sqrt ((N : ℂ) * (τ : ℂ) + 1) * etaM m τ := by
  set k : ℕ := N / m
  have hk_mul : m * k = N := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hN hdvd) hm
  let τ_m : ℍ := ⟨(m : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) τ.im_pos⟩
  have hsmul_eq : (m : ℂ) * ((lowerMat (N : ℤ) • τ : ℍ) : ℂ) =
      ((lowerMat (k : ℤ) • τ_m : ℍ) : ℂ) := by
    rw [coe_SL_smul_eq, coe_SL_smul_eq]
    change (m : ℂ) * (((1 : ℤ) * (τ : ℂ) + (0 : ℤ)) / (((N : ℤ) : ℂ) * (τ : ℂ) + (1 : ℤ))) =
      ((1 : ℤ) * ((m : ℂ) * (τ : ℂ)) + (0 : ℤ)) / (((k : ℤ) : ℂ) * ((m : ℂ) * (τ : ℂ)) + (1 : ℤ))
    have hN_c : (N : ℂ) = (k : ℂ) * (m : ℂ) := by exact_mod_cast hk_mul.symm.trans (mul_comm m k)
    push_cast; rw [hN_c]; ring
  have hc_pos : 0 < (lowerMat (k : ℤ)) 1 0 := by
    change (0 : ℤ) < (k : ℤ); exact Int.natCast_pos.mpr hk_pos
  have hd_odd : Odd ((lowerMat (k : ℤ)) 1 1) := odd_one
  dsimp only [etaM]
  rw [hsmul_eq, ModularForm.eta_SL_smul_of_odd_d hc_pos hd_odd τ_m]
  have hden : denom (lowerMat (k : ℤ)) τ_m = (N : ℂ) * (τ : ℂ) + 1 := by
    rw [denom_SL_eq]
    have hN_c : (N : ℂ) = (k : ℂ) * (m : ℂ) := by exact_mod_cast hk_mul.symm.trans (mul_comm m k)
    change ((k : ℤ) : ℂ) * ((m : ℂ) * (τ : ℂ)) + ((1 : ℤ) : ℂ) = (N : ℂ) * (τ : ℂ) + 1
    push_cast; rw [hN_c]; ring
  have hmult : ModularForm.etaMultOddD ((lowerMat (k : ℤ)) 0 0) ((lowerMat (k : ℤ)) 0 1)
      ((lowerMat (k : ℤ)) 1 0) ((lowerMat (k : ℤ)) 1 1) =
      cexp (-π * I * (k : ℂ) / 12) := by
    change ModularForm.etaMultOddD 1 0 (k : ℤ) 1 = _
    rw [ModularForm.etaMultOddD_def]
    simp only [Int.natAbs_one, jacobiSym.one_right, Int.cast_one, one_mul]
    congr 1; push_cast; ring
  rw [hden, hmult]

/-- Invariance of `generalizedEtaProduct N r` under $L_N = \begin{pmatrix} 1 & 0 \\ N & 1
\end{pmatrix}$ when `RobinsModularityCond N r` holds ($N \ge 1$). -/
theorem generalizedEtaProduct_lowerMat_smul {N : ℕ} [NeZero N] {r : ℕ → ℕ → ℚ}
    (hmod : RobinsModularityCond N r) (τ : ℍ) :
    generalizedEtaProduct N r (lowerMat (N : ℤ) • τ) = generalizedEtaProduct N r τ := by
  have hN_pos : 0 < N := NeZero.pos N
  have hsieg_mult : ∀ k : ℕ, 0 < k → ∀ (rv : Fin 2 → ℝ) (z : ℍ),
      rv 1 = 0 →
      TauCeti.ModularForm.siegelFunction rv ((lowerMat (k : ℤ) • z : ℍ) : ℂ) =
        cexp (-π * I * (k : ℂ) / 6) * TauCeti.ModularForm.siegelFunction rv (z : ℂ) := by
    intro k hk
    obtain ⟨ε, _, hε_eq⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul (lowerMat (k : ℤ))
    have hvec : ∀ rv : Fin 2 → ℝ, rv 1 = 0 →
        (rv ᵥ* (lowerMat (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) = rv := by
      intro rv hrv1
      ext i; fin_cases i <;>
        simp [lowerMat, vecMul, dotProduct, Fin.sum_univ_two, Fin.mk_one, hrv1]
    have hε_val : ε = cexp (-π * I * (k : ℂ) / 6) := by
      let z₀ : ℍ := ⟨2 * I, by simp⟩
      let w₀ : ℍ := ⟨I, by simp⟩
      have heval := hε_eq ![1 / 2, 0] z₀
      rw [hvec ![1 / 2, 0] rfl] at heval
      have him_z₀ : 0 < (z₀ : ℂ).im := z₀.im_pos
      have him_smul : 0 < ((lowerMat (k : ℤ) • z₀ : ℍ) : ℂ).im := (lowerMat (k : ℤ) • z₀).im_pos
      rw [TauCeti.ModularForm.siegelFunction_half_zero_eq_eta him_smul,
        TauCeti.ModularForm.siegelFunction_half_zero_eq_eta him_z₀] at heval
      have hlhs : ModularForm.eta (((lowerMat (k : ℤ) • z₀ : ℍ) : ℂ) / 2) /
          ModularForm.eta ((lowerMat (k : ℤ) • z₀ : ℍ) : ℂ) =
          cexp (-π * I * (k : ℂ) / 12) *
            (ModularForm.eta ((z₀ : ℂ) / 2) / ModularForm.eta (z₀ : ℂ)) := by
        have h1 := etaM_lowerMat_smul (N := 2 * k) (m := 1) (by omega) one_pos (one_dvd _) w₀
        have h2 := etaM_lowerMat_smul (N := 2 * k) (m := 2) (by omega) two_pos ⟨k, rfl⟩ w₀
        have hsmul2 : (2 : ℂ) * ((lowerMat ((2 * k : ℕ) : ℤ) • w₀ : ℍ) : ℂ) =
            ((lowerMat (k : ℤ) • z₀ : ℍ) : ℂ) := by
          rw [coe_SL_smul_eq, coe_SL_smul_eq]
          change (2 : ℂ) * (((1 : ℤ) * I + (0 : ℤ)) / ((((2 * k : ℕ) : ℤ) : ℂ) * I + (1 : ℤ))) =
            ((1 : ℤ) * (2 * I) + (0 : ℤ)) / (((k : ℤ) : ℂ) * (2 * I) + (1 : ℤ))
          push_cast; ring
        dsimp only [etaM] at h1 h2
        rw [Nat.div_one] at h1
        simp only [Nat.cast_one, one_mul] at h1
        have hz0_1 : (z₀ : ℂ) = (2 : ℂ) * (w₀ : ℂ) := rfl
        rw [Nat.mul_div_cancel_left k two_pos] at h2
        simp only [Nat.cast_ofNat, hsmul2, ← hz0_1] at h2
        have hdiv2 : ((lowerMat (k : ℤ) • z₀ : ℍ) : ℂ) / 2 =
            ((lowerMat ((2 * k : ℕ) : ℤ) • w₀ : ℍ) : ℂ) := by
          rw [← hsmul2]; ring
        have hz0_2 : (z₀ : ℂ) / 2 = (w₀ : ℂ) := by simp [z₀, w₀]
        rw [hdiv2, h1, h2, hz0_2]
        have hsq_ne : Complex.sqrt (((2 * k : ℕ) : ℂ) * (w₀ : ℂ) + 1) ≠ 0 := by
          intro h0
          have hsq := Complex.sq_sqrt (((2 * k : ℕ) : ℂ) * (w₀ : ℂ) + 1)
          rw [h0, zero_pow two_ne_zero] at hsq
          have him0 := congrArg Complex.im hsq
          rw [Complex.zero_im] at him0
          have him_pos : 0 < (((2 * k : ℕ) : ℂ) * (w₀ : ℂ) + 1).im := by
            simpa [w₀, Complex.add_im, Complex.mul_im] using hk
          linarith
        have hη_ne : ModularForm.eta (z₀ : ℂ) ≠ 0 := ModularForm.eta_ne_zero z₀.im_pos
        have he_ne : cexp (-π * I * (k : ℂ) / 12) ≠ 0 := Complex.exp_ne_zero _
        have hexp2 : cexp (-π * I * ((2 * k : ℕ) : ℂ) / 12) =
            cexp (-π * I * (k : ℂ) / 12) * cexp (-π * I * (k : ℂ) / 12) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp2]
        field_simp [hsq_ne, hη_ne, he_ne]
      rw [hlhs, mul_pow, ← Complex.exp_nat_mul,
        show (2 : ℕ) * (-π * I * (k : ℂ) / 12) = -π * I * (k : ℂ) / 6 by push_cast; ring] at heval
      have hq_ne : (ModularForm.eta ((z₀ : ℂ) / 2) / ModularForm.eta (z₀ : ℂ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (div_ne_zero (ModularForm.eta_ne_zero (by simp [z₀]))
          (ModularForm.eta_ne_zero z₀.im_pos))
      apply mul_right_cancel₀ hq_ne
      linear_combination heval
    intro rv z hrv1
    rw [hε_eq rv z, hvec rv hrv1, hε_val]
  have hgen_L : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      ModularForm.generalizedEta δ (g : ℤ) (lowerMat (N : ℤ) • τ) =
        cexp (-π * I * ((N / δ : ℕ) : ℂ) / 6) *
          ModularForm.generalizedEta δ (g : ℤ) τ := fun δ hδ g hg ↦ by
    obtain ⟨hg0, hgd⟩ := Finset.mem_Ioo.mp hg
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hδ_pos : 0 < δ := lt_trans hg0 hgd
    set k : ℕ := N / δ
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hN_pos hδ_dvd) hδ_pos
    have hk_mul : δ * k = N := Nat.mul_div_cancel' hδ_dvd
    let τ_δ : ℍ := ⟨(δ : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hδ_pos) τ.im_pos⟩
    have hsmul_δ : (δ : ℂ) * ((lowerMat (N : ℤ) • τ : ℍ) : ℂ) =
        ((lowerMat (k : ℤ) • τ_δ : ℍ) : ℂ) := by
      rw [coe_SL_smul_eq, coe_SL_smul_eq]
      change (δ : ℂ) * (((1 : ℤ) * (τ : ℂ) + (0 : ℤ)) / (((N : ℤ) : ℂ) * (τ : ℂ) + (1 : ℤ))) =
        ((1 : ℤ) * ((δ : ℂ) * (τ : ℂ)) + (0 : ℤ)) / (((k : ℤ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) + (1 : ℤ))
      have hN_c : (N : ℂ) = (k : ℂ) * (δ : ℂ) := by exact_mod_cast hk_mul.symm.trans (mul_comm δ k)
      push_cast; rw [hN_c]; ring
    rw [ModularForm.generalizedEta_eq_neg_siegelFunction hδ_pos (g : ℤ) (lowerMat (N : ℤ) • τ),
      ModularForm.generalizedEta_eq_neg_siegelFunction hδ_pos (g : ℤ) τ, hsmul_δ,
      hsieg_mult k hk_pos ![(((g : ℤ) : ℝ) / (δ : ℝ)), 0] τ_δ rfl]
    dsimp only [τ_δ]; ring
  have hhalf_L : ∀ δ ∈ N.divisors, ∀ g : ℕ, 0 < g → 2 * g = δ →
      generalizedEtaHalf δ (lowerMat (N : ℤ) • τ) =
        cexp (-π * I * ((N / δ : ℕ) : ℂ) / 12) * generalizedEtaHalf δ τ := fun δ hδ g hg0 h2g ↦ by
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hg_div : δ / 2 = g := by omega
    have hg_dvd : g ∣ N := dvd_trans (⟨2, by omega⟩ : g ∣ δ) hδ_dvd
    dsimp only [generalizedEtaHalf]
    rw [hg_div, etaM_lowerMat_smul hN_pos hg0 hg_dvd τ,
      etaM_lowerMat_smul hN_pos (by omega) hδ_dvd τ]
    have hNg : N / g = 2 * (N / δ) := by
      calc N / g = (g * (2 * (N / δ))) / g := by
            congr 1
            calc N = δ * (N / δ) := (Nat.mul_div_cancel' hδ_dvd).symm
              _ = (2 * g) * (N / δ) := by rw [h2g]
              _ = g * (2 * (N / δ)) := by ring
        _ = 2 * (N / δ) := Nat.mul_div_cancel_left _ hg0
    rw [hNg]
    have hsq_ne : Complex.sqrt ((N : ℂ) * (τ : ℂ) + 1) ≠ 0 := by
      intro h0
      have hsq := Complex.sq_sqrt ((N : ℂ) * (τ : ℂ) + 1)
      rw [h0, zero_pow two_ne_zero] at hsq
      have him0 := congrArg Complex.im hsq
      rw [Complex.zero_im] at him0
      have him_pos : 0 < ((N : ℂ) * (τ : ℂ) + 1).im := by
        simpa [Complex.add_im, Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hN_pos) τ.im_pos
      linarith
    have hη_ne : etaM δ τ ≠ 0 := etaM_ne_zero (by omega) τ
    have he_ne : cexp (-π * I * ((N / δ : ℕ) : ℂ) / 12) ≠ 0 := Complex.exp_ne_zero _
    have hexp2 : cexp (-π * I * ((2 * (N / δ) : ℕ) : ℂ) / 12) =
        cexp (-π * I * ((N / δ : ℕ) : ℂ) / 12) * cexp (-π * I * ((N / δ : ℕ) : ℂ) / 12) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp2]
    field_simp [hsq_ne, hη_ne, he_ne]
  have hfac_L : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      generalizedEtaFactor δ g (r δ g) (lowerMat (N : ℤ) • τ) =
        cexp (-π * I * ((((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g : ℚ) : ℂ)) *
          generalizedEtaFactor δ g (r δ g) τ := fun δ hδ g hg ↦ by
    obtain ⟨hg0, _⟩ := Finset.mem_Ioo.mp hg
    have h := generalizedEtaFactor_smul_eq_cexp_mul hmod.1 hδ hg (γ := lowerMat (N : ℤ))
      (c := -(((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ))) τ
      (fun h2g ↦ by
        rw [hhalf_L δ hδ g hg0 h2g]
        congr 1; congr 1; push_cast; ring)
      (fun _ ↦ by
        rw [hgen_L δ hδ g hg]
        congr 1; congr 1; push_cast; ring)
    refine h.trans ?_
    congr 1; congr 1; push_cast; ring
  have hprod_eq : generalizedEtaProduct N r (lowerMat (N : ℤ) • τ) =
      (∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ,
        cexp (-π * I * ((((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g : ℚ) : ℂ))) *
        generalizedEtaProduct N r τ := by
    dsimp only [generalizedEtaProduct]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun g hg ↦ hfac_L δ hδ g hg
  rw [hprod_eq]
  obtain ⟨m₂, hm₂⟩ := hmod.2.2
  simp only [← Complex.exp_sum]
  have hsum_eq : (∑ x ∈ N.divisors, ∑ x_1 ∈ Finset.Ioo 0 x,
      -π * I * ((((N / x : ℕ) : ℚ) * (1 / 6 : ℚ) * r x x_1 : ℚ) : ℂ)) =
      (-m₂ : ℤ) * (2 * π * I) := by
    have hq_eq : (∑ x ∈ N.divisors, ∑ x_1 ∈ Finset.Ioo 0 x,
        (((N / x : ℕ) : ℚ) * (1 / 6 : ℚ) * r x x_1 : ℂ)) = ((2 * (m₂ : ℚ) : ℚ) : ℂ) := by
      exact_mod_cast hm₂
    simp only [← Finset.mul_sum]
    push_cast at hq_eq ⊢
    linear_combination (-π * I) * hq_eq
  rw [hsum_eq, Complex.exp_int_mul_two_pi_mul_I, one_mul]

end ParabolicGenerators

end Papers.arxiv_2510_17209
