module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "Some series equivalent to
   the extended Riemann hypothesis for Dedekind zeta functions", arXiv:2509.21518 (v3),
   https://arxiv.org/abs/2509.21518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21518.Hadamard

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Main Equivalence Theorem, Corollary, and Rational Specialization (`arxiv-2509.21518`)

This module formalizes the headline results of Vincent Nguyen's preprint
*"Some series equivalent to the extended Riemann hypothesis for Dedekind zeta functions"*
(`arXiv:2509.21518v3`, dated `2025-10-21`):

* `Theorem \ref{MainResult}` (`main_result`, `main_result_sigma`, `main_result_dedekindZetaC`,
  `main_result_dedekindZetaC_sigma`, `riemannHypothesis_iff_tsum_inv_norm_sq_eq_scrX_re`): for any
  number field $K$ (generalizing the paper's assumption $\zeta_K(\frac{1}{2}) \neq 0$, which is
  not needed for $\mathscr{X}_K$), `NumberField.RiemannHypothesis K` is equivalent to the series
  identity
  $$\sum_{\rho_K \neq 1/2} \frac{1}{|\frac{1}{2} - \rho_K|^2} =
    \frac{\mathscr{X}_K''(\frac{1}{2})}{\mathscr{X}_K(\frac{1}{2})}$$
  (formulated both over zeros of `scrX K` and directly over nontrivial zeros of `dedekindZetaC K`
  not equal to $1/2$, in both multiplicity-weighted and sigma-type expanded forms).
* `Corollary` (`corollary`, `corollary_sigma`, `corollary_dedekindZetaC`,
  `corollary_dedekindZetaC_sigma`): under $\zeta_K(\frac{1}{2}) \neq 0$,
  `NumberField.RiemannHypothesis K` is equivalent to
  $$\sum_{\rho_K} \frac{1}{|\frac{1}{2} - \rho_K|^2} =
    \frac{\xi_K''(\frac{1}{2})}{\xi_K(\frac{1}{2})}.$$
* Eq. `\eqref{RiemannXi}` & `Remark` (`riemannXi_eq_formula`,
  `analyticOrderNatAt_riemannXi_eq_riemannZeta`, `nonzeroZeroDivisor_riemannXi_eq`,
  `dedekindZetaC_rat_half_ne_zero`, `remark_rat`, `remark_rat_sigma`, `remark_rat_riemannZeta`,
  `remark_rat_riemannZeta_sigma`): establishes the explicit formula `\eqref{RiemannXi}` for
  `riemannXi`, exact multiplicity preservation between `riemannXi` and `riemannZeta`, nonvanishing
  of $\zeta_{\mathbb{Q}}(1/2)$, and Suman and Das's criterion for `_root_.RiemannHypothesis` via
  both `riemannXi` and `riemannZeta`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.21518v3`, dated
`2025-10-21`):

* Eq. `\eqref{RiemannXi}`: `riemannXi_eq_formula`.
* `Theorem \ref{MainResult}` and Eq. `\eqref{MainResultEq}`: `main_result`, `main_result_sigma`,
  `main_result_dedekindZetaC`, `main_result_dedekindZetaC_sigma`,
  `riemannHypothesis_iff_tsum_inv_norm_sq_eq_scrX_re` (generalizing `\ref{MainResult}` by
  omitting the unneeded $\zeta_K(\frac{1}{2}) \neq 0$ hypothesis).
* `Corollary` (Section 3): `corollary`, `corollary_sigma`, `corollary_dedekindZetaC`,
  `corollary_dedekindZetaC_sigma`.
* `Remark` (Section 3, $K = \mathbb{Q}$): `dedekindZetaC_rat_half_ne_zero`,
  `analyticOrderNatAt_riemannXi_eq_riemannZeta`, `nonzeroZeroDivisor_riemannXi_eq`, `remark_rat`,
  `remark_rat_sigma`, `remark_rat_riemannZeta`, `remark_rat_riemannZeta_sigma`.

## Formalization notes

None (`arXiv:2509.21518v3`).
-/

public section

open Complex Filter NumberField Set TauCeti TauCeti.LFunctions
open scoped BigOperators Topology

namespace Papers.arxiv_2509_21518

section MultiplicityEquivalence

variable (K : Type*) [Field K] [NumberField K]

/-- Equating the multiplicity-weighted series over distinct zeros with the sum over the sigma
type `(ρ : ι) × Fin (D ρ)`. -/
private lemma tsum_nat_mul_eq_tsum_sigma {ι : Type*} {D : ι → ℕ} {g : ι → ℝ}
    (hsum : Summable fun ρ : ι ↦ (D ρ : ℝ) * g ρ) :
    (∑' ρ : ι, (D ρ : ℝ) * g ρ) =
      ∑' x : (Σ ρ : ι, Fin (D ρ)), g x.1 := by
  let f : (Σ ρ : ι, Fin (D ρ)) → ℝ := fun x ↦ g x.1
  have hfiber (ρ : ι) :
      HasSum (fun _ : Fin (D ρ) ↦ g ρ) ((D ρ : ℝ) * g ρ) := by
    simpa [nsmul_eq_mul] using (hasSum_fintype (fun _ : Fin (D ρ) ↦ g ρ))
  have hsum_sigma : Summable f := by
    have hnorm_sum : Summable fun ρ : ι ↦ ∑' _ : Fin (D ρ), ‖g ρ‖ := by
      refine hsum.norm.congr fun ρ ↦ ?_
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    have hsigma_norm :
        Summable (fun x : Σ ρ : ι, Fin (D ρ) ↦ ‖f x‖) :=
      (summable_sigma_of_nonneg (fun x ↦ norm_nonneg (f x))).mpr
        ⟨fun ρ ↦ (hasSum_fintype _).summable, hnorm_sum⟩
    exact Summable.of_norm hsigma_norm
  exact (hsum_sigma.hasSum.sigma hfiber).tsum_eq

private lemma tsum_sigma_div_eq_of_summable (ι : Type*) (m : ι → ℕ) (d : ι → ℝ)
    (hsum : Summable fun ρ : ι ↦ (m ρ : ℝ) / d ρ) :
    (∑' x : (Σ ρ : ι, Fin (m ρ)), 1 / d x.1) = ∑' ρ : ι, (m ρ : ℝ) / d ρ := by
  have hsum' : Summable fun ρ : ι ↦ (m ρ : ℝ) * (1 / d ρ) := by
    simpa only [mul_one_div] using hsum
  simpa only [mul_one_div] using (tsum_nat_mul_eq_tsum_sigma hsum').symm

private lemma summable_and_tsum_div_of_equiv {α β : Type*} (e : α ≃ β)
    (ma : α → ℕ) (mb : β → ℕ) (da : α → ℝ) (db : β → ℝ)
    (hm : ∀ a : α, mb (e a) = ma a) (hd : ∀ a : α, db (e a) = da a)
    (hsum : Summable fun a : α ↦ (ma a : ℝ) / da a) :
    Summable (fun b : β ↦ (mb b : ℝ) / db b) ∧
      (∑' a : α, (ma a : ℝ) / da a) = ∑' b : β, (mb b : ℝ) / db b := by
  have htsum :
      (∑' a : α, (ma a : ℝ) / da a) = ∑' b : β, (mb b : ℝ) / db b := by
    rw [← e.tsum_eq (fun b : β ↦ (mb b : ℝ) / db b)]
    refine tsum_congr fun a ↦ ?_
    rw [hm a, hd a]
  have hsum_b : Summable (fun b : β ↦ (mb b : ℝ) / db b) := by
    rw [← e.summable_iff]
    refine hsum.congr fun a ↦ ?_
    simp only [Function.comp_apply, hm a, hd a]
  exact ⟨hsum_b, htsum⟩

private lemma riemannHypothesis_iff_off_critical_error_zero :
    NumberField.RiemannHypothesis K ↔
      ∀ ρ : Function.support (nonzeroZeroDivisor (scrX K)), (ρ : ℂ).re = 1 / 2 := by
  rw [NumberField.riemannHypothesis_iff_dedekindXi]
  constructor
  · intro hERH ρ
    have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mp ρ.2
    have hξ : dedekindXi K (ρ : ℂ) = 0 := ((scrX_eq_zero_iff (K := K) (ρ : ℂ)).mp hmem.2).2
    exact hERH (ρ : ℂ) hξ
  · intro hline s hξ
    by_cases hs : s = 1 / 2
    · rw [hs]
      simp
    · have hs0 : s ≠ 0 := fun h ↦ dedekindXi_zero_ne_zero (K := K) (h ▸ hξ)
      have hscrX0 : scrX K s = 0 := (scrX_eq_zero_iff (K := K) s).mpr ⟨hs, hξ⟩
      have hsupp : s ∈ Function.support (nonzeroZeroDivisor (scrX K)) :=
        (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
          (scrX_ne_zero_fn (K := K))).mpr ⟨hs0, hscrX0⟩
      exact hline ⟨s, hsupp⟩

private lemma deriv_deriv_scrX_half_div_eq_ofReal_re :
    deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) =
      ((deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [map_div₀]
  have him_num : (deriv (deriv (scrX K)) (1 / 2)).im = 0 :=
    deriv_deriv_scrX_half_im_eq_zero (K := K)
  have him_den : (scrX K (1 / 2)).im = 0 := by
    simpa using scrX_ofReal_im_eq_zero (K := K) (1 / 2)
  rw [Complex.conj_eq_iff_im.mpr him_num, Complex.conj_eq_iff_im.mpr him_den]

private lemma tsum_inv_norm_sq_congr {f g : ℂ → ℂ} (hfg : f = g) :
    (∑' ρ : Function.support (nonzeroZeroDivisor f),
        (nonzeroZeroDivisor f ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) =
      ∑' ρ : Function.support (nonzeroZeroDivisor g),
        (nonzeroZeroDivisor g ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
  subst hfg
  rfl

private lemma tsum_sigma_inv_norm_sq_congr {f g : ℂ → ℂ} (hfg : f = g) :
    (∑' x : (Σ ρ : Function.support (nonzeroZeroDivisor f),
        Fin (nonzeroZeroDivisor f ρ)),
        1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2) =
      ∑' x : (Σ ρ : Function.support (nonzeroZeroDivisor g),
        Fin (nonzeroZeroDivisor g ρ)),
        1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 := by
  subst hfg
  rfl

/-- Real-valued equivalence between `NumberField.RiemannHypothesis K` and the zero-series
identity for `scrX K` (whose zeros are the nontrivial zeros of `dedekindZetaC K` different from
`1 / 2`), holding unconditionally for every number field `K`. -/
theorem riemannHypothesis_iff_tsum_inv_norm_sq_eq_scrX_re :
    NumberField.RiemannHypothesis K ↔
      (∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          (nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) =
        (deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)).re := by
  have hsum_abs := summable_scrX_inv_half_sub_sq K
  have hsum_err := summable_scrX_off_critical_error K
  have hsplit :
      (deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)).re =
        (∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
            (nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) -
          ∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
            (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
              ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4)) := by
    rw [deriv_deriv_scrX_half_div_re_eq_tsum, ← hsum_abs.tsum_sub hsum_err]
  rw [riemannHypothesis_iff_off_critical_error_zero]
  constructor
  · intro hERH
    have herr_zero :
        (∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
            (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
              ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4))) = 0 := by
      have hfn :
          (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
            (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
              ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4))) =
            fun _ ↦ 0 := by
        ext ρ
        have hre : (ρ : ℂ).re = 1 / 2 := hERH ρ
        rw [hre]
        ring
      rw [hfn, tsum_zero]
    linarith [hsplit, herr_zero]
  · intro heq ρ
    have herr_sum_zero :
        (∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
            (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
              ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4))) = 0 := by
      linarith [hsplit, heq]
    have hnonneg : ∀ σ : Function.support (nonzeroZeroDivisor (scrX K)),
        0 ≤ (nonzeroZeroDivisor (scrX K) σ : ℝ) *
          ((1 - 2 * (σ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (σ : ℂ)‖ ^ 4)) := fun σ ↦ by
      positivity
    have hle_tsum :
        (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
          ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4)) ≤
            ∑' σ : Function.support (nonzeroZeroDivisor (scrX K)),
              (nonzeroZeroDivisor (scrX K) σ : ℝ) *
                ((1 - 2 * (σ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (σ : ℂ)‖ ^ 4)) :=
      hsum_err.le_tsum ρ (fun σ _ ↦ hnonneg σ)
    have hterm_zero :
        (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
          ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4)) = 0 :=
      le_antisymm (herr_sum_zero ▸ hle_tsum) (hnonneg ρ)
    have hmul_pos : (0 : ℝ) < (nonzeroZeroDivisor (scrX K) ρ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Function.mem_support.mp ρ.2)
    have hfrac_zero :
        (1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4) = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left hmul_pos.ne'
    have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mp ρ.2
    have hρ_ne : (ρ : ℂ) ≠ 1 / 2 := fun h ↦ scrX_half_ne_zero (h ▸ hmem.2)
    have hden_pos : 0 < 2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4 := by
      have hz_ne : (1 / 2 : ℂ) - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
      positivity
    have hsq_zero : (1 - 2 * (ρ : ℂ).re) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hfrac_zero).resolve_right hden_pos.ne'
    linarith [sq_eq_zero_iff.mp hsq_zero]

/-- For every number field $K$, the extended Riemann hypothesis for $\zeta_K$
(`NumberField.RiemannHypothesis K`) is equivalent to
$$\sum_{\rho_K \neq \frac{1}{2}} \frac{1}{\left|\frac{1}{2} - \rho_K\right|^2} =
  \frac{\mathscr{X}_K''\left(\frac{1}{2}\right)}{\mathscr{X}_K\left(\frac{1}{2}\right)},$$
where zeros $\rho_K$ of $\mathscr{X}_K$ (equivalently, nontrivial zeros of $\zeta_K$ different
from $\frac{1}{2}$) are counted with multiplicity `nonzeroZeroDivisor (scrX K) ρ`.
This strengthens the nonvanishing hypothesis $\zeta_K(\frac{1}{2}) \neq 0$, which is unnecessary
for $\mathscr{X}_K$. -/
theorem main_result :
    NumberField.RiemannHypothesis K ↔
      ((∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          (nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) := by
  rw [deriv_deriv_scrX_half_div_eq_ofReal_re (K := K), Complex.ofReal_inj]
  exact riemannHypothesis_iff_tsum_inv_norm_sq_eq_scrX_re K

/-- Multiplicity-expanded sigma-type form of `main_result`: each zero $\rho_K$ of $\mathscr{X}_K$
appears `nonzeroZeroDivisor (scrX K) ρ_K` times in the sum over the sigma type
`(ρ : Function.support (nonzeroZeroDivisor (scrX K))) × Fin (nonzeroZeroDivisor (scrX K) ρ)`,
matching the sum $\sum_{\rho_K \neq 1/2} |\frac{1}{2} - \rho_K|^{-2}$ counting multiplicity. -/
theorem main_result_sigma :
    NumberField.RiemannHypothesis K ↔
      ((∑' x : (Σ ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          Fin (nonzeroZeroDivisor (scrX K) ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) := by
  rw [tsum_sigma_div_eq_of_summable (Function.support (nonzeroZeroDivisor (scrX K)))
    (fun ρ ↦ nonzeroZeroDivisor (scrX K) ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (summable_scrX_inv_half_sub_sq K)]
  exact main_result K

private def scrXSupportEquiv :
    Function.support (nonzeroZeroDivisor (scrX K)) ≃
      {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0} where
  toFun ρ :=
    have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mp ρ.2
    ⟨ρ.1, (scrX_eq_zero_iff_dedekindZetaC (K := K)).mp hmem.2⟩
  invFun ρ :=
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by
      have hre := ρ.2.1
      rw [h, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    ⟨ρ.1, (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mpr
        ⟨hρ0, (scrX_eq_zero_iff_dedekindZetaC (K := K)).mpr ρ.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma summable_and_tsum_scrX_dedekindZetaC :
    Summable (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0} ↦
        (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) ∧
      (∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          (nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) =
        ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0},
          (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
  let e := scrXSupportEquiv K
  refine summable_and_tsum_div_of_equiv e
    (fun ρ ↦ nonzeroZeroDivisor (scrX K) ρ)
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun ρ ↦ ?_) (fun _ ↦ rfl) (summable_scrX_inv_half_sub_sq K)
  have h := (e ρ).2
  change analyticOrderNatAt (dedekindZetaC K) (ρ : ℂ) = nonzeroZeroDivisor (scrX K) (ρ : ℂ)
  rw [nonzeroZeroDivisor_scrX_eq (K := K) (ρ : ℂ), ite_eq_left ⟨h.1, h.2.1, h.2.2.1⟩]

/-- Direct formulation of `main_result` indexed by the nontrivial zeros $\rho \neq \frac{1}{2}$
of `dedekindZetaC K` in the critical strip $0 < \mathrm{Re}(\rho) < 1$ weighted by their analytic
vanishing orders `analyticOrderNatAt (dedekindZetaC K) ρ`, holding unconditionally for every
number field $K$. -/
theorem main_result_dedekindZetaC :
    NumberField.RiemannHypothesis K ↔
      ((∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0},
          (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) /
            ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) := by
  rw [← (summable_and_tsum_scrX_dedekindZetaC K).2]
  exact main_result K

/-- Multiplicity-expanded sigma-type form of `main_result_dedekindZetaC`. -/
theorem main_result_dedekindZetaC_sigma :
    NumberField.RiemannHypothesis K ↔
      ((∑' x : (Σ ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0},
          Fin (analyticOrderNatAt (dedekindZetaC K) ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) := by
  rw [tsum_sigma_div_eq_of_summable
    {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0}
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (summable_and_tsum_scrX_dedekindZetaC K).1]
  exact main_result_dedekindZetaC K

/-- Suppose $K$ is a number field such that $\zeta_K(\frac{1}{2}) \neq 0$. Then
`NumberField.RiemannHypothesis K` is equivalent to
$$\sum_{\rho_K} \frac{1}{\left|\frac{1}{2} - \rho_K\right|^2} =
  \frac{\xi_K''\left(\frac{1}{2}\right)}{\xi_K\left(\frac{1}{2}\right)},$$
where the sum runs over all nontrivial zeros $\rho_K$ of $\zeta_K$ (equivalently zeros of
`dedekindXi K`) counted with multiplicity. -/
theorem corollary (hζ : dedekindZetaC K (1 / 2) ≠ 0) :
    NumberField.RiemannHypothesis K ↔
      ((∑' ρ : Function.support (nonzeroZeroDivisor (dedekindXi K)),
          (nonzeroZeroDivisor (dedekindXi K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (dedekindXi K)) (1 / 2) / dedekindXi K (1 / 2) := by
  have hfun : scrX K = dedekindXi K := funext (scrX_eq_dedekindXi_of_ne_zero hζ)
  have hmain := main_result K
  rw [tsum_inv_norm_sq_congr hfun, hfun] at hmain
  exact hmain

/-- Multiplicity-expanded sigma-type form of `corollary`: when $\zeta_K(\frac{1}{2}) \neq 0$,
`NumberField.RiemannHypothesis K` is equivalent to the series identity over the sigma type of
zeros of `dedekindXi K` with multiplicity. -/
theorem corollary_sigma (hζ : dedekindZetaC K (1 / 2) ≠ 0) :
    NumberField.RiemannHypothesis K ↔
      ((∑' x : (Σ ρ : Function.support (nonzeroZeroDivisor (dedekindXi K)),
          Fin (nonzeroZeroDivisor (dedekindXi K) ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (dedekindXi K)) (1 / 2) / dedekindXi K (1 / 2) := by
  have hfun : scrX K = dedekindXi K := funext (scrX_eq_dedekindXi_of_ne_zero hζ)
  have hmain := main_result_sigma K
  rw [tsum_sigma_inv_norm_sq_congr hfun, hfun] at hmain
  exact hmain

private lemma summable_and_tsum_dedekindZetaC_of_ne_zero (hζ : dedekindZetaC K (1 / 2) ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0} ↦
        (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) ∧
      (∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0},
          (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) =
        ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0},
          (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
  let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ ρ ≠ 1 / 2 ∧ dedekindZetaC K ρ = 0} ≃
      {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0} :=
    { toFun := fun ρ ↦ ⟨ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2.2⟩
      invFun := fun ρ ↦ ⟨ρ.1, ρ.2.1, ρ.2.2.1, fun h ↦ hζ (h ▸ ρ.2.2.2), ρ.2.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact summable_and_tsum_div_of_equiv e
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ)
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (summable_and_tsum_scrX_dedekindZetaC K).1

/-- Direct formulation of `corollary` indexed by all nontrivial zeros $\rho$ of `dedekindZetaC K`
in $0 < \mathrm{Re}(\rho) < 1$ weighted by `analyticOrderNatAt (dedekindZetaC K) ρ` when
$\zeta_K(\frac{1}{2}) \neq 0$. -/
theorem corollary_dedekindZetaC (hζ : dedekindZetaC K (1 / 2) ≠ 0) :
    NumberField.RiemannHypothesis K ↔
      ((∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0},
          (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) /
            ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (dedekindXi K)) (1 / 2) / dedekindXi K (1 / 2) := by
  have hfun : scrX K = dedekindXi K := funext (scrX_eq_dedekindXi_of_ne_zero hζ)
  rw [← (summable_and_tsum_dedekindZetaC_of_ne_zero K hζ).2, ← hfun]
  exact main_result_dedekindZetaC K

/-- Multiplicity-expanded sigma-type form of `corollary_dedekindZetaC`. -/
theorem corollary_dedekindZetaC_sigma (hζ : dedekindZetaC K (1 / 2) ≠ 0) :
    NumberField.RiemannHypothesis K ↔
      ((∑' x : (Σ ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0},
          Fin (analyticOrderNatAt (dedekindZetaC K) ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv (dedekindXi K)) (1 / 2) / dedekindXi K (1 / 2) := by
  rw [tsum_sigma_div_eq_of_summable {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0}
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (summable_and_tsum_dedekindZetaC_of_ne_zero K hζ).1]
  exact corollary_dedekindZetaC K hζ

end MultiplicityEquivalence

section RationalRemark

/-- Explicit Gamma–zeta formula `\eqref{RiemannXi}` for `riemannXi`:
$\xi(s) = \frac{1}{2} s (s - 1) \pi^{-s / 2} \Gamma(s / 2) \zeta(s)$ away from $s = 0$, $s = 1$,
and $s \in -2\mathbb{N}$. -/
theorem riemannXi_eq_formula {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    riemannXi s =
      (1 / 2 : ℂ) * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) *
        Complex.Gamma (s / 2) * riemannZeta s := by
  rw [riemannXi_eq_mul_Gamma_mul_riemannZeta hs0 hs1 hsneg]
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs0 (by norm_num)
  rw [add_comm 1 (s / 2), Complex.Gamma_add_one (s / 2) hs2]
  ring

private lemma dedekindZetaC_rat_eq_riemannZeta_of_re_pos {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC ℚ s = riemannZeta s := by
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp at hr
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hs2_neg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp at hr
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hξ := dedekindXi_rat_eq_riemannXi s
  rw [dedekindXi_eq_dedekindXiFormula ℚ hs_neg hs1, dedekindXiFormula_def,
    riemannXi_eq_formula hs_ne0 hs1 hs2_neg] at hξ
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcard : InfinitePlace.nrRealPlaces ℚ + 2 * InfinitePlace.nrComplexPlaces ℚ = 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
    rwa [hrank] at h
  have hr1 : InfinitePlace.nrRealPlaces ℚ = 1 := by omega
  have hr2 : InfinitePlace.nrComplexPlaces ℚ = 0 := by omega
  rw [Rat.numberField_discr, hrank, hr1, hr2] at hξ
  simp only [Int.natAbs_one, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one,
    Nat.cast_zero, mul_zero, Complex.cpow_zero, pow_one, pow_zero, neg_one_mul] at hξ
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpref_ne :
      (1 / 2 : ℂ) * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne0)
      (sub_ne_zero.mpr hs1)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0))) hΓ_ne
  apply mul_left_cancel₀ hpref_ne
  simpa only [mul_assoc] using hξ

/-- For $0 < \mathrm{Re}(s)$ and $s \neq 1$, the analytic vanishing order of `riemannXi` at $s$
equals that of `riemannZeta` at $s$. -/
theorem analyticOrderNatAt_riemannXi_eq_riemannZeta {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderNatAt riemannXi s = analyticOrderNatAt riemannZeta s := by
  have hξ : riemannXi = dedekindXi ℚ := (funext dedekindXi_rat_eq_riemannXi).symm
  rw [hξ, analyticOrderNatAt_dedekindXi_eq_dedekindZetaC (K := ℚ) hs0 hs1]
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  have hev : dedekindZetaC ℚ =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [hU.mem_nhds ⟨hs0, hs1⟩] with z hz
    exact dedekindZetaC_rat_eq_riemannZeta_of_re_pos hz.1 hz.2
  have hord := analyticOrderAt_congr hev
  rw [analyticOrderNatAt, analyticOrderNatAt, hord]

/-- For every $s \in \mathbb{C}$, `nonzeroZeroDivisor riemannXi s` equals the analytic vanishing
order of `riemannZeta` at $s$ if $0 < \mathrm{Re}(s) < 1$, and $0$ otherwise. -/
theorem nonzeroZeroDivisor_riemannXi_eq (s : ℂ) :
    nonzeroZeroDivisor riemannXi s =
      if 0 < s.re ∧ s.re < 1 then analyticOrderNatAt riemannZeta s else 0 := by
  have hξ : riemannXi = dedekindXi ℚ := (funext dedekindXi_rat_eq_riemannXi).symm
  rw [hξ, nonzeroZeroDivisor_dedekindXi_eq (K := ℚ) s]
  by_cases hstrip : 0 < s.re ∧ s.re < 1
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hstrip
    rw [ite_eq_left hstrip, ite_eq_left hstrip,
      ← analyticOrderNatAt_dedekindXi_eq_dedekindZetaC (K := ℚ) hstrip.1 hs1,
      ← hξ, analyticOrderNatAt_riemannXi_eq_riemannZeta hstrip.1 hs1]
  · rw [ite_eq_right hstrip, ite_eq_right hstrip]

/-- Nonvanishing witness `dedekindZetaC ℚ (1 / 2) ≠ 0`, establishing that the nonvanishing
hypothesis of `corollary` and `corollary_sigma` holds on $K = \mathbb{Q}$. -/
theorem dedekindZetaC_rat_half_ne_zero : dedekindZetaC ℚ (1 / 2) ≠ 0 := by
  rw [ne_eq, ← dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero (K := ℚ) (by norm_num) (by norm_num),
    dedekindXi_rat_eq_riemannXi]
  exact riemannXi_half_ne_zero

/-- Specialization to $K = \mathbb{Q}$ (Suman–Das): `_root_.RiemannHypothesis` is equivalent to
$$\sum_{\rho} \frac{1}{\left|\frac{1}{2} - \rho\right|^2} =
  \frac{\xi''\left(\frac{1}{2}\right)}{\xi\left(\frac{1}{2}\right)}$$
in terms of the classical Riemann $\xi$-function `riemannXi`. -/
theorem remark_rat :
    _root_.RiemannHypothesis ↔
      ((∑' ρ : Function.support (nonzeroZeroDivisor riemannXi),
          (nonzeroZeroDivisor riemannXi ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv riemannXi) (1 / 2) / riemannXi (1 / 2) := by
  have hcor := corollary ℚ dedekindZetaC_rat_half_ne_zero
  have hfun : dedekindXi ℚ = riemannXi := funext dedekindXi_rat_eq_riemannXi
  rw [NumberField.riemannHypothesis_rat_iff, tsum_inv_norm_sq_congr hfun, hfun] at hcor
  exact hcor

/-- Multiplicity-expanded sigma-type form of `remark_rat` in terms of `riemannXi`. -/
theorem remark_rat_sigma :
    _root_.RiemannHypothesis ↔
      ((∑' x : (Σ ρ : Function.support (nonzeroZeroDivisor riemannXi),
          Fin (nonzeroZeroDivisor riemannXi ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv riemannXi) (1 / 2) / riemannXi (1 / 2) := by
  have hcor := corollary_sigma ℚ dedekindZetaC_rat_half_ne_zero
  have hfun : dedekindXi ℚ = riemannXi := funext dedekindXi_rat_eq_riemannXi
  rw [NumberField.riemannHypothesis_rat_iff, tsum_sigma_inv_norm_sq_congr hfun, hfun] at hcor
  exact hcor

private lemma summable_and_tsum_rat_riemannZeta :
    Summable (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} ↦
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) ∧
      (∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC ℚ ρ = 0},
          (analyticOrderNatAt (dedekindZetaC ℚ) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) =
        ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0},
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
  let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC ℚ ρ = 0} ≃
      {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} :=
    { toFun := fun ρ ↦
        have hne1 : (ρ : ℂ) ≠ 1 := fun h ↦ by
          have hre := ρ.2.2.1
          rw [h, Complex.one_re] at hre
          exact lt_irrefl 1 hre
        ⟨ρ.1, ρ.2.1, ρ.2.2.1,
          (dedekindZetaC_rat_eq_riemannZeta_of_re_pos ρ.2.1 hne1).symm.trans ρ.2.2.2⟩
      invFun := fun ρ ↦
        have hne1 : (ρ : ℂ) ≠ 1 := fun h ↦ by
          have hre := ρ.2.2.1
          rw [h, Complex.one_re] at hre
          exact lt_irrefl 1 hre
        ⟨ρ.1, ρ.2.1, ρ.2.2.1,
          (dedekindZetaC_rat_eq_riemannZeta_of_re_pos ρ.2.1 hne1).trans ρ.2.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine summable_and_tsum_div_of_equiv e
    (fun ρ ↦ analyticOrderNatAt (dedekindZetaC ℚ) ρ)
    (fun ρ ↦ analyticOrderNatAt riemannZeta ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (fun ρ ↦ ?_) (fun _ ↦ rfl)
    (summable_and_tsum_dedekindZetaC_of_ne_zero ℚ dedekindZetaC_rat_half_ne_zero).1
  have hne1 : (ρ : ℂ) ≠ 1 := fun h ↦ by
    have hre := ρ.2.2.1
    rw [h, Complex.one_re] at hre
    exact lt_irrefl 1 hre
  change analyticOrderNatAt riemannZeta (ρ : ℂ) = analyticOrderNatAt (dedekindZetaC ℚ) (ρ : ℂ)
  rw [← analyticOrderNatAt_dedekindXi_eq_dedekindZetaC (K := ℚ) ρ.2.1 hne1,
    show dedekindXi ℚ = riemannXi from funext dedekindXi_rat_eq_riemannXi,
    analyticOrderNatAt_riemannXi_eq_riemannZeta ρ.2.1 hne1]

/-- Specialization to $K = \mathbb{Q}$ (Suman–Das): `_root_.RiemannHypothesis` is equivalent to
$$\sum_{\rho} \frac{1}{\left|\frac{1}{2} - \rho\right|^2} =
  \frac{\xi''\left(\frac{1}{2}\right)}{\xi\left(\frac{1}{2}\right)},$$
where the sum runs over nontrivial zeros $\rho$ of `riemannZeta` in the critical strip
$0 < \mathrm{Re}(\rho) < 1$ weighted by `analyticOrderNatAt riemannZeta ρ`. -/
theorem remark_rat_riemannZeta :
    _root_.RiemannHypothesis ↔
      ((∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0},
          (analyticOrderNatAt riemannZeta ρ : ℝ) /
            ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv riemannXi) (1 / 2) / riemannXi (1 / 2) := by
  rw [← (summable_and_tsum_rat_riemannZeta).2]
  have hcor := corollary_dedekindZetaC ℚ dedekindZetaC_rat_half_ne_zero
  have hfun : dedekindXi ℚ = riemannXi := funext dedekindXi_rat_eq_riemannXi
  rw [NumberField.riemannHypothesis_rat_iff, hfun] at hcor
  exact hcor

/-- Multiplicity-expanded sigma-type form of `remark_rat_riemannZeta` in terms of `riemannZeta`
and `riemannXi`. -/
theorem remark_rat_riemannZeta_sigma :
    _root_.RiemannHypothesis ↔
      ((∑' x : (Σ ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0},
          Fin (analyticOrderNatAt riemannZeta ρ)),
          1 / ‖(1 / 2 : ℂ) - (x.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        deriv (deriv riemannXi) (1 / 2) / riemannXi (1 / 2) := by
  rw [tsum_sigma_div_eq_of_summable {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0}
    (fun ρ ↦ analyticOrderNatAt riemannZeta ρ)
    (fun ρ ↦ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)
    (summable_and_tsum_rat_riemannZeta).1]
  exact remark_rat_riemannZeta

end RationalRemark

end Papers.arxiv_2509_21518
