module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Lodone, "Phase variation and
   angular momentum of the Riemann, and, Dirichlet Xi functions", arXiv:2501.10826 (v1),
   https://arxiv.org/abs/2501.10826. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AutomorphicForm.TripleDirichletCard
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
public import Papers.arxiv_2501_10826.AngularMomentum

import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# Hadamard Partial-Fraction Representation of Angular Momentum

Formalizes the Hadamard product and partial-fraction representations of angular momentum
(Eqs. `(1.7)–(1.8)` and `(3.2)–(3.4)`) for Riemann's $\xi$-function and for the completed
Dirichlet $\xi$-function $\xi(s, \chi)$ attached to a nonprincipal primitive Dirichlet character
$\chi$, together with the finite-$T$ truncation witness for Section 2.3 of Giovanni Lodone,
*"Phase variation and angular momentum of the Riemann, and, Dirichlet Xi functions"*
(`arXiv:2501.10826v1`).

## Main declarations

- `Papers.arxiv_2501_10826.orderLE_dirichletData_entireCompletion`: global growth order
  $\le 1$ of `(TauCeti.LFunctions.dirichletData χ hχ).entireCompletion` for every nonprincipal
  primitive Dirichlet character $\chi$ (both even and odd).
- `Papers.arxiv_2501_10826.xiZeroMult`,
  `Papers.arxiv_2501_10826.xiZeroMult_pos_iff`,
  `Papers.arxiv_2501_10826.re_mem_Ioo_of_xiZeroMult_pos`,
  `Papers.arxiv_2501_10826.xiZeroMult_one_sub_conj`,
  `Papers.arxiv_2501_10826.exists_riemannXi_zero_and_mult_pos`: zero multiplicity and
  critical-strip symmetry/existence for $\xi(s)$.
- `Papers.arxiv_2501_10826.summable_angularMomentum_riemannXi`,
  `Papers.arxiv_2501_10826.angularMomentum_riemannXi_eq_tsum`: convergent partial-fraction
  series for $\mathcal{L}[\xi](t, \varepsilon)$ away from zeros (Eq. `(3.4)`).
- `Papers.arxiv_2501_10826.dirichletXiZeroMult`,
  `Papers.arxiv_2501_10826.dirichletXiZeroMult_pos_iff`,
  `Papers.arxiv_2501_10826.re_mem_Ioo_of_dirichletXiZeroMult_pos`,
  `Papers.arxiv_2501_10826.dirichletXiZeroMult_one_sub_conj`,
  `Papers.arxiv_2501_10826.exists_dirichletXi_zero_and_mult_pos`: zero multiplicity,
  critical-strip reflection symmetry, and non-emptiness of nontrivial zeros for $\xi(s, \chi)$.
- `Papers.arxiv_2501_10826.summable_angularMomentum_completedXi`,
  `Papers.arxiv_2501_10826.angularMomentum_completedXi_eq_tsum`: convergent partial-fraction
  series for $\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)$ away from zeros (Eq. `(3.4)`).
- `Papers.arxiv_2501_10826.angularMomentum_hadamardExpTrunc_riemannXi_neg`,
  `Papers.arxiv_2501_10826.angularMomentum_hadamardExpTrunc_riemannXi_zeroSet_neg`:
  strict negativity of the finite-truncation exponential angular momentum $\mathcal{L}[E^T]$
  on genuine zero sets of $\xi$.

## Source correspondence

- `AngMomPaper18Gen25-v1.tex`:
  - Eqs. `(1.7)–(1.8)` (`\label{InfiniteProdHad}`, `\label{BAndRoots}`):
    `orderLE_dirichletData_entireCompletion`, `angularMomentum_hadamardExpTrunc_riemannXi_neg`.
  - Subsection `\label{Lemma2AngMom}`, Eqs. `(2.6)–(2.8)`:
    `angularMomentum_hadamardExpTrunc_riemannXi_neg`,
    `angularMomentum_hadamardExpTrunc_riemannXi_zeroSet_neg`.
  - Subsection `\label{3rdLemma}`, Eqs. `(3.2)–(3.4)` (`\label{ZelevNm1}`, `\label{AngMomZ}`,
    `\label{AngMomPolinomioN}`): `summable_angularMomentum_riemannXi`,
    `angularMomentum_riemannXi_eq_tsum`, `summable_angularMomentum_completedXi`,
    `angularMomentum_completedXi_eq_tsum`.
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate BigOperators

namespace Papers.arxiv_2501_10826

/-! ### 1. Growth Order at Most One for Primitive Dirichlet Completions -/

private lemma exists_exp_bound_on_Ioi_one {g : ℝ → ℝ} {p : ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0))
    (hbigO : g =O[atTop] fun u ↦ Real.exp (-p * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖(g u : ℂ) - (0 : ℂ)‖ ≤ C * Real.exp (-p * u ^ (1 : ℝ)) := by
  obtain ⟨C₀, hR⟩ := Asymptotics.isBigO_iff.mp hbigO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hR
  have hsub : Set.Icc (1 : ℝ) (max 1 R₀) ⊆ Set.Ioi 0 :=
    fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hcont_sub : ContinuousOn (fun u ↦ |g u| * Real.exp (p * u)) (Set.Icc 1 (max 1 R₀)) :=
    (hcont.mono hsub).abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sub
  refine ⟨max 0 (max C₀ M), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 < u := hu
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
  by_cases huR : u ≤ max 1 R₀
  · have hbd : ‖|g u| * Real.exp (p * u)‖ ≤ M := hM u ⟨hu1.le, huR⟩
    rw [Real.norm_eq_abs] at hbd
    have hleM : |g u| * Real.exp (p * u) ≤ max 0 (max C₀ M) :=
      ((le_abs_self _).trans hbd).trans ((le_max_right C₀ M).trans (le_max_right 0 _))
    have hexp : Real.exp (p * u) * Real.exp (-p * u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc |g u| = (|g u| * Real.exp (p * u)) * Real.exp (-p * u) := by
          rw [mul_assoc, hexp, mul_one]
      _ ≤ max 0 (max C₀ M) * Real.exp (-p * u) :=
          mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
  · have h1 := hR₀ u ((le_max_right 1 R₀).trans (le_of_not_ge huR))
    simp only [Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 0 _)) (Real.exp_pos _).le)

private lemma orderLE_hurwitzOddFEPair_Λ₀ (a : UnitAddCircle) :
    TauCeti.OrderLE (HurwitzZeta.hurwitzOddFEPair a).Λ₀ 1 := by
  obtain ⟨p₁, hp₁, hb₁⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
  obtain ⟨p₂, hp₂, hb₂⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  obtain ⟨C₁, hC₁, hf⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_oddKernel a) hb₁
  obtain ⟨C₂, hC₂, hg⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_sinKernel a) hb₂
  refine (HurwitzZeta.hurwitzOddFEPair a).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
    hC₁ hp₁ zero_lt_one hC₂ hp₂ zero_lt_one (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · simpa [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply] using hf u hu
  · simpa [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply] using hg u hu

private lemma orderLE_natCast_cpow_mul {q : ℕ} [NeZero q] (c : ℂ) :
    TauCeti.OrderLE (fun s : ℂ ↦ (q : ℂ) ^ (c * s)) 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [show (fun s : ℂ ↦ (q : ℂ) ^ (c * s)) =
    fun s : ℂ ↦ Complex.exp ((Complex.log (q : ℂ) * c) * s) from
    funext fun s ↦ by rw [Complex.cpow_def_of_ne_zero hq, mul_assoc]]
  exact TauCeti.orderLE_cexp_mul (Complex.log (q : ℂ) * c)

/-- The entire completion `(TauCeti.LFunctions.dirichletData χ hχ).entireCompletion` of every
nonprincipal primitive Dirichlet character `χ` (even or odd) has growth order at most `1`. -/
theorem orderLE_dirichletData_entireCompletion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    TauCeti.OrderLE (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion 1 := by
  rcases χ.even_or_odd with he | ho
  · exact AutomorphicForm.orderLE_dirichletData_entireCompletion_of_even χ hχ hne he
  · have hcomp : (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion =
        fun s : ℂ ↦ (q : ℂ) ^ ((1 / 2 : ℂ) * s) * ((q : ℂ) ^ ((-1 : ℂ) * s) *
          ∑ j : ZMod q, (χ j / 2) *
            (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀
              ((1 / 2 : ℂ) * s + (1 / 2 : ℂ))) := by
      rw [TauCeti.LFunctions.dirichletData_entireCompletion_eq χ hχ hne]
      funext s
      rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd ho.to_fun,
        show (s / 2 : ℂ) = (1 / 2 : ℂ) * s by ring,
        show (-s : ℂ) = (-1 : ℂ) * s by ring]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [HurwitzZeta.completedHurwitzZetaOdd, WeakFEPair.Λ₀_eq,
        HurwitzZeta.hurwitzOddFEPair_f₀, HurwitzZeta.hurwitzOddFEPair_g₀,
        smul_zero, smul_zero, add_zero, add_zero,
        show ((1 / 2 : ℂ) * s + (1 / 2 : ℂ)) = (s + 1) / 2 by ring]
      ring
    rw [hcomp]
    exact (orderLE_natCast_cpow_mul (1 / 2)).mul ((orderLE_natCast_cpow_mul (-1)).mul
      (TauCeti.OrderLE.sum fun j _ ↦
        ((orderLE_hurwitzOddFEPair_Λ₀ (ZMod.toAddCircle j)).comp_mul_add
          (1 / 2) (1 / 2)).const_mul (χ j / 2)))

/-! ### 2. Hadamard Partial-Fraction Formula for `riemannXi` (Eq. `(3.4)`) -/

private lemma re_sub_stripPoint_inv (ρ : ℂ) (t ε : ℝ) :
    ((stripPoint t ε - ρ)⁻¹).re = (1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_sub_rev, sub_re, stripPoint_re]

/-- Zero multiplicity $m(\rho) = \mathrm{ord}_{s=\rho}\,\xi(s)$ of Riemann's $\xi$-function
(equivalently of `TauCeti.LFunctions.zetaEntireCompletion`). -/
@[expose] noncomputable def xiZeroMult (ρ : ℂ) : ℕ :=
  analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ

theorem xiZeroMult_def (ρ : ℂ) :
    xiZeroMult ρ = analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ := rfl

private lemma analyticOrderAt_zetaEntireCompletion_ne_top (ρ : ℂ) :
    analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt]
  intro h
  have h0 : TauCeti.LFunctions.zetaEntireCompletion 0 = 0 := by simp [h]
  rw [TauCeti.LFunctions.zetaEntireCompletion_zero] at h0
  exact one_ne_zero h0

/-- A complex number $\rho$ has positive multiplicity `0 < xiZeroMult ρ` iff $\xi(\rho) = 0$. -/
theorem xiZeroMult_pos_iff (ρ : ℂ) : 0 < xiZeroMult ρ ↔ riemannXi ρ = 0 := by
  rw [xiZeroMult_def, pos_iff_ne_zero, ne_eq, analyticOrderNatAt,
    ENat.toNat_eq_zero, not_or,
    (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ).analyticOrderAt_eq_zero,
    not_not, riemannXi_def]
  exact ⟨fun h ↦ by simp [h.1],
    fun h ↦ ⟨(mul_eq_zero.mp h).resolve_left (by norm_num),
      analyticOrderAt_zetaEntireCompletion_ne_top ρ⟩⟩

/-- Every zero of $\xi$ lies strictly inside the open critical strip $0 < \mathrm{Re}\,\rho < 1$. -/
theorem re_mem_Ioo_of_xiZeroMult_pos {ρ : ℂ} (hρ : 0 < xiZeroMult ρ) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hxi : riemannXi ρ = 0 := (xiZeroMult_pos_iff ρ).mp hρ
  rw [riemannXi_def] at hxi
  exact Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
    ((mul_eq_zero.mp hxi).resolve_left (by norm_num))

/-- Functional-equation and Schwarz reflection symmetry of zero multiplicities of $\xi$:
$m(1 - \overline{\rho}) = m(\rho)$. -/
theorem xiZeroMult_one_sub_conj (ρ : ℂ) :
    xiZeroMult (1 - starRingEnd ℂ ρ) = xiZeroMult ρ := by
  have hf := TauCeti.LFunctions.differentiable_zetaEntireCompletion
  have hm := TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation
    |>.meromorphicOrderAt_entireCompletion_one_sub_conj
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation ρ
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion,
    (hf.analyticAt (1 - starRingEnd ℂ ρ)).meromorphicOrderAt_eq,
    (hf.analyticAt ρ).meromorphicOrderAt_eq,
    ← ENat.natCast_toNat (analyticOrderAt_zetaEntireCompletion_ne_top (1 - starRingEnd ℂ ρ)),
    ← ENat.natCast_toNat (analyticOrderAt_zetaEntireCompletion_ne_top ρ)] at hm
  simp only [ENat.map_natCast, WithTop.coe_inj, Nat.cast_inj] at hm
  exact hm

/-- Riemann's $\xi$-function has at least one zero in the open critical strip (for example the
first critical-line zero `riemannZetaCriticalLineZero 0`). -/
theorem exists_riemannXi_zero_and_mult_pos :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < xiZeroMult ρ := by
  refine ⟨riemannZetaCriticalLineZero 0, ?_, ?_, ?_⟩
  · rw [riemannZetaCriticalLineZero_re]; norm_num
  · rw [riemannZetaCriticalLineZero_re]; norm_num
  · exact (xiZeroMult_pos_iff _).mpr (riemannXi_criticalLineZero_eq_zero 0)

private lemma orderLE_riemannZetaData_entireCompletion :
    TauCeti.OrderLE TauCeti.LFunctions.riemannZetaData.entireCompletion 1 := by
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]
  exact Nat.ExplicitPrimeAbundancy.orderLE_zetaEntireCompletion

private lemma riemannZetaData_entireCompletion_zero_ne_zero :
    TauCeti.LFunctions.riemannZetaData.entireCompletion 0 ≠ 0 := by
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion,
    TauCeti.LFunctions.zetaEntireCompletion_zero]
  exact one_ne_zero

private lemma re_mem_Icc_of_riemannZetaData_entireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.riemannZetaData.entireCompletion ρ = 0) :
    ρ.re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at hρ
  have h := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero hρ
  exact ⟨h.1.le, h.2.le⟩

private lemma re_logDeriv_zetaEntireCompletion_stripPoint {t ε : ℝ}
    (hxi : riemannXi (stripPoint t ε) ≠ 0) :
    Summable (fun ρ : ℂ ↦ (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) ∧
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion (stripPoint t ε)).re =
        ∑' ρ : ℂ, (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) := by
  have hz_ne : TauCeti.LFunctions.zetaEntireCompletion (stripPoint t ε) ≠ 0 := by
    intro h; apply hxi; rw [riemannXi_def, h, mul_zero]
  have htsum := TauCeti.LFunctions.re_logDeriv_entireCompletion_eq_tsum
    TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation
    orderLE_riemannZetaData_entireCompletion
    riemannZetaData_entireCompletion_zero_ne_zero
    (fun _ hρ ↦ re_mem_Icc_of_riemannZetaData_entireCompletion_eq_zero hρ)
    (by rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]; exact hz_ne)
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at htsum
  have hcongr : (fun ρ : ℂ ↦ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        ((stripPoint t ε - ρ)⁻¹).re) =
      fun ρ : ℂ ↦ (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) :=
    funext fun ρ ↦ by rw [xiZeroMult_def, re_sub_stripPoint_inv]
  rw [hcongr, ← logDeriv_apply] at htsum
  exact htsum

/-- Summability of the partial-fraction zero series for $\mathcal{L}[\xi](t, \varepsilon)$
away from zeros of $\xi$. -/
theorem summable_angularMomentum_riemannXi {t ε : ℝ} (hxi : riemannXi (stripPoint t ε) ≠ 0) :
    Summable (fun ρ : ℂ ↦
      (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) :=
  (re_logDeriv_zetaEntireCompletion_stripPoint hxi).1

/-- **Hadamard partial-fraction formula for $\mathcal{L}[\xi](t, \varepsilon)$** (Eq. `(3.4)`):
away from zeros of $\xi$,
$$\mathcal{L}[\xi](t, \varepsilon) = \|\xi(s)\|^2 \sum_{\rho} m(\rho)\,
\frac{\frac{1}{2} + \varepsilon - \mathrm{Re}\,\rho}{\|\rho - s\|^2}.$$ -/
theorem angularMomentum_riemannXi_eq_tsum {t ε : ℝ} (hxi : riemannXi (stripPoint t ε) ≠ 0) :
    angularMomentum riemannXi t ε =
      ‖riemannXi (stripPoint t ε)‖ ^ 2 *
        ∑' ρ : ℂ, (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) := by
  rw [angularMomentum_eq_normSq_mul_re_logDeriv
    (differentiable_riemannXi (stripPoint t ε)) hxi]
  have hld : logDeriv riemannXi (stripPoint t ε) =
      logDeriv TauCeti.LFunctions.zetaEntireCompletion (stripPoint t ε) := by
    rw [show riemannXi = fun z ↦ (1 / 2 : ℂ) * TauCeti.LFunctions.zetaEntireCompletion z from
        funext riemannXi_def,
      logDeriv_const_mul (stripPoint t ε) (1 / 2 : ℂ) (by norm_num)]
  rw [hld, (re_logDeriv_zetaEntireCompletion_stripPoint hxi).2]

/-! ### 3. Hadamard Partial-Fraction Formula for `χ.completedXi` (Eq. `(3.4)`) -/

/-- Zero multiplicity $m(\rho, \chi) = \mathrm{ord}_{s=\rho}\,\xi(s, \chi)$ of the completed
Dirichlet $\xi$-function for a Dirichlet character $\chi$. -/
@[expose] noncomputable def dirichletXiZeroMult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.completedXi ρ

theorem dirichletXiZeroMult_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    dirichletXiZeroMult χ ρ = analyticOrderNatAt χ.completedXi ρ := rfl

private lemma completedXi_eq_const_mul_dirichletData {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.completedXi = fun s : ℂ ↦
      (q : ℂ) ^ ((χ.parity : ℂ) / 2) *
        (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion s := by
  funext s
  rw [DirichletCharacter.completedXi_eq_cpow_mul_dirichletData_completed χ hχ s,
    TauCeti.LFunctions.dirichletData_entireCompletion_of_ne_one χ hχ hne]

private lemma dirichletData_const_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (q : ℂ) ^ ((χ.parity : ℂ) / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))

private lemma dirichletXiZeroMult_eq_dirichletData {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ρ : ℂ) :
    dirichletXiZeroMult χ ρ =
      analyticOrderNatAt (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion ρ := by
  rw [dirichletXiZeroMult_def, completedXi_eq_const_mul_dirichletData χ hχ hne,
    analyticOrderNatAt, analyticOrderNatAt]
  congr 1
  have hf := (TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ)
    |>.differentiable_entireCompletion
  have hmul : (fun s : ℂ ↦ (q : ℂ) ^ ((χ.parity : ℂ) / 2) *
      (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion s) =
      (fun _ : ℂ ↦ (q : ℂ) ^ ((χ.parity : ℂ) / 2)) *
        (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion := rfl
  rw [hmul, analyticOrderAt_mul analyticAt_const (hf.analyticAt ρ),
    analyticAt_const.analyticOrderAt_eq_zero.mpr (dirichletData_const_ne_zero χ), zero_add]

private lemma analyticOrderAt_completedXi_ne_top {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (ρ : ℂ) :
    analyticOrderAt χ.completedXi ρ ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ
    (DirichletCharacter.differentiable_completedXi hne).analyticAt]
  intro h
  have h2 : χ.completedXi 2 = 0 := by simp [h]
  rw [DirichletCharacter.completedXi_def] at h2
  have hq : (q : ℂ) ^ (((2 : ℂ) + (χ.parity : ℂ)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hcomp : χ.completedLFunction 2 = 0 := (mul_eq_zero.mp h2).resolve_left hq
  have hL : χ.LFunction 2 ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num)
  apply hL
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2
    (Or.inl (by norm_num)), hcomp, zero_div]

/-- For every nonprincipal Dirichlet character $\chi$, `0 < dirichletXiZeroMult χ ρ` holds iff
$\xi(\rho, \chi) = 0$. -/
theorem dirichletXiZeroMult_pos_iff {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (ρ : ℂ) :
    0 < dirichletXiZeroMult χ ρ ↔ χ.completedXi ρ = 0 := by
  rw [dirichletXiZeroMult_def, pos_iff_ne_zero, ne_eq, analyticOrderNatAt,
    ENat.toNat_eq_zero, not_or,
    ((DirichletCharacter.differentiable_completedXi hne).analyticAt ρ).analyticOrderAt_eq_zero,
    not_not]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, analyticOrderAt_completedXi_ne_top hne ρ⟩⟩

/-- For every nonprincipal primitive Dirichlet character $\chi$, every zero of $\xi(\cdot, \chi)$
lies strictly inside the open critical strip $0 < \mathrm{Re}\,\rho < 1$. -/
theorem re_mem_Ioo_of_dirichletXiZeroMult_pos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {ρ : ℂ} (hρ : 0 < dirichletXiZeroMult χ ρ) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hxi : χ.completedXi ρ = 0 := (dirichletXiZeroMult_pos_iff hne ρ).mp hρ
  rw [completedXi_eq_const_mul_dirichletData χ hχ hne] at hxi
  have hd : (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion ρ = 0 :=
    (mul_eq_zero.mp hxi).resolve_left (dirichletData_const_ne_zero χ)
  exact TauCeti.LFunctions.re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hd

/-- Critical-line reflection symmetry of zero multiplicities of $\xi(\cdot, \chi)$:
$m(1 - \overline{\rho}, \chi) = m(\rho, \chi)$ (Eq. `(1.6)`). -/
theorem dirichletXiZeroMult_one_sub_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ρ : ℂ) :
    dirichletXiZeroMult χ (1 - starRingEnd ℂ ρ) = dirichletXiZeroMult χ ρ := by
  rw [dirichletXiZeroMult_eq_dirichletData χ hχ hne,
    dirichletXiZeroMult_eq_dirichletData χ hχ hne,
    analyticOrderNatAt, analyticOrderNatAt,
    TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_one_sub_conj]

private lemma norm_logDeriv_LFunction_le_of_two_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖logDeriv χ.LFunction (σ : ℂ)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k ↦ (χ k : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ))
        (2 : ℂ) n‖ := by
  have hs1 : 1 < (σ : ℂ).re := by simp; linarith
  rw [χ.logDeriv_LFunction_eq_neg_LSeries hs1, norm_neg, LSeries]
  have hsum_σ : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun k ↦ (χ k : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_2 : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun k ↦ (χ k : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)).norm
  refine (norm_tsum_le_tsum_norm hsum_σ).trans (hsum_σ.tsum_le_tsum (fun n ↦ ?_) hsum_2)
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp only [ofReal_re, re_ofNat]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

/-- Every nonprincipal primitive Dirichlet character $\chi$ admits at least one nontrivial zero of
$\xi(s, \chi)$ in the open critical strip $0 < \mathrm{Re}\,\rho < 1$. -/
theorem exists_dirichletXi_zero_and_mult_pos {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < dirichletXiZeroMult χ ρ := by
  by_contra hno
  classical
  push Not at hno
  set f : ℂ → ℂ := (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion
  have hf_diff : Differentiable ℂ f :=
    (TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ)
      |>.differentiable_entireCompletion
  have hf0 : f 0 ≠ 0 :=
    TauCeti.LFunctions.dirichletData_entireCompletion_zero_ne_zero χ hχ
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have ho : TauCeti.OrderLE f 1 := orderLE_dirichletData_entireCompletion χ hχ hne
  have hord0 : ∀ ρ : ℂ, analyticOrderNatAt f ρ = 0 := by
    intro ρ
    by_contra hm
    have hpos : 0 < dirichletXiZeroMult χ ρ := by
      rw [dirichletXiZeroMult_eq_dirichletData χ hχ hne]
      exact Nat.pos_of_ne_zero hm
    have hre := re_mem_Ioo_of_dirichletXiZeroMult_pos hχ hne hpos
    exact Nat.not_lt.mpr (hno ρ hre.1 hre.2) hpos
  have hprod1 : ∀ z : ℂ, TauCeti.LFunctions.canonicalProductOne f z = 1 := by
    intro z
    rw [TauCeti.LFunctions.canonicalProductOne_def]
    simp [hord0]
  obtain ⟨A, B, hfac⟩ := TauCeti.LFunctions.exists_hadamard_factorization_orderOne hf_diff hf_ne ho
  have hf_exp : f = fun z : ℂ ↦ Complex.exp (A + B * z) := by
    funext z
    rw [hfac z, hord0 0, pow_zero, one_mul, hprod1 z, mul_one]
  have hre_const : ∀ σ : ℝ, (logDeriv f (σ : ℂ)).re = B.re := by
    intro σ
    have hlin : HasDerivAt (fun z : ℂ ↦ A + B * z) (0 + B * 1) (σ : ℂ) :=
      (hasDerivAt_const (σ : ℂ) A).add ((hasDerivAt_id (σ : ℂ)).const_mul B)
    rw [zero_add, mul_one] at hlin
    rw [hf_exp, logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  set C₀ : ℝ :=
    ∑' n : ℕ, ‖LSeries.term (fun k ↦ (χ k : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ))
      (2 : ℂ) n‖
  set M : ℝ := 2 * (|B.re| + |Real.log q / 2| + Real.log Real.pi / 2 + C₀ + 2)
  set σ : ℝ := max 2 (2 * Real.exp M)
  have hσ2 : 2 ≤ σ := le_max_left _ _
  have hσ_exp : 2 * Real.exp M ≤ σ := le_max_right _ _
  have hL_ne : χ.LFunction (σ : ℂ) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by simp; linarith)
  have hdig := TauCeti.LFunctions.logDeriv_dirichletData_entireCompletion_eq_digamma
    χ hχ hne (by simp; linarith : 0 < (σ : ℂ).re) hL_ne
  change logDeriv f (σ : ℂ) = _ at hdig
  set a : ℝ := if χ.Even then 0 else 1
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> norm_num
  set x : ℝ := (σ + a) / 2
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have harg : (((σ : ℂ) + if χ.Even then (0 : ℂ) else 1) / 2) = (x : ℂ) := by
    dsimp [x, a]
    split_ifs <;> push_cast <;> ring
  rw [harg, Complex.digamma_ofReal] at hdig
  have hre_dig := congrArg Complex.re hdig
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re] at hre_dig
  rw [hre_const σ] at hre_dig
  have hdig_ge : Real.log x - 1 ≤ Real.digamma x := by
    have habs := Real.abs_digamma_sub_log_le hx_pos
    have h1x : 1 / x ≤ 1 := div_le_one_of_le₀ hx1 hx_pos.le
    linarith [(abs_le.mp habs).1]
  have hL_re_ge : -C₀ ≤ (logDeriv χ.LFunction (σ : ℂ)).re := by
    have hnorm := norm_logDeriv_LFunction_le_of_two_le χ hσ2
    have habs : |(logDeriv χ.LFunction (σ : ℂ)).re| ≤ C₀ :=
      (Complex.abs_re_le_norm _).trans hnorm
    linarith [(abs_le.mp habs).1]
  have hlogx : M ≤ Real.log x := by
    have hexp_le : Real.exp M ≤ x := by dsimp [x]; linarith
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos M) hexp_le
  have hB_abs : B.re ≤ |B.re| := le_abs_self B.re
  have hq_abs : -|Real.log q / 2| ≤ Real.log q / 2 := neg_abs_le _
  dsimp [M] at hlogx
  linarith

private lemma re_logDeriv_dirichletData_stripPoint {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {t ε : ℝ}
    (hxi : χ.completedXi (stripPoint t ε) ≠ 0) :
    Summable (fun ρ : ℂ ↦
      (dirichletXiZeroMult χ ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) ∧
      (logDeriv (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion (stripPoint t ε)).re =
        ∑' ρ : ℂ,
          (dirichletXiZeroMult χ ρ : ℝ) *
            ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) := by
  have hd_ne : (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion (stripPoint t ε) ≠ 0 := by
    intro h
    apply hxi
    rw [completedXi_eq_const_mul_dirichletData χ hχ hne]
    dsimp only
    rw [h, mul_zero]
  have htsum := TauCeti.LFunctions.re_logDeriv_entireCompletion_eq_tsum
    (TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ)
    (TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ)
    (orderLE_dirichletData_entireCompletion χ hχ hne)
    (TauCeti.LFunctions.dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (fun ρ hρ ↦ by
      have h := TauCeti.LFunctions.re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero
        χ hχ hρ
      exact ⟨h.1.le, h.2.le⟩)
    hd_ne
  have hcongr : (fun ρ : ℂ ↦
        (analyticOrderNatAt (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion ρ : ℝ) *
          ((stripPoint t ε - ρ)⁻¹).re) =
      fun ρ : ℂ ↦
        (dirichletXiZeroMult χ ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) :=
    funext fun ρ ↦ by
      rw [dirichletXiZeroMult_eq_dirichletData χ hχ hne, re_sub_stripPoint_inv]
  rw [hcongr, ← logDeriv_apply] at htsum
  exact htsum

/-- Summability of the partial-fraction zero series for
$\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)$ away from zeros of $\xi(\cdot, \chi)$. -/
theorem summable_angularMomentum_completedXi {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {t ε : ℝ}
    (hxi : χ.completedXi (stripPoint t ε) ≠ 0) :
    Summable (fun ρ : ℂ ↦
      (dirichletXiZeroMult χ ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) :=
  (re_logDeriv_dirichletData_stripPoint hχ hne hxi).1

/-- **Hadamard partial-fraction formula for $\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)$**
(Eq. `(3.4)`): for every nonprincipal primitive Dirichlet character $\chi$ and every
$s = \frac{1}{2} + \varepsilon + i t$ with $\xi(s, \chi) \ne 0$,
$$\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon) = \|\xi(s, \chi)\|^2 \sum_{\rho} m(\rho, \chi)\,
\frac{\frac{1}{2} + \varepsilon - \mathrm{Re}\,\rho}{\|\rho - s\|^2}.$$ -/
theorem angularMomentum_completedXi_eq_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {t ε : ℝ}
    (hxi : χ.completedXi (stripPoint t ε) ≠ 0) :
    angularMomentum χ.completedXi t ε =
      ‖χ.completedXi (stripPoint t ε)‖ ^ 2 *
        ∑' ρ : ℂ,
          (dirichletXiZeroMult χ ρ : ℝ) *
            ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) := by
  rw [angularMomentum_eq_normSq_mul_re_logDeriv
    (DirichletCharacter.differentiable_completedXi hne (stripPoint t ε)) hxi]
  have hld : logDeriv χ.completedXi (stripPoint t ε) =
      logDeriv (TauCeti.LFunctions.dirichletData χ hχ).entireCompletion (stripPoint t ε) := by
    rw [completedXi_eq_const_mul_dirichletData χ hχ hne,
      logDeriv_const_mul (stripPoint t ε) _ (dirichletData_const_ne_zero χ)]
  rw [hld, (re_logDeriv_dirichletData_stripPoint hχ hne hxi).2]

/-! ### 4. Section 2.3 Finite-Truncation Erratum Witness for `riemannXi` -/

private lemma xiZeroMult_mul_re_inv_nonneg (ρ : ℂ) :
    0 ≤ (xiZeroMult ρ : ℝ) * (ρ⁻¹).re := by
  rcases Nat.eq_zero_or_pos (xiZeroMult ρ) with hm | hm
  · simp [hm]
  · have hre := (re_mem_Ioo_of_xiZeroMult_pos hm).1
    have hinv : 0 ≤ (ρ⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      exact div_nonneg hre.le (sq_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) hinv

private lemma summable_xiZeroMult_mul_re_inv :
    Summable (fun ρ : ℂ ↦ (xiZeroMult ρ : ℝ) * (ρ⁻¹).re) := by
  have hsum := TauCeti.LFunctions.summable_re_inv_entireCompletion
    TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    orderLE_riemannZetaData_entireCompletion
    riemannZetaData_entireCompletion_zero_ne_zero
    (fun _ hρ ↦ re_mem_Icc_of_riemannZetaData_entireCompletion_eq_zero hρ)
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at hsum
  exact hsum

private lemma infinite_xiZeroMult_mul_re_inv_pos :
    {ρ : ℂ | 0 < (xiZeroMult ρ : ℝ) * (ρ⁻¹).re}.Infinite := by
  let φ : ℝ → ℂ := fun t ↦ 1 / 2 + (t : ℂ) * I
  have hinj : Function.Injective φ := fun t₁ t₂ h ↦ by
    have him := congrArg Complex.im h
    simpa [φ] using him
  refine (infinite_riemannZeta_criticalLine_zeros.image hinj.injOn).mono ?_
  rintro _ ⟨t, ⟨_, hζ⟩, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have h0 : 0 < (φ t).re := by simp [φ]
  have h1 : (φ t).re < 1 := by simp [φ]; norm_num
  have hxi : riemannXi (φ t) = 0 :=
    (riemannXi_eq_zero_iff_riemannZeta_eq_zero h0 h1).mpr hζ
  have hm : (0 : ℝ) < (xiZeroMult (φ t) : ℝ) :=
    Nat.cast_pos.mpr ((xiZeroMult_pos_iff (φ t)).mpr hxi)
  have hφ_ne : φ t ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hinv : 0 < ((φ t)⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_pos h0 (sq_pos_of_pos (norm_pos_iff.mpr hφ_ne))
  exact mul_pos hm hinv

private lemma re_hadamardB_riemannXi_eq {A B : ℂ}
    (hfac : ∀ z : ℂ, TauCeti.LFunctions.zetaEntireCompletion z =
      z ^ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion 0) *
        Complex.exp (A + B * z) *
        TauCeti.LFunctions.canonicalProductOne TauCeti.LFunctions.zetaEntireCompletion z) :
    B.re = -∑' ρ : ℂ, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re := by
  have hB := TauCeti.LFunctions.re_hadamardB_eq_neg_tsum
    TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation
    orderLE_riemannZetaData_entireCompletion
    riemannZetaData_entireCompletion_zero_ne_zero
    (fun _ hρ ↦ re_mem_Icc_of_riemannZetaData_entireCompletion_eq_zero hρ)
    (fun z ↦ by rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]; exact hfac z)
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at hB
  exact hB

/-- **Section 2.3 finite-truncation erratum specialization for $\xi(s)$**: for any Hadamard
factorization $\xi(z) = \frac{1}{2} z^{m_0} e^{A + B z} P_1(z)$ of $\xi$ and any finite
truncation set $S$ of zeros (counted with multiplicity $m(\rho)$), the truncated exponential
factor has strictly negative angular momentum $\mathcal{L}[E^T](t, \varepsilon) < 0$ everywhere
in the plane (contradicting the paper's finite-$T$ assertion $\mathcal{L}[E^T] = 0$). -/
theorem angularMomentum_hadamardExpTrunc_riemannXi_neg {A B : ℂ}
    (hfac : ∀ z : ℂ, TauCeti.LFunctions.zetaEntireCompletion z =
      z ^ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion 0) *
        Complex.exp (A + B * z) *
        TauCeti.LFunctions.canonicalProductOne TauCeti.LFunctions.zetaEntireCompletion z)
    (S : Finset ℂ) (t ε : ℝ) :
    angularMomentum
      (fun s ↦ Complex.exp (A + (B + ∑ ρ ∈ S, (xiZeroMult ρ : ℂ) * ρ⁻¹) * s)) t ε < 0 := by
  have hS_re : (∑ ρ ∈ S, (ρ / (xiZeroMult ρ : ℂ))⁻¹).re =
      ∑ ρ ∈ S, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [inv_div, div_eq_mul_inv]
    simp
  have hneg := angularMomentum_hadamardExpTrunc_neg_of_infinite_pos
    xiZeroMult_mul_re_inv_nonneg summable_xiZeroMult_mul_re_inv
    infinite_xiZeroMult_mul_re_inv_pos A B S
    (fun ρ ↦ ρ / (xiZeroMult ρ : ℂ)) (re_hadamardB_riemannXi_eq hfac) hS_re t ε
  have hsum_eq : ∑ ρ ∈ S, (ρ / (xiZeroMult ρ : ℂ))⁻¹ = ∑ ρ ∈ S, (xiZeroMult ρ : ℂ) * ρ⁻¹ := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [inv_div, div_eq_mul_inv]
  have hfun : (fun s : ℂ ↦ Complex.exp (A + (B + ∑ ρ ∈ S, (ρ / (xiZeroMult ρ : ℂ))⁻¹) * s)) =
      fun s : ℂ ↦ Complex.exp (A + (B + ∑ ρ ∈ S, (xiZeroMult ρ : ℂ) * ρ⁻¹) * s) := by
    funext s
    rw [hsum_eq]
  rwa [hfun] at hneg

/-- Unweighted finite zero-set variant of `angularMomentum_hadamardExpTrunc_riemannXi_neg`:
for any finite set $S$ of zeros of $\xi$, `angularMomentum (hadamardExpTrunc A B S) t ε < 0`. -/
theorem angularMomentum_hadamardExpTrunc_riemannXi_zeroSet_neg {A B : ℂ}
    (hfac : ∀ z : ℂ, TauCeti.LFunctions.zetaEntireCompletion z =
      z ^ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion 0) *
        Complex.exp (A + B * z) *
        TauCeti.LFunctions.canonicalProductOne TauCeti.LFunctions.zetaEntireCompletion z)
    {S : Finset ℂ} (hS : ∀ ρ ∈ S, riemannXi ρ = 0) (t ε : ℝ) :
    angularMomentum (hadamardExpTrunc A B S) t ε < 0 := by
  rw [show hadamardExpTrunc A B S =
      fun s ↦ Complex.exp (A + (B + ∑ ρ ∈ S, ρ⁻¹) * s) from
      funext (hadamardExpTrunc_def A B S),
    angularMomentum_cexp_linear]
  have hnorm_pos :
      0 < ‖Complex.exp (A + (B + ∑ ρ ∈ S, ρ⁻¹) * stripPoint t ε)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  have hle_w : (∑ ρ ∈ S, ρ⁻¹).re ≤ ∑ ρ ∈ S, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hm1 : (1 : ℝ) ≤ (xiZeroMult ρ : ℝ) :=
      Nat.one_le_cast.mpr ((xiZeroMult_pos_iff ρ).mpr (hS ρ hρ))
    have hinv_nonneg : 0 ≤ (ρ⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      exact div_nonneg (re_mem_Ioo_of_xiZeroMult_pos ((xiZeroMult_pos_iff ρ).mpr (hS ρ hρ))).1.le
        (sq_nonneg _)
    exact le_mul_of_one_le_left hinv_nonneg hm1
  have hlt_tsum : ∑ ρ ∈ S, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re <
      ∑' ρ : ℂ, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re := by
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_notMem⟩ := infinite_xiZeroMult_mul_re_inv_pos.exists_notMem_finset S
    have hinsert : ∑ ρ ∈ insert ρ₀ S, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re ≤
        ∑' ρ : ℂ, (xiZeroMult ρ : ℝ) * (ρ⁻¹).re :=
      summable_xiZeroMult_mul_re_inv.sum_le_tsum (insert ρ₀ S)
        (fun ρ _ ↦ xiZeroMult_mul_re_inv_nonneg ρ)
    rw [Finset.sum_insert hρ₀_notMem] at hinsert
    have hρ₀ : 0 < (xiZeroMult ρ₀ : ℝ) * (ρ₀⁻¹).re := hρ₀_pos
    linarith
  have hdiff_neg : (B + ∑ ρ ∈ S, ρ⁻¹).re < 0 := by
    rw [Complex.add_re, re_hadamardB_riemannXi_eq hfac]
    linarith
  exact mul_neg_of_pos_of_neg hnorm_pos hdiff_neg

end Papers.arxiv_2501_10826
