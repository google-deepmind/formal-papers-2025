module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dorodnitsyn, Roman Kozlov, Sergey
   Meleshko, "Symmetry Approach to Integration of Ordinary Differential Equations with Retarded
   Argument", arXiv:2510.25391 (v3), https://arxiv.org/abs/2510.25391, DOI:
   https://doi.org/10.46298/ocnmp.16819. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25391.HamiltonianNoether
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Integral First-Variation Stationarity for Delay Hamiltonian Functionals

Formalizes the Subsection 6.2 integral first-variation stationarity characterizations of
Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations

* Integrated delay Hamiltonian first-variation identity:
  `delay_ham_variational_integral_identity`, `hasDerivAt_delayHamActionFunctional_variation`.
* Fundamental-lemma characterizations: `hamVarP_eq_zero_on_iff_integral_mul_eq_zero`,
  `hamVarQ_eq_zero_on_iff_integral_mul_eq_zero`, `hamVarT_eq_zero_on_iff_integral_mul_eq_zero`.
* Canonical and group-orbit stationarity equivalences:
  `delay_canonical_eq_zero_on_iff_variations`, `hamLocalExtremal_eq_zero_on_iff_orbit_variation`.

## Source correspondence

* Subsection 6.2: `delay_ham_variational_integral_identity` through
  `hamLocalExtremal_eq_zero_on_iff_orbit_variation`.

## Formalization Notes

None in Subsection 6.2.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2510_25391

/-! ### Subsection 6.2: Integral First-Variation Stationarity Characterizations -/

private theorem contDiff_one_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu).2.2
private theorem contDiff_comp_phase_traj {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hf : ContDiff ℝ n (uncurry3 f)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun s ↦ f s (q s) (p s)) := by
  have hEq : (fun s ↦ f s (q s) (p s)) = uncurry3 f ∘ fun s ↦ ![s, q s, p s] := funext fun _ ↦ rfl
  rw [hEq]
  exact hf.comp (contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [contDiff_id, hq, hp])
private theorem contDiff_hamXi {n : WithTop ℕ∞} {ξ : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hξ : ContDiff ℝ n (uncurry3 ξ)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (hamXi ξ q p) := by rw [hamXi_def]; exact contDiff_comp_phase_traj hξ hq hp
private theorem contDiff_hamEta {n : WithTop ℕ∞} {η : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hη : ContDiff ℝ n (uncurry3 η)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (hamEta η q p) := by rw [hamEta_def]; exact contDiff_comp_phase_traj hη hq hp
private theorem contDiff_hamNu {n : WithTop ℕ∞} {ν : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hν : ContDiff ℝ n (uncurry3 ν)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (hamNu ν q p) := by rw [hamNu_def]; exact contDiff_comp_phase_traj hν hq hp

private theorem deriv_eq_zero_outside_Ioo {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (h0 : ∀ t ∉ Set.Ioo α β, f t = 0)
    {x : ℝ} (hx : x ∉ Set.Ioo α β) : deriv f x = 0 := by
  have _ := hαβ
  rcases le_or_gt x α with hle | hgt
  · have hc : ∀ t ∈ Set.Iic x, f t = 0 := fun t ht ↦ h0 t fun h ↦ not_lt_of_ge (ht.trans hle) h.1
    exact UniqueDiffWithinAt.eq_deriv (Set.Iic x) (uniqueDiffWithinAt_Iic x)
      (hf x).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Set.Iic x) (0 : ℝ)).congr hc (hc x le_rfl))
  · have hge : β ≤ x := le_of_not_gt fun hlt ↦ hx ⟨hgt, hlt⟩
    have hc : ∀ t ∈ Set.Ici x, f t = 0 := fun t ht ↦ h0 t fun h ↦ not_lt_of_ge (hge.trans ht) h.2
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici x) (uniqueDiffWithinAt_Ici x)
      (hf x).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr hc (hc x le_rfl))

private theorem contDiff_add_const (c : ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ s + c) :=
  contDiff_id.add contDiff_const
private theorem contDiff_sub_const (c : ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ s - c) :=
  contDiff_id.sub contDiff_const

private theorem contDiff_one_evalHam_of_contDiff_one (τ : ℝ)
    {G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hG : ContDiff ℝ 1 (uncurry6 G)) (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (evalHam τ G q p) := by
  have hjet : ContDiff ℝ 1 (fun s : ℝ ↦
      (![s, s - τ, q s, q (s - τ), p s, p (s - τ)] : Fin 6 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      exacts [contDiff_id, contDiff_sub_const τ, hq, hq.comp (contDiff_sub_const τ),
        hp, hp.comp (contDiff_sub_const τ)]
  rw [show evalHam τ G q p = (uncurry6 G) ∘ (fun s ↦
      (![s, s - τ, q s, q (s - τ), p s, p (s - τ)] : Fin 6 → ℝ)) from
      funext fun s ↦ evalHam_def τ G q p s]
  exact hG.comp hjet

private theorem continuous_evalHam_of_continuous (τ : ℝ)
    {G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hG : Continuous (uncurry6 G)) (hq : Continuous q) (hp : Continuous p) :
    Continuous (evalHam τ G q p) := by
  have hjet : Continuous (fun s : ℝ ↦
      (![s, s - τ, q s, q (s - τ), p s, p (s - τ)] : Fin 6 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      exacts [continuous_id, continuous_id.sub continuous_const, hq,
        hq.comp (continuous_id.sub continuous_const), hp,
        hp.comp (continuous_id.sub continuous_const)]
  rw [show evalHam τ G q p = (uncurry6 G) ∘ (fun s ↦
      (![s, s - τ, q s, q (s - τ), p s, p (s - τ)] : Fin 6 → ℝ)) from
      funext fun s ↦ evalHam_def τ G q p s]
  exact hG.comp hjet

private theorem continuous_coordHamPartial (i : Fin 6) {H G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hG : ∀ x : Fin 6 → ℝ,
      deriv (fun s ↦ uncurry6 H (Function.update x i s)) (x i) = uncurry6 G x) :
    Continuous (uncurry6 G) := by
  rw [show uncurry6 G = fun x ↦ fderiv ℝ (uncurry6 H) x (Pi.single i 1) from funext fun x ↦ by
    rw [← hG x, deriv_update_eq_fderiv_single (hH.differentiable one_ne_zero x) i]]
  exact ((hH.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

private theorem continuous_uncurry6_hamPartials {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) :
    Continuous (uncurry6 (hamPartialT H)) ∧ Continuous (uncurry6 (hamPartialTMinus H)) ∧
      Continuous (uncurry6 (hamPartialQ H)) ∧ Continuous (uncurry6 (hamPartialQMinus H)) ∧
      Continuous (uncurry6 (hamPartialP H)) ∧ Continuous (uncurry6 (hamPartialPMinus H)) := by
  have hv : ∀ x : Fin 6 → ℝ, ![x 0, x 1, x 2, x 3, x 4, x 5] = x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hp := fun x : Fin 6 → ℝ ↦ uncurry6_hamPartial_vec H (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  exact ⟨continuous_coordHamPartial 0 hH fun x ↦ by have h := (hp x).1; rwa [hv x] at h,
    continuous_coordHamPartial 1 hH fun x ↦ by have h := (hp x).2.1; rwa [hv x] at h,
    continuous_coordHamPartial 2 hH fun x ↦ by have h := (hp x).2.2.1; rwa [hv x] at h,
    continuous_coordHamPartial 3 hH fun x ↦ by have h := (hp x).2.2.2.1; rwa [hv x] at h,
    continuous_coordHamPartial 4 hH fun x ↦ by have h := (hp x).2.2.2.2.1; rwa [hv x] at h,
    continuous_coordHamPartial 5 hH fun x ↦ by have h := (hp x).2.2.2.2.2; rwa [hv x] at h⟩

private theorem continuous_hamVarP_of_contDiff (τ α₁ α₂ α₃ α₄ : ℝ)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) :
    Continuous (hamVarP τ α₁ α₂ α₃ α₄ H q p) := by
  obtain ⟨-, -, -, -, hpP, hpPM⟩ := continuous_uncurry6_hamPartials hH
  have hdq : Continuous (deriv q) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hq).2.2.continuous
  rw [funext fun t ↦ hamVarP_def τ α₁ α₂ α₃ α₄ H q p t]
  exact (((hdq.comp (continuous_id.add continuous_const)).const_mul α₁).add
      (hdq.const_mul (α₂ + α₃)) |>.add
      ((hdq.comp (continuous_id.sub continuous_const)).const_mul α₄)).sub
    ((continuous_evalHam_of_continuous τ hpP hq.continuous hp.continuous).add
      ((continuous_evalHam_of_continuous τ hpPM hq.continuous hp.continuous).comp
        (continuous_id.add continuous_const)))

private theorem continuous_hamVarQ_of_contDiff (τ α₁ α₂ α₃ α₄ : ℝ)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) :
    Continuous (hamVarQ τ α₁ α₂ α₃ α₄ H q p) := by
  obtain ⟨-, -, hpQ, hpQM, -, -⟩ := continuous_uncurry6_hamPartials hH
  have hdp : Continuous (deriv p) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hp).2.2.continuous
  rw [funext fun t ↦ hamVarQ_def τ α₁ α₂ α₃ α₄ H q p t]
  exact ((((hdp.comp (continuous_id.add continuous_const)).const_mul α₄).add
      (hdp.const_mul (α₂ + α₃)) |>.add
      ((hdp.comp (continuous_id.sub continuous_const)).const_mul α₁)).add
    (continuous_evalHam_of_continuous τ hpQ hq.continuous hp.continuous) |>.add
    ((continuous_evalHam_of_continuous τ hpQM hq.continuous hp.continuous).comp
      (continuous_id.add continuous_const))).neg

private theorem continuous_hamVarT_of_contDiff (τ α₂ α₄ : ℝ)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    Continuous (hamVarT τ α₂ α₄ H q p) := by
  obtain ⟨hpT, hpTM, -, -, -, -⟩ := continuous_uncurry6_hamPartials hH
  have hdq := contDiff_one_deriv_of_two hq; have hq1 := hq.of_le one_le_two
  have hbr : ContDiff ℝ 1 (fun s : ℝ ↦
      α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
      α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) :=
    (contDiff_const.mul ((hp.mul hdq).sub
      ((hp.comp (contDiff_sub_const τ)).mul (hdq.comp (contDiff_sub_const τ))))).add
      (contDiff_const.mul (((hp.comp (contDiff_add_const τ)).mul hdq).sub
        (hp.mul (hdq.comp (contDiff_sub_const τ)))))
  have hEv := contDiff_one_evalHam_of_contDiff_one τ hH hq1 hp
  rw [funext fun t ↦ hamVarT_def τ α₂ α₄ H q p t]
  exact (((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hbr).2.2.continuous.add
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hEv).2.2.continuous).sub
    ((continuous_evalHam_of_continuous τ hpT hq1.continuous hp.continuous).add
      ((continuous_evalHam_of_continuous τ hpTM hq1.continuous hp.continuous).comp
        (continuous_id.add continuous_const)))

private theorem contDiff_one_hamNoetherCurrent_of_contDiff (τ α₁ α₂ α₃ α₄ : ℝ)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {ξ η : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hξ : ContDiff ℝ 1 (uncurry3 ξ))
    (hη : ContDiff ℝ 1 (uncurry3 η)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) := by
  have hdq := contDiff_one_deriv_of_two hq; have hq1 := hq.of_le one_le_two
  have hM : ContDiff ℝ 1 (fun s : ℝ ↦ α₄ * p (s + τ) + (α₂ + α₃) * p s + α₁ * p (s - τ)) :=
    ((contDiff_const.mul (hp.comp (contDiff_add_const τ))).add
      (contDiff_const.mul hp)).add (contDiff_const.mul (hp.comp (contDiff_sub_const τ)))
  have hB : ContDiff ℝ 1 (fun s : ℝ ↦
      α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
      α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ)) + evalHam τ H q p s) :=
    ((contDiff_const.mul ((hp.mul hdq).sub
        ((hp.comp (contDiff_sub_const τ)).mul (hdq.comp (contDiff_sub_const τ))))).add
      (contDiff_const.mul (((hp.comp (contDiff_add_const τ)).mul hdq).sub
        (hp.mul (hdq.comp (contDiff_sub_const τ)))))).add
      (contDiff_one_evalHam_of_contDiff_one τ hH hq1 hp)
  rw [funext fun t ↦ hamNoetherCurrent_def τ α₁ α₂ α₃ α₄ H ξ η q p t]
  exact ((contDiff_hamEta hη hq1 hp).mul hM).sub ((contDiff_hamXi hξ hq1 hp).mul hB)

private theorem continuous_hamNoetherDiffTerm_of_contDiff (τ α₁ α₂ α₄ : ℝ)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {ξ η ν : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hξ : ContDiff ℝ 1 (uncurry3 ξ))
    (hη : ContDiff ℝ 1 (uncurry3 η)) (hν : ContDiff ℝ 1 (uncurry3 ν))
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    Continuous (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) := by
  obtain ⟨-, hpTM, -, hpUM, -, hpPM⟩ := continuous_uncurry6_hamPartials hH
  have hdq := contDiff_one_deriv_of_two hq; have hq1 := hq.of_le one_le_two
  have hXi1 := contDiff_hamXi hξ hq1 hp; have hEta1 := contDiff_hamEta hη hq1 hp
  have hNu1 := contDiff_hamNu hν hq1 hp
  have hdXi := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hXi1).2.2.continuous
  have hdEta := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hEta1).2.2.continuous
  have hshift : Continuous (fun s : ℝ ↦ s - τ) := continuous_id.sub continuous_const
  have hwt : Continuous (fun s : ℝ ↦ α₂ * p (s - τ) + α₄ * p s) :=
    (continuous_const.mul (hp.continuous.comp hshift)).add (continuous_const.mul hp.continuous)
  rw [funext fun t ↦ hamNoetherDiffTerm_def τ α₁ α₂ α₄ H ξ η ν q p t]
  exact (((((hwt.mul (hdEta.comp hshift)).add
      ((hNu1.continuous.comp hshift).mul
        ((continuous_const.mul hdq.continuous).add
          (continuous_const.mul (hdq.continuous.comp hshift))))).sub
      ((hwt.mul (hdq.continuous.comp hshift)).mul (hdXi.comp hshift))).sub
      ((hXi1.continuous.comp hshift).mul
        (continuous_evalHam_of_continuous τ hpTM hq1.continuous hp.continuous))).sub
      ((hEta1.continuous.comp hshift).mul
        (continuous_evalHam_of_continuous τ hpUM hq1.continuous hp.continuous))).sub
      ((hNu1.continuous.comp hshift).mul
        (continuous_evalHam_of_continuous τ hpPM hq1.continuous hp.continuous))

/-- **Integrated delay Hamiltonian first-variation identity**: for $\tau > 0$, $a + \tau < b$,
$C^1$ $H, p$, $C^2$ $q$, and $C^1$ perturbations $\xi, \eta, \nu$ vanishing outside
$(a, b - \tau)$, $\int_a^b (X(\tilde{H}) + \tilde{H}\,D(\xi))\,dt =
\int_a^b (\xi\,\frac{\delta \tilde{H}}{\delta t} + \eta\,\frac{\delta \tilde{H}}{\delta q} +
\nu\,\frac{\delta \tilde{H}}{\delta p})\,dt$. -/
theorem delay_ham_variational_integral_identity {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p ξ η ν : ℝ → ℝ)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p)
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η) (hν : ContDiff ℝ 1 ν)
    (hξ0 : ∀ t ∉ Set.Ioo a (b - τ), ξ t = 0)
    (hη0 : ∀ t ∉ Set.Ioo a (b - τ), η t = 0)
    (hν0 : ∀ t ∉ Set.Ioo a (b - τ), ν t = 0) :
    (∫ t in a..b, hamInvarianceLHS τ α₁ α₂ α₃ α₄ H
        (fun s _ _ ↦ ξ s) (fun s _ _ ↦ η s) (fun s _ _ ↦ ν s) q p t) =
      ∫ t in a..b, (ξ t * hamVarT τ α₂ α₄ H q p t + η t * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
        ν t * hamVarP τ α₁ α₂ α₃ α₄ H q p t) := by
  set ξ3 : ℝ → ℝ → ℝ → ℝ := fun s _ _ ↦ ξ s
  set η3 : ℝ → ℝ → ℝ → ℝ := fun s _ _ ↦ η s
  set ν3 : ℝ → ℝ → ℝ → ℝ := fun s _ _ ↦ ν s
  have hξ3 : ContDiff ℝ 1 (uncurry3 ξ3) := hξ.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)
  have hη3 : ContDiff ℝ 1 (uncurry3 η3) := hη.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)
  have hν3 : ContDiff ℝ 1 (uncurry3 ν3) := hν.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)
  have hC1 := contDiff_one_hamNoetherCurrent_of_contDiff τ α₁ α₂ α₃ α₄ hH hξ3 hη3 hq hp
  have hdC := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hC1).2.2.continuous
  have hP := continuous_hamNoetherDiffTerm_of_contDiff τ α₁ α₂ α₄ hH hξ3 hη3 hν3 hq hp
  have hq1 := hq.of_le one_le_two
  have hExt : Continuous (hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ3 η3 ν3 q p) := by
    rw [funext fun t ↦ hamLocalExtremal_def τ α₁ α₂ α₃ α₄ H ξ3 η3 ν3 q p t]
    exact ((hξ.continuous.mul (continuous_hamVarT_of_contDiff τ α₂ α₄ hH hq hp)).add
      (hη.continuous.mul (continuous_hamVarQ_of_contDiff τ α₁ α₂ α₃ α₄ hH hq1 hp))).add
      (hν.continuous.mul (continuous_hamVarP_of_contDiff τ α₁ α₂ α₃ α₄ hH hq1 hp))
  have hC0 : ∀ x ∉ Set.Ioo a (b - τ),
      hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ3 η3 q p x = 0 := fun x hx ↦ by
    rw [hamNoetherCurrent_def, hamXi_apply, hamEta_apply]
    simp [ξ3, η3, hξ0 x hx, hη0 x hx]
  have hIntC : (∫ t in a..b, deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ3 η3 q p) t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hC1.differentiable one_ne_zero t).hasDerivAt) (hdC.intervalIntegrable a b),
      hC0 b (fun h ↦ by linarith [h.2, hτ]), hC0 a (fun h ↦ by linarith [h.1]), sub_self]
  have hP0 : ∀ s, s - τ ∉ Set.Ioo a (b - τ) →
      hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p s = 0 := fun s hs ↦ by
    have hdξ := deriv_eq_zero_outside_Ioo (by linarith [hab]) (hξ.differentiable one_ne_zero) hξ0 hs
    have hdη := deriv_eq_zero_outside_Ioo (by linarith [hab]) (hη.differentiable one_ne_zero) hη0 hs
    have h1 : hamXi ξ3 q p = ξ := funext fun _ ↦ by simp [ξ3]
    have h2 : hamEta η3 q p = η := funext fun _ ↦ by simp [η3]
    have h3 : hamNu ν3 q p = ν := funext fun _ ↦ by simp [ν3]
    rw [hamNoetherDiffTerm_def, h1, h2, h3, hξ0 _ hs, hη0 _ hs, hν0 _ hs, hdξ, hdη]; ring
  have hPa : (∫ s in a..(a + τ), hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p s) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hP0 s fun h ↦ by linarith [hs.2, h.1]).trans intervalIntegral.integral_zero
  have hPb : (∫ s in b..(b + τ), hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p s) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hP0 s fun h ↦ by linarith [hs.1, h.2]).trans intervalIntegral.integral_zero
  have hShift : (∫ t in a..b, hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p (t + τ)) =
      ∫ t in a..b, hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p t := by
    rw [intervalIntegral.integral_comp_add_right]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (hP.intervalIntegrable (μ := MeasureTheory.volume) b (b + τ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) a (a + τ))
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a + τ) (b + τ))
    linarith
  have hiP : IntervalIntegrable (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p)
      MeasureTheory.volume a b := hP.intervalIntegrable a b
  have hiPs :
      IntervalIntegrable (fun t ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p (t + τ))
        MeasureTheory.volume a b :=
    (hP.comp (continuous_id.add continuous_const)).intervalIntegrable a b
  have hIntP : (∫ t in a..b,
      (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p t -
        hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ3 η3 ν3 q p (t + τ))) = 0 := by
    rw [intervalIntegral.integral_sub hiP hiPs, hShift, sub_self]
  rw [intervalIntegral.integral_congr fun t _ ↦
      hamiltonian_noether_identity_of_contDiff τ α₁ α₂ α₃ α₄ H ξ3 η3 ν3 q p t hH hξ3 hη3 hq hp,
    intervalIntegral.integral_add ((hExt.intervalIntegrable a b).add (hdC.intervalIntegrable a b))
      (hiP.sub hiPs),
    intervalIntegral.integral_add (hExt.intervalIntegrable a b) (hdC.intervalIntegrable a b),
    hIntC, hIntP, add_zero, add_zero]
  exact intervalIntegral.integral_congr fun t _ ↦
    hamLocalExtremal_def τ α₁ α₂ α₃ α₄ H ξ3 η3 ν3 q p t

/-- First variation of `delayHamActionFunctional` at $\varepsilon = 0$ along phase-space
perturbations $(q + \varepsilon \eta, p + \varepsilon \nu)$ vanishing outside $(a, b - \tau)$. -/
theorem hasDerivAt_delayHamActionFunctional_variation {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p η ν : ℝ → ℝ)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p)
    (hη : ContDiff ℝ 2 η) (hν : ContDiff ℝ 1 ν)
    (hη0 : ∀ t ∉ Set.Ioo a (b - τ), η t = 0)
    (hν0 : ∀ t ∉ Set.Ioo a (b - τ), ν t = 0) :
    HasDerivAt (fun ε ↦ delayHamActionFunctional τ α₁ α₂ α₃ α₄ H a b
        (fun s ↦ q s + ε * η s) (fun s ↦ p s + ε * ν s))
      (∫ t in a..b, (η t * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
        ν t * hamVarP τ α₁ α₂ α₃ α₄ H q p t)) 0 := by
  have hq1 := hq.of_le one_le_two
  have hη1 := hη.of_le one_le_two
  have hdq := contDiff_one_deriv_of_two hq
  have hdη := contDiff_one_deriv_of_two hη
  let Ψ : ℝ × ℝ → ℝ := fun z ↦
    (p (z.2 - τ) + z.1 * ν (z.2 - τ)) *
        (α₁ * (deriv q z.2 + z.1 * deriv η z.2) +
          α₂ * (deriv q (z.2 - τ) + z.1 * deriv η (z.2 - τ))) +
      (p z.2 + z.1 * ν z.2) *
        (α₃ * (deriv q z.2 + z.1 * deriv η z.2) +
          α₄ * (deriv q (z.2 - τ) + z.1 * deriv η (z.2 - τ))) -
      H z.2 (z.2 - τ) (q z.2 + z.1 * η z.2) (q (z.2 - τ) + z.1 * η (z.2 - τ))
        (p z.2 + z.1 * ν z.2) (p (z.2 - τ) + z.1 * ν (z.2 - τ))
  have hΨ : ContDiff ℝ 1 Ψ := by
    have hfst : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
    have hsnd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2) := contDiff_snd
    have hsm : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2 - τ) := hsnd.sub contDiff_const
    have hq_z := hq1.comp hsnd
    have hqm_z := hq1.comp hsm
    have hη_z := hη1.comp hsnd
    have hηm_z := hη1.comp hsm
    have hp_z := hp.comp hsnd
    have hpm_z := hp.comp hsm
    have hν_z := hν.comp hsnd
    have hνm_z := hν.comp hsm
    have hdq_z := hdq.comp hsnd
    have hdqm_z := hdq.comp hsm
    have hdη_z := hdη.comp hsnd
    have hdηm_z := hdη.comp hsm
    have hP0 := hp_z.add (hfst.mul hν_z)
    have hPm := hpm_z.add (hfst.mul hνm_z)
    have hQ0 := hq_z.add (hfst.mul hη_z)
    have hQm := hqm_z.add (hfst.mul hηm_z)
    have hdQ0 := hdq_z.add (hfst.mul hdη_z)
    have hdQm := hdqm_z.add (hfst.mul hdηm_z)
    have hH_z : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ H z.2 (z.2 - τ)
        (q z.2 + z.1 * η z.2) (q (z.2 - τ) + z.1 * η (z.2 - τ))
        (p z.2 + z.1 * ν z.2) (p (z.2 - τ) + z.1 * ν (z.2 - τ))) := by
      have hEq : (fun z : ℝ × ℝ ↦ H z.2 (z.2 - τ)
          (q z.2 + z.1 * η z.2) (q (z.2 - τ) + z.1 * η (z.2 - τ))
          (p z.2 + z.1 * ν z.2) (p (z.2 - τ) + z.1 * ν (z.2 - τ))) =
          uncurry6 H ∘ fun z : ℝ × ℝ ↦ (![z.2, z.2 - τ, q z.2 + z.1 * η z.2,
            q (z.2 - τ) + z.1 * η (z.2 - τ), p z.2 + z.1 * ν z.2,
            p (z.2 - τ) + z.1 * ν (z.2 - τ)] : Fin 6 → ℝ) := funext fun _ ↦ rfl
      rw [hEq]
      exact hH.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i; exacts [hsnd, hsm, hQ0, hQm, hP0, hPm])
    exact ((hPm.mul (((contDiff_const (c := α₁)).mul hdQ0).add
        ((contDiff_const (c := α₂)).mul hdQm))).add
      (hP0.mul (((contDiff_const (c := α₃)).mul hdQ0).add
        ((contDiff_const (c := α₄)).mul hdQm)))).sub hH_z
  have hΨ_pt : ∀ t : ℝ, HasDerivAt (fun ε ↦ Ψ (ε, t))
      (hamInvarianceLHS τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) (fun s _ _ ↦ η s)
        (fun s _ _ ↦ ν s) q p t) 0 := fun t ↦ by
    have hP0 := ((hasDerivAt_id (0 : ℝ)).mul_const (ν t)).const_add (p t)
    have hPm := ((hasDerivAt_id (0 : ℝ)).mul_const (ν (t - τ))).const_add (p (t - τ))
    have hdQ0 := ((hasDerivAt_id (0 : ℝ)).mul_const (deriv η t)).const_add (deriv q t)
    have hdQm := ((hasDerivAt_id (0 : ℝ)).mul_const (deriv η (t - τ))).const_add (deriv q (t - τ))
    have hkin := (hPm.fun_mul ((hdQ0.const_mul α₁).fun_add (hdQm.const_mul α₂))).fun_add
      (hP0.fun_mul ((hdQ0.const_mul α₃).fun_add (hdQm.const_mul α₄)))
    let γ : Fin 6 → ℝ → ℝ := fun i ε ↦
      ![t, t - τ, q t + ε * η t, q (t - τ) + ε * η (t - τ),
        p t + ε * ν t, p (t - τ) + ε * ν (t - τ)] i
    let γ' : Fin 6 → ℝ := ![0, 0, η t, η (t - τ), ν t, ν (t - τ)]
    have hx0 : (fun i ↦ γ i 0) = ![t, t - τ, q t, q (t - τ), p t, p (t - τ)] := by
      ext i; fin_cases i <;> dsimp only [γ] <;> simp
    have hγ : ∀ i : Fin 6, HasDerivAt (γ i) (γ' i) 0 := fun i ↦ by
      fin_cases i <;> simp only [γ, γ', Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      · exact hasDerivAt_const 0 t
      · exact hasDerivAt_const 0 (t - τ)
      · exact (((hasDerivAt_id (0 : ℝ)).mul_const (η t)).const_add (q t)).congr_deriv (by ring)
      · exact (((hasDerivAt_id (0 : ℝ)).mul_const (η (t - τ))).const_add
          (q (t - τ))).congr_deriv (by ring)
      · exact (((hasDerivAt_id (0 : ℝ)).mul_const (ν t)).const_add (p t)).congr_deriv (by ring)
      · exact (((hasDerivAt_id (0 : ℝ)).mul_const (ν (t - τ))).const_add
          (p (t - τ))).congr_deriv (by ring)
    have hH_comp : HasDerivAt (fun ε ↦ H t (t - τ) (q t + ε * η t) (q (t - τ) + ε * η (t - τ))
        (p t + ε * ν t) (p (t - τ) + ε * ν (t - τ)))
        (η t * evalHam τ (hamPartialQ H) q p t +
          η (t - τ) * evalHam τ (hamPartialQMinus H) q p t +
          ν t * evalHam τ (hamPartialP H) q p t +
          ν (t - τ) * evalHam τ (hamPartialPMinus H) q p t) 0 := by
      have hH_at : DifferentiableAt ℝ (uncurry6 H) (fun i ↦ γ i 0) :=
        hx0.symm ▸ hH.differentiable one_ne_zero ![t, t - τ, q t, q (t - τ), p t, p (t - τ)]
      refine (hasDerivAt_comp_fin hH_at hγ).congr_deriv ?_
      have hx0' : ∀ i, γ i 0 = ![t, t - τ, q t, q (t - τ), p t, p (t - τ)] i := congr_fun hx0
      simp_rw [hx0, hx0']
      obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ :=
        uncurry6_hamPartial_vec H t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
      rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5]
      simp only [γ', evalHam_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    refine (hkin.fun_sub hH_comp).congr_deriv ?_
    have hXi0 : hamXi (fun _ _ _ ↦ (0 : ℝ)) q p = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [hamXi_apply]
    have hEta0 : hamEta (fun s _ _ ↦ η s) q p = η := funext fun _ ↦ by rw [hamEta_apply]
    have hNu0 : hamNu (fun s _ _ ↦ ν s) q p = ν := funext fun _ ↦ by rw [hamNu_apply]
    rw [hamInvarianceLHS_eq_expanded, hXi0, hEta0, hNu0]
    simp only [evalHam_def, deriv_const, mul_zero, zero_mul, add_zero, one_mul, id_eq]
    ring
  obtain ⟨-, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hΨ.contDiffOn (x₀ := 0) (a := a) (b := b) (fun _ _ ↦ Set.mem_univ _)
  have hslice : ∀ t : ℝ, fderiv ℝ Ψ (0, t) (1, 0) =
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) (fun s _ _ ↦ η s)
        (fun s _ _ ↦ ν s) q p t := fun t ↦ by
    have hp' := hasDerivAt_parameterCurve (hΨ.differentiable one_ne_zero (0, t))
    rw [timeFDeriv_apply] at hp'
    exact hp'.unique (hΨ_pt t)
  have hId := delay_ham_variational_integral_identity
    (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (α₄ := α₄) hτ hab H q p (fun _ ↦ 0) η ν
    hH hq hp contDiff_const hη1 hν (fun _ _ ↦ rfl) hη0 hν0
  have hFn : (fun ε ↦ ∫ t in a..b, Ψ (ε, t)) = fun ε ↦ delayHamActionFunctional τ α₁ α₂ α₃ α₄ H a b
      (fun s ↦ q s + ε * η s) (fun s ↦ p s + ε * ν s) := by
    ext ε
    rw [delayHamActionFunctional_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd_q : ∀ s, deriv (fun r ↦ q r + ε * η r) s = deriv q s + ε * deriv η s := fun s ↦
      ((hq1.differentiable one_ne_zero s).hasDerivAt.add
        ((hη1.differentiable one_ne_zero s).hasDerivAt.const_mul ε)).deriv
    rw [hamTilde_def, evalHam_def, hd_q t, hd_q (t - τ)]
  rw [hFn] at hd
  refine hd.congr_deriv ?_
  rw [intervalIntegral.integral_congr fun t _ ↦ hslice t, hId]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private theorem eq_zero_on_Ioo_iff_integral_mul_eq_zero {a b α β : ℝ}
    (ha : a ≤ α) (hαβ : α < β) (hb : β ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo α β)) :
    (∀ t ∈ Set.Ioo α β, g t = 0) ↔
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo α β → ∫ t in a..b, ψ t * g t = 0 := by
  refine ⟨fun hZero ψ _ hψU ↦ (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_
      ).trans intervalIntegral.integral_zero, fun hInt t₀ ht₀ ↦ ?_⟩
  · by_cases ht : t ∈ Set.Ioo α β
    · rw [hZero t ht, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hψU h)), zero_mul]
  · have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo α β →
        ∫ x, ψ x • g x = 0 := fun ψ hψ _ hψU ↦ by
      have h1 : ∫ x in a..b, ψ x • g x = 0 := by simpa only [smul_eq_mul] using hInt ψ hψ hψU
      rw [intervalIntegral.integral_of_le (by linarith [ha, hαβ, hb])] at h1
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_, h1]
      have hx' : x ∉ Set.Ioo α β := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hψU h)), zero_smul]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hg.locallyIntegrableOn measurableSet_Ioo) htest)) isOpen_Ioo hg continuousOn_const ht₀

/-- Fundamental-lemma characterization of $\delta \tilde{H} / \delta p = 0$ on
$(a, b - \tau)$. -/
theorem hamVarP_eq_zero_on_iff_integral_mul_eq_zero {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hg : ContinuousOn (hamVarP τ α₁ α₂ α₃ α₄ H q p) (Set.Ioo a (b - τ))) :
    (∀ t ∈ Set.Ioo a (b - τ), hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0) ↔
      ∀ ν : ℝ → ℝ, ContDiff ℝ ∞ ν → tsupport ν ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, ν t * hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0 :=
  eq_zero_on_Ioo_iff_integral_mul_eq_zero le_rfl (by linarith [hab]) (by linarith [hτ]) hg

/-- Fundamental-lemma characterization of $\delta \tilde{H} / \delta q = 0$ on
$(a, b - \tau)$. -/
theorem hamVarQ_eq_zero_on_iff_integral_mul_eq_zero {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hg : ContinuousOn (hamVarQ τ α₁ α₂ α₃ α₄ H q p) (Set.Ioo a (b - τ))) :
    (∀ t ∈ Set.Ioo a (b - τ), hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0) ↔
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, η t * hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0 :=
  eq_zero_on_Ioo_iff_integral_mul_eq_zero le_rfl (by linarith [hab]) (by linarith [hτ]) hg

/-- Fundamental-lemma characterization of $\delta \tilde{H} / \delta t = 0$ on
$(a, b - \tau)$. -/
theorem hamVarT_eq_zero_on_iff_integral_mul_eq_zero {τ α₂ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hg : ContinuousOn (hamVarT τ α₂ α₄ H q p) (Set.Ioo a (b - τ))) :
    (∀ t ∈ Set.Ioo a (b - τ), hamVarT τ α₂ α₄ H q p t = 0) ↔
      ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → tsupport ξ ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, ξ t * hamVarT τ α₂ α₄ H q p t = 0 :=
  eq_zero_on_Ioo_iff_integral_mul_eq_zero le_rfl (by linarith [hab]) (by linarith [hτ]) hg

/-- **Canonical delay Hamiltonian stationarity characterization**: for $C^1$ $H, p$ and $C^2$
$q$, the canonical delay Hamiltonian equations $\delta \tilde{H} / \delta p = 0$ and
$\delta \tilde{H} / \delta q = 0$ hold on $(a, b - \tau)$ if and only if the first
variation of `delayHamActionFunctional` vanishes along all smooth compactly supported phase-space
perturbations $(q + \varepsilon \eta, p + \varepsilon \nu)$ supported in $(a, b - \tau)$.
-/
theorem delay_canonical_eq_zero_on_iff_variations {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    (∀ t ∈ Set.Ioo a (b - τ),
        hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0 ∧ hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0) ↔
      ∀ η ν : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ν →
        tsupport η ⊆ Set.Ioo a (b - τ) → tsupport ν ⊆ Set.Ioo a (b - τ) →
        deriv (fun ε ↦ delayHamActionFunctional τ α₁ α₂ α₃ α₄ H a b
          (fun s ↦ q s + ε * η s) (fun s ↦ p s + ε * ν s)) 0 = 0 := by
  have hvar := fun (η ν : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hν : ContDiff ℝ ∞ ν)
      (hηU : tsupport η ⊆ Set.Ioo a (b - τ)) (hνU : tsupport ν ⊆ Set.Ioo a (b - τ)) ↦
    hasDerivAt_delayHamActionFunctional_variation
      (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (α₄ := α₄) hτ hab H q p η ν hH hq hp
      (hη.of_le (by norm_num)) (hν.of_le (by norm_num))
      (fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hηU hm))
      (fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hνU hm))
  have hts0 : tsupport (fun _ : ℝ ↦ (0 : ℝ)) ⊆ Set.Ioo a (b - τ) := by
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact Set.empty_subset _
  constructor
  · intro hCan η ν hη hν hηU hνU
    rw [(hvar η ν hη hν hηU hνU).deriv]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
      intervalIntegral.integral_zero
    by_cases ht : t ∈ Set.Ioo a (b - τ)
    · rw [(hCan t ht).1, (hCan t ht).2]; ring
    · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hηU hm)),
        image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hνU hm))]; ring
  · intro hStat
    have hP_cont : ContinuousOn (hamVarP τ α₁ α₂ α₃ α₄ H q p) (Set.Ioo a (b - τ)) :=
      (continuous_hamVarP_of_contDiff τ α₁ α₂ α₃ α₄ hH (hq.of_le one_le_two) hp).continuousOn
    have hQ_cont : ContinuousOn (hamVarQ τ α₁ α₂ α₃ α₄ H q p) (Set.Ioo a (b - τ)) :=
      (continuous_hamVarQ_of_contDiff τ α₁ α₂ α₃ α₄ hH (hq.of_le one_le_two) hp).continuousOn
    have hP0 : ∀ t ∈ Set.Ioo a (b - τ), hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0 :=
      (hamVarP_eq_zero_on_iff_integral_mul_eq_zero hτ hab hP_cont).mpr fun ν hν hνU ↦ by
        have h1 := hStat (fun _ ↦ 0) ν contDiff_const hν hts0 hνU
        rw [(hvar (fun _ ↦ 0) ν contDiff_const hν hts0 hνU).deriv] at h1
        simpa only [zero_mul, zero_add] using h1
    have hQ0 : ∀ t ∈ Set.Ioo a (b - τ), hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0 :=
      (hamVarQ_eq_zero_on_iff_integral_mul_eq_zero hτ hab hQ_cont).mpr fun η hη hηU ↦ by
        have h1 := hStat η (fun _ ↦ 0) hη contDiff_const hηU hts0
        rw [(hvar η (fun _ ↦ 0) hη contDiff_const hηU hts0).deriv] at h1
        simpa only [zero_mul, add_zero] using h1
    exact fun t ht ↦ ⟨hP0 t ht, hQ0 t ht⟩

/-- **Group-orbit Hamiltonian local extremal stationarity characterization**:
$\xi\,\frac{\delta \tilde{H}}{\delta t} + \eta\,\frac{\delta \tilde{H}}{\delta q} +
\nu\,\frac{\delta \tilde{H}}{\delta p} = 0$ on $(a, b - \tau)$ iff integrated variations
along $(\varphi\xi, \varphi\eta, \varphi\nu)$ vanish. -/
theorem hamLocalExtremal_eq_zero_on_iff_orbit_variation {τ α₁ α₂ α₃ α₄ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hξ : ContDiff ℝ 1 (uncurry3 ξ))
    (hη : ContDiff ℝ 1 (uncurry3 η)) (hν : ContDiff ℝ 1 (uncurry3 ν))
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    (∀ t ∈ Set.Ioo a (b - τ), hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0) ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, hamInvarianceLHS τ α₁ α₂ α₃ α₄ H
          (fun s x y ↦ φ s * ξ s x y) (fun s x y ↦ φ s * η s x y)
          (fun s x y ↦ φ s * ν s x y) q p t = 0 := by
  have hq1 := hq.of_le one_le_two
  have hXi1 := contDiff_hamXi hξ hq1 hp
  have hEta1 := contDiff_hamEta hη hq1 hp
  have hNu1 := contDiff_hamNu hν hq1 hp
  have hExt_cont : Continuous (hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p) := by
    have hEq : hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p =
        hamXi ξ q p * hamVarT τ α₂ α₄ H q p + hamEta η q p * hamVarQ τ α₁ α₂ α₃ α₄ H q p +
          hamNu ν q p * hamVarP τ α₁ α₂ α₃ α₄ H q p := by
      ext t
      simp only [hamLocalExtremal_def, Pi.add_apply, Pi.mul_apply, hamXi_apply, hamEta_apply,
        hamNu_apply]
    rw [hEq]
    exact ((hXi1.continuous.mul (continuous_hamVarT_of_contDiff τ α₂ α₄ hH hq hp)).add
      (hEta1.continuous.mul (continuous_hamVarQ_of_contDiff τ α₁ α₂ α₃ α₄ hH hq1 hp))).add
      (hNu1.continuous.mul (continuous_hamVarP_of_contDiff τ α₁ α₂ α₃ α₄ hH hq1 hp))
  rw [eq_zero_on_Ioo_iff_integral_mul_eq_zero (a := a) (b := b)
    le_rfl (by linarith [hab]) (by linarith [hτ]) hExt_cont.continuousOn]
  have hEqLHS : ∀ (φ : ℝ → ℝ) (t : ℝ),
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H
          (fun s x y ↦ φ s * ξ s x y) (fun s x y ↦ φ s * η s x y)
          (fun s x y ↦ φ s * ν s x y) q p t =
        hamInvarianceLHS τ α₁ α₂ α₃ α₄ H
          (fun s _ _ ↦ φ s * hamXi ξ q p s) (fun s _ _ ↦ φ s * hamEta η q p s)
          (fun s _ _ ↦ φ s * hamNu ν q p s) q p t := by
    intro φ t
    have h1 : hamXi (fun s x y ↦ φ s * ξ s x y) q p =
        hamXi (fun s _ _ ↦ φ s * hamXi ξ q p s) q p := funext fun _ ↦ by simp
    have h2 : hamEta (fun s x y ↦ φ s * η s x y) q p =
        hamEta (fun s _ _ ↦ φ s * hamEta η q p s) q p := funext fun _ ↦ by simp
    have h3 : hamNu (fun s x y ↦ φ s * ν s x y) q p =
        hamNu (fun s _ _ ↦ φ s * hamNu ν q p s) q p := funext fun _ ↦ by simp
    rw [hamInvarianceLHS_def, hamInvarianceLHS_def, hamProlongedXTilde_def,
      hamProlongedXTilde_def, hamZetaEta_def, hamZetaEta_def, hamZetaEta_def, hamZetaEta_def,
      h1, h2, h3]
  refine forall_congr' fun φ ↦ imp_congr_right fun hφ ↦ imp_congr_right fun hφU ↦ ?_
  simp_rw [hEqLHS φ]
  rw [delay_ham_variational_integral_identity hτ hab H q p
    (fun s ↦ φ s * hamXi ξ q p s) (fun s ↦ φ s * hamEta η q p s)
    (fun s ↦ φ s * hamNu ν q p s) hH hq hp
    ((hφ.of_le (by norm_num)).mul hXi1) ((hφ.of_le (by norm_num)).mul hEta1)
    ((hφ.of_le (by norm_num)).mul hNu1)
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hφU hm)), zero_mul])
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hφU hm)), zero_mul])
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hφU hm)), zero_mul]),
    show (∫ t in a..b, φ t * hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t) =
      ∫ t in a..b, (φ t * hamXi ξ q p t * hamVarT τ α₂ α₄ H q p t +
        φ t * hamEta η q p t * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
        φ t * hamNu ν q p t * hamVarP τ α₁ α₂ α₃ α₄ H q p t) from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [hamLocalExtremal_def, hamXi_apply, hamEta_apply, hamNu_apply]; ring]

end Papers.arxiv_2510_25391
end
