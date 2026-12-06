module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2502_15364.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Short-Interval Kronecker–Weyl Criterion and Prime Phase-Alignment Density

This module establishes the linear-flow uniform distribution theorem modulo $1$ in short intervals
and the asymptotic Lebesgue measure of prime phase-alignment sets from Section 2 of Yoonbok Lee
and Łukasz Pańkowski (`arXiv:2502.15364v1`, *Universality of the zeta function in short intervals*):

* **Linear independence of normalized prime logarithms**: for any injective family of primes
  $p_1, \dots, p_n$, the frequencies $\frac{\log p_i}{2\pi}$ are linearly independent over
  $\mathbb{Q}$ (`Papers.«arxiv-2502.15364».linearIndependent_prime_log_div_two_pi`).
* **Short-interval uniform distribution of linear flows**: for $\alpha_1, \dots, \alpha_n \in
  \mathbb{R}$ linearly independent over $\mathbb{Q}$ and any window function $H(T) \to \infty$ as
  $T \to \infty$, the linear flow $\tau \mapsto (\tau \alpha_1, \dots, \tau \alpha_n)$ is
  uniformly distributed modulo $1$ in short intervals of length $H(T)$
  (`Papers.«arxiv-2502.15364».isUnifDistModOneShort_linear`,
  `Papers.«arxiv-2502.15364».eventually_pos_of_isUnifDistModOneShort`).
* **Asymptotic measure of prime phase-alignment sets**: Jordan measurability and exact volume
  $\delta^n$ of `Papers.«arxiv-2502.15364».phaseTorusSet`, yielding
  $H(T)^{-1}\,\mu(C(\delta, M, T)) \to \delta^{|M|}$ for every finite set of primes $M$ and
  $\delta \in (0, 1]$ (`Papers.«arxiv-2502.15364».isJordanMeasurable_phaseTorusSet`,
  `Papers.«arxiv-2502.15364».volume_real_phaseTorusSet`,
  `Papers.«arxiv-2502.15364».tendsto_shortInterval_phaseAlignSet`).

## Main declarations

* `Papers.«arxiv-2502.15364».linearIndependent_prime_log_div_two_pi`
* `Papers.«arxiv-2502.15364».isUnifDistModOneShort_linear`,
  `Papers.«arxiv-2502.15364».eventually_pos_of_isUnifDistModOneShort`
* `Papers.«arxiv-2502.15364».isJordanMeasurable_phaseTorusSet`,
  `Papers.«arxiv-2502.15364».volume_real_phaseTorusSet`,
  `Papers.«arxiv-2502.15364».tendsto_shortInterval_phaseAlignSet`

## Source correspondence

* `main.tex`, Section 2 (`\eqref{eqn:C delta asymp}`, lines
  189–191): `isJordanMeasurable_phaseTorusSet`, `volume_real_phaseTorusSet`, and
  `tendsto_shortInterval_phaseAlignSet`.
* `main.tex`, Section 2 (`\label{lem:KroneckerWeyl}`, lines
  194–199, and lines 210–214): `linearIndependent_prime_log_div_two_pi` and
  `isUnifDistModOneShort_linear`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric UnitAddTorus
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Linear Independence of Normalized Prime Logarithms over ℚ -/

private lemma nat_factorization_prod_prime_pow {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) (c : Fin n → ℕ) (j : Fin n) :
    (∏ i : Fin n, p i ^ c i).factorization (p j) = c j := by
  rw [Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (hp i).ne_zero, Finsupp.finsetSum_apply]
  have hterm : ∑ i : Fin n, (p i ^ c i).factorization (p j) =
      ∑ i : Fin n, if i = j then c i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hp i).factorization,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hpij : p i ≠ p j := fun h ↦ hij (hinj h)
      simp [hij, hpij]
  rw [hterm]
  simp

private lemma linearIndependent_prime_log {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i : Fin n ↦ Real.log (p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  let D : ℕ := ∏ i : Fin n, (g i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (g i).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let m : Fin n → ℤ := fun i ↦ (g i).num * ((D / (g i).den : ℕ) : ℤ)
  have hm_eq : ∀ i : Fin n, (m i : ℝ) = (D : ℝ) * (g i : ℝ) := fun i ↦ by
    have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((g i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g i).pos.ne'
    have hmul : ((D / (g i).den : ℕ) : ℝ) * ((g i).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Rat.cast_def]
    dsimp only [m]
    push_cast
    calc ((g i).num : ℝ) * ((D / (g i).den : ℕ) : ℝ)
        = ((g i).num : ℝ) * (((D / (g i).den : ℕ) : ℝ) * ((g i).den : ℝ)) / ((g i).den : ℝ) := by
            field_simp [hden_ne]
      _ = (D : ℝ) * (((g i).num : ℝ) / ((g i).den : ℝ)) := by rw [hmul]; ring
  have hsum_m : ∑ i : Fin n, (m i : ℝ) * Real.log (p i) = 0 := by
    have h1 : ∑ i : Fin n, (m i : ℝ) * Real.log (p i) =
        (D : ℝ) * ∑ i : Fin n, (g i : ℝ) * Real.log (p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hm_eq i, mul_assoc]
    have h2 : ∑ i : Fin n, (g i : ℝ) * Real.log (p i) = 0 := by
      simpa [Rat.smul_def] using hg
    rw [h1, h2, mul_zero]
  let a : Fin n → ℕ := fun i ↦ (m i).toNat
  let b : Fin n → ℕ := fun i ↦ (-m i).toNat
  have hab : ∀ i : Fin n, (m i : ℝ) = (a i : ℝ) - (b i : ℝ) := fun i ↦ by
    have hZ : m i = (a i : ℤ) - (b i : ℤ) := by dsimp only [a, b]; omega
    exact_mod_cast hZ
  have hsum_ab : ∑ i : Fin n, (a i : ℝ) * Real.log (p i) =
      ∑ i : Fin n, (b i : ℝ) * Real.log (p i) := by
    have hsub : ∑ i : Fin n, ((a i : ℝ) * Real.log (p i) - (b i : ℝ) * Real.log (p i)) = 0 := by
      rw [← hsum_m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hab i, sub_mul]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsub
  have hlog_prod : ∀ c : Fin n → ℕ,
      ∑ i : Fin n, (c i : ℝ) * Real.log (p i) = Real.log ((∏ i : Fin n, p i ^ c i : ℕ) : ℝ) := by
    intro c
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)), ((p i ^ c i : ℕ) : ℝ) ≠ 0 := fun i _ ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp i).ne_zero)
    rw [Nat.cast_prod, Real.log_prod hne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hA_pos : (0 : ℝ) < ((∏ i : Fin n, p i ^ a i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos _)
  have hB_pos : (0 : ℝ) < ((∏ i : Fin n, p i ^ b i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos _)
  have hAB : ∏ i : Fin n, p i ^ a i = ∏ i : Fin n, p i ^ b i := by
    apply Nat.cast_injective (R := ℝ)
    apply Real.log_injOn_pos hA_pos hB_pos
    rw [← hlog_prod a, ← hlog_prod b, hsum_ab]
  have hai₀ : a i₀ = b i₀ := by
    have hf := congrArg (fun N : ℕ ↦ N.factorization (p i₀)) hAB
    rwa [nat_factorization_prod_prime_pow hp hinj a i₀,
      nat_factorization_prod_prime_pow hp hinj b i₀] at hf
  have hmi₀ : (m i₀ : ℝ) = 0 := by rw [hab i₀, hai₀, sub_self]
  have hgi₀ : (g i₀ : ℝ) = 0 := (mul_eq_zero.mp (hm_eq i₀ ▸ hmi₀)).resolve_left hD_ne
  exact_mod_cast hgi₀

/-- For any injective family of primes $p : \mathrm{Fin}\, n \to \mathbb{N}$, the normalized
prime logarithms $\frac{\log p_i}{2\pi}$ are linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_prime_log_div_two_pi {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i : Fin n ↦ Real.log (p i) / (2 * Real.pi)) := by
  have hlog := linearIndependent_prime_log hp hinj
  rw [Fintype.linearIndependent_iff] at hlog ⊢
  intro g hg
  apply hlog g
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiv : (∑ i : Fin n, g i • Real.log (p i)) / (2 * Real.pi) = 0 := by
    rw [Finset.sum_div, ← hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Rat.smul_def, mul_div_assoc]
  exact (div_eq_zero_iff.mp hdiv).resolve_right h2pi

/-! ### 2. Short-Interval Weyl Criterion and Linear Flows Modulo One -/

private lemma nonresonant_of_linearIndependent_rat {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {m : Fin n → ℤ} (hm : ∑ i : Fin n, (m i : ℝ) * α i = 0) :
    m = 0 := by
  have hq : ∑ i : Fin n, (m i : ℚ) • α i = 0 := by
    simpa [Rat.smul_def] using hm
  ext i
  have hi : (m i : ℚ) = 0 := Fintype.linearIndependent_iff.mp hα (fun j ↦ (m j : ℚ)) hq i
  exact_mod_cast hi

private lemma tendsto_shortInterval_mFourier_of_ne_zero {n : ℕ} {α : Fin n → ℝ}
    (m : Fin n → ℤ) (hc : ∑ i : Fin n, (m i : ℝ) * α i ≠ 0)
    {H : ℝ → ℝ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun T : ℝ ↦ (H T)⁻¹ • ∫ τ in T..(T + H T),
      mFourier m (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle))) atTop (𝓝 0) := by
  set c : ℝ := ∑ i : Fin n, (m i : ℝ) * α i
  set z : ℂ := 2 * Real.pi * Complex.I * c
  have hz : z ≠ 0 := by
    dsimp only [z]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc)
  have heval : ∀ τ : ℝ,
      mFourier m (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle)) = Complex.exp (z * τ) := fun τ ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1
    dsimp only [z, c]
    push_cast
    rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [heval]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (z * x)‖ = 1 := fun x ↦ by
    have hre : (z * (x : ℂ)).re = 0 := by
      dsimp only [z]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hinv : Tendsto (fun T : ℝ ↦ (H T)⁻¹ * (2 / ‖z‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hH).mul_const (2 / ‖z‖)
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [hH.eventually_gt_atTop 0] with T hHT
  rw [integral_exp_mul_complex hz, norm_smul, norm_div, Real.norm_of_nonneg (inv_nonneg.mpr hHT.le)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg z))
    (inv_nonneg.mpr hHT.le)
  calc ‖Complex.exp (z * ((T + H T : ℝ) : ℂ)) - Complex.exp (z * (T : ℂ))‖
      ≤ ‖Complex.exp (z * ((T + H T : ℝ) : ℂ))‖ + ‖Complex.exp (z * (T : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by
        rw [hnorm_exp (T + H T), hnorm_exp T]
        norm_num

private lemma tendsto_shortInterval_torus_span {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {H : ℝ → ℝ} (hH : Tendsto H atTop atTop)
    {g : C(UnitAddTorus (Fin n), ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin n)))) :
    Tendsto (fun T : ℝ ↦ (H T)⁻¹ • ∫ τ in T..(T + H T),
      g (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle))) atTop (𝓝 (∫ x, g x)) := by
  have hint : ∀ (f : C(UnitAddTorus (Fin n), ℂ)) (T : ℝ),
      IntervalIntegrable (fun τ ↦ f (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle)))
        volume T (T + H T) := fun f T ↦
    (f.continuous.comp (by fun_prop)).intervalIntegrable _ _
  have hgi : ∀ f : C(UnitAddTorus (Fin n), ℂ), Integrable f := fun f ↦
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    rw [TauCeti.UnitAddTorus.integral_mFourier]
    split_ifs with hm
    · subst hm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hH.eventually_gt_atTop 0] with T hHT
      simp [mFourier_zero, hHT.ne']
    · exact tendsto_shortInterval_mFourier_of_ne_zero m
        (fun hc ↦ hm (nonresonant_of_linearIndependent_rat hα hc)) hH
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    simp only [ContinuousMap.add_apply, intervalIntegral.integral_add (hint f₁ _) (hint f₂ _),
      integral_add (hgi f₁) (hgi f₂), smul_add]
    exact hf₁.add hf₂
  | smul c f _ hf =>
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, integral_smul]
    exact (hf.const_smul c).congr fun T ↦ smul_comm c (H T)⁻¹ _

private lemma tendsto_shortInterval_torus_continuous_complex {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {H : ℝ → ℝ} (hH : Tendsto H atTop atTop)
    (f : C(UnitAddTorus (Fin n), ℂ)) :
    Tendsto (fun T : ℝ ↦ (H T)⁻¹ • ∫ τ in T..(T + H T),
      f (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle))) atTop (𝓝 (∫ x, f x)) := by
  set γ_tor : ℝ → UnitAddTorus (Fin n) := fun τ i ↦ ((τ * α i : ℝ) : UnitAddCircle)
  have hint : ∀ (g : C(UnitAddTorus (Fin n), ℂ)) (T : ℝ),
      IntervalIntegrable (fun τ ↦ g (γ_tor τ)) volume T (T + H T) := fun g T ↦
    (g.continuous.comp (by fun_prop)).intervalIntegrable _ _
  have hgi : ∀ g : C(UnitAddTorus (Fin n), ℂ), Integrable g := fun g ↦
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have havg : ∀ (g : C(UnitAddTorus (Fin n), ℂ)) {T : ℝ}, 0 < H T →
      ‖(H T)⁻¹ • ∫ τ in T..(T + H T), g (γ_tor τ)‖ ≤ ‖g‖ := by
    intro g T hHT
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHT.le)]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      fun τ _ ↦ g.norm_coe_le_norm (γ_tor τ)) (inv_nonneg.mpr hHT.le)).trans_eq ?_
    have hsub : T + H T - T = H T := by ring
    rw [hsub, abs_of_pos hHT, mul_comm ‖g‖ (H T), inv_mul_cancel_left₀ hHT.ne']
  have hmean : ∀ g : C(UnitAddTorus (Fin n), ℂ), ‖∫ x, g x‖ ≤ ‖g‖ := fun g ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := volume)
      (Eventually.of_forall g.norm_coe_le_norm)
  have hf_cl : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) :
      Set C(UnitAddTorus (Fin n), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf_cl (ε / 3) (by positivity)
  have hg_lim := (Metric.tendsto_nhds.mp (tendsto_shortInterval_torus_span hα hH hg))
    (ε / 3) (by positivity)
  filter_upwards [hH.eventually_gt_atTop 0, hg_lim] with T hHT hT_g
  rw [dist_eq_norm] at hfg hT_g ⊢
  have h1 := havg (f - g) hHT
  have h2 := hmean (f - g)
  have e1 : ((H T)⁻¹ • ∫ τ in T..(T + H T), (f - g) (γ_tor τ)) =
      ((H T)⁻¹ • ∫ τ in T..(T + H T), f (γ_tor τ)) -
        (H T)⁻¹ • ∫ τ in T..(T + H T), g (γ_tor τ) := by
    simp only [ContinuousMap.sub_apply, intervalIntegral.integral_sub (hint f T) (hint g T),
      smul_sub]
  have e2 : ∫ x, (f - g) x = (∫ x, f x) - ∫ x, g x := by
    simp only [ContinuousMap.sub_apply, integral_sub (hgi f) (hgi g)]
  calc ‖((H T)⁻¹ • ∫ τ in T..(T + H T), f (γ_tor τ)) - ∫ x, f x‖
      = ‖((H T)⁻¹ • ∫ τ in T..(T + H T), (f - g) (γ_tor τ)) +
          (((H T)⁻¹ • ∫ τ in T..(T + H T), g (γ_tor τ)) - ∫ x, g x) -
          ∫ x, (f - g) x‖ := by
        rw [e1, e2]; congr 1; abel
    _ ≤ ‖(H T)⁻¹ • ∫ τ in T..(T + H T), (f - g) (γ_tor τ)‖ +
          ‖((H T)⁻¹ • ∫ τ in T..(T + H T), g (γ_tor τ)) - ∫ x, g x‖ +
          ‖∫ x, (f - g) x‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

private lemma tendsto_shortInterval_torus_continuous_real {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {H : ℝ → ℝ} (hH : Tendsto H atTop atTop)
    (f : C(UnitAddTorus (Fin n), ℝ)) :
    Tendsto (fun T : ℝ ↦ (H T)⁻¹ * ∫ τ in T..(T + H T),
      f (fun i ↦ ((τ * α i : ℝ) : UnitAddCircle))) atTop (𝓝 (∫ x, f x)) := by
  let fc : C(UnitAddTorus (Fin n), ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.2⟩
  have hlim := (Complex.continuous_re.tendsto _).comp
    (tendsto_shortInterval_torus_continuous_complex hα hH fc)
  have hrhs : (∫ x, fc x).re = ∫ x, f x := by
    change (∫ x, ((f x : ℝ) : ℂ)).re = ∫ x, f x
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hrhs] at hlim
  refine hlim.congr fun T ↦ ?_
  dsimp only [Function.comp_apply, fc, ContinuousMap.coe_mk]
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma coe_image_Icc_eq_closedBall_unitAddCircle (a b : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Icc a b =
      Metric.closedBall (((a + b) / 2 : ℝ) : UnitAddCircle) ((b - a) / 2) := by
  set c : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  ext z
  constructor
  · rintro ⟨y, ⟨hya, hyb⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    have hyc : |y - c| ≤ r := by
      rw [abs_le]
      dsimp only [c, r]
      exact ⟨by linarith, by linarith⟩
    exact (round_le (y - c) 0 |>.trans (by simp)).trans hyc
  · intro hz
    induction z using QuotientAddGroup.induction_on with | H x => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hz
    set m : ℤ := round (x - c)
    refine ⟨x - (m : ℝ), ?_, ?_⟩
    · have hxc : |(x - (m : ℝ)) - c| ≤ r := by
        have heq : (x - (m : ℝ)) - c = x - c - (m : ℝ) := by ring
        rw [heq]
        exact hz
      rw [abs_le] at hxc
      dsimp only [c, r] at hxc
      exact ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
    · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨m, by simp⟩

private lemma memModOne_pi_Icc_iff_torus {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) :
    MemModOne x (Set.pi Set.univ fun j ↦ Icc (a j) (b j)) ↔
      (fun j ↦ (x j : UnitAddCircle)) ∈ Set.pi Set.univ fun j ↦
        Metric.closedBall (((a j + b j) / 2 : ℝ) : UnitAddCircle) ((b j - a j) / 2) := by
  rw [memModOne_def]
  simp_rw [← coe_image_Icc_eq_closedBall_unitAddCircle]
  constructor
  · rintro ⟨k, hk⟩ j _
    refine ⟨x j - (k j : ℝ), hk j (Set.mem_univ j), ?_⟩
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨k j, by simp⟩
  · intro hx
    have hcoord : ∀ j : Fin n, ∃ m : ℤ, x j - (m : ℝ) ∈ Icc (a j) (b j) := fun j ↦ by
      obtain ⟨y, hy, hyeq⟩ := hx j (Set.mem_univ j)
      have hzero : ((x j - y : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hyeq, sub_self]
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hzero
      simp only [zsmul_eq_mul, mul_one] at hm
      refine ⟨m, ?_⟩
      have hy_eq : x j - (m : ℝ) = y := by linarith
      rwa [hy_eq]
    choose k hk using hcoord
    exact ⟨k, fun j _ ↦ hk j⟩

/-- Every linear flow $\tau \mapsto (\tau \alpha_1, \dots, \tau \alpha_n)$ with frequencies
$\alpha_1, \dots, \alpha_n$ linearly independent over $\mathbb{Q}$ is uniformly distributed modulo
$1$ in short intervals of length $H(T)$ whenever $H(T) \to \infty$ as $T \to \infty$. -/
theorem isUnifDistModOneShort_linear {n : ℕ} {α : Fin n → ℝ} (hα : LinearIndependent ℚ α)
    {H : ℝ → ℝ} (hH : Tendsto H atTop atTop) :
    IsUnifDistModOneShort (fun τ i ↦ τ * α i) H := by
  rw [isUnifDistModOneShort_def]
  intro a b hab
  set u : Fin n → UnitAddCircle := fun j ↦ (((a j + b j) / 2 : ℝ) : UnitAddCircle)
  set r : Fin n → ℝ := fun j ↦ (b j - a j) / 2
  have hr_pos : ∀ j : Fin n, 0 < r j := fun j ↦ by dsimp only [r]; linarith [(hab j).2.1]
  have hr_half : ∀ j : Fin n, r j ≤ 1 / 2 := fun j ↦ by
    dsimp only [r]; linarith [(hab j).1, (hab j).2.2]
  let fLo1D (δ : ℝ) (j : Fin n) : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ max 0 (min 1 ((r j - dist z (u j)) / δ)), by fun_prop⟩
  let fHi1D (δ : ℝ) (j : Fin n) : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ max 0 (min 1 ((r j + δ - dist z (u j)) / δ)), by fun_prop⟩
  let FLo (δ : ℝ) : C(UnitAddTorus (Fin n), ℝ) :=
    ⟨fun z ↦ ∏ j : Fin n, fLo1D δ j (z j), by fun_prop⟩
  let FHi (δ : ℝ) : C(UnitAddTorus (Fin n), ℝ) :=
    ⟨fun z ↦ ∏ j : Fin n, fHi1D δ j (z j), by fun_prop⟩
  have hfLo_range : ∀ {δ : ℝ}, 0 < δ → ∀ (j : Fin n) (z : UnitAddCircle),
      0 ≤ fLo1D δ j z ∧ fLo1D δ j z ≤ (Metric.closedBall (u j) (r j)).indicator 1 z := by
    intro δ hδ j z
    refine ⟨le_max_left _ _, ?_⟩
    by_cases hz : z ∈ Metric.closedBall (u j) (r j)
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact max_le zero_le_one (min_le_left 1 _)
    · rw [Set.indicator_of_notMem hz]
      rw [Metric.mem_closedBall, not_le] at hz
      have hneg : (r j - dist z (u j)) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hδ.le
      exact max_le le_rfl ((min_le_right 1 _).trans hneg)
  have hfLo_ge : ∀ {δ : ℝ}, 0 < δ → ∀ (j : Fin n) (z : UnitAddCircle),
      (Metric.closedBall (u j) (r j - δ)).indicator 1 z ≤ fLo1D δ j z := by
    intro δ hδ j z
    by_cases hz : z ∈ Metric.closedBall (u j) (r j - δ)
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      rw [Metric.mem_closedBall] at hz
      have h1 : 1 ≤ (r j - dist z (u j)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
      exact (le_min le_rfl h1).trans (le_max_right 0 _)
    · rw [Set.indicator_of_notMem hz]
      exact le_max_left 0 _
  have hfHi_range : ∀ {δ : ℝ}, 0 < δ → ∀ (j : Fin n) (z : UnitAddCircle),
      (Metric.closedBall (u j) (r j)).indicator 1 z ≤ fHi1D δ j z ∧
        fHi1D δ j z ≤ (Metric.closedBall (u j) (r j + δ)).indicator 1 z := by
    intro δ hδ j z
    constructor
    · by_cases hz : z ∈ Metric.closedBall (u j) (r j)
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        rw [Metric.mem_closedBall] at hz
        have h1 : 1 ≤ (r j + δ - dist z (u j)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
        exact (le_min le_rfl h1).trans (le_max_right 0 _)
      · rw [Set.indicator_of_notMem hz]
        exact le_max_left 0 _
    · by_cases hz : z ∈ Metric.closedBall (u j) (r j + δ)
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        exact max_le zero_le_one (min_le_left 1 _)
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, not_le] at hz
        have hneg : (r j + δ - dist z (u j)) / δ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hδ.le
        exact max_le le_rfl ((min_le_right 1 _).trans hneg)
  have hint_lo_tendsto :
      Tendsto (fun δ : ℝ ↦ ∫ z : UnitAddTorus (Fin n), FLo δ z) (𝓝[>] 0)
        (𝓝 (∏ j : Fin n, (b j - a j))) := by
    have hprod_eq : ∀ δ : ℝ, ∫ z : UnitAddTorus (Fin n), FLo δ z =
        ∏ j : Fin n, ∫ w : UnitAddCircle, fLo1D δ j w := fun δ ↦
      MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j w ↦ fLo1D δ j w)
    simp_rw [hprod_eq]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun δ : ℝ ↦ (b j - a j) - 2 * δ) (h := fun _ : ℝ ↦ b j - a j) ?_ tendsto_const_nhds
      ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ (b j - a j) - 2 * δ) (𝓝 0) (𝓝 ((b j - a j) - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (hr_pos j)] with δ ⟨hδ0, hδr⟩
      have hsub_pos : 0 < r j - δ := sub_pos.mpr hδr
      have h2le : 2 * (r j - δ) ≤ 1 := by linarith [hr_half j]
      have hvol : volume.real (Metric.closedBall (u j) (r j - δ)) = (b j - a j) - 2 * δ := by
        rw [Measure.real, AddCircle.volume_closedBall, min_eq_right h2le,
          ENNReal.toReal_ofReal (by positivity)]
        dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r j - δ)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fLo1D δ j) :=
        (fLo1D δ j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_ind hint_f (hfLo_ge hδ0 j)
      rwa [integral_indicator_one isClosed_closedBall.measurableSet, hvol] at hle
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
      have h2le : 2 * r j ≤ 1 := by linarith [hr_half j]
      have hvol : volume.real (Metric.closedBall (u j) (r j)) = b j - a j := by
        rw [Measure.real, AddCircle.volume_closedBall, min_eq_right h2le,
          ENNReal.toReal_ofReal (by linarith [hr_pos j])]
        dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r j)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fLo1D δ j) :=
        (fLo1D δ j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_f hint_ind fun w ↦ (hfLo_range hδ0 j w).2
      rwa [integral_indicator_one isClosed_closedBall.measurableSet, hvol] at hle
  have hint_hi_tendsto :
      Tendsto (fun δ : ℝ ↦ ∫ z : UnitAddTorus (Fin n), FHi δ z) (𝓝[>] 0)
        (𝓝 (∏ j : Fin n, (b j - a j))) := by
    have hprod_eq : ∀ δ : ℝ, ∫ z : UnitAddTorus (Fin n), FHi δ z =
        ∏ j : Fin n, ∫ w : UnitAddCircle, fHi1D δ j w := fun δ ↦
      MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j w ↦ fHi1D δ j w)
    simp_rw [hprod_eq]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun δ : ℝ ↦ (b j - a j) + 2 * δ) ?_ ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ (b j - a j) + 2 * δ) (𝓝 0) (𝓝 ((b j - a j) + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
      have h2le : 2 * r j ≤ 1 := by linarith [hr_half j]
      have hvol : volume.real (Metric.closedBall (u j) (r j)) = b j - a j := by
        rw [Measure.real, AddCircle.volume_closedBall, min_eq_right h2le,
          ENNReal.toReal_ofReal (by linarith [hr_pos j])]
        dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r j)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fHi1D δ j) :=
        (fHi1D δ j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_ind hint_f fun w ↦ (hfHi_range hδ0 j w).1
      rwa [integral_indicator_one isClosed_closedBall.measurableSet, hvol] at hle
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
      have hvol_le : volume.real (Metric.closedBall (u j) (r j + δ)) ≤ (b j - a j) + 2 * δ := by
        rw [Measure.real, AddCircle.volume_closedBall]
        have hmin_nn : 0 ≤ min (1 : ℝ) (2 * (r j + δ)) :=
          le_min zero_le_one (by linarith [hr_pos j])
        rw [ENNReal.toReal_ofReal hmin_nn]
        calc min (1 : ℝ) (2 * (r j + δ)) ≤ 2 * (r j + δ) := min_le_right _ _
          _ = (b j - a j) + 2 * δ := by dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r j + δ)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fHi1D δ j) :=
        (fHi1D δ j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_f hint_ind fun w ↦ (hfHi_range hδ0 j w).2
      rw [integral_indicator_one isClosed_closedBall.measurableSet] at hle
      exact hle.trans hvol_le
  set V : ℝ := ∏ j : Fin n, (b j - a j)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo_ev := (Metric.tendsto_nhds.mp hint_lo_tendsto) (ε / 2) (half_pos hε)
  have hhi_ev := (Metric.tendsto_nhds.mp hint_hi_tendsto) (ε / 2) (half_pos hε)
  obtain ⟨δ, ⟨hδ0, hδ_lo, hδ_hi⟩⟩ :=
    (eventually_mem_nhdsWithin.and (hlo_ev.and hhi_ev)).exists
  change 0 < δ at hδ0
  rw [Real.dist_eq] at hδ_lo hδ_hi
  have hweyl_lo := (Metric.tendsto_nhds.mp
    (tendsto_shortInterval_torus_continuous_real hα hH (FLo δ))) (ε / 2) (half_pos hε)
  have hweyl_hi := (Metric.tendsto_nhds.mp
    (tendsto_shortInterval_torus_continuous_real hα hH (FHi δ))) (ε / 2) (half_pos hε)
  set A_tor : Set (UnitAddTorus (Fin n)) :=
    Set.pi Set.univ fun j ↦ Metric.closedBall (u j) (r j)
  have hA_meas : MeasurableSet A_tor :=
    MeasurableSet.univ_pi fun _ ↦ isClosed_closedBall.measurableSet
  set γ_tor : ℝ → UnitAddTorus (Fin n) := fun τ j ↦ ((τ * α j : ℝ) : UnitAddCircle)
  have hγ_cont : Continuous γ_tor := by fun_prop
  filter_upwards [hH.eventually_gt_atTop 0, hweyl_lo, hweyl_hi] with T hHT hT_lo hT_hi
  rw [Real.dist_eq] at hT_lo hT_hi ⊢
  set E_T : Set ℝ :=
    {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) (Set.pi Set.univ fun j ↦ Icc (a j) (b j))}
  have hE_eq : E_T = Icc T (T + H T) ∩ γ_tor ⁻¹' A_tor := by
    ext τ
    simp only [E_T, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right' (memModOne_pi_Icc_iff_torus a b fun i ↦ τ * α i)
  have hvol_eq_int : volume.real E_T =
      ∫ τ in T..(T + H T), (A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hind_comp : (fun τ : ℝ ↦ (A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ)) =
        (γ_tor ⁻¹' A_tor).indicator (1 : ℝ → ℝ) := rfl
    rw [hind_comp, MeasureTheory.integral_indicator (hA_meas.preimage hγ_cont.measurable)]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.restrict_restrict (hA_meas.preimage hγ_cont.measurable), Set.inter_comm, ← hE_eq,
      Measure.real]
  have hFLo_le_ind : ∀ z : UnitAddTorus (Fin n),
      FLo δ z ≤ A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ) z := fun z ↦ by
    dsimp only [FLo, ContinuousMap.coe_mk]
    by_cases hz : z ∈ A_tor
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      calc ∏ j : Fin n, fLo1D δ j (z j)
          ≤ ∏ _j : Fin n, (1 : ℝ) := by
              classical
              refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_le : fLo1D δ a (z a) ≤ 1 := ((hfLo_range hδ0 a (z a)).2).trans (by
                rw [Set.indicator_of_mem (hz a (Set.mem_univ a)), Pi.one_apply])
              exact mul_le_mul ha_le ih (Finset.prod_nonneg fun j _ ↦ (hfLo_range hδ0 j (z j)).1)
                zero_le_one
        _ = 1 := Finset.prod_const_one
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Set.univ, z j ∉ Metric.closedBall (u j) (r j) := by
        simpa [A_tor, Set.mem_pi] using hz
      have h0 : fLo1D δ j₀ (z j₀) = 0 := le_antisymm
        (((hfLo_range hδ0 j₀ (z j₀)).2).trans (by simp [hj₀])) (hfLo_range hδ0 j₀ (z j₀)).1
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ j₀) h0)
  have hind_le_FHi : ∀ z : UnitAddTorus (Fin n),
      A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ) z ≤ FHi δ z := fun z ↦ by
    dsimp only [FHi, ContinuousMap.coe_mk]
    by_cases hz : z ∈ A_tor
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      calc (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ j : Fin n, fHi1D δ j (z j) := by
              classical
              refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_ge : 1 ≤ fHi1D δ a (z a) := by
                have h1 := (hfHi_range hδ0 a (z a)).1
                rwa [Set.indicator_of_mem (hz a (Set.mem_univ a)), Pi.one_apply] at h1
              exact mul_le_mul ha_ge ih (Finset.prod_nonneg fun _ _ ↦ zero_le_one)
                (zero_le_one.trans ha_ge)
    · rw [Set.indicator_of_notMem hz]
      exact Finset.prod_nonneg fun j _ ↦
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans (hfHi_range hδ0 j (z j)).1
  have hint_ind_T : IntervalIntegrable
      (fun τ : ℝ ↦ (A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ))
      volume T (T + H T) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    have hind_comp : (fun τ : ℝ ↦ (A_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ)) =
        (γ_tor ⁻¹' A_tor).indicator (1 : ℝ → ℝ) := rfl
    rw [hind_comp]
    exact IntegrableOn.indicator (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hA_meas.preimage hγ_cont.measurable)
  have hint_FLo_T : IntervalIntegrable (fun τ : ℝ ↦ FLo δ (γ_tor τ)) volume T (T + H T) :=
    ((FLo δ).continuous.comp hγ_cont).intervalIntegrable _ _
  have hint_FHi_T : IntervalIntegrable (fun τ : ℝ ↦ FHi δ (γ_tor τ)) volume T (T + H T) :=
    ((FHi δ).continuous.comp hγ_cont).intervalIntegrable _ _
  have hle1 : (H T)⁻¹ * ∫ τ in T..(T + H T), FLo δ (γ_tor τ) ≤ (H T)⁻¹ * volume.real E_T := by
    rw [hvol_eq_int]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHT.le)
    exact intervalIntegral.integral_mono_on (by linarith) hint_FLo_T hint_ind_T
      fun τ _ ↦ hFLo_le_ind (γ_tor τ)
  have hle2 : (H T)⁻¹ * volume.real E_T ≤ (H T)⁻¹ * ∫ τ in T..(T + H T), FHi δ (γ_tor τ) := by
    rw [hvol_eq_int]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHT.le)
    exact intervalIntegral.integral_mono_on (by linarith) hint_ind_T hint_FHi_T
      fun τ _ ↦ hind_le_FHi (γ_tor τ)
  rw [abs_lt] at hδ_lo hδ_hi hT_lo hT_hi ⊢
  exact ⟨by linarith, by linarith⟩

/-- Any curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ that is uniformly distributed modulo $1$ in
short intervals of length $H(T)$ automatically satisfies $H(T) > 0$ eventually as $T \to \infty$. -/
theorem eventually_pos_of_isUnifDistModOneShort {n : ℕ} {γ : ℝ → (Fin n → ℝ)} {H : ℝ → ℝ}
    (hγ_ud : IsUnifDistModOneShort γ H) :
    ∀ᶠ T in atTop, 0 < H T := by
  rw [isUnifDistModOneShort_def] at hγ_ud
  have hbox := hγ_ud (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, zero_lt_one, le_rfl⟩)
  have hprod : (∏ _j : Fin n, ((1 : ℝ) - 0)) = 1 := by simp
  rw [hprod] at hbox
  have hpos := (tendsto_order.mp hbox).1 (0 : ℝ) zero_lt_one
  filter_upwards [hpos] with T hT
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h0 | hneg
  · simp [h0] at hT
  · have hIcc : Icc T (T + H T) = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hIcc] at hT
    simp at hT

/-! ### 3. Asymptotic Measure of Prime Phase-Alignment Sets -/

private lemma volume_frontier_univ_pi_eq_zero {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ i : Fin n, volume (frontier (A i)) = 0) :
    volume (frontier (Set.pi Set.univ A)) = 0 := by
  have hcl : closure (Set.pi Set.univ A) ⊆ Set.pi Set.univ fun i ↦ closure (A i) :=
    closure_minimal (fun x hx i hi ↦ subset_closure (hx i hi))
      (isClosed_set_pi fun _ _ ↦ isClosed_closure)
  have hint : (Set.pi Set.univ fun i ↦ interior (A i)) ⊆ interior (Set.pi Set.univ A) :=
    interior_maximal (fun x hx i hi ↦ interior_subset (hx i hi))
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior)
  have hsub : frontier (Set.pi Set.univ A) ⊆
      ⋃ i : Fin n, Set.pi Set.univ (fun j ↦ if j = i then frontier (A i) else closure (A j)) := by
    rintro x ⟨hx_cl, hx_nint⟩
    have hx_cl' := hcl hx_cl
    have hnot_all : ¬ ∀ i : Fin n, x i ∈ interior (A i) := fun hall ↦
      hx_nint (hint fun i _ ↦ hall i)
    push Not at hnot_all
    obtain ⟨i, hi⟩ := hnot_all
    refine Set.mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
    dsimp only
    split_ifs with hji
    · subst hji; exact ⟨hx_cl' j (Set.mem_univ j), hi⟩
    · exact hx_cl' j (Set.mem_univ j)
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hA i])

private lemma volume_frontier_Icc_zero_one : volume (frontier (Icc (0 : ℝ) 1)) = 0 := by
  have hsub : frontier (Icc (0 : ℝ) 1) ⊆ ({0, 1} : Set ℝ) := by
    intro t ⟨ht_cl, ht_nint⟩
    rw [closure_Icc] at ht_cl
    rw [interior_Icc] at ht_nint
    rcases lt_or_eq_of_le ht_cl.1 with h0 | rfl
    · rcases lt_or_eq_of_le ht_cl.2 with h1 | rfl
      · exact False.elim (ht_nint ⟨h0, h1⟩)
      · exact Or.inr rfl
    · exact Or.inl rfl
  exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) _)

private lemma volume_frontier_Icc_distInt_lt (α r : ℝ) :
    volume (frontier {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < r}) = 0 := by
  set U : Set ℝ := {t : ℝ | Real.distInt (α - t) < r}
  have hcont : Continuous (fun t : ℝ ↦ Real.distInt (α - t)) :=
    Real.continuous_distInt.comp (continuous_const.sub continuous_id)
  have hU_open : IsOpen U := isOpen_lt hcont continuous_const
  have hU_cl : closure U ⊆ {t : ℝ | Real.distInt (α - t) ≤ r} :=
    closure_minimal (fun _ (h : Real.distInt (α - _) < r) ↦ h.le)
      (isClosed_le hcont continuous_const)
  have hsub : frontier (Icc (0 : ℝ) 1 ∩ U) ⊆
      frontier (Icc (0 : ℝ) 1) ∪ ⋃ m : ℤ, ({α - (m : ℝ) - r, α - (m : ℝ) + r} : Set ℝ) := by
    rintro t ⟨ht_cl, ht_nint⟩
    have ht_cl_Icc : t ∈ closure (Icc (0 : ℝ) 1) := closure_mono Set.inter_subset_left ht_cl
    have ht_cl_U : t ∈ closure U := closure_mono Set.inter_subset_right ht_cl
    rw [interior_inter, hU_open.interior_eq] at ht_nint
    by_cases ht_int : t ∈ interior (Icc (0 : ℝ) 1)
    · have ht_nU : t ∉ U := fun hU ↦ ht_nint ⟨ht_int, hU⟩
      have hle : Real.distInt (α - t) ≤ r := hU_cl ht_cl_U
      have hge : r ≤ Real.distInt (α - t) := not_lt.mp ht_nU
      have heq_r : Real.distInt (α - t) = r := le_antisymm hle hge
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (α - t)
      rw [heq_r] at hm
      have hmul_zero : (t - (α - (m : ℝ) - r)) * (t - (α - (m : ℝ) + r)) = 0 := by
        have hsq : ((α - t) - (m : ℝ)) ^ 2 = r ^ 2 := by rw [← sq_abs, ← hm]
        calc (t - (α - (m : ℝ) - r)) * (t - (α - (m : ℝ) + r))
            = ((α - t) - (m : ℝ)) ^ 2 - r ^ 2 := by ring
          _ = 0 := by rw [hsq, sub_self]
      refine Or.inr (Set.mem_iUnion.mpr ⟨m, ?_⟩)
      rcases mul_eq_zero.mp hmul_zero with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    · exact Or.inl ⟨ht_cl_Icc, ht_int⟩
  have heq : {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < r} = Icc (0 : ℝ) 1 ∩ U := rfl
  rw [heq]
  exact measure_mono_null hsub (measure_union_null volume_frontier_Icc_zero_one
    (measure_iUnion_null fun _ ↦ Set.Finite.measure_zero (by simp) _))

/-- Every finite-coordinate torus phase neighborhood `Papers.«arxiv-2502.15364».phaseTorusSet`
is Jordan measurable in $\mathbb{R}^n$. -/
theorem isJordanMeasurable_phaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n)) (θ : Fin n → ℝ) :
    IsJordanMeasurable (phaseTorusSet δ S θ) := by
  classical
  rw [isJordanMeasurable_def]
  refine ⟨?_, ?_⟩
  · have hcube_bdd : Bornology.IsBounded (unitCube n) := by
      rw [unitCube_def]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded
    exact hcube_bdd.subset fun _ h ↦ (mem_phaseTorusSet.mp h).1
  · have hpi : phaseTorusSet δ S θ = Set.pi Set.univ fun i : Fin n ↦
        if i ∈ S then {t ∈ Icc (0 : ℝ) 1 | Real.distInt (θ i - t) < δ / 2}
        else Icc (0 : ℝ) 1 := by
      ext ϑ
      rw [mem_phaseTorusSet, mem_unitCube, Set.mem_univ_pi]
      constructor
      · rintro ⟨hc, hS⟩ i
        split_ifs with hi
        · exact ⟨hc i, hS i hi⟩
        · exact hc i
      · intro h
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · have hi := h i
          split_ifs at hi with his
          · exact hi.1
          · exact hi
        · have hi' := h i
          simp only [hi, ↓reduceIte] at hi'
          exact hi'.2
    rw [hpi]
    refine volume_frontier_univ_pi_eq_zero fun i ↦ ?_
    split_ifs
    · exact volume_frontier_Icc_distInt_lt (θ i) (δ / 2)
    · exact volume_frontier_Icc_zero_one

private lemma volume_Icc_distInt_lt {δ : ℝ} (hδ1 : δ ≤ 1) (α : ℝ) :
    volume {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < δ / 2} = ENNReal.ofReal δ := by
  let q : ℝ → UnitAddCircle := (↑)
  have hdist : ∀ t : ℝ, Real.distInt (α - t) = dist (q t) (q α) := fun t ↦ by
    dsimp only [q]
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, ← Real.distInt_def,
      Real.distInt_sub_comm]
  have heq : {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < δ / 2} =
      Icc (0 : ℝ) 1 ∩ q ⁻¹' Metric.ball (q α) (δ / 2) := by
    ext t
    simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, hdist]
  have hae : (Icc (0 : ℝ) 1 ∩ q ⁻¹' Metric.ball (q α) (δ / 2) : Set ℝ) =ᵐ[volume]
      Ioc (0 : ℝ) (0 + 1) ∩ q ⁻¹' Metric.ball (q α) (δ / 2) := by
    have h1 : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) (0 + 1) := by
      simpa using Ioc_ae_eq_Icc.symm
    exact h1.inter .rfl
  rw [heq, measure_congr hae, Set.inter_comm, ← Measure.restrict_apply' measurableSet_Ioc,
    (UnitAddCircle.measurePreserving_mk 0).measure_preimage measurableSet_ball.nullMeasurableSet,
    ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
  have h2 : 2 * (δ / 2) = δ := by ring
  rw [h2, min_eq_right hδ1]

/-- For $\delta \in (0, 1]$ and any target phase vector $\theta \in \mathbb{R}^n$, the full-index
torus phase neighborhood `Papers.«arxiv-2502.15364».phaseTorusSet δ Set.univ θ` has Lebesgue
volume $\delta^n$. -/
theorem volume_real_phaseTorusSet {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (θ : Fin n → ℝ) :
    volume.real (phaseTorusSet δ Set.univ θ) = δ ^ n := by
  have hpi : phaseTorusSet δ Set.univ θ = Set.pi Set.univ fun i : Fin n ↦
      {t ∈ Icc (0 : ℝ) 1 | Real.distInt (θ i - t) < δ / 2} := by
    ext ϑ
    simp only [mem_phaseTorusSet, mem_unitCube, Set.mem_univ, forall_true_left, Set.mem_univ_pi,
      Set.mem_sep_iff]
    exact forall_and.symm
  have hvol : volume (phaseTorusSet δ Set.univ θ) = ENNReal.ofReal (δ ^ n) := by
    rw [hpi, MeasureTheory.volume_pi_pi]
    simp_rw [volume_Icc_distInt_lt hδ1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hδ0.le]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg hδ0.le n)]

private lemma tendsto_shortInterval_torus_ball {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {H : ℝ → ℝ} (hH : Tendsto H atTop atTop)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θVec : Fin n → ℝ) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
        ∀ i : Fin n, Real.distInt (θVec i - τ * α i) < δ / 2})
      atTop (𝓝 (δ ^ n)) := by
  set u : Fin n → UnitAddCircle := fun j ↦ ((θVec j : ℝ) : UnitAddCircle)
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ0
  have hr_half : r ≤ 1 / 2 := by dsimp only [r]; linarith
  let fLo1D (η : ℝ) (j : Fin n) : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ max 0 (min 1 ((r - dist z (u j)) / η)), by fun_prop⟩
  let fHi1D (η : ℝ) (j : Fin n) : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ max 0 (min 1 ((r + η - dist z (u j)) / η)), by fun_prop⟩
  let FLo (η : ℝ) : C(UnitAddTorus (Fin n), ℝ) :=
    ⟨fun z ↦ ∏ j : Fin n, fLo1D η j (z j), by fun_prop⟩
  let FHi (η : ℝ) : C(UnitAddTorus (Fin n), ℝ) :=
    ⟨fun z ↦ ∏ j : Fin n, fHi1D η j (z j), by fun_prop⟩
  have hfLo_range : ∀ {η : ℝ}, 0 < η → ∀ (j : Fin n) (z : UnitAddCircle),
      0 ≤ fLo1D η j z ∧ fLo1D η j z ≤ (Metric.ball (u j) r).indicator 1 z := by
    intro η hη j z
    refine ⟨le_max_left _ _, ?_⟩
    by_cases hz : z ∈ Metric.ball (u j) r
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact max_le zero_le_one (min_le_left 1 _)
    · rw [Set.indicator_of_notMem hz]
      rw [Metric.mem_ball, not_lt] at hz
      have hneg : (r - dist z (u j)) / η ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hη.le
      exact max_le le_rfl ((min_le_right 1 _).trans hneg)
  have hfLo_ge : ∀ {η : ℝ}, 0 < η → ∀ (j : Fin n) (z : UnitAddCircle),
      (Metric.closedBall (u j) (r - η)).indicator 1 z ≤ fLo1D η j z := by
    intro η hη j z
    by_cases hz : z ∈ Metric.closedBall (u j) (r - η)
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      rw [Metric.mem_closedBall] at hz
      have h1 : 1 ≤ (r - dist z (u j)) / η := (le_div_iff₀ hη).mpr (by linarith)
      exact (le_min le_rfl h1).trans (le_max_right 0 _)
    · rw [Set.indicator_of_notMem hz]
      exact le_max_left 0 _
  have hfHi_range : ∀ {η : ℝ}, 0 < η → ∀ (j : Fin n) (z : UnitAddCircle),
      (Metric.ball (u j) r).indicator 1 z ≤ fHi1D η j z ∧
        fHi1D η j z ≤ (Metric.closedBall (u j) (r + η)).indicator 1 z := by
    intro η hη j z
    constructor
    · by_cases hz : z ∈ Metric.ball (u j) r
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        rw [Metric.mem_ball] at hz
        have h1 : 1 ≤ (r + η - dist z (u j)) / η := (le_div_iff₀ hη).mpr (by linarith)
        exact (le_min le_rfl h1).trans (le_max_right 0 _)
      · rw [Set.indicator_of_notMem hz]
        exact le_max_left 0 _
    · by_cases hz : z ∈ Metric.closedBall (u j) (r + η)
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        exact max_le zero_le_one (min_le_left 1 _)
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, not_le] at hz
        have hneg : (r + η - dist z (u j)) / η ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hη.le
        exact max_le le_rfl ((min_le_right 1 _).trans hneg)
  have hint_lo_tendsto :
      Tendsto (fun η : ℝ ↦ ∫ z : UnitAddTorus (Fin n), FLo η z) (𝓝[>] 0) (𝓝 (δ ^ n)) := by
    have hprod_eq : ∀ η : ℝ, ∫ z : UnitAddTorus (Fin n), FLo η z =
        ∏ j : Fin n, ∫ w : UnitAddCircle, fLo1D η j w := fun η ↦
      MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j w ↦ fLo1D η j w)
    have hpow : δ ^ n = ∏ _j : Fin n, δ := by simp
    rw [hpow]
    simp_rw [hprod_eq]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun η : ℝ ↦ δ - 2 * η) (h := fun _ : ℝ ↦ δ) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun η : ℝ ↦ δ - 2 * η) (𝓝 0) (𝓝 (δ - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hr_pos] with η ⟨hη0, hηr⟩
      have hsub_pos : 0 < r - η := sub_pos.mpr hηr
      have h2le : 2 * (r - η) ≤ 1 := by linarith [hr_half]
      have hvol : volume.real (Metric.closedBall (u j) (r - η)) = δ - 2 * η := by
        rw [Measure.real, AddCircle.volume_closedBall, min_eq_right h2le,
          ENNReal.toReal_ofReal (by positivity)]
        dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r - η)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fLo1D η j) :=
        (fLo1D η j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_ind hint_f (hfLo_ge hη0 j)
      rwa [integral_indicator_one isClosed_closedBall.measurableSet, hvol] at hle
    · filter_upwards [self_mem_nhdsWithin] with η (hη0 : 0 < η)
      have hvol : volume.real (Metric.ball (u j) r) = δ := by
        rw [Measure.real, ← measure_congr AddCircle.closedBall_ae_eq_ball,
          AddCircle.volume_closedBall, show 2 * r = δ by dsimp only [r]; ring, min_eq_right hδ1,
          ENNReal.toReal_ofReal hδ0.le]
      have hint_ind : Integrable ((Metric.ball (u j) r).indicator (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff measurableSet_ball |>.mpr integrableOn_const
      have hint_f : Integrable (fLo1D η j) :=
        (fLo1D η j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_f hint_ind fun w ↦ (hfLo_range hη0 j w).2
      rwa [integral_indicator_one measurableSet_ball, hvol] at hle
  have hint_hi_tendsto :
      Tendsto (fun η : ℝ ↦ ∫ z : UnitAddTorus (Fin n), FHi η z) (𝓝[>] 0) (𝓝 (δ ^ n)) := by
    have hprod_eq : ∀ η : ℝ, ∫ z : UnitAddTorus (Fin n), FHi η z =
        ∏ j : Fin n, ∫ w : UnitAddCircle, fHi1D η j w := fun η ↦
      MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j w ↦ fHi1D η j w)
    have hpow : δ ^ n = ∏ _j : Fin n, δ := by simp
    rw [hpow]
    simp_rw [hprod_eq]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun η : ℝ ↦ δ + 2 * η) ?_ ?_ ?_
    · have h0 : Tendsto (fun η : ℝ ↦ δ + 2 * η) (𝓝 0) (𝓝 (δ + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη0 : 0 < η)
      have hvol : volume.real (Metric.ball (u j) r) = δ := by
        rw [Measure.real, ← measure_congr AddCircle.closedBall_ae_eq_ball,
          AddCircle.volume_closedBall, show 2 * r = δ by dsimp only [r]; ring, min_eq_right hδ1,
          ENNReal.toReal_ofReal hδ0.le]
      have hint_ind : Integrable ((Metric.ball (u j) r).indicator (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff measurableSet_ball |>.mpr integrableOn_const
      have hint_f : Integrable (fHi1D η j) :=
        (fHi1D η j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_ind hint_f fun w ↦ (hfHi_range hη0 j w).1
      rwa [integral_indicator_one measurableSet_ball, hvol] at hle
    · filter_upwards [self_mem_nhdsWithin] with η (hη0 : 0 < η)
      have hvol_le : volume.real (Metric.closedBall (u j) (r + η)) ≤ δ + 2 * η := by
        rw [Measure.real, AddCircle.volume_closedBall]
        have hmin_nn : 0 ≤ min (1 : ℝ) (2 * (r + η)) := le_min zero_le_one (by positivity)
        rw [ENNReal.toReal_ofReal hmin_nn]
        calc min (1 : ℝ) (2 * (r + η)) ≤ 2 * (r + η) := min_le_right _ _
          _ = δ + 2 * η := by dsimp only [r]; ring
      have hint_ind : Integrable ((Metric.closedBall (u j) (r + η)).indicator
          (1 : UnitAddCircle → ℝ)) :=
        integrable_indicator_iff isClosed_closedBall.measurableSet |>.mpr integrableOn_const
      have hint_f : Integrable (fHi1D η j) :=
        (fHi1D η j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint_f hint_ind fun w ↦ (hfHi_range hη0 j w).2
      rw [integral_indicator_one isClosed_closedBall.measurableSet] at hle
      exact hle.trans hvol_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo_ev := (Metric.tendsto_nhds.mp hint_lo_tendsto) (ε / 2) (half_pos hε)
  have hhi_ev := (Metric.tendsto_nhds.mp hint_hi_tendsto) (ε / 2) (half_pos hε)
  obtain ⟨η, ⟨hη0, hη_lo, hη_hi⟩⟩ :=
    (eventually_mem_nhdsWithin.and (hlo_ev.and hhi_ev)).exists
  change 0 < η at hη0
  rw [Real.dist_eq] at hη_lo hη_hi
  have hweyl_lo := (Metric.tendsto_nhds.mp
    (tendsto_shortInterval_torus_continuous_real hα hH (FLo η))) (ε / 2) (half_pos hε)
  have hweyl_hi := (Metric.tendsto_nhds.mp
    (tendsto_shortInterval_torus_continuous_real hα hH (FHi η))) (ε / 2) (half_pos hε)
  set B_tor : Set (UnitAddTorus (Fin n)) := Set.pi Set.univ fun j ↦ Metric.ball (u j) r
  have hB_meas : MeasurableSet B_tor := MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  set γ_tor : ℝ → UnitAddTorus (Fin n) := fun τ j ↦ ((τ * α j : ℝ) : UnitAddCircle)
  have hγ_cont : Continuous γ_tor := by fun_prop
  filter_upwards [hH.eventually_gt_atTop 0, hweyl_lo, hweyl_hi] with T hHT hT_lo hT_hi
  rw [Real.dist_eq] at hT_lo hT_hi ⊢
  set E_T : Set ℝ :=
    {τ ∈ Icc T (T + H T) | ∀ i : Fin n, Real.distInt (θVec i - τ * α i) < δ / 2}
  have hE_eq : E_T = Icc T (T + H T) ∩ γ_tor ⁻¹' B_tor := by
    ext τ
    simp only [E_T, B_tor, γ_tor, u, r, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ_pi, Metric.mem_ball, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq,
      ← Real.distInt_def, Real.distInt_sub_comm]
  have hvol_eq_int : volume.real E_T =
      ∫ τ in T..(T + H T), (B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hind_comp : (fun τ : ℝ ↦ (B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ)) =
        (γ_tor ⁻¹' B_tor).indicator (1 : ℝ → ℝ) := rfl
    rw [hind_comp, MeasureTheory.integral_indicator (hB_meas.preimage hγ_cont.measurable)]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.restrict_restrict (hB_meas.preimage hγ_cont.measurable), Set.inter_comm, ← hE_eq,
      Measure.real]
  have hFLo_le_ind : ∀ z : UnitAddTorus (Fin n),
      FLo η z ≤ B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ) z := fun z ↦ by
    dsimp only [FLo, ContinuousMap.coe_mk]
    by_cases hz : z ∈ B_tor
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      calc ∏ j : Fin n, fLo1D η j (z j)
          ≤ ∏ _j : Fin n, (1 : ℝ) := by
              classical
              refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_le : fLo1D η a (z a) ≤ 1 := ((hfLo_range hη0 a (z a)).2).trans (by
                rw [Set.indicator_of_mem (hz a (Set.mem_univ a)), Pi.one_apply])
              exact mul_le_mul ha_le ih (Finset.prod_nonneg fun j _ ↦ (hfLo_range hη0 j (z j)).1)
                zero_le_one
        _ = 1 := Finset.prod_const_one
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Set.univ, z j ∉ Metric.ball (u j) r := by
        simpa [B_tor, Set.mem_pi] using hz
      have h0 : fLo1D η j₀ (z j₀) = 0 := le_antisymm
        (((hfLo_range hη0 j₀ (z j₀)).2).trans (by simp [hj₀])) (hfLo_range hη0 j₀ (z j₀)).1
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ j₀) h0)
  have hind_le_FHi : ∀ z : UnitAddTorus (Fin n),
      B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ) z ≤ FHi η z := fun z ↦ by
    dsimp only [FHi, ContinuousMap.coe_mk]
    by_cases hz : z ∈ B_tor
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      calc (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ j : Fin n, fHi1D η j (z j) := by
              classical
              refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_ge : 1 ≤ fHi1D η a (z a) := by
                have h1 := (hfHi_range hη0 a (z a)).1
                rwa [Set.indicator_of_mem (hz a (Set.mem_univ a)), Pi.one_apply] at h1
              exact mul_le_mul ha_ge ih (Finset.prod_nonneg fun _ _ ↦ zero_le_one)
                (zero_le_one.trans ha_ge)
    · rw [Set.indicator_of_notMem hz]
      exact Finset.prod_nonneg fun j _ ↦
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans (hfHi_range hη0 j (z j)).1
  have hint_ind_T : IntervalIntegrable
      (fun τ : ℝ ↦ (B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ))
      volume T (T + H T) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    have hind_comp : (fun τ : ℝ ↦ (B_tor.indicator (1 : UnitAddTorus (Fin n) → ℝ)) (γ_tor τ)) =
        (γ_tor ⁻¹' B_tor).indicator (1 : ℝ → ℝ) := rfl
    rw [hind_comp]
    exact IntegrableOn.indicator (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hB_meas.preimage hγ_cont.measurable)
  have hint_FLo_T : IntervalIntegrable (fun τ : ℝ ↦ FLo η (γ_tor τ)) volume T (T + H T) :=
    ((FLo η).continuous.comp hγ_cont).intervalIntegrable _ _
  have hint_FHi_T : IntervalIntegrable (fun τ : ℝ ↦ FHi η (γ_tor τ)) volume T (T + H T) :=
    ((FHi η).continuous.comp hγ_cont).intervalIntegrable _ _
  have hle1 : (H T)⁻¹ * ∫ τ in T..(T + H T), FLo η (γ_tor τ) ≤ (H T)⁻¹ * volume.real E_T := by
    rw [hvol_eq_int]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHT.le)
    exact intervalIntegral.integral_mono_on (by linarith) hint_FLo_T hint_ind_T
      fun τ _ ↦ hFLo_le_ind (γ_tor τ)
  have hle2 : (H T)⁻¹ * volume.real E_T ≤ (H T)⁻¹ * ∫ τ in T..(T + H T), FHi η (γ_tor τ) := by
    rw [hvol_eq_int]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHT.le)
    exact intervalIntegral.integral_mono_on (by linarith) hint_ind_T hint_FHi_T
      fun τ _ ↦ hind_le_FHi (γ_tor τ)
  rw [abs_lt] at hη_lo hη_hi hT_lo hT_hi ⊢
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic density of the prime phase-alignment set: for $\delta \in (0, 1]$, any finite set
$M$ of primes, any target phases $\theta : \mathbb{N} \to \mathbb{R}$, and any window $H(T) \to
\infty$, the normalized Lebesgue measure $H(T)^{-1}\,\mu(C(\delta, M, T))$ converges to
$\delta^{|M|}$ as $T \to \infty$. -/
theorem tendsto_shortInterval_phaseAlignSet {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {M : Finset ℕ} (hM : ∀ p ∈ M, Nat.Prime p) (θ : ℕ → ℝ)
    {H : ℝ → ℝ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun T : ℝ ↦ (H T)⁻¹ * volume.real (phaseAlignSet δ M θ T (H T)))
      atTop (𝓝 (δ ^ M.card)) := by
  let e : Fin M.card ≃ {p : ℕ // p ∈ M} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let pVec : Fin M.card → ℕ := fun i ↦ (e i).1
  let α : Fin M.card → ℝ := fun i ↦ Real.log (pVec i) / (2 * Real.pi)
  let θVec : Fin M.card → ℝ := fun i ↦ θ (pVec i)
  have hp : ∀ i : Fin M.card, Nat.Prime (pVec i) := fun i ↦ hM (e i).1 (e i).2
  have hinj : Function.Injective pVec := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hα : LinearIndependent ℚ α := linearIndependent_prime_log_div_two_pi hp hinj
  refine (tendsto_shortInterval_torus_ball hα hH hδ0 hδ1 θVec).congr fun T ↦ ?_
  congr 2
  ext τ
  rw [mem_phaseAlignSet, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hall p hpM
    have hi := hall (e.symm ⟨p, hpM⟩)
    dsimp only [θVec, α, pVec] at hi
    rw [Equiv.apply_symm_apply] at hi
    simpa [mul_div_assoc] using hi
  · intro hall i
    simpa [θVec, α, pVec, mul_div_assoc] using hall (e i).1 (e i).2

end Papers.arxiv_2502_15364
