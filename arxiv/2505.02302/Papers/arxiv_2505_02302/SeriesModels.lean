module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem 6 (Buldygin–Kozachenko $\mathrm{Conv}_s$ Inequality) and Series Norm Bounds

Formalizes Theorem 6 and its infinite-series and truncated-series
extensions from: Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the
space $L_p(T)$ of stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$ decomposable in series
with independent elements* (`arXiv:2505.02302v1`, Section 3). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02302.IsConvOrder.sum_le_of_pos`: superadditivity
  `∑ i ∈ σ, φ (a i) ≤ φ ((∑ i ∈ σ, |a i| ^ s) ^ (1 / s))` for `0 < s` and `IsConvOrder φ ⊤ s`.
* `Papers.arxiv_2505_02302.hasSubPhiMGF_sum_of_iIndepFun_of_pos`: `HasSubPhiMGF` bound for
  finite independent sums under `IsConvOrder φ ⊤ s` (`0 < s`).
* `theorem_6_buldygin_kozachenko_conv_s`: **Theorem 6**, `(τ_φ(∑ i ∈ σ, ξ i)) ^ s ≤ ∑ i ∈ σ,
  (τ_φ(ξ i)) ^ s` for `0 < s`
  (covering all `s ∈ (0, 2]`).
* `Papers.arxiv_2505_02302.subPhiENorm_tsum_le`,
  `Papers.arxiv_2505_02302.tauPhi_tsum_rpow_le`: Fatou-lemma extension to infinite series
  `∑' k, ξ_k b_k`.
* `Papers.arxiv_2505_02302.series_error_tauPhi_rpow_le`,
  `Papers.arxiv_2505_02302.series_error_tauPhi_rpow_le_of_summable`: split norm bound for
  the approximation error `X(t) - seriesModel ξ aHat N t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02302

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

/-! ### Internal helpers for $N$-Orlicz monotonicity and independent exponential sums -/

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isNOrliczFunction_mono_abs {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {x y : ℝ} (hxy : |x| ≤ |y|) : φ x ≤ φ y := by
  rw [← hφ.eq_abs x, ← hφ.eq_abs y]
  exact hφ.2.2.2.1.monotoneOn (abs_nonneg x) (abs_nonneg y) hxy

private lemma aemeasurable_of_hasSubPhiMGF {φ : ℝ → ℝ} (hzero : φ 0 = 0)
    {X : Ω → ℝ} {τ : ℝ≥0} {P : Measure Ω} (hX : HasSubPhiMGF φ ⊤ X τ P) :
    AEMeasurable X P := by
  obtain ⟨hint, _⟩ := hX.integrable_and_mgf_le hzero (lam := 1) ENNReal.ofReal_lt_top
  simpa using aemeasurable_of_aemeasurable_exp hint.1.aemeasurable

private lemma integrable_exp_mul_finset_sum_of_iIndepFun {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) {σ : Finset ι} {lam : ℝ}
    (h_int : ∀ i ∈ σ, Integrable (fun ω ↦ Real.exp (lam * X i ω)) P) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ σ, X i ω)) P := by
  classical
  induction σ using Finset.induction_on with
  | empty => simp
  | insert i σ hi ih =>
    simpa [Finset.sum_insert hi, Pi.add_apply, Finset.sum_apply] using
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm.integrable_exp_mul_add
        (h_int i (Finset.mem_insert_self _ _))
        (by simpa [Finset.sum_apply] using ih fun j hj ↦ h_int j (Finset.mem_insert_of_mem hj))

private lemma memSubPhi_mul_const {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {ξ : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : MemSubPhi φ ξ P) (c : ℝ) :
    MemSubPhi φ (fun ω ↦ ξ ω * c) P := by
  refine ⟨?_, ?_⟩
  · have hmul : (fun ω ↦ ξ ω * c) = fun ω ↦ c * ξ ω := funext fun ω ↦ mul_comm _ _
    rw [hmul, integral_const_mul, hξ.1, mul_zero]
  · have hmul : (fun ω ↦ ξ ω * c) = fun ω ↦ c * ξ ω := funext fun ω ↦ mul_comm _ _
    rw [hmul, subPhiENorm_const_mul (fun x _ ↦ hφ.even x) c]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ.2

end Helpers

/-! ### Theorem 6: Buldygin–Kozachenko inequality for $\mathrm{Conv}_s$ (`0 < s`) -/

section Theorem6
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Superadditivity of $\mathrm{Conv}_s$ functions on $\ell^s$ sums**: for `0 < s`,
`IsConvOrder φ ⊤ s`, `φ 0 = 0`, and even `φ`, we have
`∑ i ∈ σ, φ (a i) ≤ φ ((∑ i ∈ σ, |a i| ^ s) ^ (1 / s))` (proved under standard Lean axioms). -/
theorem IsConvOrder.sum_le_of_pos {ι : Type*} {φ : ℝ → ℝ} {s : ℝ}
    (hconv : IsConvOrder φ ⊤ s) (hs : 0 < s) (hzero : φ 0 = 0) (heven : ∀ x : ℝ, φ (-x) = φ x)
    (σ : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ σ, φ (a i) ≤ φ ((∑ i ∈ σ, |a i| ^ s) ^ (1 / s)) := by
  set S : ℝ := ∑ i ∈ σ, |a i| ^ s
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (a i)) s
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have h0 : ∀ i ∈ σ, a i = 0 := fun i hi ↦ by
      have hterm_nn : 0 ≤ |a i| ^ s := Real.rpow_nonneg (abs_nonneg (a i)) s
      have hterm_le : |a i| ^ s ≤ 0 :=
        hS0 ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (a j)) s) hi
      have hpow0 : |a i| ^ s = 0 := le_antisymm hterm_le hterm_nn
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (a i)) hs.ne').mp hpow0)
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h0 i hi], ← hS0,
      Real.zero_rpow (one_div_ne_zero hs.ne')]
    simp [hzero]
  · have h0_dom : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / s)) < ⊤} :=
      ⟨le_rfl, ENNReal.ofReal_lt_top⟩
    have hS_dom : S ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / s)) < ⊤} :=
      ⟨hS_nn, ENNReal.ofReal_lt_top⟩
    have hterm : ∀ i ∈ σ, φ (a i) ≤ (|a i| ^ s / S) * φ (S ^ (1 / s)) := fun i hi ↦ by
      have hleS : |a i| ^ s ≤ S :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (a j)) s) hi
      have hcx := hconv.2 h0_dom hS_dom (sub_nonneg.mpr ((div_le_one hSpos).mpr hleS))
        (div_nonneg (Real.rpow_nonneg (abs_nonneg (a i)) s) hSpos.le) (sub_add_cancel 1 _)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.zero_rpow (one_div_ne_zero hs.ne'),
        hzero] at hcx
      rw [div_mul_cancel₀ _ hSpos.ne', ← Real.rpow_mul (abs_nonneg (a i)),
        mul_one_div_cancel hs.ne', Real.rpow_one] at hcx
      have habs_eq : φ |a i| = φ (a i) := by
        rcases le_total 0 (a i) with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, heven (a i)]
      rwa [habs_eq] at hcx
    calc ∑ i ∈ σ, φ (a i) ≤ ∑ i ∈ σ, (|a i| ^ s / S) * φ (S ^ (1 / s)) := Finset.sum_le_sum hterm
      _ = φ (S ^ (1 / s)) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hSpos.ne', one_mul]

/-- **MGF bound for independent sums under $\mathrm{Conv}_s$ (`0 < s`)**: if `φ` is an
$N$-Orlicz function with `IsConvOrder φ ⊤ s` (`0 < s`), `(ξ i)` are independent on a
probability space, and `HasSubPhiMGF φ ⊤ (ξ i) (τ i) P` for `i ∈ σ`, then `∑ i ∈ σ, ξ i`
satisfies `HasSubPhiMGF` with parameter `(∑ i ∈ σ, (τ i : ℝ) ^ s) ^ (1 / s)` (proved under
standard Lean axioms). -/
theorem hasSubPhiMGF_sum_of_iIndepFun_of_pos {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ P) {σ : Finset ι} {τ : ι → ℝ≥0}
    (hξ : ∀ i ∈ σ, HasSubPhiMGF φ ⊤ (ξ i) (τ i) P) :
    HasSubPhiMGF φ ⊤ (fun ω ↦ ∑ i ∈ σ, ξ i ω)
      ⟨(∑ i ∈ σ, (τ i : ℝ) ^ s) ^ (1 / s),
        Real.rpow_nonneg
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (τ i).coe_nonneg s) _⟩ P := by
  set τs : ℝ≥0 :=
    ⟨(∑ i ∈ σ, (τ i : ℝ) ^ s) ^ (1 / s),
      Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (τ i).coe_nonneg s) _⟩
  have hsub_meas : ∀ i : σ, AEMeasurable (ξ i) P := fun i ↦
    aemeasurable_of_hasSubPhiMGF hφ.map_zero (hξ i i.2)
  have hsub_indep : iIndepFun (fun i : σ ↦ ξ i) P := h_indep.precomp Subtype.val_injective
  have hstep : ∀ lam : ℝ,
      Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ σ, ξ i ω)) P ∧
        mgf (fun ω ↦ ∑ i ∈ σ, ξ i ω) P lam ≤ Real.exp (φ (lam * (τs : ℝ))) := fun lam ↦ by
    have hsum_att : ∀ ω, (∑ i : σ, ξ i ω) = ∑ i ∈ σ, ξ i ω := fun ω ↦
      Finset.sum_coe_sort σ (fun i ↦ ξ i ω)
    have hint_i : ∀ i : σ, Integrable (fun ω ↦ Real.exp (lam * ξ i ω)) P := fun i ↦
      ((hξ i i.2).integrable_and_mgf_le hφ.map_zero ENNReal.ofReal_lt_top).1
    refine ⟨(integrable_exp_mul_finset_sum_of_iIndepFun hsub_indep hsub_meas (σ := Finset.univ)
        (lam := lam) fun i _ ↦ hint_i i).congr
        (ae_of_all _ fun ω ↦ by simp only [hsum_att ω]), ?_⟩
    have hmgf_prod : mgf (fun ω ↦ ∑ i ∈ σ, ξ i ω) P lam = ∏ i ∈ σ, mgf (ξ i) P lam := by
      have h1 := hsub_indep.mgf_sum₀ hsub_meas (Finset.univ : Finset σ) (t := lam)
      rwa [Finset.prod_coe_sort (s := σ) (f := fun i ↦ mgf (ξ i) P lam),
        show (∑ i : σ, ξ i) = fun ω ↦ ∑ i ∈ σ, ξ i ω from
          funext fun ω ↦ (Finset.sum_apply ω _ _).trans (hsum_att ω)] at h1
    have hrpow_eq : (∑ i ∈ σ, |lam * (τ i : ℝ)| ^ s) ^ (1 / s) = |lam| * (τs : ℝ) := by
      have hsum_eq : ∑ i ∈ σ, |lam * (τ i : ℝ)| ^ s =
          |lam| ^ s * ∑ i ∈ σ, (τ i : ℝ) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (τ i).coe_nonneg,
          Real.mul_rpow (abs_nonneg lam) (τ i).coe_nonneg]
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg lam) s)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (τ i).coe_nonneg s),
        ← Real.rpow_mul (abs_nonneg lam), mul_one_div_cancel hs.ne', Real.rpow_one]
      rfl
    have hsum_phi : ∑ i ∈ σ, φ (lam * (τ i : ℝ)) ≤ φ (lam * (τs : ℝ)) := by
      have h1 := IsConvOrder.sum_le_of_pos hconv hs hφ.map_zero hφ.even σ
        (fun i ↦ lam * (τ i : ℝ))
      rwa [hrpow_eq, show |lam| * (τs : ℝ) = |lam * (τs : ℝ)| by
        rw [abs_mul, abs_of_nonneg τs.coe_nonneg], hφ.eq_abs _] at h1
    rw [hmgf_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
      ((hξ i hi).integrable_and_mgf_le hφ.map_zero ENNReal.ofReal_lt_top).2).trans
      ((Real.exp_sum σ _).symm ▸ Real.exp_le_exp.mpr hsum_phi)
  refine ⟨fun hτs0 lam ↦ ?_, fun _ lam _ ↦ hstep lam⟩
  obtain ⟨hint, hmgf⟩ := hstep lam
  rw [hτs0, NNReal.coe_zero, mul_zero, hφ.map_zero, Real.exp_zero] at hmgf
  exact ⟨hint, hmgf⟩

/-- **Theorem 6** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 280–284, citing
Buldygin–Kozachenko): if `0 < s` (covering all `s ∈ (0, 2]`), `φ` is an $N$-Orlicz function
with `IsConvOrder φ ⊤ s`, and `(ξ i)_{i ∈ σ}` are independent random variables in
`Sub_φ(Ω)`, then
`(tauPhi φ (fun ω ↦ ∑ i ∈ σ, ξ i ω) P) ^ s ≤ ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s`
(proved under standard Lean axioms). -/
theorem theorem_6_buldygin_kozachenko_conv_s {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ P) (σ : Finset ι)
    (hξ : ∀ i ∈ σ, MemSubPhi φ (ξ i) P) :
    (tauPhi φ (fun ω ↦ ∑ i ∈ σ, ξ i ω) P) ^ s ≤ ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s := by
  let τ : ι → ℝ≥0 := fun i ↦ ⟨tauPhi φ (ξ i) P, tauPhi_nonneg φ (ξ i) P⟩
  have hMGF : ∀ i ∈ σ, HasSubPhiMGF φ ⊤ (ξ i) (τ i) P := fun i hi ↦
    hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 (hξ i hi).2
  let τs : ℝ≥0 :=
    ⟨(∑ i ∈ σ, (τ i : ℝ) ^ s) ^ (1 / s),
      Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (τ i).coe_nonneg s) _⟩
  have hle_enorm : subPhiENorm φ ⊤ (fun ω ↦ ∑ i ∈ σ, ξ i ω) P ≤ (τs : ℝ≥0∞) :=
    subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_sum_of_iIndepFun_of_pos hφ hs hconv h_indep hMGF)
  have hle_real : tauPhi φ (fun ω ↦ ∑ i ∈ σ, ξ i ω) P ≤ (τs : ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top hle_enorm).trans_eq rfl
  have hrpow := Real.rpow_le_rpow (tauPhi_nonneg _ _ _) hle_real hs.le
  have hS_nn : 0 ≤ ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (tauPhi_nonneg φ (ξ i) P) s
  refine hrpow.trans_eq ?_
  change ((∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s) ^ (1 / s)) ^ s = ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s
  rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hs.ne', Real.rpow_one]

/-- **Weighted finite-sum corollary of Theorem 6**: for deterministic weights `b : ι → ℝ`,
`(tauPhi φ (fun ω ↦ ∑ i ∈ σ, ξ i ω * b i) P) ^ s ≤ ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s * |b i| ^ s`
(proved under standard Lean axioms). -/
theorem tauPhi_finset_sum_mul_rpow_le {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ P) (σ : Finset ι)
    (hξ : ∀ i ∈ σ, MemSubPhi φ (ξ i) P) (b : ι → ℝ) :
    (tauPhi φ (fun ω ↦ ∑ i ∈ σ, ξ i ω * b i) P) ^ s ≤
      ∑ i ∈ σ, (tauPhi φ (ξ i) P) ^ s * |b i| ^ s := by
  have h_indep_mul : iIndepFun (fun i ω ↦ ξ i ω * b i) P :=
    h_indep.comp (fun i x ↦ x * b i) (fun i ↦ measurable_id.mul_const (b i))
  have hξ_mul : ∀ i ∈ σ, MemSubPhi φ (fun ω ↦ ξ i ω * b i) P := fun i hi ↦
    memSubPhi_mul_const hφ (hξ i hi) (b i)
  refine (theorem_6_buldygin_kozachenko_conv_s hφ hs hconv h_indep_mul σ hξ_mul).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (fun ω ↦ ξ i ω * b i) = fun ω ↦ b i * ξ i ω := funext fun ω ↦ mul_comm _ _
  rw [hmul, tauPhi_const_mul hφ.even (b i),
    Real.mul_rpow (abs_nonneg (b i)) (tauPhi_nonneg φ (ξ i) P), mul_comm]

end Theorem6

/-! ### Infinite-series extension and split series-model norm bound -/

section SeriesBounds
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Extended-norm bound for infinite series in $\mathrm{Sub}_\varphi(\Omega)$**: under the
hypotheses of Theorem 6 (`0 < s`, `IsNOrliczFunction φ`, `IsConvOrder φ ⊤ s`) for independent
`ξ k ∈ Sub_φ(Ω)` and coefficients `b : ℕ → ℝ` with `∑' k, (τ_φ(ξ k))^s |b k|^s < ∞`, any
a.s. limit `S` of the partial sums `∑_{k < N} ξ_k b_k` satisfies
`subPhiENorm φ ⊤ S P ≤ ENNReal.ofReal ((∑' k, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s) ^ (1 / s))`
(proved under standard Lean axioms). -/
theorem subPhiENorm_tsum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (hξ : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    {b : ℕ → ℝ} (hb : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ s * |b k| ^ s))
    {S : Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ξ k ω * b k) atTop (𝓝 (S ω))) :
    subPhiENorm φ ⊤ S P ≤
      ENNReal.ofReal ((∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s) ^ (1 / s)) := by
  have hterm_nn : ∀ k : ℕ, 0 ≤ (tauPhi φ (ξ k) P) ^ s * |b k| ^ s := fun k ↦
    mul_nonneg (Real.rpow_nonneg (tauPhi_nonneg φ (ξ k) P) s)
      (Real.rpow_nonneg (abs_nonneg (b k)) s)
  set T : ℝ := (∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s) ^ (1 / s)
  have hT_nn : 0 ≤ T := Real.rpow_nonneg (tsum_nonneg hterm_nn) (1 / s)
  let τ : ℝ≥0 := ⟨T, hT_nn⟩
  let SN : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, ξ k ω * b k
  have hξ_aem : ∀ k : ℕ, AEMeasurable (ξ k) P := fun k ↦
    aemeasurable_of_hasSubPhiMGF hφ.map_zero (hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 (hξ k).2)
  have hSN_aem : ∀ N : ℕ, AEMeasurable (SN N) P := fun N ↦
    Finset.aemeasurable_fun_sum (Finset.range N) fun k _ ↦ (hξ_aem k).mul_const (b k)
  have hS_aem : AEMeasurable S P := aemeasurable_of_tendsto_metrizable_ae atTop hSN_aem hS
  have h_indep_mul : iIndepFun (fun k ω ↦ ξ k ω * b k) P :=
    h_indep.comp (fun k x ↦ x * b k) (fun k ↦ measurable_id.mul_const (b k))
  have hξ_mul : ∀ k : ℕ, MemSubPhi φ (fun ω ↦ ξ k ω * b k) P := fun k ↦
    memSubPhi_mul_const hφ (hξ k) (b k)
  have hSN_fin : ∀ N : ℕ, subPhiENorm φ ⊤ (SN N) P < ⊤ := fun N ↦ by
    let τN : ℕ → ℝ≥0 := fun k ↦
      ⟨tauPhi φ (fun ω ↦ ξ k ω * b k) P, tauPhi_nonneg φ (fun ω ↦ ξ k ω * b k) P⟩
    have hMGF_N : ∀ k ∈ Finset.range N,
        HasSubPhiMGF φ ⊤ (fun ω ↦ ξ k ω * b k) (τN k) P := fun k _ ↦
      hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 (hξ_mul k).2
    exact lt_of_le_of_lt
      (subPhiENorm_le_of_hasSubPhiMGF
        (hasSubPhiMGF_sum_of_iIndepFun_of_pos hφ hs hconv h_indep_mul hMGF_N))
      ENNReal.coe_lt_top
  have hSN_tau : ∀ N : ℕ, tauPhi φ (SN N) P ≤ T := fun N ↦ by
    have hpow_le : (tauPhi φ (SN N) P) ^ s ≤ ∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s :=
      (tauPhi_finset_sum_mul_rpow_le hφ hs hconv h_indep (Finset.range N)
        (fun k _ ↦ hξ k) b).trans (hb.sum_le_tsum (Finset.range N) fun k _ ↦ hterm_nn k)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (tauPhi_nonneg φ (SN N) P) s)
      hpow_le (one_div_pos.mpr hs).le
    rwa [← Real.rpow_mul (tauPhi_nonneg φ (SN N) P), mul_one_div_cancel hs.ne',
      Real.rpow_one] at hrpow
  have hMGF_S : HasSubPhiMGF φ ⊤ S τ P := by
    have hstep : ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * S ω)) P ∧
          mgf S P lam ≤ Real.exp (φ (lam * T)) := fun lam ↦ by
      let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal (Real.exp (lam * SN N ω))
      have hf_aem : ∀ N : ℕ, AEMeasurable (f N) P := fun N ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (((hSN_aem N).const_mul lam).exp)
      have h_liminf_ae :
          (fun ω ↦ ENNReal.ofReal (Real.exp (lam * S ω))) =ᵐ[P]
            fun ω ↦ liminf (fun N ↦ f N ω) atTop := by
        filter_upwards [hS] with ω hω
        have htend : Tendsto (fun N ↦ f N ω) atTop
            (𝓝 (ENNReal.ofReal (Real.exp (lam * S ω)))) :=
          (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).tendsto (S ω) |>.comp hω
        exact htend.liminf_eq.symm
      have h_int_bound : ∀ N : ℕ,
          ∫⁻ ω, f N ω ∂P ≤ ENNReal.ofReal (Real.exp (φ (lam * T))) := fun N ↦ by
        obtain ⟨hintN, hmgfN⟩ := mgf_le_exp_tauPhi hφ.map_zero hφ.1 (hSN_fin N) lam
        have hphi_le : φ (lam * tauPhi φ (SN N) P) ≤ φ (lam * T) := by
          refine isNOrliczFunction_mono_abs hφ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (tauPhi_nonneg φ (SN N) P), abs_of_nonneg hT_nn]
          exact mul_le_mul_of_nonneg_left (hSN_tau N) (abs_nonneg lam)
        rw [← ofReal_integral_eq_lintegral_ofReal hintN
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hmgfN.trans (Real.exp_le_exp.mpr hphi_le))
      have hlint_le :
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * S ω)) ∂P ≤
            ENNReal.ofReal (Real.exp (φ (lam * T))) := by
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * S ω)) ∂P
            = ∫⁻ ω, liminf (fun N ↦ f N ω) atTop ∂P := lintegral_congr_ae h_liminf_ae
          _ ≤ liminf (fun N ↦ ∫⁻ ω, f N ω ∂P) atTop := MeasureTheory.lintegral_liminf_le' hf_aem
          _ ≤ ENNReal.ofReal (Real.exp (φ (lam * T))) :=
            Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall h_int_bound)
      have hintS : Integrable (fun ω ↦ Real.exp (lam * S ω)) P :=
        ⟨((hS_aem.const_mul lam).exp).aestronglyMeasurable, by
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
      refine ⟨hintS, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, mgf,
        ofReal_integral_eq_lintegral_ofReal hintS (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact hlint_le
    refine ⟨fun hτ0 lam ↦ ?_, fun _ lam _ ↦ hstep lam⟩
    have hT0 : T = 0 := congrArg NNReal.toReal hτ0
    obtain ⟨hintS, hmgfS⟩ := hstep lam
    exact ⟨hintS, by simpa [hT0, hφ.map_zero] using hmgfS⟩
  exact (subPhiENorm_le_of_hasSubPhiMGF hMGF_S).trans_eq (ENNReal.ofReal_eq_coe_nnreal hT_nn).symm

/-- **Infinite-series extension of Theorem 6** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines
239–244 and 300–329): for independent `ξ k ∈ Sub_φ(Ω)` with `IsNOrliczFunction φ` and
`IsConvOrder φ ⊤ s` (`0 < s`), if `∑' k, (τ_φ(ξ k))^s |b k|^s < ∞` and `S` is the a.s. limit
of `∑_{k < N} ξ_k b_k`, then
`(tauPhi φ S P) ^ s ≤ ∑' k, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s`
(proved under standard Lean axioms). -/
theorem tauPhi_tsum_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (hξ : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    {b : ℕ → ℝ} (hb : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ s * |b k| ^ s))
    {S : Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ξ k ω * b k) atTop (𝓝 (S ω))) :
    (tauPhi φ S P) ^ s ≤ ∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s := by
  have hterm_nn : ∀ k : ℕ, 0 ≤ (tauPhi φ (ξ k) P) ^ s * |b k| ^ s := fun k ↦
    mul_nonneg (Real.rpow_nonneg (tauPhi_nonneg φ (ξ k) P) s)
      (Real.rpow_nonneg (abs_nonneg (b k)) s)
  set T : ℝ := (∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |b k| ^ s) ^ (1 / s)
  have hT_nn : 0 ≤ T := Real.rpow_nonneg (tsum_nonneg hterm_nn) (1 / s)
  have hle_enorm := subPhiENorm_tsum_le hφ hs hconv h_indep hξ hb hS
  have hle_real : tauPhi φ S P ≤ T := by
    rw [tauPhi_def, ← ENNReal.toReal_ofReal hT_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enorm
  have hrpow := Real.rpow_le_rpow (tauPhi_nonneg φ S P) hle_real hs.le
  refine hrpow.trans_eq ?_
  dsimp only [T]
  rw [← Real.rpow_mul (tsum_nonneg hterm_nn), one_div_mul_cancel hs.ne', Real.rpow_one]

/-- **Split series-model norm bound** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 255–257,
302–306, and 325–328): for `X(t) = ∑' k, ξ_k a_k(t)` (a.s. limit of partial sums) and the
truncated model `X_N(t) = seriesModel ξ aHat N t`, under `IsNOrliczFunction φ` and
`IsConvOrder φ ⊤ s` (`0 < s`),
`(τ_φ(X(t) - X_N(t)))^s ≤ ∑_{k < N} (τ_φ(ξ_k))^s |a_k(t) - \hat{a}_k(t)|^s +
∑' k, (τ_φ(ξ_{k+N}))^s |a_{k+N}(t)|^s` (proved under standard Lean axioms). -/
theorem series_error_tauPhi_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (hξ : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    {a aHat : ℕ → ℝ → ℝ} {X : ℝ → Ω → ℝ} {N : ℕ} {t : ℝ}
    (ha : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ s * |a k t| ^ s))
    (hX : ∀ᵐ ω ∂P, Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ξ k ω * a k t) atTop (𝓝 (X t ω))) :
    (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ s ≤
      ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ s * |a k t - aHat k t| ^ s +
        ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ s * |a (k + N) t| ^ s := by
  let c : ℕ → ℝ := fun k ↦ if k < N then a k t - aHat k t else a k t
  have hc_tail : ∀ k : ℕ, c (k + N) = a (k + N) t := fun k ↦ by
    simp [c]
  have hc_summable : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ s * |c k| ^ s) := by
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).mpr ha).congr fun k ↦ ?_
    simp only [hc_tail k]
  have hc_tsum :
      ∑' k : ℕ, (tauPhi φ (ξ k) P) ^ s * |c k| ^ s =
        ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ s * |a k t - aHat k t| ^ s +
          ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ s * |a (k + N) t| ^ s := by
    rw [← hc_summable.sum_add_tsum_nat_add N]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < N := Finset.mem_range.mp hk
      simp [c, hlt]
    · refine tsum_congr fun k ↦ ?_
      simp only [hc_tail k]
  have h_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ξ k ω * c k) atTop
        (𝓝 (X t ω - seriesModel ξ aHat N t ω)) := by
    filter_upwards [hX] with ω hω
    have hev : ∀ᶠ M in atTop,
        ∑ k ∈ Finset.range M, ξ k ω * c k =
          (∑ k ∈ Finset.range M, ξ k ω * a k t) - seriesModel ξ aHat N t ω := by
      filter_upwards [Filter.eventually_ge_atTop N] with M hNM
      have hdecomp : ∀ g : ℕ → ℝ,
          ∑ k ∈ Finset.range M, g k = ∑ k ∈ Finset.range N, g k + ∑ k ∈ Finset.Ico N M, g k :=
        fun g ↦ (Finset.sum_range_add_sum_Ico g hNM).symm
      rw [hdecomp (fun k ↦ ξ k ω * c k), hdecomp (fun k ↦ ξ k ω * a k t), seriesModel_apply]
      have hhead : ∑ k ∈ Finset.range N, ξ k ω * c k =
          (∑ k ∈ Finset.range N, ξ k ω * a k t) - ∑ k ∈ Finset.range N, ξ k ω * aHat k t := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < N := Finset.mem_range.mp hk
        simp [c, hlt, mul_sub]
      have htail_sum :
          ∑ k ∈ Finset.Ico N M, ξ k ω * c k = ∑ k ∈ Finset.Ico N M, ξ k ω * a k t := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hge : N ≤ k := (Finset.mem_Ico.mp hk).1
        simp [c, not_lt.mpr hge]
      rw [hhead, htail_sum]
      ring
    exact (hω.sub tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  exact (tauPhi_tsum_rpow_le hφ hs hconv h_indep hξ hc_summable h_tendsto).trans_eq hc_tsum

/-- **Split series-model norm bound for `tsum`-defined processes**: specialization of
`series_error_tauPhi_rpow_le` when `X t ω = ∑' k, ξ k ω * a k t` with a.s. summable terms
(proved under standard Lean axioms). -/
theorem series_error_tauPhi_rpow_le_of_summable {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {s : ℝ} (hs : 0 < s) (hconv : IsConvOrder φ ⊤ s)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (hξ : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    {a aHat : ℕ → ℝ → ℝ} {N : ℕ} {t : ℝ}
    (ha : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ s * |a k t| ^ s))
    (hX_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ ξ k ω * a k t)) :
    (tauPhi φ (fun ω ↦ (∑' k : ℕ, ξ k ω * a k t) - seriesModel ξ aHat N t ω) P) ^ s ≤
      ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ s * |a k t - aHat k t| ^ s +
        ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ s * |a (k + N) t| ^ s :=
  series_error_tauPhi_rpow_le (X := fun t' ω ↦ ∑' k : ℕ, ξ k ω * a k t')
    hφ hs hconv h_indep hξ ha
    (hX_sum.mono fun _ hω ↦ hω.hasSum.tendsto_sum_nat)

end SeriesBounds

end Papers.arxiv_2505_02302
