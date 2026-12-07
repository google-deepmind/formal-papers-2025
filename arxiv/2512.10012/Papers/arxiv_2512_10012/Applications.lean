module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10012.ConditionalMoments
public import Papers.arxiv_2512_10012.Definitions

import Mathlib.Probability.Distributions.Bernoulli
import Papers.arxiv_2512_10012.MainTheorems

/-!
# Applications: Independent Sums, Heavy-Tailed McDiarmid & Hölder Bounds (arXiv:2512.10012v2)

Corollaries and applications of the Banach-space Fuk–Nagaev inequality from Section 2.2,
Section 3, and Section 3.1 of Mollenhauer–Fiedler (2025), `arXiv:2512.10012v2`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Heavy-tailed McDiarmid inequalities (Section 3, Corollary 3.1)**:
   `mcdiarmid_heavy_tailed_confidence_bound` (`2 < q`, verbatim `fnConst q D`),
   `mcdiarmid_heavy_tailed_confidence_bound_of_three_lt` (`3 < q`, `fnConst q D`), and
   `mcdiarmid_heavy_tailed_hilbert_confidence_bound` (Hilbert spaces, `2 < q`, `fnConst q 1`).
2. **Independent / i.i.d. sample means (Section 2.2)**:
   `fukNagaev_iid_sampleMean_confidence_bound` (`0 ≤ C₀`, verbatim `fnConst q D`),
   `fukNagaev_iid_sampleMean_confidence_bound_of_three_lt` (`3 < q`, `fnConst q D`), and
   `fukNagaev_iid_sampleMean_hilbert_confidence_bound` (Hilbert spaces, `2 < q`, `fnConst q 1`).
3. **Hölder-continuous and normed-space specializations (Section 3.1)**:
   `mcdiarmid_holder_confidence_bound`, `mcdiarmid_holder_confidence_bound_of_three_lt`,
   `mcdiarmid_holder_normed_confidence_bound` (all `α ∈ (0, 1]`, verbatim `fnConst q D`), and
   `mcdiarmid_holder_normed_confidence_bound_of_half_le` (`1 ≤ 2 * α`, verbatim `fnConst q D`).
4. **Joint non-vacuity witness (`exists_nontrivial_fukNagaev_banach_witness`)** on the non-Hilbert
   `(2, 3)`-smooth Banach space `Lp ℝ 4 (uniformOn univ)` over `Fin 2`.
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have h0 : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ h ⟨ω⟩
  have h1 := measure_univ (μ := P)
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

private lemma measureReal_le_of_le_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | X ω ≤ a} ≤ P.real {ω | X ω ≤ b} :=
  measureReal_mono fun _ hω ↦ le_trans hω hab

private lemma integrable_and_integral_sum {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {g : ι → Ω → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      ∫ ω, ∑ i ∈ s, g i ω ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hih := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hga.add hih.1, by rw [integral_add hga hih.1, hih.2]⟩

/-! ### Section 3 (Corollary 3.1): Heavy-tailed McDiarmid inequalities -/

/-- Coordinatewise supremum of centered $p$-th moments of the $k$-th slice `condSliceFun f k z Z`:
$\sup_{\mathbf{z}} \mathbb{E}[\|f_k(\mathbf{z}; \mathbf{Z}) -
  \mathbb{E}[f_k(\mathbf{z}; \mathbf{Z})]\|^p]$. -/
noncomputable abbrev condSliceSupMoment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Z_ty : Fin n → Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (Z : ∀ i, Ω → Z_ty i) (f : (∀ i, Z_ty i) → E) (k : Fin n) (p : ℝ) : ℝ :=
  ⨆ z : ∀ i, Z_ty i,
    ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P

/-- **McDiarmid inequality for heavy-tailed Banach-space functions (Section 3, Corollary 3.1)**:
for independent random variables $Z_0, \dots, Z_{n-1}$ and a strongly measurable function
$f : \prod_i \mathcal{Z}_i \to E$ into a `(2, D)`-smooth Banach space with
$\sigma^2 = \sum_{k=0}^{n-1} \sup_{\mathbf{z}}
  \mathbb{E}[\|f_k(\mathbf{z}; \mathbf{Z}) - \mathbb{E}f_k(\mathbf{z}; \mathbf{Z})\|^2] < \infty$
and
$C_q^q = \sum_{k=0}^{n-1} \sup_{\mathbf{z}}
  \mathbb{E}[\|f_k(\mathbf{z}; \mathbf{Z}) - \mathbb{E}f_k(\mathbf{z}; \mathbf{Z})\|^q] < \infty$
($q > 2$),
$$\mathbb{P}\!\left[\|f(\mathbf{Z}) - \mathbb{E}[f(\mathbf{Z})]\| \le
  D \sigma \sqrt{2\log(2/u)} + c_{q,D} C_q
  \left(\frac{2}{u}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem mcdiarmid_heavy_tailed_confidence_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MeasurableSpace (Z_ty i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {Z : ∀ i, Ω → Z_ty i}
    (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i)) {f : (∀ i, Z_ty i) → E}
    (hf_sm : StronglyMeasurable f) {q u : ℝ} (hq : 2 < q) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hf_q : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ q) P)
    (hM2_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ 2 ∂P))
    (hMq_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ q ∂P)) :
    let σ : ℝ := Real.sqrt (∑ k : Fin n, condSliceSupMoment P Z f k 2)
    let Cq : ℝ := (∑ k : Fin n, condSliceSupMoment P Z f k q) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  intro σ Cq
  have hq0 : 0 < q := by linarith
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (P := P)
  let z₀ : ∀ i, Z_ty i := fun i ↦ Z i ω₀
  let S2 : ℝ := ∑ k : Fin n, condSliceSupMoment P Z f k 2
  let Sq : ℝ := ∑ k : Fin n, condSliceSupMoment P Z f k q
  have hM2_bdd' : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ (2 : ℝ) ∂P) :=
    fun k ↦ by simpa only [Real.rpow_two] using hM2_bdd k
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ ↦
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans (le_ciSup (hM2_bdd' k) z₀)
  have hSq_nn : 0 ≤ Sq := Finset.sum_nonneg fun k _ ↦
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q).trans (le_ciSup (hMq_bdd k) z₀)
  have hσ_sq : σ ^ 2 = S2 := Real.sq_sqrt hS2_nn
  have hCq_q : Cq ^ q = Sq := by
    dsimp only [Cq, Sq]; rw [← Real.rpow_mul hSq_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hf_lp : MemLp (fun ω ↦ f (fun i ↦ Z i ω)) (ENNReal.ofReal q) P :=
    (integrable_norm_rpow_iff
      (hf_sm.comp_measurable (measurable_pi_iff.mpr hZm)).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hq0.le, Function.comp_apply] using hf_q)
  have hf_int : Integrable (fun ω ↦ f (fun i ↦ Z i ω)) P :=
    memLp_one_iff_integrable.mp (hf_lp.mono_exponent (ENNReal.one_le_ofReal.mpr (by linarith)))
  have hf_sq : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ (2 : ℝ)) P := by
    simpa only [ENNReal.toReal_ofReal zero_le_two] using
      (hf_lp.mono_exponent (ENNReal.ofReal_le_ofReal hq.le)).integrable_norm_rpow (by norm_num)
        ENNReal.ofReal_ne_top
  let M := doobMartingale P Z f
  let ℱ := prefixFiltration Z hZm
  have hM_mart : Martingale M ℱ P := martingale_doobMartingale hindep hZm hf_sm hf_int
  have hM_zero : M 0 = 0 := by ext ω; exact doobMartingale_zero P Z f ω
  have hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) P := fun k hk ↦
    integrable_norm_doobMartingale_sub_rpow hindep hZm hf_sm (by linarith) hf_q ⟨k, hk⟩
  have hsum2 : ∑ k ∈ Finset.range n,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
    have hterm : ∀ k : Fin n,
        P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ 2 | ℱ k.val] ≤ᵐ[P] fun _ ↦
          condSliceSupMoment P Z f k 2 := fun k ↦ by
      have h := condExp_norm_doobMartingale_sub_rpow_le hindep hZm hf_sm one_le_two hf_sq k
        (hM2_bdd' k)
      have hlhs : (fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ (2 : ℝ)) =
          fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ 2 := funext fun _ ↦ Real.rpow_two _
      rwa [hlhs] at h
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    simp only [Finset.sum_apply, hσ_sq, S2]; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun k _ ↦ hω k
  have hsumq : ∑ k ∈ Finset.range n,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[P] fun _ ↦ Cq ^ q := by
    have hterm : ∀ k : Fin n,
        P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ q | ℱ k.val] ≤ᵐ[P] fun _ ↦
          condSliceSupMoment P Z f k q := fun k ↦
      condExp_norm_doobMartingale_sub_rpow_le hindep hZm hf_sm (by linarith) hf_q k (hMq_bdd k)
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    simp only [Finset.sum_apply, hCq_q, Sq]; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun k _ ↦ hω k
  refine (fukNagaev_confidence_bound (D := D) hq (Real.sqrt_nonneg S2) (Real.rpow_nonneg hSq_nn _)
    hu hM_mart hM_zero hξ_int hsum2 hsumq).trans (measureReal_mono fun ω hω ↦ ?_)
  have hdev : ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤ martingaleRunningMax M n ω := by
    rw [← doobMartingale_ge hindep hZm hf_sm le_rfl ω]
    cases n with
    | zero => rw [doobMartingale_zero, norm_zero]; exact martingaleRunningMax_nonneg M 0 ω
    | succ m => exact norm_le_martingaleRunningMax M (Nat.succ_pos m) le_rfl ω
  exact hdev.trans hω

/-- **Exact Corollary 3.1 for `3 < q`**: McDiarmid inequality for heavy-tailed Banach-space
functions with verbatim constant `fnConst q D`. -/
theorem mcdiarmid_heavy_tailed_confidence_bound_of_three_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MeasurableSpace (Z_ty i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {Z : ∀ i, Ω → Z_ty i}
    (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i)) {f : (∀ i, Z_ty i) → E}
    (hf_sm : StronglyMeasurable f) {q u : ℝ} (hq : 3 < q) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hf_q : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ q) P)
    (hM2_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ 2 ∂P))
    (hMq_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ q ∂P)) :
    let σ : ℝ := Real.sqrt (∑ k : Fin n, condSliceSupMoment P Z f k 2)
    let Cq : ℝ := (∑ k : Fin n, condSliceSupMoment P Z f k q) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  exact mcdiarmid_heavy_tailed_confidence_bound (D := D) hindep hZm hf_sm (by linarith) hu
    hf_q hM2_bdd hMq_bdd

/-- **Exact Hilbert-space Corollary 3.1 (`D = 1`)** for all `2 < q`: McDiarmid inequality for
heavy-tailed Hilbert-space functions with verbatim constant `fnConst q 1`. -/
theorem mcdiarmid_heavy_tailed_hilbert_confidence_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MeasurableSpace (Z_ty i)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → H} (hf_sm : StronglyMeasurable f) {q u : ℝ} (hq : 2 < q)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hf_q : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ q) P)
    (hM2_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ 2 ∂P))
    (hMq_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ q ∂P)) :
    let σ : ℝ := Real.sqrt (∑ k : Fin n, condSliceSupMoment P Z f k 2)
    let Cq : ℝ := (∑ k : Fin n, condSliceSupMoment P Z f k q) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q 1 * Cq * (2 / u) ^ (1 / q)} := by
  let _ : IsTwoSmoothWith H 1 := InnerProductSpace.toIsTwoSmoothWith
  have h := mcdiarmid_heavy_tailed_confidence_bound (D := 1) hindep hZm hf_sm hq hu
    hf_q hM2_bdd hMq_bdd
  simpa only [one_mul] using h

/-! ### Section 2.2: Independent sample means -/

/-- **Section 2.2: Fuk–Nagaev confidence bound for sample means of
independent centered random variables** in a `(2, D)`-smooth Banach space: for $n \ge 1$ and
independent centered $\xi_0, \dots, \xi_{n-1}$ with $\mathbb{E}[\|\xi_i\|^2] \le \sigma_0^2$ and
$\mathbb{E}[\|\xi_i\|^q] \le C_0^q$ ($q > 2$, $\sigma_0 \ge 0$, $C_0 \ge 0$),
$$\mathbb{P}\!\left[\max_{1 \le k \le n} \left\|\frac{1}{n} \sum_{i=1}^k \xi_i\right\| \le
  D \sigma_0 \sqrt{\frac{2\log(2/u)}{n}} +
  c_{q,D} C_0 \left(\frac{2}{u n^{q-1}}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_iid_sampleMean_confidence_bound {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {D : ℝ} [IsTwoSmoothWith E D] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E}
    (hindep : iIndepFun ξ P) (hξm : ∀ i, Measurable (ξ i)) {q σ₀ C₀ u : ℝ} (hq : 2 < q)
    (hσ₀ : 0 ≤ σ₀) (hC₀ : 0 ≤ C₀) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hξ_zero : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hξ_q : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ q) P)
    (hξ2_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ₀ ^ 2) (hξq_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ C₀ ^ q) :
    1 - u ≤ P.real {ω | martingaleRunningMax
      (fun k ω' ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω')
      n ω ≤
      D * σ₀ * Real.sqrt (2 * Real.log (2 / u) / n) +
        fnConst q D * C₀ * (2 / (u * (n : ℝ) ^ (q - 1))) ^ (1 / q)} := by
  have hq0 : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hξ_lp : ∀ i, MemLp (ξ i) (ENNReal.ofReal q) P := fun i ↦
    (integrable_norm_rpow_iff (hξm i).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hq0.le] using hξ_q i)
  have hξ_int1 : ∀ i, Integrable (ξ i) P := fun i ↦
    memLp_one_iff_integrable.mp ((hξ_lp i).mono_exponent (ENNReal.one_le_ofReal.mpr (by linarith)))
  let f : (Fin n → E) → E := fun z ↦ ∑ i : Fin n, z i
  have hf_sm : StronglyMeasurable f :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (continuous_apply i).stronglyMeasurable
  have hf_lp : MemLp (fun ω ↦ f (fun i ↦ ξ i ω)) (ENNReal.ofReal q) P := by
    change MemLp (fun ω ↦ ∑ i : Fin n, ξ i ω) (ENNReal.ofReal q) P
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hξ_lp a).add ih
  have hf_q : Integrable (fun ω ↦ ‖f (fun i ↦ ξ i ω)‖ ^ q) P := by
    simpa only [ENNReal.toReal_ofReal hq0.le] using
      hf_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  have hf_sum_int : Integrable (fun ω ↦ f (fun i ↦ ξ i ω)) P :=
    (integrable_and_integral_sum Finset.univ fun i _ ↦ hξ_int1 i).1
  have hf_sq : Integrable (fun ω ↦ ‖f (fun i ↦ ξ i ω)‖ ^ (2 : ℝ)) P := by
    simpa only [ENNReal.toReal_ofReal zero_le_two] using
      (hf_lp.mono_exponent (ENNReal.ofReal_le_ofReal hq.le)).integrable_norm_rpow (by norm_num)
        ENNReal.ofReal_ne_top
  let M := doobMartingale P ξ f
  let ℱ := prefixFiltration ξ hξm
  have hM_mart : Martingale M ℱ P := martingale_doobMartingale hindep hξm hf_sm hf_sum_int
  have hM_zero : M 0 = 0 := by ext ω; exact doobMartingale_zero P ξ f ω
  have hslice_eq : ∀ (k : Fin n) (z : Fin n → E) (ω : Ω),
      condSliceFun f k z ξ ω - ∫ ω', condSliceFun f k z ξ ω' ∂P = ξ k ω := fun k z ω ↦ by
    simp only [condSliceFun_def, f]
    have hsum_upd : ∀ y : E, ∑ i : Fin n, Function.update z k y i =
        (∑ i ∈ Finset.univ.erase k, z i) + y := fun y ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) y z
    simp_rw [hsum_upd]
    rw [integral_add (integrable_const _) (hξ_int1 k), integral_const, probReal_univ, one_smul,
      hξ_zero k, add_zero]
    abel
  have hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) P := fun k hk ↦
    integrable_norm_doobMartingale_sub_rpow hindep hξm hf_sm (by linarith) hf_q ⟨k, hk⟩
  have hsum2 : ∑ k ∈ Finset.range n,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (Real.sqrt n * σ₀) ^ 2 := by
    have hterm : ∀ k : Fin n,
        P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ 2 | ℱ k.val] ≤ᵐ[P] fun _ ↦ σ₀ ^ 2 :=
      fun k ↦ by
        simpa only [Real.rpow_two] using
          condExp_norm_doobMartingale_sub_rpow_le_of_le hindep hξm hf_sm one_le_two hf_sq k
            fun z ↦ by simp_rw [hslice_eq k z, Real.rpow_two]; exact hξ2_le k
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    simp only [Finset.sum_apply]; rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ k : Fin n, P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ 2 | ℱ k.val] ω
        ≤ ∑ _k : Fin n, σ₀ ^ 2 := Finset.sum_le_sum fun k _ ↦ hω k
      _ = (Real.sqrt n * σ₀) ^ 2 := by simp [mul_pow, Real.sq_sqrt hn_pos.le]
  let Cq : ℝ := (n : ℝ) ^ (1 / q) * C₀
  have hCq : 0 ≤ Cq := mul_nonneg (Real.rpow_nonneg hn_pos.le _) hC₀
  have hsumq : ∑ k ∈ Finset.range n,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[P] fun _ ↦ Cq ^ q := by
    have hterm : ∀ k : Fin n,
        P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ q | ℱ k.val] ≤ᵐ[P] fun _ ↦ C₀ ^ q :=
      fun k ↦ condExp_norm_doobMartingale_sub_rpow_le_of_le hindep hξm hf_sm (by linarith) hf_q k
        fun z ↦ by simp_rw [hslice_eq k z]; exact hξq_le k
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    simp only [Finset.sum_apply]; rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ k : Fin n, P[fun ω' ↦ ‖M (k.val + 1) ω' - M k.val ω'‖ ^ q | ℱ k.val] ω
        ≤ ∑ _k : Fin n, C₀ ^ q := Finset.sum_le_sum fun k _ ↦ hω k
      _ = Cq ^ q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Cq]
        rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hC₀, ← Real.rpow_mul hn_pos.le,
          one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hM_eq_sum : ∀ k ≤ n, ∀ ω,
      M k ω = ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω := by
    intro k _ ω
    let μ : ∀ i : Fin n, Measure E := fun i ↦ P.map (ξ i)
    let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (hξm i).aemeasurable).mpr ‹_›
    have heval_int : ∀ i : Fin n, Integrable (fun z : Fin n → E ↦ z i) (Measure.pi μ) := fun i ↦
      (measurePreserving_eval μ i).integrable_comp_of_integrable
        ((integrable_map_measure aestronglyMeasurable_id (hξm i).aemeasurable).mpr (hξ_int1 i))
    have heval_zero : ∀ i : Fin n, ∫ z : Fin n → E, z i ∂Measure.pi μ = 0 := fun i ↦ by
      have h1 := integral_map (μ := Measure.pi μ) (measurable_pi_apply i).aemeasurable
        (aestronglyMeasurable_id (α := E))
      have h2 := integral_map (μ := P) (hξm i).aemeasurable (aestronglyMeasurable_id (α := E))
      simp only [id_eq] at h1 h2
      rw [← h1, (measurePreserving_eval μ i).map_eq, show μ i = P.map (ξ i) from rfl, h2, hξ_zero i]
    have h0_pi : ∫ z : Fin n → E, f z ∂Measure.pi μ = 0 := by
      dsimp only [f]
      rw [(integrable_and_integral_sum Finset.univ (g := fun i (z : Fin n → E) ↦ z i)
        fun i _ ↦ heval_int i).2]
      exact Finset.sum_eq_zero fun i _ ↦ heval_zero i
    have hbp : banachPrefixExp μ k f (fun i ↦ ξ i ω) =
        ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω := by
      rw [banachPrefixExp_def]; dsimp only [f]
      rw [(integrable_and_integral_sum Finset.univ
        (g := fun i (z : Fin n → E) ↦ if i.val < k then ξ i ω else z i) fun i _ ↦ by
          by_cases hi : i.val < k <;> simp only [hi, ↓reduceIte]
          exacts [integrable_const _, heval_int i]).2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < k <;> simp only [hi, ↓reduceIte, integral_const, probReal_univ,
        one_smul, heval_zero i]
    dsimp only [M]; rw [doobMartingale_def, hbp, h0_pi, sub_zero]
  refine (fukNagaev_confidence_bound (D := D) hq (by positivity) hCq hu hM_mart hM_zero hξ_int
    hsum2 hsumq).trans (measureReal_mono fun ω hω ↦ ?_)
  change martingaleRunningMax M n ω ≤ _ at hω
  change martingaleRunningMax
      (fun k ω' ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω')
      n ω ≤ _
  have hmax_eq : martingaleRunningMax
      (fun k ω' ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω')
      n ω = (n : ℝ)⁻¹ * martingaleRunningMax M n ω := by
    rw [← martingaleRunningMax_smul M (inv_nonneg.mpr hn_pos.le) n ω]
    simp only [martingaleRunningMax_def, show 1 ≤ n by omega, ↓reduceDIte]
    refine Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun k hk ↦ ?_
    rw [hM_eq_sum k (Finset.mem_Icc.mp hk).2 ω]
  rw [hmax_eq]
  refine (mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
  have h2u_pos : 0 < 2 / u := div_pos two_pos hu.1
  have hlog_nn : 0 ≤ Real.log (2 / u) :=
    Real.log_nonneg ((one_lt_div hu.1).mpr (by linarith [hu.2])).le
  have hterm1 : (n : ℝ)⁻¹ * (D * (Real.sqrt n * σ₀) * Real.sqrt (2 * Real.log (2 / u))) =
      D * σ₀ * Real.sqrt (2 * Real.log (2 / u) / n) := by
    rw [Real.sqrt_div (by positivity)]
    have hsn : (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le, sq, mul_inv]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; exact Real.sqrt_sq (Real.sqrt_nonneg _)
    calc (n : ℝ)⁻¹ * (D * (Real.sqrt n * σ₀) * Real.sqrt (2 * Real.log (2 / u)))
        = D * σ₀ * ((n : ℝ)⁻¹ * Real.sqrt n) * Real.sqrt (2 * Real.log (2 / u)) := by ring
      _ = D * σ₀ * (Real.sqrt (2 * Real.log (2 / u)) / Real.sqrt n) := by rw [hsn]; ring
  have hterm2 : (n : ℝ)⁻¹ * Cq * (2 / u) ^ (1 / q) =
      C₀ * (2 / (u * (n : ℝ) ^ (q - 1))) ^ (1 / q) := by
    dsimp only [Cq]
    have hn_rpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 / q) = ((n : ℝ) ^ (q - 1))⁻¹ ^ (1 / q) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hq0.ne']; ring
    have h2u_split : 2 / (u * (n : ℝ) ^ (q - 1)) = (2 / u) * ((n : ℝ) ^ (q - 1))⁻¹ := by
      field_simp [hu.1.ne', (Real.rpow_pos_of_pos hn_pos (q - 1)).ne']
    rw [h2u_split, Real.mul_rpow h2u_pos.le (by positivity), ← hn_rpow]; ring
  rw [mul_add, hterm1, show (n : ℝ)⁻¹ * (fnConst q D * Cq * (2 / u) ^ (1 / q)) =
    fnConst q D * ((n : ℝ)⁻¹ * Cq * (2 / u) ^ (1 / q)) by ring, hterm2]; ring

/-- **Exact Section 2.2 for `3 < q`**: sample-mean Fuk–Nagaev
confidence bound with verbatim constant `fnConst q D`. -/
theorem fukNagaev_iid_sampleMean_confidence_bound_of_three_lt {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {D : ℝ} [IsTwoSmoothWith E D] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E}
    (hindep : iIndepFun ξ P) (hξm : ∀ i, Measurable (ξ i)) {q σ₀ C₀ u : ℝ} (hq : 3 < q)
    (hσ₀ : 0 ≤ σ₀) (hC₀ : 0 ≤ C₀) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hξ_zero : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hξ_q : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ q) P)
    (hξ2_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ₀ ^ 2) (hξq_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ C₀ ^ q) :
    1 - u ≤ P.real {ω | martingaleRunningMax
      (fun k ω' ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω')
      n ω ≤
      D * σ₀ * Real.sqrt (2 * Real.log (2 / u) / n) +
        fnConst q D * C₀ * (2 / (u * (n : ℝ) ^ (q - 1))) ^ (1 / q)} :=
  fukNagaev_iid_sampleMean_confidence_bound (D := D) hn hindep hξm (by linarith) hσ₀ hC₀ hu
    hξ_zero hξ_q hξ2_le hξq_le

/-- **Exact Hilbert-space Section 2.2 (`D = 1`)** for all `2 < q`: sample-mean Fuk–Nagaev
confidence bound with verbatim constant `fnConst q 1`. -/
theorem fukNagaev_iid_sampleMean_hilbert_confidence_bound {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [SecondCountableTopology H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → H} (hindep : iIndepFun ξ P)
    (hξm : ∀ i, Measurable (ξ i)) {q σ₀ C₀ u : ℝ} (hq : 2 < q) (hσ₀ : 0 ≤ σ₀) (hC₀ : 0 ≤ C₀)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hξ_zero : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hξ_q : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ q) P) (hξ2_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ₀ ^ 2)
    (hξq_le : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ C₀ ^ q) :
    1 - u ≤ P.real {ω | martingaleRunningMax
      (fun k ω' ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.filter (fun j : Fin n ↦ j.val < k) Finset.univ, ξ i ω')
      n ω ≤
      σ₀ * Real.sqrt (2 * Real.log (2 / u) / n) +
        fnConst q 1 * C₀ * (2 / (u * (n : ℝ) ^ (q - 1))) ^ (1 / q)} := by
  let _ : IsTwoSmoothWith H 1 := InnerProductSpace.toIsTwoSmoothWith
  have h := fukNagaev_iid_sampleMean_confidence_bound (D := 1) hn hindep hξm hq hσ₀ hC₀ hu
    hξ_zero hξ_q hξ2_le hξq_le
  simpa only [one_mul] using h

/-! ### Section 3.1: Hölder & normed-space bounds -/

/-- **Section 3.1: McDiarmid inequality for Hölder-continuous
functions** on a product of metric spaces equipped with the $\ell^1$ sum metric
$d(\mathbf{z}, \hat{\mathbf{z}}) = \sum_{i} d_i(z_i, \hat{z}_i)$: under
$\|f(\mathbf{z}) - f(\hat{\mathbf{z}})\| \le L\, d(\mathbf{z}, \hat{\mathbf{z}})^\alpha$
($\alpha \in (0, 1]$, $L \ge 0$), automatically derives moment integrability of $f(\mathbf{Z})$ and
all coordinate slices, and takes
$\sigma^2 = L^2 \sum_i \mathbb{E}[d_i(Z_i, \hat{Z}_i)^{2\alpha}]$ and
$C_q^q = L^q \sum_i \mathbb{E}[d_i(Z_i, \hat{Z}_i)^{\alpha q}]$. -/
theorem mcdiarmid_holder_confidence_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MetricSpace (Z_ty i)] [∀ i, MeasurableSpace (Z_ty i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {α L q u : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hq : 2 < q) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hhold : ∀ z₁ z₂ : ∀ i, Z_ty i, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hdist_q : ∀ k : Fin n,
      Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * q)) (P.prod P)) :
    let σ : ℝ := Real.sqrt (L ^ 2 * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (2 * α) ∂(P.prod P))
    let Cq : ℝ := (L ^ q * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (α * q) ∂(P.prod P)) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  intro σ Cq
  have hq0 : 0 < q := by linarith
  have hα_pos : 0 < α := hα.1
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const E D)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (P := P)
  have : Nonempty (∀ i, Z_ty i) := ⟨fun i ↦ Z i ω₀⟩
  have hdist_2 : ∀ k : Fin n,
      Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * 2)) (P.prod P) := fun k ↦ by
    have heq : (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * 2)) =
        fun p : Ω × Ω ↦ (dist (Z k p.1) (Z k p.2) ^ (α * q)) ^ (2 / q) := by
      ext p; rw [← Real.rpow_mul dist_nonneg]; congr 1; field_simp [hq0.ne']
    refine ((hdist_q k).add (integrable_const 1)).mono'
      (heq ▸ (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        (hdist_q k).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    simp only [Pi.add_apply]
    rcases le_or_gt (dist (Z k p.1) (Z k p.2)) 1 with hd1 | hd1
    · linarith [Real.rpow_le_one dist_nonneg hd1 (show 0 ≤ α * 2 by positivity),
        Real.rpow_nonneg (dist_nonneg (x := Z k p.1) (y := Z k p.2)) (α * q)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hd1.le (mul_le_mul_of_nonneg_left hq.le hα_pos.le)]
  have hf_q := integrable_norm_comp_rpow_of_holder hZm hf_sm hα hL (by linarith) hhold hdist_q
  have hslice_q : ∀ (k : Fin n) (z : ∀ i, Z_ty i),
      Integrable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ q) P := fun k z ↦
    integrable_norm_condSliceFun_rpow_of_holder hZm hf_sm k z hα hL (by linarith) hhold (hdist_q k)
  have hslice_2 : ∀ (k : Fin n) (z : ∀ i, Z_ty i),
      Integrable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ (2 : ℝ)) P := fun k z ↦
    integrable_norm_condSliceFun_rpow_of_holder hZm hf_sm k z hα hL one_le_two hhold (hdist_2 k)
  have hM2_le : ∀ (k : Fin n) (z : ∀ i, Z_ty i),
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ 2 ∂P ≤
        L ^ 2 * ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (2 * α) ∂(P.prod P) := fun k z ↦ by
    simpa only [Real.rpow_two, show α * 2 = 2 * α by ring] using
      integral_norm_condSliceFun_sub_le_holder hZm hf_sm k z hα hL one_le_two hhold
        (hslice_2 k z) (hdist_2 k)
  have hMq_le : ∀ (k : Fin n) (z : ∀ i, Z_ty i),
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ q ∂P ≤
        L ^ q * ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (α * q) ∂(P.prod P) := fun k z ↦
    integral_norm_condSliceFun_sub_le_holder hZm hf_sm k z hα hL (by linarith) hhold
      (hslice_q k z) (hdist_q k)
  have hM2_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ 2 ∂P) := fun k ↦
    ⟨_, by rintro _ ⟨z, rfl⟩; exact hM2_le k z⟩
  have hMq_bdd : ∀ k : Fin n, BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ q ∂P) := fun k ↦
    ⟨_, by rintro _ ⟨z, rfl⟩; exact hMq_le k z⟩
  have hσ_le : Real.sqrt (∑ k : Fin n, condSliceSupMoment P Z f k 2) ≤ σ := by
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ ciSup_le fun z ↦ by
      simpa only [Real.rpow_two] using hM2_le k z
  have hCq_le : (∑ k : Fin n, condSliceSupMoment P Z f k q) ^ (1 / q) ≤ Cq := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q).trans
        (le_ciSup (hMq_bdd k) fun i ↦ Z i ω₀)) ?_ (by positivity)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ ciSup_le (hMq_le k)
  have hfn_nn : 0 ≤ fnConst q D := fnConst_nonneg hq0 D
  have h2u_nn : 0 ≤ (2 / u) ^ (1 / q) := Real.rpow_nonneg (div_pos two_pos hu.1).le _
  exact (mcdiarmid_heavy_tailed_confidence_bound (D := D) hindep hZm hf_sm hq hu hf_q
    hM2_bdd hMq_bdd).trans (measureReal_le_of_le_rhs (by gcongr))

/-- **Exact Section 3.1 for `3 < q`**: McDiarmid inequality
for Hölder-continuous functions with verbatim constant `fnConst q D`. -/
theorem mcdiarmid_holder_confidence_bound_of_three_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MetricSpace (Z_ty i)] [∀ i, MeasurableSpace (Z_ty i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {α L q u : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hq : 3 < q) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hhold : ∀ z₁ z₂ : ∀ i, Z_ty i, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hdist_q : ∀ k : Fin n,
      Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * q)) (P.prod P)) :
    let σ : ℝ := Real.sqrt (L ^ 2 * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (2 * α) ∂(P.prod P))
    let Cq : ℝ := (L ^ q * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (α * q) ∂(P.prod P)) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} :=
  mcdiarmid_holder_confidence_bound (D := D) hindep hZm hf_sm hα hL (by linarith) hu hhold hdist_q

/-- **Section 3.1 normed-space specialization (all $\alpha \in (0, 1]$)**: when each coordinate
space $\mathcal{Z}_i$ is a normed additive group, symmetric distance moments simplify via
$\mathbb{E}[\|Z_i - \hat{Z}_i\|^{\alpha p}] \le \max(2, 2^{\alpha p})\,
\mathbb{E}[\|Z_i\|^{\alpha p}]$. -/
theorem mcdiarmid_holder_normed_confidence_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Z_ty i)] [∀ i, MeasurableSpace (Z_ty i)]
    [∀ i, SecondCountableTopology (Z_ty i)] [∀ i, BorelSpace (Z_ty i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {α L q u : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hq : 2 < q) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hhold : ∀ z₁ z₂ : ∀ i, Z_ty i, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hZ_aq : ∀ k : Fin n, Integrable (fun ω ↦ ‖Z k ω‖ ^ (α * q)) P) :
    let σ : ℝ := Real.sqrt (L ^ 2 * ∑ k : Fin n,
      max 2 ((2 : ℝ) ^ (2 * α)) * ∫ ω, ‖Z k ω‖ ^ (2 * α) ∂P)
    let Cq : ℝ := (L ^ q * ∑ k : Fin n,
      max 2 ((2 : ℝ) ^ (α * q)) * ∫ ω, ‖Z k ω‖ ^ (α * q) ∂P) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  intro σ Cq
  have hα_pos : 0 < α := hα.1
  have hq0 : 0 < q := by linarith
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const E D)
  have hdist_q : ∀ k : Fin n,
      Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * q)) (P.prod P) := fun k ↦
    integrable_dist_rpow_of_aestronglyMeasurable k (hZm k).aestronglyMeasurable
      (by positivity) (hZ_aq k)
  have hZ_2a : ∀ k : Fin n, Integrable (fun ω ↦ ‖Z k ω‖ ^ (2 * α)) P := fun k ↦ by
    refine ((hZ_aq k).add (integrable_const 1)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
        (hZm k).aemeasurable.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    simp only [Pi.add_apply]
    rcases le_or_gt ‖Z k ω‖ 1 with hn1 | hn1
    · linarith [Real.rpow_le_one (norm_nonneg _) hn1 (show 0 ≤ 2 * α by positivity),
        Real.rpow_nonneg (norm_nonneg (Z k ω)) (α * q)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hn1.le (by nlinarith : 2 * α ≤ α * q)]
  have hσ_le : Real.sqrt (L ^ 2 * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (2 * α) ∂(P.prod P)) ≤ σ :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      integral_dist_rpow_le_max_two_pow_mul_integral_norm_rpow Z k (hZm k).aestronglyMeasurable
        (by positivity) (hZ_2a k))
      (sq_nonneg L))
  have hCq_le : (L ^ q * ∑ k : Fin n,
      ∫ p : Ω × Ω, dist (Z k p.1) (Z k p.2) ^ (α * q) ∂(P.prod P)) ^ (1 / q) ≤ Cq :=
    Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hL q)
      (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        integral_dist_rpow_le_max_two_pow_mul_integral_norm_rpow Z k (hZm k).aestronglyMeasurable
          (by positivity) (hZ_aq k))
        (Real.rpow_nonneg hL q)) (by positivity)
  have hfn_nn : 0 ≤ fnConst q D := fnConst_nonneg hq0 D
  have h2u_nn : 0 ≤ (2 / u) ^ (1 / q) := Real.rpow_nonneg (div_pos two_pos hu.1).le _
  exact (mcdiarmid_holder_confidence_bound (D := D) hindep hZm hf_sm hα hL hq hu hhold
    hdist_q).trans (measureReal_le_of_le_rhs (by gcongr))

/-- **Section 3.1 normed-space specialization for `1 ≤ 2 * α`**: when $2\alpha \ge 1$,
$\max(2, 2^{2\alpha}) = 2^{2\alpha}$ and $\max(2, 2^{\alpha q}) = 2^{\alpha q}$, recovering the
verbatim powers $2^{2\alpha}$ and $2^{\alpha q}$ from Section 3.1. -/
theorem mcdiarmid_holder_normed_confidence_bound_of_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Z_ty i)] [∀ i, MeasurableSpace (Z_ty i)]
    [∀ i, SecondCountableTopology (Z_ty i)] [∀ i, BorelSpace (Z_ty i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {α L q u : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hα2 : 1 ≤ 2 * α) (hL : 0 ≤ L) (hq : 2 < q)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hhold : ∀ z₁ z₂ : ∀ i, Z_ty i, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hZ_aq : ∀ k : Fin n, Integrable (fun ω ↦ ‖Z k ω‖ ^ (α * q)) P) :
    let σ : ℝ := Real.sqrt (L ^ 2 * ∑ k : Fin n,
      (2 : ℝ) ^ (2 * α) * ∫ ω, ‖Z k ω‖ ^ (2 * α) ∂P)
    let Cq : ℝ := (L ^ q * ∑ k : Fin n,
      (2 : ℝ) ^ (α * q) * ∫ ω, ‖Z k ω‖ ^ (α * q) ∂P) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  have hmax2 : max (2 : ℝ) ((2 : ℝ) ^ (2 * α)) = (2 : ℝ) ^ (2 * α) :=
    max_eq_right (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two hα2)
  have hmaxq : max (2 : ℝ) ((2 : ℝ) ^ (α * q)) = (2 : ℝ) ^ (α * q) :=
    max_eq_right (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hα.1] : (1 : ℝ) ≤ α * q))
  simpa only [hmax2, hmaxq] using
    mcdiarmid_holder_normed_confidence_bound (D := D) hindep hZm hf_sm hα hL hq hu hhold hZ_aq

/-- **Exact Section 3.1 normed-space specialization for `1 ≤ 2 * α` and `3 < q`**: recovers
both the verbatim powers $2^{2\alpha}, 2^{\alpha q}$ and the verbatim constant `fnConst q D`. -/
theorem mcdiarmid_holder_normed_confidence_bound_of_three_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Z_ty i)] [∀ i, MeasurableSpace (Z_ty i)]
    [∀ i, SecondCountableTopology (Z_ty i)] [∀ i, BorelSpace (Z_ty i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {α L q u : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hα2 : 1 ≤ 2 * α) (hL : 0 ≤ L) (hq : 3 < q)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hhold : ∀ z₁ z₂ : ∀ i, Z_ty i, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hZ_aq : ∀ k : Fin n, Integrable (fun ω ↦ ‖Z k ω‖ ^ (α * q)) P) :
    let σ : ℝ := Real.sqrt (L ^ 2 * ∑ k : Fin n,
      (2 : ℝ) ^ (2 * α) * ∫ ω, ‖Z k ω‖ ^ (2 * α) ∂P)
    let Cq : ℝ := (L ^ q * ∑ k : Fin n,
      (2 : ℝ) ^ (α * q) * ∫ ω, ‖Z k ω‖ ^ (α * q) ∂P) ^ (1 / q)
    1 - u ≤ P.real {ω | ‖f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P‖ ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q D * Cq * (2 / u) ^ (1 / q)} :=
  mcdiarmid_holder_normed_confidence_bound_of_half_le (D := D) hindep hZm hf_sm hα hα2 hL
    (by linarith) hu hhold hZ_aq

/-! ### Joint intended-domain non-vacuity witness on non-Hilbert `L^4` -/

/-- **Joint intended-domain non-vacuity witness**: on the genuinely non-Hilbert `(2, 3)`-smooth
Banach space $E = L^4(\{0, 1\}, \mathrm{uniformOn})$ (`Lp.isTwoSmoothWith_four_three`), there
exists a probability space `(Bool, P)`, filtration `ℱ`, and non-degenerate martingale `M` (`n = 1`,
`q = 4`, `D = 3`, `σ = 1`, `Cq = 1`, `u = 1 / 2`) jointly satisfying every hypothesis of
`fukNagaev_confidence_bound_of_three_lt` with verbatim constant `fnConst 4 3`. -/
theorem exists_nontrivial_fukNagaev_banach_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : IsTwoSmoothWith E 3) (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance) (M : ℕ → Bool → E) (v : E),
      ‖v‖ = 1 ∧ Martingale M ℱ P ∧ M 0 = 0 ∧
      (∀ k < 1, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ (4 : ℝ)) P) ∧
      (∑ k ∈ Finset.range 1,
        P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∑ k ∈ Finset.range 1,
        P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ (4 : ℝ) | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ (4 : ℝ)) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | martingaleRunningMax M 1 ω ≤
        3 * 1 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ))) +
          fnConst 4 3 * 1 * (2 / (1 / 2 : ℝ)) ^ (1 / (4 : ℝ))} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let E := Lp ℝ 4 (uniformOn (Set.univ : Set (Fin 2)))
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hP_prob : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))
  let v : E := MemLp.toLp (fun _ : Fin 2 ↦ (1 : ℝ)) (memLp_const 1)
  have hv_norm : ‖v‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (by norm_num)]; simp
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by simp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
      le' := fun k ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let ξ : ℕ → Bool → E := fun k b ↦ if k = 0 then (if b then v else -v) else 0
  let M : ℕ → Bool → E := fun k b ↦ ∑ i ∈ Finset.range k, ξ i b
  have hξ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦ by
    rw [show ℱ (k + 1) = ⊤ by simp [ℱ],
      show ξ k = fun b ↦ if b then ξ k true else ξ k false by ext b; cases b <;> rfl]
    exact stronglyMeasurable_const.ite MeasurableSpace.measurableSet_top stronglyMeasurable_const
  have hξ_zero : ∀ k, P[ξ k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show ℱ 0 = ⊥ by simp [ℱ], condExp_bot, integral_bernoulliMeasure]
      simp only [ξ, ↓reduceIte, Bool.false_eq_true]; norm_num; exact EventuallyEq.rfl
    · rw [show ξ k = 0 by ext b; simp [ξ, hk0], condExp_zero]
  have hM_mart : Martingale M ℱ P := by
    have hS_step : ∀ k, M (k + 1) = M k + ξ k := fun k ↦ by ext b; simp [M, Finset.sum_range_succ]
    refine martingale_of_setIntegral_eq_succ
      (fun k ↦ by
        induction k with
        | zero => simp [M, stronglyMeasurable_const]
        | succ k ih => rw [hS_step k]; exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hξ_sm k))
      (fun _ ↦ Integrable.of_finite) (fun k s hs ↦ ?_)
    change ∫ b in s, M k b ∂P = ∫ b in s, M (k + 1) b ∂P
    rw [hS_step k]; simp only [Pi.add_apply]
    rw [integral_add Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
      ← setIntegral_condExp (ℱ.le k) (f := ξ k) Integrable.of_finite hs,
      setIntegral_congr_ae (ℱ.le k s hs) ((hξ_zero k).mono fun b hb _ ↦ hb),
      Pi.zero_def, integral_zero, add_zero]
  have hM_zero : M 0 = 0 := by ext b; simp [M]
  have hinc0 : ∀ b : Bool, ‖M 1 b - M 0 b‖ = 1 := fun b ↦ by
    simp only [M, Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
      sub_zero, ξ, ↓reduceIte]; cases b <;> simp [hv_norm]
  have hsum2 : ∑ k ∈ Finset.range 1,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2 := by
    rw [Finset.range_one, Finset.sum_singleton,
      show (fun ω' ↦ ‖M 1 ω' - M 0 ω'‖ ^ 2) = fun _ ↦ (1 : ℝ) by ext b; rw [hinc0 b]; norm_num,
      condExp_const (ℱ.le 0) (1 : ℝ)]
    exact ae_of_all _ fun _ ↦ by norm_num
  have hsumq : ∑ k ∈ Finset.range 1,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ (4 : ℝ) | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ (4 : ℝ) := by
    rw [Finset.range_one, Finset.sum_singleton,
      show (fun ω' ↦ ‖M 1 ω' - M 0 ω'‖ ^ (4 : ℝ)) =
        fun _ ↦ (1 : ℝ) by ext b; rw [hinc0 b]; norm_num,
      condExp_const (ℱ.le 0) (1 : ℝ)]
    exact ae_of_all _ fun _ ↦ by norm_num
  refine ⟨E, inferInstance, inferInstance, inferInstance, Lp.isTwoSmoothWith_four_three,
    P, hP_prob, ℱ, M, v, hv_norm, hM_mart, hM_zero,
    fun _ _ ↦ Integrable.of_finite, hsum2, hsumq, ?_⟩
  have : IsTwoSmoothWith E 3 := Lp.isTwoSmoothWith_four_three
  exact fukNagaev_confidence_bound_of_three_lt (D := 3) (by norm_num) zero_le_one
    zero_le_one ⟨by norm_num, by norm_num⟩ hM_mart hM_zero (fun _ _ ↦ Integrable.of_finite)
    hsum2 hsumq

end Papers.arxiv_2512_10012
