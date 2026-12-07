module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.Lemma1Bound
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Strong Solution Definition and Pathwise Supremum Helpers for S-TaSP on $\mathrm{SO}(n)$

This module defines `Papers.arxiv_2504_12650.IsSOItoSDESolution` for the Itô matrix SDE
(`Eq. (2)`, `eq:SDE-I`, `main_new.tex`, `lines 113–123`)
$$dR(t) = R(t) B_{o,I}(R(t))\,dt + R(t) \sum_{j=1}^d B_j(R(t))\,dW_j(t), \qquad R(0) = R_0,$$
and provides integral decompositions, measurability, and uniform $L^1$ dominators for the
pathwise supremum $\sup_{0 \le u \le t} \|R_\delta(u) - R(u)\|_F^2$ used in the proof of
**Lemma 2** (`main_new.tex`, `lines 262–268`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section SDEDefinition

/-- Strong solution $R(t) \in \mathrm{SO}(n)$ to the Itô matrix SDE (`Eq. (2)`, `eq:SDE-I`,
`main_new.tex`, `lines 113–123`):
$$dR(t) = R(t) B_{o,I}(R(t))\,dt + R(t) \sum_{j=1}^d B_j(R(t))\,dW_j(t), \qquad R(0) = R_0,$$
expressed entrywise via Lebesgue drift integrals and Brownian Itô stochastic integrals. -/
structure IsSOItoSDESolution {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  /-- Initial state $R(0) = R_0$. -/
  init_eq : ∀ ω : Ω, R 0 ω = R₀
  /-- Adaptedness of the matrix-valued process $R(t)$ to $\mathcal{F}_t$. -/
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))
  /-- Pathwise continuity of $t \mapsto R(t, \omega)$. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))
  /-- Brownian integrability of each diffusion matrix entry $(R(s) B_j(R(s)))_{pq}$. -/
  ito_integrable : ∀ (j : Fin d) (p q : Fin n),
    BrownianIntegrable ℱ P (fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q)
  /-- Stochastic integral processes $\int_0^t (R(s) B_j(R(s)))_{pq}\,dW_j(s)$. -/
  itoTerm : Fin d → Fin n → Fin n → ℝ≥0 → Ω → ℝ
  /-- Characterization of `itoTerm j p q` as the Brownian Itô integral against $W_j$. -/
  is_ito_integral : ∀ (j : Fin d) (p q : Fin n),
    ProbabilityTheory.IsBrownianItoIntegral ℱ (W j) P
      (fun s ω ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q)
      (itoTerm j p q)
  /-- Integral form of `Eq. (2)` on $[0, t]$ for every matrix entry $(p, q)$. -/
  integral_eq : ∀ (t : ℝ≥0) (p q : Fin n), ∀ᵐ ω ∂P,
    (R t ω : Matrix (Fin n) (Fin n) ℝ) p q =
      (R₀ : Matrix (Fin n) (Fin n) ℝ) p q +
        (∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) +
        ∑ j : Fin d, itoTerm j p q t ω

/-- `IsSOItoSDESolution` depends only on the values of `BoI` and `B` along $\mathrm{SO}(n)$. -/
def IsSOItoSDESolution.ofEqOnSO {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R) :
    IsSOItoSDESolution ℱ W P BoI' B' R₀ R where
  init_eq := hR.init_eq
  adapted := hR.adapted
  continuous_paths := hR.continuous_paths
  ito_integrable j p q := by
    have hfun : (fun s ω ↦
        ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B' j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) =
        (fun s ω ↦
          ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) := by
      funext s ω
      rw [hB_eq]
    rw [hfun]
    exact hR.ito_integrable j p q
  itoTerm := hR.itoTerm
  is_ito_integral j p q := by
    have hfun : (fun s ω ↦
        ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B' j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) =
        (fun s ω ↦
          ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) := by
      funext s ω
      rw [hB_eq]
    rw [hfun]
    exact hR.is_ito_integral j p q
  integral_eq t p q := by
    filter_upwards [hR.integral_eq t p q] with ω hω
    simp_rw [hBoI_eq]
    exact hω

end SDEDefinition

section ConvergenceHelpers

private lemma measurable_matrix_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_matrix_of_entries {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j : Fin n, Measurable fun a ↦ f a i j) : Measurable f :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hf i j

private lemma measurable_matrix_add {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 + p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).add
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_sub {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 - p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).sub
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_smul {n : ℕ} :
    Measurable (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 • p.2) :=
  measurable_matrix_of_entries fun i j ↦
    measurable_fst.mul ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_mul {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
  measurable_matrix_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_matrix_entry i l).comp measurable_fst).mul
        ((measurable_matrix_entry l j).comp measurable_snd)

private lemma measurable_finset_sum_matrix {n : ℕ} {ι α : Type*} {mα : MeasurableSpace α}
    (s : Finset ι) {f : ι → α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact measurable_matrix_add.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma measurable_frobenius_norm_sq {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ ‖f a‖ ^ 2) := by
  have heq : (fun a ↦ ‖f a‖ ^ 2) = fun a ↦ ∑ p : Fin n, ∑ q : Fin n, (f a p q) ^ 2 :=
    funext fun a ↦ frobenius_norm_sq_eq_sum_entries (f a)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    Finset.measurable_sum Finset.univ fun q _ ↦
      ((measurable_matrix_entry p q).comp hf).pow_const 2

private lemma continuous_finset_sum_matrix {n : ℕ} {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Cauchy–Schwarz bound for Lebesgue set integrals on `Set.Ioc 0 u` (`0 ≤ u`):
`(∫ r in Set.Ioc 0 u, f r) ^ 2 ≤ u * ∫ r in Set.Ioc 0 u, f r ^ 2`. -/
lemma sq_setIntegral_Ioc_le {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioc 0 u)) (hf_sq : IntegrableOn (fun r ↦ f r ^ 2) (Set.Ioc 0 u)) :
    (∫ r in Set.Ioc 0 u, f r) ^ 2 ≤ u * ∫ r in Set.Ioc 0 u, f r ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · let μ := volume.restrict (Set.Ioc 0 u)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hμ_real : volume.real (Set.Ioc 0 u) = u := by
      simp [measureReal_def, Real.volume_Ioc, hu_pos.le]
    let c : ℝ := (∫ r in Set.Ioc 0 u, f r) / u
    have hnn : 0 ≤ ∫ r in Set.Ioc 0 u, (f r - c) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun r ↦ (f r - c) ^ 2) = fun r ↦ f r ^ 2 - (2 * c * f r - c ^ 2) := by
      ext r; ring
    have hlin : IntegrableOn (fun r ↦ 2 * c * f r - c ^ 2) (Set.Ioc 0 u) :=
      (hf_int.const_mul (2 * c)).sub (integrableOn_const measure_Ioc_lt_top.ne)
    rw [hexp, integral_sub hf_sq hlin,
      integral_sub (hf_int.const_mul (2 * c)) (integrableOn_const measure_Ioc_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, hμ_real] at hnn
    have hc_mul : c * u = ∫ r in Set.Ioc 0 u, f r := div_mul_cancel₀ _ hu_pos.ne'
    have hquad : 0 ≤ u * (∫ r in Set.Ioc 0 u, f r ^ 2) - (∫ r in Set.Ioc 0 u, f r) ^ 2 := by
      have hmul := mul_nonneg hu_pos.le hnn
      rw [← hc_mul] at hmul
      calc
        0 ≤ u * ((∫ r in Set.Ioc 0 u, f r ^ 2) - (2 * c * (c * u) - u * c ^ 2)) := hmul
        _ = u * (∫ r in Set.Ioc 0 u, f r ^ 2) - (c * u) ^ 2 := by ring
        _ = u * (∫ r in Set.Ioc 0 u, f r ^ 2) - (∫ r in Set.Ioc 0 u, f r) ^ 2 := by rw [hc_mul]
    linarith

/-- Lipschitz-and-bounded product bound on $\mathrm{SO}(n)$:
$\|A F(A) - B' F(B')\|_F \le (L + C) \|A - B'\|_F$ for $A, B' \in \mathrm{SO}(n)$. -/
lemma matrix_mul_coeff_sub_norm_le {n : ℕ}
    (A B' : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L C : ℝ} (hLip : ∀ X Y : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ‖F (X : Matrix (Fin n) (Fin n) ℝ) - F (Y : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        L * ‖(X : Matrix (Fin n) (Fin n) ℝ) - (Y : Matrix (Fin n) (Fin n) ℝ)‖)
    (hBdd : ∀ X : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ‖F (X : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C) :
    ‖(A : Matrix (Fin n) (Fin n) ℝ) * F A - (B' : Matrix (Fin n) (Fin n) ℝ) * F B'‖ ≤
      (L + C) * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ := by
  have hdecomp :
      (A : Matrix (Fin n) (Fin n) ℝ) * F A - (B' : Matrix (Fin n) (Fin n) ℝ) * F B' =
        (A : Matrix (Fin n) (Fin n) ℝ) * (F A - F B') +
          ((A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)) * F B' := by
    rw [mul_sub, sub_mul]
    abel
  rw [hdecomp]
  have h1 : ‖(A : Matrix (Fin n) (Fin n) ℝ) * (F A - F B')‖ ≤
      L * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ := by
    rw [frobenius_norm_so_mul A]
    exact hLip A B'
  have h2 : ‖((A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)) * F B'‖ ≤
      C * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ := by
    calc
      ‖((A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)) * F B'‖
        ≤ ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ * ‖F B'‖ :=
          norm_mul_le _ _
      _ ≤ ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ * C :=
          mul_le_mul_of_nonneg_left (hBdd B') (norm_nonneg _)
      _ = C * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ := mul_comm _ _
  calc
    ‖(A : Matrix (Fin n) (Fin n) ℝ) * (F A - F B') +
        ((A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)) * F B'‖
      ≤ ‖(A : Matrix (Fin n) (Fin n) ℝ) * (F A - F B')‖ +
          ‖((A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)) * F B'‖ :=
        norm_add_le _ _
    _ ≤ L * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ +
          C * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ :=
        add_le_add h1 h2
    _ = (L + C) * ‖(A : Matrix (Fin n) (Fin n) ℝ) - (B' : Matrix (Fin n) (Fin n) ℝ)‖ := by ring

/-- Partition of `(0, T]` into the `M` grid subintervals `Ioc (k * δ) ((k + 1) * δ)` (`k < M`). -/
lemma Ioc_eq_biUnion_grid {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    Set.Ioc (0 : ℝ) T =
      ⋃ k ∈ Finset.range M,
        Set.Ioc ((k : ℝ) * taspStepSize T M) (((k + 1 : ℕ) : ℝ) * taspStepSize T M) := by
  let δ := taspStepSize T M
  have hδ : 0 < δ := taspStepSize_pos hT hM
  ext s
  simp only [Set.mem_Ioc, Finset.mem_range, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hs0, hsT⟩
    have hdiv_pos : 0 < s / δ := div_pos hs0 hδ
    have hdiv_le : s / δ ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδ, mul_taspStepSize_self T hM]
      exact hsT
    let m := ⌈s / δ⌉₊
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
    have hm_le : m ≤ M := Nat.ceil_le.mpr hdiv_le
    refine ⟨m - 1, by omega, ?_, ?_⟩
    · have hlt : ((m - 1 : ℕ) : ℝ) < s / δ := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
        exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hdiv_pos.le)
      exact (lt_div_iff₀ hδ).mp hlt
    · have hle : s / δ ≤ ((m - 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.sub_add_cancel hm_pos]
        exact Nat.le_ceil (s / δ)
      exact (div_le_iff₀ hδ).mp hle
  · rintro ⟨k, hk, hlo, hhi⟩
    refine ⟨(mul_nonneg (Nat.cast_nonneg k) hδ.le).trans_lt hlo, ?_⟩
    have hm1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
    calc
      s ≤ ((k + 1 : ℕ) : ℝ) * δ := hhi
      _ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hδ.le
      _ = T := mul_taspStepSize_self T hM

/-- Drift integral identity for `eulerItoGridProcess` on `[0, T]`. -/
lemma eulerItoGridProcess_drift_eq_integral {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) {t : ℝ} (htT : t ≤ T)
    (p q : Fin n) (ω : Ω) :
    let δ := taspStepSize T M
    let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    (∑ k ∈ Finset.range M,
      (max 0 (min (t - (k : ℝ) * δ) δ)) • (Rhat k * BoI (Rhat k))) p q =
      ∫ s in Set.Ioc (0 : ℝ) t,
        ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
  intro δ Rhat
  let I : ℕ → Set ℝ := fun k ↦
    Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)
  have hδ : 0 < δ := taspStepSize_pos hT hM
  have hpart : Set.Ioc (0 : ℝ) t = ⋃ k ∈ Finset.range M, (Set.Ioc (0 : ℝ) t ∩ I k) := by
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) T := Set.Ioc_subset_Ioc_right htT
    calc
      Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t ∩ Set.Ioc (0 : ℝ) T := (Set.inter_eq_left.mpr hsub).symm
      _ = Set.Ioc (0 : ℝ) t ∩ ⋃ k ∈ Finset.range M, I k := by rw [Ioc_eq_biUnion_grid hT hM]
      _ = ⋃ k ∈ Finset.range M, (Set.Ioc (0 : ℝ) t ∩ I k) := Set.inter_iUnion₂ _ _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun k ↦ Set.Ioc (0 : ℝ) t ∩ I k) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    have h1 := hs₁.2
    have h2 := hs₂.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k₁ + 1 : ℕ) : ℝ) * δ ≤ (k₂ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hδ.le
      linarith [h1.2, h2.1]
    · have hk : ((k₂ + 1 : ℕ) : ℝ) * δ ≤ (k₁ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hδ.le
      linarith [h2.2, h1.1]
  have hint_k : ∀ k ∈ Finset.range M,
      IntegrableOn (fun s ↦
        ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q)
        (Set.Ioc (0 : ℝ) t ∩ I k) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hcongr : Set.EqOn
        (fun s ↦ ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q)
        (fun _ ↦ (Rhat k * BoI (Rhat k)) p q)
        ((Set.Ioc (0 : ℝ) t ∩ I k) \ {((k + 1 : ℕ) : ℝ) * δ}) := by
      intro s hs
      have hlo : (k : ℝ) * δ ≤ s := hs.1.2.1.le
      have hhi : s < ((k + 1 : ℕ) : ℝ) * δ := lt_of_le_of_ne hs.1.2.2 hs.2
      have htr : taspTraj BoI B R₀ T M W s ω = taspIterate BoI B R₀ T M W k ω :=
        taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hlo hhi ω
      dsimp only [Rhat]
      rw [htr]
    have hae : (fun s ↦ ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) t ∩ I k)]
        (fun _ ↦ (Rhat k * BoI (Rhat k)) p q) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.inter measurableSet_Ioc)]
      have hnull : ({((k + 1 : ℕ) : ℝ) * δ} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [hnull] with s hs_ne hs_mem
      exact hcongr ⟨hs_mem, hs_ne⟩
    have hfin : volume (Set.Ioc (0 : ℝ) t ∩ I k) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top
    exact (integrableOn_const hfin.ne).congr_fun_ae hae.symm
  rw [hpart, integral_biUnion_finset (Finset.range M)
    (fun k _ ↦ measurableSet_Ioc.inter measurableSet_Ioc) hdisj hint_k]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < M := Finset.mem_range.mp hk
  have hcongr : Set.EqOn
      (fun s ↦ ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q)
      (fun _ ↦ (Rhat k * BoI (Rhat k)) p q)
      ((Set.Ioc (0 : ℝ) t ∩ I k) \ {((k + 1 : ℕ) : ℝ) * δ}) := by
    intro s hs
    have hlo : (k : ℝ) * δ ≤ s := hs.1.2.1.le
    have hhi : s < ((k + 1 : ℕ) : ℝ) * δ := lt_of_le_of_ne hs.1.2.2 hs.2
    have htr : taspTraj BoI B R₀ T M W s ω = taspIterate BoI B R₀ T M W k ω :=
      taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hlo hhi ω
    dsimp only [Rhat]
    rw [htr]
  have hae : (fun s ↦ ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q) =ᵐ[
        volume.restrict (Set.Ioc (0 : ℝ) t ∩ I k)]
      (fun _ ↦ (Rhat k * BoI (Rhat k)) p q) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.inter measurableSet_Ioc)]
    have hnull : ({((k + 1 : ℕ) : ℝ) * δ} : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hnull] with s hs_ne hs_mem
    exact hcongr ⟨hs_mem, hs_ne⟩
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]
  congr 1
  have hinter_eq : Set.Ioc (0 : ℝ) t ∩ I k =
      Set.Ioc ((k : ℝ) * δ) (min t (((k + 1 : ℕ) : ℝ) * δ)) := by
    ext s
    simp only [I, Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨_, hst⟩, ⟨hks, hsk1⟩⟩
      exact ⟨hks, hst, hsk1⟩
    · rintro ⟨hks, hst, hsk1⟩
      exact ⟨⟨(mul_nonneg (Nat.cast_nonneg k) hδ.le).trans_lt hks, hst⟩, ⟨hks, hsk1⟩⟩
  rw [hinter_eq, measureReal_def, Real.volume_Ioc]
  have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
  rw [hstep]
  rcases le_total t ((k : ℝ) * δ) with hle1 | hle1
  · have hmin1 : min t ((k : ℝ) * δ + δ) = t := min_eq_left (by linarith)
    have hmin2 : min (t - (k : ℝ) * δ) δ = t - (k : ℝ) * δ := min_eq_left (by linarith)
    rw [hmin1, hmin2, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
      max_eq_left (by linarith)]
  · rcases le_total (t - (k : ℝ) * δ) δ with hle2 | hle2
    · have hmin1 : min t ((k : ℝ) * δ + δ) = t := min_eq_left (by linarith)
      have hmin2 : min (t - (k : ℝ) * δ) δ = t - (k : ℝ) * δ := min_eq_left hle2
      rw [hmin1, hmin2, ENNReal.toReal_ofReal (by linarith), max_eq_right (by linarith)]
    · have hmin1 : min t ((k : ℝ) * δ + δ) = (k : ℝ) * δ + δ := min_eq_right (by linarith)
      have hmin2 : min (t - (k : ℝ) * δ) δ = δ := min_eq_right hle2
      rw [hmin1, hmin2, ENNReal.toReal_ofReal (by linarith), max_eq_right hδ.le]
      ring

/-- The grid Euler–Itô process `eulerItoGridProcess` equals `R₀ + drift_integral + ∑ j, itoIntegral`
simultaneously for all `t ∈ [0, T]` almost surely. -/
lemma eulerItoGridProcess_entry_eq_integral_ae {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    let τ : ℕ → ℝ≥0 := taspGridTime T M
    let a : Fin d → Fin n → Fin n → ℕ → Ω → ℝ := fun j p q k ω ↦
      ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) p q
    let Hδ : Fin d → Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun j p q ↦
      simpleHolding τ M (a j p q)
    (∀ (j : Fin d) (p q : Fin n), BrownianIntegrable ℱ P (Hδ j p q)) ∧
    (∀ᵐ ω ∂P, ∀ (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ T) (p q : Fin n),
      eulerItoGridProcess BoI B R₀ T M W t ω p q =
        (R₀ : Matrix (Fin n) (Fin n) ℝ) p q +
          (∫ s in Set.Ioc (0 : ℝ) t,
            ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q) +
          ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (Hδ j p q) (Real.toNNReal t) ω) := by
  intro τ a Hδ
  have hτ_mono : MonotoneOn τ (Set.Iic M) := fun i _ j _ hij ↦
    taspGridTime_mono hT.le M hij
  let 𝒢 := taspGridFiltration ℱ T M hT.le
  have hRk_meas : ∀ k, Measurable[𝒢 k]
      (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
    measurable_taspIterate_grid hW hBoI_meas hB_meas R₀ hT.le M
  have ha_sm : ∀ (j : Fin d) (p q : Fin n) (k : ℕ),
      StronglyMeasurable[ℱ (τ k)] (a j p q k) := by
    intro j p q k
    have hm : Measurable[𝒢 k] (a j p q k) := by
      let _ : MeasurableSpace Ω := 𝒢 k
      exact (measurable_matrix_entry p q).comp
        (measurable_matrix_mul.comp ((hRk_meas k).prodMk ((hB_meas j).comp (hRk_meas k))))
    exact hm.stronglyMeasurable
  have ha_bdd : ∀ (j : Fin d) (p q : Fin n) (k : ℕ) (ω : Ω), |a j p q k ω| ≤ C := by
    intro j p q k ω
    refine (matrix_entry_abs_le_frobenius
      ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) p q).trans ?_
    rw [frobenius_norm_so_mul (taspIterate BoI B R₀ T M W k ω)]
    exact hC.2.2 j (taspIterate BoI B R₀ T M W k ω)
  have ha_lp : ∀ (j : Fin d) (p q : Fin n) (k : ℕ), MemLp (a j p q k) 2 P := fun j p q k ↦
    MemLp.of_bound ((ha_sm j p q k).mono (ℱ.le (τ k))).aestronglyMeasurable C
      (Filter.Eventually.of_forall (ha_bdd j p q k))
  have hHδ_bi : ∀ (j : Fin d) (p q : Fin n), BrownianIntegrable ℱ P (Hδ j p q) := fun j p q ↦
    brownianIntegrable_simpleHolding (fun k _ ↦ ha_sm j p q k) (fun k _ ↦ ha_lp j p q k)
  refine ⟨hHδ_bi, ?_⟩
  have hind_all : ∀ᵐ ω ∂P, ∀ (j : Fin d) (p q : Fin n) (t : ℝ≥0),
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Hδ j p q) t ω =
        simpleGains τ M (a j p q) (W j) t ω := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    exact (hW.coord_isFilteredPreBrownianReal j).itoIntegral_simpleHolding_indist
      (Filter.Eventually.of_forall (hcont j)) hτ_mono
      (fun k _ ↦ ha_sm j p q k) (fun k _ ↦ ha_lp j p q k)
  filter_upwards [hind_all] with ω hω t ht0 htT p q
  have hdrift := eulerItoGridProcess_drift_eq_integral BoI B R₀ hT hM W htT p q ω
  dsimp only at hdrift
  rw [eulerItoGridProcess_def]
  let m := taspGridIndex T M t
  let δ := taspStepSize T M
  let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  have hm_le : m ≤ M := (taspGridIndex_mem_Icc hT hM ht0 htT).1
  have ht_lo : (m : ℝ) * δ ≤ t := (taspGridIndex_mem_Icc hT hM ht0 htT).2.1
  have ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * δ := (taspGridIndex_mem_Icc hT hM ht0 htT).2.2
  have hdrift_all :
      ((∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
        (t - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))) p q =
      (∑ k ∈ Finset.range M,
        (max 0 (min (t - (k : ℝ) * δ) δ)) • (Rhat k * BoI (Rhat k))) p q := by
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsplit_sum :
        ∑ k ∈ Finset.range M, max 0 (min (t - (k : ℝ) * δ) δ) * (Rhat k * BoI (Rhat k)) p q =
          (∑ k ∈ Finset.range m,
            max 0 (min (t - (k : ℝ) * δ) δ) * (Rhat k * BoI (Rhat k)) p q) +
          ∑ k ∈ Finset.Ico m M,
            max 0 (min (t - (k : ℝ) * δ) δ) * (Rhat k * BoI (Rhat k)) p q :=
      (Finset.sum_range_add_sum_Ico _ hm_le).symm
    rw [hsplit_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hle_m : ((k + 1 : ℕ) : ℝ) * δ ≤ (m : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt))
          (taspStepSize_pos hT hM).le
      have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
      have hge_δ : δ ≤ t - (k : ℝ) * δ := by linarith
      rw [min_eq_right hge_δ, max_eq_right (taspStepSize_pos hT hM).le]
    · rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
      · have ht_eq : t = (M : ℝ) * δ := by
          have h1 : (M : ℝ) * δ ≤ t := by rwa [hm_eq] at ht_lo
          have h2 : t ≤ (M : ℝ) * δ := by rwa [← mul_taspStepSize_self T hM] at htT
          exact le_antisymm h2 h1
        rw [hm_eq, ht_eq]
        simp
      · rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt]
        have hrem_nn : 0 ≤ t - (m : ℝ) * δ := sub_nonneg.mpr ht_lo
        have hrem_le : t - (m : ℝ) * δ ≤ δ := by
          have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
          linarith
        rw [min_eq_left hrem_le, max_eq_right hrem_nn]
        have htail : ∑ k ∈ Finset.Ico (m + 1) M,
            max 0 (min (t - (k : ℝ) * δ) δ) * (Rhat k * BoI (Rhat k)) p q = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_ge : ((m + 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1)
              (taspStepSize_pos hT hM).le
          have hle0 : t - (k : ℝ) * δ ≤ 0 := by linarith
          have hmin_le : min (t - (k : ℝ) * δ) δ ≤ 0 := (min_le_left _ _).trans hle0
          rw [max_eq_left hmin_le, zero_mul]
        rw [htail, add_zero]
  have hito_all :
      ((∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
          (W j (τ (k + 1)) ω - W j (τ k) ω) • B j (Rhat k)) +
        Rhat m * ∑ j : Fin d,
          (W j (Real.toNNReal t) ω - W j (τ m) ω) • B j (Rhat m)) p q =
      ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (Hδ j p q) (Real.toNNReal t) ω := by
    simp_rw [hω]
    simp only [simpleGains_def, Matrix.mul_sum, mul_smul_comm, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsplit_ito :
        ∑ j : Fin d, ∑ k ∈ Finset.range M,
          a j p q k ω * (W j (min (τ (k + 1)) (Real.toNNReal t)) ω -
            W j (min (τ k) (Real.toNNReal t)) ω) =
        (∑ k ∈ Finset.range m, ∑ j : Fin d,
          a j p q k ω * (W j (min (τ (k + 1)) (Real.toNNReal t)) ω -
            W j (min (τ k) (Real.toNNReal t)) ω)) +
        ∑ k ∈ Finset.Ico m M, ∑ j : Fin d,
          a j p q k ω * (W j (min (τ (k + 1)) (Real.toNNReal t)) ω -
            W j (min (τ k) (Real.toNNReal t)) ω) := by
      rw [Finset.sum_comm, ← Finset.sum_range_add_sum_Ico _ hm_le]
    rw [hsplit_ito]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hτk_le : τ k ≤ Real.toNNReal t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
        have hk_le : (k : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) (taspStepSize_pos hT hM).le
        linarith
      have hτk1_le : τ (k + 1) ≤ Real.toNNReal t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
        have hk1_le : ((k + 1 : ℕ) : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt))
            (taspStepSize_pos hT hM).le
        linarith
      rw [min_eq_left hτk1_le, min_eq_left hτk_le]
      dsimp only [a, Rhat]
      ring
    · rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
      · have ht_eq : t = T := by
          have h1 : T ≤ t := by rwa [hm_eq, mul_taspStepSize_self T hM] at ht_lo
          exact le_antisymm htT h1
        rw [hm_eq]
        simp only [Finset.Ico_self, Finset.sum_empty]
        have htime : Real.toNNReal t = τ M := by
          ext
          rw [ht_eq, Real.coe_toNNReal T hT.le, coe_taspGridTime hT.le, mul_taspStepSize_self T hM]
        simp [htime]
      · rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt]
        have hτm_le : τ m ≤ Real.toNNReal t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
          exact ht_lo
        have ht_le_τm1 : Real.toNNReal t ≤ τ (m + 1) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
          exact ht_hi
        have hhead : ∑ j : Fin d,
            (W j (Real.toNNReal t) ω - W j (τ m) ω) * (Rhat m * B j (Rhat m)) p q =
            ∑ j : Fin d, a j p q m ω *
              (W j (min (τ (m + 1)) (Real.toNNReal t)) ω -
                W j (min (τ m) (Real.toNNReal t)) ω) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [min_eq_right ht_le_τm1, min_eq_left hτm_le]
          dsimp only [a, Rhat]
          ring
        have htail : ∑ k ∈ Finset.Ico (m + 1) M, ∑ j : Fin d,
            a j p q k ω * (W j (min (τ (k + 1)) (Real.toNNReal t)) ω -
              W j (min (τ k) (Real.toNNReal t)) ω) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have ht_le_τk : Real.toNNReal t ≤ τ k := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, coe_taspGridTime hT.le]
            have hk_ge : ((m + 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1)
                (taspStepSize_pos hT hM).le
            linarith
          have ht_le_τk1 : Real.toNNReal t ≤ τ (k + 1) :=
            ht_le_τk.trans (taspGridTime_mono hT.le M (Nat.le_succ k))
          rw [min_eq_right ht_le_τk1, min_eq_right ht_le_τk, sub_self, mul_zero]
        rw [hhead, htail, add_zero]
  have hrearr :
      ((R₀ : Matrix (Fin n) (Fin n) ℝ) +
        (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
        (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
          (W j (τ (k + 1)) ω - W j (τ k) ω) • B j (Rhat k)) +
        (t - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
        Rhat m * ∑ j : Fin d,
          (W j (Real.toNNReal t) ω - W j (τ m) ω) • B j (Rhat m)) p q =
      (R₀ : Matrix (Fin n) (Fin n) ℝ) p q +
        ((∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
          (t - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))) p q +
        ((∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
            (W j (τ (k + 1)) ω - W j (τ k) ω) • B j (Rhat k)) +
          Rhat m * ∑ j : Fin d,
            (W j (Real.toNNReal t) ω - W j (τ m) ω) • B j (Rhat m)) p q := by
    simp only [Matrix.add_apply]
    ring
  rw [hrearr, hdrift_all, hdrift, hito_all]

/-- On `(0, T] \ {kδ : k ≤ M}`, `simpleHolding (taspGridTime T M) M a (Real.toNNReal s) ω`
agrees with `((taspTraj ... s ω) * B j (taspTraj ... s ω)) p q`. -/
lemma simpleHolding_taspGrid_eq_traj {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (j : Fin d) (p q : Fin n)
    {s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T)
    (hne_grid : ∀ k : ℕ, s ≠ (k : ℝ) * taspStepSize T M) (ω : Ω) :
    simpleHolding (taspGridTime T M) M
      (fun k ω' ↦ ((taspIterate BoI B R₀ T M W k ω' : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspIterate BoI B R₀ T M W k ω' : Matrix (Fin n) (Fin n) ℝ)) p q)
      (Real.toNNReal s) ω =
      ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs0, hsT⟩
  rw [Ioc_eq_biUnion_grid hT hM] at hs_mem
  simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_Ioc, exists_prop] at hs_mem
  obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := hs_mem
  have hk_lt_hi : s < ((k + 1 : ℕ) : ℝ) * taspStepSize T M :=
    lt_of_le_of_ne hk_hi (hne_grid (k + 1))
  have hτ_mono : MonotoneOn (taspGridTime T M) (Set.Iic M) := fun i _ l _ hil ↦
    taspGridTime_mono hT.le M hil
  have hs_ioc : Real.toNNReal s ∈ Set.Ioc (taspGridTime T M k) (taspGridTime T M (k + 1)) := by
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0.le, coe_taspGridTime hT.le]
      exact hk_lo
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0.le, coe_taspGridTime hT.le]
      exact hk_hi
  rw [simpleHolding_of_mem_Ioc hτ_mono hk_lt hs_ioc ω,
    taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hk_lo.le hk_lt_hi ω]

/-- Measurability of the pathwise supremum `ω ↦ sSup_{u ∈ [0, t]} ‖R_δ(u, ω) - R(u, ω)‖_F^2`
for `t ∈ [0, T]`. -/
theorem measurable_sSup_eulerIto_sub_sol {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u))
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    (hR_cont : ∀ ω : Ω, Continuous (fun u : ℝ≥0 ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Measurable (fun ω ↦ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 t)) := by
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let E_step (m : ℕ) (s : ℝ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix (Fin n) (Fin n) ℝ) +
      (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
      (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
        (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
      (s - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
      Rhat m * ∑ j : Fin d,
        (W j (Real.toNNReal s) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)
  have hE_step_succ_grid : ∀ (k : ℕ) (ω : Ω),
      E_step k (((k + 1 : ℕ) : ℝ) * δ) ω = E_step (k + 1) (((k + 1 : ℕ) : ℝ) * δ) ω := by
    intro k ω
    have htime : Real.toNNReal (((k + 1 : ℕ) : ℝ) * δ) = taspGridTime T M (k + 1) := by
      ext
      rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le),
        coe_taspGridTime hT.le]
    have hsub2 : ((k + 1 : ℕ) : ℝ) * δ - (k : ℝ) * δ = δ := by push_cast; ring
    ext p q
    dsimp only [E_step]
    simp only [Finset.sum_range_succ, htime, hsub2, sub_self, zero_smul,
      Finset.sum_const_zero, mul_zero, add_zero, Matrix.add_apply, Matrix.zero_apply]
    ring
  have hE_step_cont : ∀ m ω, Continuous (fun s ↦ E_step m s ω) := by
    intro m ω
    dsimp only [E_step]
    refine (continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const)).add ?_
    refine continuous_const.mul (continuous_finset_sum_matrix Finset.univ fun j _ ↦ ?_)
    exact (((hcont j ω).comp continuous_real_toNNReal).sub continuous_const).smul continuous_const
  have hE_cont : ∀ ω, ContinuousOn (fun u ↦ eulerItoGridProcess BoI B R₀ T M W u ω)
      (Set.Icc 0 t) := by
    intro ω u hu
    have huT : u ≤ T := hu.2.trans htT
    rcases eq_or_lt_of_le huT with hu_eq | hu_lt
    · set m₀ := M - 1
      have hm_lt : m₀ < M := Nat.sub_lt (by omega) zero_lt_one
      have hm_succ : m₀ + 1 = M := Nat.sub_add_cancel hM
      have hlo : (m₀ : ℝ) * δ ≤ u := by
        rw [hu_eq, ← mul_taspStepSize_self T hM]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 1)) hδ_pos.le
      have hagree : Set.EqOn (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
          (E_step m₀ · ω) (Set.Icc 0 t ∩ Set.Icc ((m₀ : ℝ) * δ) T) := by
        intro s hs
        dsimp only
        rcases eq_or_lt_of_le hs.2.2 with hsT_eq | hsT_lt
        · have hidx : taspGridIndex T M s = M := by rw [hsT_eq, taspGridIndex_self hT M]
          have hE_eq : eulerItoGridProcess BoI B R₀ T M W s ω = E_step M s ω := by
            rw [eulerItoGridProcess_def, hidx]
          have hs_grid : s = ((m₀ + 1 : ℕ) : ℝ) * δ := by
            rw [hsT_eq, hm_succ, mul_taspStepSize_self T hM]
          rw [hE_eq, hs_grid, ← hm_succ, ← hE_step_succ_grid m₀ ω]
        · have hidx : taspGridIndex T M s = m₀ := by
            refine taspGridIndex_eq_of_mem_Ico hT hm_lt hs.2.1 ?_
            rw [hm_succ, mul_taspStepSize_self T hM]
            exact hsT_lt
          rw [eulerItoGridProcess_def, hidx]
      have hnhds : Set.Icc 0 t ∩ Set.Icc ((m₀ : ℝ) * δ) T ∈ 𝓝[Set.Icc 0 t] u := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg m₀) hδ_pos.le) with h0 | hpos
        · refine Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦ ⟨hs, ?_, hs.2.trans htT⟩
          linarith [hs.1]
        · have hlt_u : (m₀ : ℝ) * δ < u := by
            have h1 : (m₀ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hm_lt
            calc
              (m₀ : ℝ) * δ < (M : ℝ) * δ := mul_lt_mul_of_pos_right h1 hδ_pos
              _ = u := (mul_taspStepSize_self T hM).trans hu_eq.symm
          refine inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Set.Ioi ((m₀ : ℝ) * δ), isOpen_Ioi, hlt_u, ?_⟩)
          rintro s ⟨hs_gt, hs_icc⟩
          exact ⟨hs_gt.le, hs_icc.2.trans htT⟩
      exact ((hE_step_cont m₀ ω).continuousAt.continuousWithinAt).congr_of_eventuallyEq
        ((eventuallyEq_nhdsWithin_of_eqOn hagree).filter_mono (nhdsWithin_le_iff.mpr hnhds))
        (hagree ⟨hu, hlo, huT⟩)
    · let m := taspGridIndex T M u
      have hmem_u := taspGridIndex_mem_Icc hT hM hu.1 huT
      have hm_lt : m < M := by
        refine lt_of_le_of_ne hmem_u.1 fun heq ↦ ?_
        have h1 : (m : ℝ) * δ ≤ u := hmem_u.2.1
        rw [heq, mul_taspStepSize_self T hM] at h1
        exact not_le_of_gt hu_lt h1
      have hu_lo : (m : ℝ) * δ ≤ u := hmem_u.2.1
      have hu_hi : u < ((m + 1 : ℕ) : ℝ) * δ := by
        refine lt_of_le_of_ne hmem_u.2.2 fun heq ↦ ?_
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_lt) with hm1_lt | hm1_eq
        · have hstep : ((m + 1 : ℕ) : ℝ) * δ < (((m + 1) + 1 : ℕ) : ℝ) * δ := by
            push_cast; linarith
          have hidx : m = m + 1 := taspGridIndex_eq_of_mem_Ico hT hm1_lt heq.ge (heq ▸ hstep)
          omega
        · have hm1_eq' : m + 1 = M := hm1_eq
          have hT_eq : u = T := by
            rw [heq, hm1_eq', mul_taspStepSize_self T hM]
          linarith
      rcases eq_or_lt_of_le hu_lo with hu_grid | hu_gt
      · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hagree : Set.EqOn (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
              (E_step 0 · ω) (Set.Icc 0 t ∩ Set.Iio ((1 : ℕ) * δ)) := by
            intro s hs
            dsimp only
            have hidx : taspGridIndex T M s = 0 := by
              refine taspGridIndex_eq_of_mem_Ico hT (hm0 ▸ hm_lt) ?_ hs.2
              simpa using hs.1.1
            rw [eulerItoGridProcess_def, hidx]
          have hnhds : Set.Icc 0 t ∩ Set.Iio ((1 : ℕ) * δ) ∈ 𝓝[Set.Icc 0 t] u :=
            inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by simpa [hm0] using hu_hi)))
          exact ((hE_step_cont 0 ω).continuousAt.continuousWithinAt).congr_of_eventuallyEq
            ((eventuallyEq_nhdsWithin_of_eqOn hagree).filter_mono (nhdsWithin_le_iff.mpr hnhds))
            (hagree ⟨hu, by simpa [hm0] using hu_hi⟩)
        · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hk_lt : k < M := by omega
          have hk1_lt : k + 1 < M := by omega
          have hu_eq_k : u = ((k + 1 : ℕ) : ℝ) * δ := by rw [← hu_grid, hk_eq]
          have h_left : ContinuousWithinAt (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
              (Set.Icc 0 t ∩ Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) u := by
            have hagree : Set.EqOn (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
                (E_step k · ω)
                (Set.Icc 0 t ∩ Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) := by
              intro s hs
              dsimp only
              rcases eq_or_lt_of_le hs.2.2 with hs_eq | hs_lt
              · have hidx : taspGridIndex T M s = k + 1 := by
                  refine taspGridIndex_eq_of_mem_Ico hT hk1_lt hs_eq.ge ?_
                  rw [hs_eq]
                  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self (k + 1))) hδ_pos
                have hE_eq : eulerItoGridProcess BoI B R₀ T M W s ω = E_step (k + 1) s ω := by
                  rw [eulerItoGridProcess_def, hidx]
                rw [hE_eq, hs_eq, hE_step_succ_grid k ω]
              · have hidx : taspGridIndex T M s = k :=
                  taspGridIndex_eq_of_mem_Ico hT hk_lt hs.2.1.le hs_lt
                rw [eulerItoGridProcess_def, hidx]
            exact ((hE_step_cont k ω).continuousAt.continuousWithinAt).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn hagree)
              (hagree ⟨hu, by
                rw [hu_eq_k]
                exact ⟨mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hδ_pos,
                  le_rfl⟩⟩)
          have h_right : ContinuousWithinAt (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
              (Set.Icc 0 t ∩ Set.Ico (((k + 1 : ℕ) : ℝ) * δ) (((k + 2 : ℕ) : ℝ) * δ)) u := by
            have hagree : Set.EqOn (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
                (E_step (k + 1) · ω)
                (Set.Icc 0 t ∩ Set.Ico (((k + 1 : ℕ) : ℝ) * δ) (((k + 2 : ℕ) : ℝ) * δ)) := by
              intro s hs
              dsimp only
              have hidx : taspGridIndex T M s = k + 1 :=
                taspGridIndex_eq_of_mem_Ico hT hk1_lt hs.2.1 hs.2.2
              rw [eulerItoGridProcess_def, hidx]
            exact ((hE_step_cont (k + 1) ω).continuousAt.continuousWithinAt).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn hagree)
              (hagree ⟨hu, by
                rw [hu_eq_k]
                exact ⟨le_rfl,
                  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self (k + 1))) hδ_pos⟩⟩)
          have hunion := h_left.union h_right
          have hlo_u : (k : ℝ) * δ < u := by
            rw [hu_eq_k]
            exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hδ_pos
          have hhi_u : u < ((k + 2 : ℕ) : ℝ) * δ := by
            rw [hu_eq_k]
            exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self (k + 1))) hδ_pos
          have hnhds : Set.Icc 0 t ∩ Set.Ioo ((k : ℝ) * δ) (((k + 2 : ℕ) : ℝ) * δ) ∈
              𝓝[Set.Icc 0 t] u :=
            inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hlo_u, hhi_u⟩))
          refine hunion.mono_of_mem_nhdsWithin (Filter.mem_of_superset hnhds fun s hs ↦ ?_)
          rcases le_or_gt s (((k + 1 : ℕ) : ℝ) * δ) with hle | hgt
          · exact Or.inl ⟨hs.1, hs.2.1, hle⟩
          · exact Or.inr ⟨hs.1, hgt.le, hs.2.2⟩
      · have hagree : Set.EqOn (fun s ↦ eulerItoGridProcess BoI B R₀ T M W s ω)
            (E_step m · ω)
            (Set.Icc 0 t ∩ Set.Ioo ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ)) := by
          intro s hs
          dsimp only
          have hidx : taspGridIndex T M s = m :=
            taspGridIndex_eq_of_mem_Ico hT hm_lt hs.2.1.le hs.2.2
          rw [eulerItoGridProcess_def, hidx]
        have hnhds : Set.Icc 0 t ∩ Set.Ioo ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) ∈
            𝓝[Set.Icc 0 t] u :=
          inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hu_gt, hu_hi⟩))
        exact ((hE_step_cont m ω).continuousAt.continuousWithinAt).congr_of_eventuallyEq
          ((eventuallyEq_nhdsWithin_of_eqOn hagree).filter_mono (nhdsWithin_le_iff.mpr hnhds))
          (hagree ⟨hu, hu_gt, hu_hi⟩)
  let q_pt (k : ℕ) : ℝ :=
    ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) / ((max 1 k.unpair.2 : ℕ) : ℝ) * t
  have hq_mem : ∀ k, q_pt k ∈ Set.Icc 0 t := by
    intro k
    dsimp only [q_pt]
    have hden : (0 : ℝ) < ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) ≤
        ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    have hfrac_nn : 0 ≤ ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
        ((max 1 k.unpair.2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hfrac_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
        ((max 1 k.unpair.2 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum_le
    exact ⟨mul_nonneg hfrac_nn ht0, by nlinarith⟩
  have hsup_iSup : ∀ ω, sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 t) =
      ⨆ k : ℕ, ‖eulerItoGridProcess BoI B R₀ T M W (q_pt k) ω -
        (R (Real.toNNReal (q_pt k)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
    intro ω
    have hcont_fn : ContinuousOn (fun u ↦
        ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) (Set.Icc 0 t) :=
      ((hE_cont ω).sub ((hR_cont ω).comp continuous_real_toNNReal).continuousOn).norm.pow 2
    have hbdd_all : BddAbove ((fun u ↦
        ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 t) :=
      (isCompact_Icc.image_of_continuousOn hcont_fn).bddAbove
    have hbdd_q : BddAbove (Set.range fun k : ℕ ↦
        ‖eulerItoGridProcess BoI B R₀ T M W (q_pt k) ω -
          (R (Real.toNNReal (q_pt k)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := by
      refine ⟨sSup ((fun u ↦
        ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 t), ?_⟩
      rintro _ ⟨k, rfl⟩
      exact le_csSup hbdd_all ⟨q_pt k, hq_mem k, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, 0, ⟨le_rfl, ht0⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hu0 : u = 0 := le_antisymm (ht_zero ▸ hu.2) hu.1
        have hq0 : q_pt 0 = 0 := by simp [q_pt, ← ht_zero]
        rw [hu0, ← hq0]
        exact le_ciSup hbdd_q 0
      · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr, hclose⟩ := Metric.continuousOn_iff.mp hcont_fn u hu η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (t / r)
        let N' := max 1 N
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
        let a := Nat.floor (u / t * (N' : ℝ))
        let k := Nat.pair a N'
        have ha_le_N' : a ≤ N' := by
          refine Nat.floor_le_of_le ?_
          have hfrac : u / t ≤ 1 := (div_le_one ht_pos).mpr hu.2
          nlinarith
        have hq_eq : q_pt k = (a : ℝ) / (N' : ℝ) * t := by
          have hmax1 : max 1 N' = N' := max_eq_right (le_max_left 1 N)
          simp only [q_pt, k, Nat.unpair_pair, hmax1, Nat.min_eq_left ha_le_N']
        have hdist : dist (q_pt k) u < r := by
          rw [Real.dist_eq, hq_eq]
          have hfl_lo : (a : ℝ) ≤ u / t * (N' : ℝ) :=
            Nat.floor_le (mul_nonneg (div_nonneg hu.1 ht_pos.le) hN'_pos.le)
          have hfl_hi : u / t * (N' : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlo : (a : ℝ) / (N' : ℝ) * t ≤ u := by
            have h1 : (a : ℝ) / (N' : ℝ) ≤ u / t := (div_le_iff₀ hN'_pos).mpr hfl_lo
            exact (le_div_iff₀ ht_pos).mp h1
          have hhi : u < (a : ℝ) / (N' : ℝ) * t + t / (N' : ℝ) := by
            have h1 : u / t < ((a : ℝ) + 1) / (N' : ℝ) := (lt_div_iff₀ hN'_pos).mpr hfl_hi
            have h2 : u < (((a : ℝ) + 1) / (N' : ℝ)) * t := (div_lt_iff₀ ht_pos).mp h1
            have h3 : (((a : ℝ) + 1) / (N' : ℝ)) * t = (a : ℝ) / (N' : ℝ) * t + t / (N' : ℝ) := by
              ring
            linarith
          rw [abs_of_nonpos (by linarith)]
          have htN : t / (N' : ℝ) < r := by
            rw [div_lt_iff₀ hN'_pos]
            have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
            have h1 := (div_lt_iff₀ hr).mp hN
            nlinarith
          linarith
        have hval := abs_lt.mp (hclose (q_pt k) (hq_mem k) hdist)
        have hle_sup := le_ciSup hbdd_q k
        linarith
    · refine ciSup_le fun k ↦ le_csSup hbdd_all ⟨q_pt k, hq_mem k, rfl⟩
  rw [funext hsup_iSup]
  refine Measurable.iSup fun k ↦ ?_
  have hE_k : Measurable (fun ω ↦ eulerItoGridProcess BoI B R₀ T M W (q_pt k) ω) := by
    simp_rw [eulerItoGridProcess_def]
    let m := taspGridIndex T M (q_pt k)
    have hdrift_l : ∀ l, Measurable (fun ω ↦
        δ • ((taspIterate BoI B R₀ T M W l ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspIterate BoI B R₀ T M W l ω : Matrix (Fin n) (Fin n) ℝ))) := fun l ↦
      measurable_matrix_smul.comp (measurable_const.prodMk
        (measurable_matrix_mul.comp ((hRk_meas l).prodMk (hBoI_meas.comp (hRk_meas l)))))
    have hdiff_l : ∀ (u v : ℝ≥0) (l : ℕ), Measurable (fun ω ↦
        (taspIterate BoI B R₀ T M W l ω : Matrix (Fin n) (Fin n) ℝ) *
          ∑ j : Fin d, (W j u ω - W j v ω) •
            B j (taspIterate BoI B R₀ T M W l ω : Matrix (Fin n) (Fin n) ℝ)) := by
      intro u v l
      refine measurable_matrix_mul.comp ((hRk_meas l).prodMk ?_)
      refine measurable_finset_sum_matrix (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
      exact measurable_matrix_smul.comp
        ((((hmeas j u).measurable).sub ((hmeas j v).measurable)).prodMk
          ((hB_meas j).comp (hRk_meas l)))
    exact measurable_matrix_add.comp ((measurable_matrix_add.comp ((measurable_matrix_add.comp
      ((measurable_matrix_add.comp (measurable_const.prodMk
        (measurable_finset_sum_matrix (Finset.range m) fun l _ ↦ hdrift_l l))).prodMk
        (measurable_finset_sum_matrix (Finset.range m) fun l _ ↦
          hdiff_l (taspGridTime T M (l + 1)) (taspGridTime T M l) l))).prodMk
      (measurable_matrix_smul.comp (measurable_const.prodMk
        (measurable_matrix_mul.comp ((hRk_meas m).prodMk (hBoI_meas.comp (hRk_meas m)))))))).prodMk
      (hdiff_l (Real.toNNReal (q_pt k)) (taspGridTime T M m) m))
  exact measurable_frobenius_norm_sq
    (measurable_matrix_sub.comp (hE_k.prodMk (hR_meas (Real.toNNReal (q_pt k)))))

/-- Pathwise quadratic upper bound on `‖R_δ(u, ω) - R(u, ω)‖_F^2` for `u ∈ [0, T]` in terms of
the running Brownian oscillation `incrementRunningMaxAbs (W j) 0 (Real.toNNReal T) ω`. -/
lemma frobenius_norm_sq_eulerIto_sub_sol_le {n d : ℕ} {Ω : Type*}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) (ω : Ω) :
    let δ := taspStepSize T M
    let Tnn := Real.toNNReal T
    ‖eulerItoGridProcess BoI B R₀ T M W u ω -
      (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
      2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
        2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
          ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := by
  intro δ Tnn
  have hC_nn : 0 ≤ C := hC.1
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let m := taspGridIndex T M u
  have hm_le : m ≤ M := (taspGridIndex_mem_Icc hT hM hu0 huT).1
  let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
  have hW_diff : ∀ {s₁ s₂ : ℝ≥0}, s₁ ≤ Tnn → s₂ ≤ Tnn → ∀ j : Fin d,
      |W j s₁ ω - W j s₂ ω| ≤ 2 * incrementRunningMaxAbs (W j) 0 Tnn ω := by
    intro s₁ s₂ hs₁ hs₂ j
    have h1 := le_incrementRunningMaxAbs_of_mem_Icc (hcont j ω) ⟨zero_le, hs₁⟩
    have h2 := le_incrementRunningMaxAbs_of_mem_Icc (hcont j ω) ⟨zero_le, hs₂⟩
    calc
      |W j s₁ ω - W j s₂ ω| = |(W j s₁ ω - W j 0 ω) - (W j s₂ ω - W j 0 ω)| := by ring_nf
      _ ≤ |W j s₁ ω - W j 0 ω| + |W j s₂ ω - W j 0 ω| := abs_sub _ _
      _ ≤ 2 * incrementRunningMaxAbs (W j) 0 Tnn ω := by linarith
  have hτ_le : ∀ k ≤ M, taspGridTime T M k ≤ Tnn := by
    intro k hk
    rw [← NNReal.coe_le_coe, coe_taspGridTime hT.le, Real.coe_toNNReal T hT.le]
    conv_rhs => rw [← mul_taspStepSize_self T hM]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ_pos.le
  have hdiff_k : ∀ {k : ℕ} {s₁ s₂ : ℝ≥0}, s₁ ≤ Tnn → s₂ ≤ Tnn →
      ‖Rhat k * ∑ j : Fin d, (W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖ ≤
        2 * Real.sqrt n * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
    intro k s₁ s₂ hs₁ hs₂
    have hsum : ‖∑ j : Fin d, (W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖ ≤
        2 * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
      calc
        ‖∑ j : Fin d, (W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖
          ≤ ∑ j : Fin d, ‖(W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, (2 * incrementRunningMaxAbs (W j) 0 Tnn ω) * C := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hW_diff hs₁ hs₂ j) (hC.2.2 j (taspIterate BoI B R₀ T M W k ω))
            (norm_nonneg _) (mul_nonneg zero_le_two
              ((abs_nonneg _).trans
                (le_incrementRunningMaxAbs_of_mem_Icc (hcont j ω) ⟨le_rfl, zero_le⟩)))
        _ = 2 * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      ‖Rhat k * ∑ j : Fin d, (W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖
        ≤ ‖Rhat k‖ * ‖∑ j : Fin d, (W j s₁ ω - W j s₂ ω) • B j (Rhat k)‖ := norm_mul_le _ _
      _ ≤ Real.sqrt n * (2 * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) := by
        rw [frobenius_norm_specialOrthogonalGroup (taspIterate BoI B R₀ T M W k ω)]
        exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg n)
      _ = 2 * Real.sqrt n * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by ring
  have hE_norm : ‖eulerItoGridProcess BoI B R₀ T M W u ω‖ ≤
      Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C) +
        2 * ((M : ℝ) + 1) * Real.sqrt n * C *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
    rw [eulerItoGridProcess_def]
    have h1 : ‖(R₀ : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
      frobenius_norm_specialOrthogonalGroup R₀
    have h2 : ‖∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))‖ ≤
        (m : ℝ) * (δ * (Real.sqrt n * C)) := by
      calc
        ‖∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))‖
          ≤ ∑ k ∈ Finset.range m, ‖δ • (Rhat k * BoI (Rhat k))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range m, δ * (Real.sqrt n * C) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
          calc
            ‖Rhat k * BoI (Rhat k)‖ ≤ ‖Rhat k‖ * ‖BoI (Rhat k)‖ := norm_mul_le _ _
            _ ≤ Real.sqrt n * C := by
              rw [frobenius_norm_specialOrthogonalGroup (taspIterate BoI B R₀ T M W k ω)]
              exact mul_le_mul_of_nonneg_left (hC.2.1 (taspIterate BoI B R₀ T M W k ω))
                (Real.sqrt_nonneg n)
        _ = (m : ℝ) * (δ * (Real.sqrt n * C)) := by simp
    have h3 : ‖(u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))‖ ≤ δ * (Real.sqrt n * C) := by
      have hrem_nn : 0 ≤ u - (m : ℝ) * δ :=
        sub_nonneg.mpr (taspGridIndex_mem_Icc hT hM hu0 huT).2.1
      have hrem_le : u - (m : ℝ) * δ ≤ δ := by
        have hhi := (taspGridIndex_mem_Icc hT hM hu0 huT).2.2
        have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
        linarith
      rw [norm_smul, Real.norm_of_nonneg hrem_nn]
      refine mul_le_mul hrem_le ?_ (norm_nonneg _) hδ_pos.le
      calc
        ‖Rhat m * BoI (Rhat m)‖ ≤ ‖Rhat m‖ * ‖BoI (Rhat m)‖ := norm_mul_le _ _
        _ ≤ Real.sqrt n * C := by
          rw [frobenius_norm_specialOrthogonalGroup (taspIterate BoI B R₀ T M W m ω)]
          exact mul_le_mul_of_nonneg_left (hC.2.1 (taspIterate BoI B R₀ T M W m ω))
            (Real.sqrt_nonneg n)
    have h4 : ‖∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
        (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)‖ ≤
        (m : ℝ) * (2 * Real.sqrt n * C *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) := by
      calc
        ‖∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)‖
          ≤ ∑ k ∈ Finset.range m, ‖Rhat k * ∑ j : Fin d,
              (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range m, 2 * Real.sqrt n * C *
              ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < m := Finset.mem_range.mp hk
          exact hdiff_k (hτ_le (k + 1) (by omega)) (hτ_le k (by omega))
        _ = (m : ℝ) * (2 * Real.sqrt n * C *
              ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) := by simp
    have h5 : ‖Rhat m * ∑ j : Fin d,
        (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ ≤
        2 * Real.sqrt n * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω :=
      hdiff_k (Real.toNNReal_le_toNNReal huT) (hτ_le m hm_le)
    have hm_cast : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_le
    have htri : ‖(R₀ : Matrix (Fin n) (Fin n) ℝ) +
        (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
        (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
          (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
        (u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
        Rhat m * ∑ j : Fin d,
          (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ ≤
        ‖(R₀ : Matrix (Fin n) (Fin n) ℝ)‖ +
          ‖∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))‖ +
          ‖∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)‖ +
          ‖(u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))‖ +
          ‖Rhat m * ∑ j : Fin d,
            (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ := by
      calc
        _ ≤ ‖(R₀ : Matrix (Fin n) (Fin n) ℝ) +
              (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
              (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
              (u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))‖ +
            ‖Rhat m * ∑ j : Fin d,
              (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ :=
          norm_add_le _ _
        _ ≤ ‖(R₀ : Matrix (Fin n) (Fin n) ℝ) +
              (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
              (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k))‖ +
            ‖(u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))‖ +
            ‖Rhat m * ∑ j : Fin d,
              (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖(R₀ : Matrix (Fin n) (Fin n) ℝ) +
              (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k)))‖ +
            ‖∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
              (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)‖ +
            ‖(u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m))‖ +
            ‖Rhat m * ∑ j : Fin d,
              (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have hm_drift : (m : ℝ) * (δ * (Real.sqrt n * C)) + δ * (Real.sqrt n * C) ≤
        ((M : ℝ) + 1) * δ * (Real.sqrt n * C) := by
      have hnonneg : 0 ≤ δ * (Real.sqrt n * C) :=
        mul_nonneg hδ_pos.le (mul_nonneg (Real.sqrt_nonneg n) hC_nn)
      nlinarith
    have hm_diff : (m : ℝ) * (2 * Real.sqrt n * C *
        ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) +
        2 * Real.sqrt n * C * ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω ≤
        2 * ((M : ℝ) + 1) * Real.sqrt n * C *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
      have hnonneg : 0 ≤ 2 * Real.sqrt n * C *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
        refine mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg n)) hC_nn)
          (Finset.sum_nonneg fun j _ ↦ ?_)
        exact (abs_nonneg _).trans
          (le_incrementRunningMaxAbs_of_mem_Icc (hcont j ω) ⟨le_rfl, zero_le⟩)
      nlinarith
    linarith
  have hdiff_norm : ‖eulerItoGridProcess BoI B R₀ T M W u ω -
      (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) +
        (2 * ((M : ℝ) + 1) * Real.sqrt n * C) *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω := by
    have hR_norm : ‖(R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
      frobenius_norm_specialOrthogonalGroup (R (Real.toNNReal u) ω)
    calc
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖
        ≤ ‖eulerItoGridProcess BoI B R₀ T M W u ω‖ +
            ‖(R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hsq1 : ‖eulerItoGridProcess BoI B R₀ T M W u ω -
      (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
      2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
        2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) *
          ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    set a₀ := 2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)
    set b₀ := (2 * ((M : ℝ) + 1) * Real.sqrt n * C) *
      ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω
    nlinarith [sq_nonneg (a₀ - b₀)]
  have hsq2 : (∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 ≤
      (d : ℝ) * ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (fun j : Fin d ↦ incrementRunningMaxAbs (W j) 0 Tnn ω)
  calc
    ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2
      ≤ 2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
          2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) *
            ∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := hsq1
    _ = 2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
          2 * (2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 *
            (∑ j : Fin d, incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := by ring
    _ ≤ 2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
          2 * (2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 *
            ((d : ℝ) * ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2) := by
      gcongr
    _ = 2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
          2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
            ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2 := by ring

/-- Uniform $L^1$ integrability of the pathwise supremum
`ω ↦ sSup_{u ∈ [0, T]} ‖R_δ(u, ω) - R(u, ω)‖_F^2`. -/
theorem integrable_sSup_eulerIto_sub_sol {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    (hR_cont : ∀ ω : Ω, Continuous (fun u : ℝ≥0 ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :
    Integrable (fun ω ↦ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P := by
  have hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u) := fun j u ↦
    ((hW.2.2.1 j u).mono (ℱ.le u) le_rfl).stronglyMeasurable
  let δ := taspStepSize T M
  let Tnn : ℝ≥0 := Real.toNNReal T
  let K₀ : ℝ := 2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2
  let K₁ : ℝ := 2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ))
  let dom (ω : Ω) : ℝ :=
    K₀ + K₁ * ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2
  have hdom_int : Integrable dom P := by
    refine (integrable_const K₀).add
      ((integrable_finset_sum_idx Finset.univ fun j _ ↦ ?_).const_mul K₁)
    exact (hW.coord_isFilteredPreBrownianReal j).integrable_incrementRunningMaxAbs_pow
      (hmeas j) (hcont j) zero_le 2
  have hpt_le : ∀ ω : Ω, ∀ u ∈ Set.Icc (0 : ℝ) T,
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ dom ω :=
    fun ω u hu ↦ frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM hu.1 hu.2 ω
  have hsup_meas : AEStronglyMeasurable (fun ω ↦ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P :=
    (measurable_sSup_eulerIto_sub_sol (t := T) hmeas hcont hBoI_meas hB_meas
      R₀ hR_meas hR_cont hT hM hRk_meas hT.le (le_refl T)).aestronglyMeasurable
  refine hdom_int.mono' hsup_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsup_nn : 0 ≤ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
    have hbdd : BddAbove ((fun u ↦
        ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨dom ω, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hpt_le ω u hu
    exact (sq_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  rw [Real.norm_of_nonneg hsup_nn]
  exact csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hpt_le ω u hu)

/-- Nonnegativity and interval-monotonicity of the pathwise supremum
`sSup_{u ∈ [0, t]} ‖R_δ(u, ω) - R(u, ω)‖_F^2` for `0 ≤ t ≤ T`. -/
theorem sSup_eulerIto_sub_sol_bounds {n d : ℕ} {Ω : Type*}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) :
    0 ≤ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 s) ∧
    sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 s) ≤
    sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 t) := by
  let δ := taspStepSize T M
  let Tnn : ℝ≥0 := Real.toNNReal T
  let Bnd : ℝ :=
    2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
      2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
        ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 Tnn ω) ^ 2
  have hbdd_of : ∀ {r : ℝ}, r ≤ T → BddAbove ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 r) := by
    intro r hrT
    refine ⟨Bnd, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM hu.1 (hu.2.trans hrT) ω
  refine ⟨?_, ?_⟩
  · exact (sq_nonneg _).trans (le_csSup (hbdd_of (hst.trans htT)) ⟨0, ⟨le_rfl, hs0⟩, rfl⟩)
  · exact csSup_le_csSup (hbdd_of htT) ⟨_, 0, ⟨le_rfl, hs0⟩, rfl⟩
      (Set.image_mono (Set.Icc_subset_Icc_right hst))

end ConvergenceHelpers

end Papers.arxiv_2504_12650
